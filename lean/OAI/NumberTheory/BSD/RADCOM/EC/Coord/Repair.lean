module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Round

/-! # Rounding partial projections

For the ordinary scalar splitter we use local optimal-entry-cost
projections at places of a number field. These lie in a finite
menu, over the number field: pick a maximal minor in absolute value.
Then repair to a global solution using small columns.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
set_option autoImplicit false

open Matrix
variable {F : NF} {k n : ℕ} {A : Matrix (Fin k) (Fin n) KB}

public lemma inv_field {M : Matrix (Fin k) (Fin k) KB} (h : ∀ i j, M i j ∈ F)
    (i j) : M⁻¹ i j ∈ F := by
  let B : Matrix (Fin k) (Fin k) F := of fun i j => ⟨M i j, h i j⟩
  change ((algebraMap F KB).mapMatrix B)⁻¹ i j ∈ F
  rw [inv_def, Ring.inverse_eq_inv, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact mul_mem (inv_mem B.det.property) (B.adjugate i j).property

private lemma minor_ne (ha : Function.Surjective A.mulVec) :
    ∃ f : Fin k → Fin n, (A.submatrix id f).det ≠ 0 := by
  choose l hl using fun i => ha (Pi.single i (1 : KB))
  let d := (detRowAlternating (n := Fin k) (R := KB)).toMultilinearMap
  let g i j := l i j • Aᵀ j
  have h (i) : (∑ j, g i j) = (1 : Matrix (Fin k) (Fin k) KB) i := by
    funext k
    simp only [Matrix.one_apply, eq_comm (a := i)]
    rw [← Pi.single_apply, ← hl, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  by_contra! hh
  have e : (1 : KB) = 0 := by
    calc
      _ = d (fun i => ∑ j, g i j) := by simp_rw [h]; exact det_one.symm
      _ = 0 := by
        rw [d.map_sum g]
        apply Finset.sum_eq_zero
        intro f _
        unfold g
        rw [d.map_smul_univ]
        have z : d (fun i => Aᵀ (f i)) = 0 := (det_transpose _).trans (hh f)
        rw [z, smul_zero]
  exact one_ne_zero e

private def put (f : Fin k → Fin n) : Matrix (Fin n) (Fin k) KB :=
  of fun j i => if j = f i then 1 else 0

private def pivotRight (A : Matrix (Fin k) (Fin n) KB) (f : Fin k → Fin n) :
    Matrix (Fin n) (Fin k) KB :=
  put f * (A.submatrix id f)⁻¹

public lemma field_mprod {l : ℕ} {B : Matrix (Fin n) (Fin l) KB}
    (ha : ∀ i j, A i j ∈ F) (hb : ∀ i j, B i j ∈ F) (i j) :
    (A * B) i j ∈ F := by
  rw [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (ha ..) (hb ..)

private lemma field_pivot (ha : ∀ i j, A i j ∈ F) (f : Fin k → Fin n) :
    ∀ i j, pivotRight A f i j ∈ F :=
  field_mprod (fun _ _ => by rw [put, of_apply]; split <;> simp) (inv_field fun _ _ => ha ..)

private lemma put_bound {r} (v : Abs r) {f : Fin k → Fin n} (hf : Function.Injective f)
    (ha : ∀ i j, v.abs (A i j) ≤ 1) (i j) :
    v.abs ((put f * A) i j) ≤ 1 := by
  by_cases h : ∃ t, i = f t
  · obtain ⟨t,rfl⟩ := h
    simpa [Matrix.mul_apply, put, hf.eq_iff] using ha t j
  · push Not at h
    simp [Matrix.mul_apply, put, h]

private lemma best_pivot (ha : Function.Surjective A.mulVec) {r} (v : Abs r) :
    ∃ f, A * pivotRight A f = 1 ∧ ∀ i j, v.abs ((pivotRight A f * A) i j) ≤ 1 := by
  obtain ⟨g,hg⟩ := minor_ne ha
  have : Nonempty (Fin k → Fin n) := ⟨g⟩
  obtain ⟨f,hf⟩ := Finite.exists_max fun f => v.abs (A.submatrix id f).det
  let M := A.submatrix id f
  have pos : 0 < v.abs M.det := (v.abs.pos hg).trans_le (hf g)
  have hu : IsUnit M.det := (v.abs.pos_iff.mp pos).isUnit
  have inj : Function.Injective f := fun i j e => by
    by_contra h
    exact hu.ne_zero (det_zero_of_column_eq h (fun _ => by simp [M, e]))
  refine ⟨f, ?_, fun i j => ?_⟩
  · rw [pivotRight, ← Matrix.mul_assoc]
    have e : A * put f = M := by ext; simp [Matrix.mul_apply, put, M]
    rw [e]
    exact mul_nonsing_inv M hu
  rw [pivotRight, Matrix.mul_assoc]
  apply put_bound v inj
  intro i j
  have e := congrFun (det_smul_inv_mulVec_eq_cramer M (Aᵀ j) hu) i
  change M.det * (M⁻¹ * A) i j = _ at e
  have e' : M.updateCol i (Aᵀ j) = A.submatrix id (Function.update f i j) := by
    ext a b
    simp [M, updateCol_apply, Function.update_apply, apply_ite (A a)]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← map_mul, e, cramer_apply, e', mul_one]
  exact hf _

/-- Seatwise right inverses with projections entrywise bounded by one. -/
public lemma right_seat (ha : Function.Surjective A.mulVec) (h : ∀ i j, A i j ∈ F) :
    ∃ u : Seat F → Matrix (Fin n) (Fin k) KB, (Set.range u).Finite ∧
      (∀ s i j, u s i j ∈ F) ∧ (∀ s, A * u s = 1) ∧
      ∀ r (v : Abs r) i j, v.abs ((u (seat F v) * A) i j) ≤ 1 := by
  choose f h1 h2 using fun s : Seat F => best_pivot ha s.2.lift
  refine ⟨pivotRight A ∘ f, (Set.finite_range _).subset (Set.range_comp_subset_range ..),
    fun s => field_pivot h (f s), h1, fun r v i j => ?_⟩
  have e : v.restr F = (seat F v).2.lift.restr F := by simp [seat]
  rw [Function.comp_apply, AV.restr_eq_iff.mp e _ (field_mprod (field_pivot h _) h i j)]
  exact h2 _ i j

open Real Filter

/-- The uniform arithmetic smallness condition. -/
public structure Tiny (F : NF) (B : ℝ) (x : KB) : Prop where
  field : x ∈ F
  bound {r} (v : Abs r) : v.abs x ≤ archLoss r B

public theorem tiny_iff {B : ℝ} {x : KB} :
    Tiny F B x ↔ x ∈ F ∧ IsIntegral ℤ x ∧ ∀ v : Abs none, v.abs x ≤ B := by
  rw [Abs.integral_iff]
  exact ⟨fun h => ⟨h.field, fun p v => h.bound v, h.bound⟩,
    fun h => ⟨h.1, fun {r} v => by cases r; exact h.2.2 v; exact h.2.1 _ v⟩⟩

@[expose] public def TinyGen (F : NF) (B : ℝ) (W : Submodule KB (Fin n → KB)) : Prop :=
  W ≤ Submodule.span KB {x | x ∈ W ∧ ∀ i, Tiny F B (x i)}

private lemma coefficients {S : Set (Fin n → KB)} [Fintype S]
    (hs : ∀ v : S, ∀ i, v.val i ∈ F) {x} (hx : ∀ i, x i ∈ F)
    (h : x ∈ Submodule.span KB S) :
    ∃ c : S → KB, (∀ j, c j ∈ F) ∧ ∑ j, c j • j.val = x := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun KB (v := (Subtype.val : S → _))
    (x := x)).mp (by simpa)
  obtain ⟨g,hg⟩ := (Algebra.linearMap F KB).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F KB).injective)
  let f := (Algebra.linearMap F KB).comp g
  refine ⟨f ∘ b, fun _ => (g _).property, ?_⟩
  funext i
  have e : f (x i) = x i :=
    congrArg (Algebra.linearMap F KB) (DFunLike.congr_fun hg ⟨x i, hx i⟩)
  rw [← e, ← hb, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change f (b j) * _ = f (b j * _)
  rw [mul_comm, mul_comm (b j)]
  exact (map_smul f (⟨j.val i,hs j i⟩ : F) (b j)).symm

private lemma round_short {a : Seat F → KB} (ha : ∀ s, a s ∈ F)
    (hf : (Set.range a).Finite) :
    ∃ b ∈ F, ∀ r (v : Abs r), v.abs (b - a (seat F v)) ≤ archLoss r (exp (fee F ∅)) := by
  have ht : FinTail a := by
    filter_upwards [(eventually_all_finite hf).mpr (fun x _ => Abs.cofinite_le_one x)] with p h v
    exact h _ (Set.mem_range_self _) v
  obtain ⟨b,hb,h1,-,h2⟩ := approx0 ∅ ha ht
  exact ⟨b,hb,fun r v => by cases r; exact h2 v; exact h1 _ v⟩

private lemma abs_many {r} (v : Abs r) {ι : Type*} [Fintype ι] {D B C : ℝ}
    (hd : (Fintype.card ι : ℝ) ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {a b : ι → KB} (ha : ∀ i, v.abs (a i) ≤ archLoss r B) (hb : ∀ i, v.abs (b i) ≤ archLoss r C) :
    v.abs (∑ i, a i * b i) ≤ archLoss r (D * (B * C)) := by
  rw [archLoss_mul, archLoss_mul]
  refine (v.sum_le _ (mul_nonneg (archLoss_nonneg r hB) (archLoss_nonneg r hC)) ?_).trans ?_
  · intro i _
    rw [map_mul]
    exact mul_le_mul (ha i) (hb i) (v.abs.nonneg _) (archLoss_nonneg r hB)
  · rw [Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (archLoss_mono r hd)
      (mul_nonneg (archLoss_nonneg r hB) (archLoss_nonneg r hC))

private lemma repair {B : ℝ} (hB : 0 ≤ B) {W : Submodule KB (Fin n → KB)}
    (hw : TinyGen F B W) {x : Seat F → Fin n → KB}
    (hx : ∀ s i, x s i ∈ F) (hf : (Set.range x).Finite) (hm : ∀ s t, x s - x t ∈ W) :
    ∃ y : Fin n → KB, (∀ i, y i ∈ F) ∧ (∀ s, y - x s ∈ W) ∧
      ∀ r (v : Abs r) i, v.abs (y i - x (seat F v) i) ≤
        archLoss r (n * (exp (fee F ∅) * B)) := by
  obtain ⟨S,hS,g,lin⟩ := exists_linearIndependent KB {x | x ∈ W ∧ ∀ i, Tiny F B (x i)}
  have := lin.finite
  let := Fintype.ofFinite S
  have hsf (j : S) (i) : j.val i ∈ F := ((hS j.property).2 i).field
  let := hf.fintype
  let lift (s) : Set.range x := ⟨x s,s,rfl⟩
  obtain ⟨t⟩ := (inferInstance : Nonempty (Seat F))
  have expand (z : Set.range x) :
      ∃ c : S → KB, (∀ j, c j ∈ F) ∧ ∑ j, c j • j.val = z.val - x t := by
    rcases z with ⟨-,s,rfl⟩
    exact coefficients hsf (fun _ => sub_mem (hx ..) (hx ..)) (g.ge (hw (hm ..)))
  choose c hc he using expand
  choose b hb hbd using fun j => round_short (fun s => hc (lift s) j)
    ((Set.finite_range (fun z => c z j)).subset (by rintro _ ⟨s,rfl⟩; exact ⟨lift s,rfl⟩))
  let y := ∑ j, b j • j.val + x t
  have diff (s) : y - x s = ∑ j, (b j - c (lift s) j) • j.val := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, he]
    unfold y lift
    dsimp
    abel
  refine ⟨y, fun i => ?_, fun s => ?_, fun r v i => ?_⟩
  · simp only [y, Pi.add_apply, Finset.sum_apply]
    exact add_mem (sum_mem fun j _ => mul_mem (hb j) (hsf j i)) (hx t i)
  · rw [diff]
    exact W.sum_mem (fun j _ => W.smul_mem _ (hS j.property).1)
  · rw [← Pi.sub_apply, diff, Finset.sum_apply]
    have card : Fintype.card S ≤ n := by simpa using lin.fintype_card_le_finrank
    exact abs_many v (by exact_mod_cast card) (exp_nonneg _) hB
      (fun j => hbd j r v) (fun j => ((hS j.property).2 i).bound v)

/-- General-purpose optimal scalar splitting up to bounded-cost error. -/
public theorem repair_pivot (ha : Function.Surjective A.mulVec)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : TinyGen F B (LinearMap.ker A.mulVecLin)) (h : ∀ i j, Tiny F C (A i j))
    {z : KB} (hz : z ∈ F) (iz : IsIntegral ℤ z) :
    ∃ Y : Matrix (Fin n) (Fin k) KB, A * Y = z • (1 : Matrix (Fin k) (Fin k) KB) ∧
      (∀ i j, (Y * A) i j ∈ F) ∧ (∀ i j, IsIntegral ℤ ((Y * A) i j)) ∧
      (∀ (v : Abs none) i j,
        v.abs ((Y * A) i j) ≤ v.abs z + k * ((n * (exp (fee F ∅) * B)) * C)) := by
  obtain ⟨u,fu,hu,eu,bu⟩ := right_seat ha (fun i j => (h i j).field)
  let x j s := z • (u s)ᵀ j
  have xf (j s i) : x j s i ∈ F := mul_mem hz (hu ..)
  have fx (j) : (Set.range (x j)).Finite := by
    refine (fu.image fun U => z • Uᵀ j).subset ?_
    rintro _ ⟨s,rfl⟩
    exact ⟨u s, Set.mem_range_self _,rfl⟩
  have ex (j s) : A *ᵥ x j s = z • Pi.single j 1 := by
    unfold x
    rw [mulVec_smul]
    congr 1
    funext i
    change (A * u s) i j = _
    rw [eu, Matrix.one_apply, Pi.single_apply]
  choose y hy ey by' using fun j => repair hB hw (xf j) (fx j) (fun s t => by
    change A *ᵥ _ = 0
    rw [mulVec_sub, ex, ex, sub_self])
  let Y : Matrix (Fin n) (Fin k) KB := of fun i j => y j i
  have estimate {r} (v : Abs r) (i j) : ∃ a b : KB, (Y * A) i j = a + b ∧
      v.abs a ≤ v.abs z ∧ v.abs b ≤ archLoss r (k * ((n * (exp (fee F ∅) * B)) * C)) := by
    let Z := z • u (seat F v)
    refine ⟨(Z * A) i j, ((Y - Z) * A) i j,
      by rw [Matrix.sub_mul, Matrix.sub_apply, add_sub_cancel], ?_, ?_⟩
    · unfold Z
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, map_mul]
      exact mul_le_of_le_one_right (v.abs.nonneg _) (bu r v i j)
    · rw [Matrix.mul_apply]
      exact abs_many v (by simp) (by positivity) hC (fun l => by' l r v i)
        (fun l => (h l j).bound v)
  refine ⟨Y, ?_, field_mprod (fun _ _ => hy ..) (fun _ _ => (h ..).field), fun i j => ?_,
    fun v i j => ?_⟩
  · obtain ⟨s⟩ := (inferInstance : Nonempty (Seat F))
    ext i j
    have eq : A *ᵥ (y j - x j s) = 0 := ey j s
    rw [mulVec_sub, ex, sub_eq_zero] at eq
    change (A *ᵥ y j) i = _
    rw [eq, Pi.smul_apply, Pi.single_apply, Matrix.smul_apply, Matrix.one_apply]
  · rw [Abs.integral_iff]
    intro p v
    obtain ⟨_,_,e,h₁,h₂⟩ := estimate v i j
    rw [e]
    exact (v.nonarch ..).trans (max_le (h₁.trans (v.integral_le_one iz)) h₂)
  · obtain ⟨_,_,e,h₁,h₂⟩ := estimate v i j
    rw [e]
    exact (v.abs.add_le ..).trans (add_le_add h₁ h₂)

end OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
