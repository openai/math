module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Standard
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Taking the degree against a fixed linear system

Directional derivative of volume; positivity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.LinSys

open Filter Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

section

private def term (i j k a b c : ℕ) : ℚ :=
  ((a:ℚ)^i / i.factorial) * ((b:ℚ)^j / j.factorial) * ((c:ℚ)^k / k.factorial)

private lemma term_tendsto (i j k d b c : ℕ) (h : i + j + k = d) :
    Tendsto (fun a : ℕ =>
      (term i j k a b c - term i j k a 0 0) *
        (d-1).factorial / (a:ℚ)^(d-1)) atTop
      (𝓝 ((if j = 1 ∧ k = 0 then (b:ℚ) else 0) +
        (if j = 0 ∧ k = 1 then (c:ℚ) else 0))) := by
  by_cases low : j+k ≤ 1
  · rcases (show j = 0 ∧ k = 0 ∨ j = 1 ∧ k = 0 ∨ j = 0 ∧ k = 1 by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [term]
    all_goals
      rw [show d-1 = i by omega]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with a ha
      have : 0 < i.factorial := Nat.factorial_pos _
      simp [term]
      field_simp
  rw [_root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega), add_zero]
  let C := (term i j k 1 b c - term i j k 1 0 0) * (d-1).factorial
  have : Tendsto (fun a : ℕ => C / (a:ℚ)^(j+k-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  unfold C term
  rw [show d-1 = i+(j+k-1) by omega, pow_add (a:ℚ)]
  push_cast
  field_simp
  ring

variable [Algebra.EssFiniteType K F]

def HasDeg (U V : LinSys K F) (x : ℕ) : Prop :=
  Tendsto (fun a : ℕ => ((U^a * V).vol - (U^a).vol) *
    (trdim K F - 1).factorial / (a:ℚ)^(trdim K F - 1))
    atTop (𝓝 (x:ℚ))

lemma HasDeg.unique {U V : LinSys K F} {x y : ℕ} (hx : U.HasDeg V x) (hy : U.HasDeg V y) :
    x = y :=
  Nat.cast_injective (tendsto_nhds_unique hx hy)

private lemma hasDeg_pair (U V W : LinSys K F) :
    ∃ x y : ℕ, U.HasDeg V x ∧ U.HasDeg W y ∧ U.HasDeg (V*W) (x+y) ∧
      (x = 0 → V.dim ≤ 2 → ∀ a b : ℕ, (U^a * V^b).vol = (U^a).vol) := by
  obtain ⟨C,_,k,tot,bound,p⟩ := vol_formula ![U,V,W]
  have t (a b c : ℕ) :
      (U^a * (V^b * W^c)).vol = ∑ i, term (k i 0) (k i 1) (k i 2) a b c := by
    simpa [Fin.prod_univ_three, term, ← mul_assoc, -Finset.prod_div_distrib] using p ![a,b,c]
  have t₀ (a : ℕ) : (U^a).vol = ∑ i, term (k i 0) (k i 1) (k i 2) a 0 0 := by
    simpa using t a 0 0
  let x := Finset.univ.filter fun i => k i 1 = 1 ∧ k i 2 = 0
  let y := Finset.univ.filter fun i => k i 1 = 0 ∧ k i 2 = 1
  have h (b c : ℕ) : U.HasDeg (V^b * W^c) (x.card * b + y.card * c) := by
    simp only [HasDeg, t, t₀, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
    simp only [Fin.sum_univ_three] at tot
    have := tendsto_finsetSum Finset.univ (fun i _ =>
      term_tendsto _ _ _ _ b c (tot i))
    simpa [Finset.sum_add_distrib, ← Finset.sum_filter, x, y] using this
  refine ⟨x.card,y.card,by simpa using h 1 0,by simpa using h 0 1,by simpa using h 1 1,?_⟩
  intro hx hd a b
  rw [t₀, show V^b = V^b * W^(0:ℕ) by simp, t]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : k i 2 = 0
  · have hn : k i 1 ≠ 1 := by
      intro h1
      have : i ∈ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,he⟩
      simp [Finset.card_eq_zero.mp hx] at this
    have : k i 1 < V.dim := bound i 1
    simp [term, show k i 1 = 0 by omega]
  simp [term, zero_pow he]

/-- Degree against U, i.e. volume derivative times (d-1)!. -/
@[no_expose] def degree (U V : LinSys K F) : ℕ :=
  (hasDeg_pair U V V).choose

lemma hasDeg (U V : LinSys K F) : U.HasDeg V (U.degree V) :=
  let ⟨_,h⟩ := (hasDeg_pair U V V).choose_spec; h.1

@[simp] lemma degree_mul (U V W : LinSys K F) :
    U.degree (V*W) = U.degree V + U.degree W := by
  obtain ⟨_,_,h,g,j,_⟩ := hasDeg_pair U V W
  rw [(hasDeg ..).unique j, h.unique (hasDeg ..), g.unique (hasDeg ..)]

@[simp] lemma degree_line (U : LinSys K F) (x : Fˣ) :
    U.degree (line K x) = 0 := by
  apply (hasDeg ..).unique
  simp [HasDeg, mul_comm _ (line K x)]

@[simp] lemma degree_one (U : LinSys K F) : U.degree 1 = 0 := by
  simpa using U.degree_line 1

@[simp] lemma degree_pow (U V : LinSys K F) (n : ℕ) : U.degree (V^n) = n * U.degree V := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, degree_mul, ih, Nat.succ_mul]

lemma degree_mono (U : LinSys K F) : Monotone (U.degree) := by
  intro V W h
  refine Nat.cast_le (α := ℚ) |>.mp (le_of_tendsto_of_tendsto'
    (U.hasDeg V) (U.hasDeg W) fun n => ?_)
  gcongr
  exact vol_mono (mul_le_mul' le_rfl h)

lemma vol_eq_of_degree_zero (U V : LinSys K F) (h : U.degree V = 0) (hd : V.dim ≤ 2) (a b : ℕ) :
    (U^a * V^b).vol = (U^a).vol := by
  obtain ⟨_,_,x,_,_,p⟩ := hasDeg_pair U V V
  exact p ((x.unique (U.hasDeg V)).trans h) hd _ _

end

section Boxes

variable (K)

def pencil (x : F) : LinSys K F where
  space := Submodule.span K {1,x}
  fg := Submodule.fg_span (by simp)
  ne := by
    intro h
    have h1 : 1 ∈ Submodule.span K {1,x} := Submodule.subset_span (by simp)
    simp [h] at h1

lemma dim_pencil (x : F) : (pencil K x).dim ≤ 2 := by
  classical
  refine (finrank_span_le_card ({1,x} : Set F)).trans ?_
  rw [Set.toFinset_insert]
  exact (Finset.card_insert_le ..).trans (by simp)

lemma pencil_pow (x : F) {k n : ℕ} (h : k ≤ n) : x^k ∈ (pencil K x ^ n).space := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have hx : x ∈ (pencil K x).space := Submodule.subset_span (by simp)
  have h1 : 1 ∈ (pencil K x).space := Submodule.subset_span (by simp)
  rw [space_pow, pow_add]
  simpa using Submodule.mul_mem_mul
    (Submodule.pow_mem_pow _ hx k) (Submodule.pow_mem_pow _ h1 m)

variable {K}

lemma prod_mem_space {ι : Type*} (s : Finset ι) (V : ι → LinSys K F) (y : ι → F)
    (hy : ∀ i, y i ∈ (V i).space) :
    ∏ i ∈ s, y i ∈ (∏ i ∈ s, V i).space := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, space_one]
    exact Submodule.one_le.mp le_rfl
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact Submodule.mul_mem_mul (hy i) ih

variable {ι : Type} [Fintype ι]

lemma dim_box {y : ι → F} (hy : AlgebraicIndependent K y) (n : ι → ℕ) :
    ∏ i, n i ≤ (∏ i, pencil K (y i) ^ n i).dim := by
  classical
  let e (a : ∀ i, Fin (n i)) (i) := (a i).val
  let f a := ∏ i, y i ^ e a i
  have hi : LinearIndependent K f :=
    ((algIndep_iff_lin _).mp hy).comp e (fun _ _ h =>
      funext fun i => Fin.ext (congrFun h i))
  have he : Submodule.span K (Set.range f) ≤ (∏ i, pencil K (y i) ^ n i).space := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact prod_mem_space _ _ _ (fun i => pencil_pow K _ (a i).isLt.le)
  simpa [finrank_span_eq_card hi, Fintype.card_pi, dim] using Submodule.finrank_mono he

variable [Algebra.EssFiniteType K F]

open Cardinal

lemma vol_box {y : ι → F} (hy : IsTranscendenceBasis K y) (n : ι → ℕ) :
    ∏ i, (n i:ℚ) ≤ (∏ i, pencil K (y i) ^ n i).vol := by
  have hd : trdim K F = Fintype.card ι := by
    rw [trdim, ← hy.cardinalMk_eq_trdeg]
    simp
  apply le_vol
  refine Eventually.of_forall fun m => ?_
  rw [hd]
  norm_cast
  simpa [pow_mul, ← Finset.prod_pow, Finset.prod_mul_distrib] using
    dim_box hy.1 (fun i => n i * m)

lemma finite_basis {s : Set F} (h : IsTranscendenceBasis K ((↑) : s → F)) :
    Finite s := by
  rw [← mk_lt_aleph0_iff, h.cardinalMk_eq_trdeg, trdeg_eq_trdim]
  simp

lemma Full.vol_pos {U : LinSys K F} (hu : U.Full) : 0 < U.vol := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis K F
  have := finite_basis h
  let := Fintype.ofFinite s
  let P := ∏ i : s, pencil K (i:F)
  have le : 1 ≤ P.vol := by simpa using vol_box h (fun _ => 1)
  obtain ⟨a,x,hx⟩ := hu.cofinal P
  have l := vol_mono hx
  rw [vol_line_mul, vol_pow] at l
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (le.trans l)) (by positivity)

private lemma pencil_pos_of_basis {U : LinSys K F} (hu : U.Full)
    {y : ι → F} (hy : IsTranscendenceBasis K y) (i : ι) :
    0 < U.degree (pencil K (y i)) := by
  classical
  by_contra! hnon
  let P j := pencil K (y j)
  obtain ⟨a,x,hx⟩ := hu.cofinal (∏ j, P j)
  obtain ⟨b,hb⟩ := exists_nat_gt (U^a).vol
  have le := vol_mono (mul_le_mul' hx (le_refl (P i ^ b)))
  rw [mul_assoc, vol_line_mul, U.vol_eq_of_degree_zero _ (Nat.eq_zero_of_le_zero hnon)
    (dim_pencil ..)] at le
  have h := vol_box hy (fun j => if j = i then 1 + b else 1)
  have e (j : ι) :
      pencil K (y j) ^ (if j = i then 1 + b else 1) =
        P j * (if j = i then P j ^ b else 1) := by
    by_cases hj : j = i <;> simp [P, hj, pow_add]
  simp only [e, Finset.prod_mul_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_add,
    Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact (lt_irrefl _ ((lt_add_of_pos_left _ zero_lt_one).trans ((h.trans le).trans_lt hb)))

lemma Full.pencil_pos {U : LinSys K F} (hu : U.Full) (x : F) (hx : Transcendental K x) :
    0 < U.degree (pencil K x) := by
  have : AlgebraicIndepOn K id ({x} : Set F) :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set F))).mpr hx
  obtain ⟨s,hx,hs⟩ := exists_isTranscendenceBasis_superset this
  have := finite_basis hs
  let := Fintype.ofFinite s
  exact pencil_pos_of_basis hu hs ⟨x,hx rfl⟩

/-- Testing degree against a full system detects systems with nonconstant ratios. -/
theorem Full.degree_pos {U V : LinSys K F} (hu : U.Full)
    {x : F} (hx : x ∈ V.ratios) (ht : Transcendental K x) :
    0 < U.degree V := by
  obtain ⟨a,ha,hne,hax⟩ := hx
  have le : line K (Units.mk0 a hne) * pencil K x ≤ V := by
    rw [line_mul_le]
    change Submodule.span K {1,x} ≤ V.space.comap (LinearMap.mulLeft K a)
    apply Submodule.span_le.mpr
    rintro _ (rfl|hx)
    · simpa
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hax
  have := degree_mono U le
  rw [degree_mul, degree_line, zero_add] at this
  exact (hu.pencil_pos x ht).trans_le this

end Boxes
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.LinSys
