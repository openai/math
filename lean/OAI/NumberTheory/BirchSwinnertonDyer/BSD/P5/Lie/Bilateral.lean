module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.ArchCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal



namespace PathBand

section interp
variable {K J : Type} [Fintype J]

private theorem interp_aux [Fintype K] (t : Set J) (y : J → K → ℂ) :
    ∃ (U : K → K → ℂ) (z : J → K → ℂ),
      (∀ j ∈ t, ∀ i, y j i = ∑ k, U k i * z j k) ∧
      (∀ j ∈ t, ∀ k, ‖z j k‖ ≤ 1) ∧
      ∀ k, U k = 0 ∨ ∃ j ∈ t, U k = y j := by
  classical
  -- Largest absolute minor among the full-rank ones:
  -- fill unused columns by identity.
  let M (v : K → Option t) : Matrix K K ℂ :=
    .of fun i k => (v k).elim ((1 : Matrix K K ℂ) i k) (fun j => y j i)
  let s (v : K → Option t) := Finset.univ.filter (v · ≠ none)
  obtain ⟨v,hv,max⟩ := Set.exists_max_image {v | (M v).det ≠ 0}
    (fun v => toLex ((s v).card, ‖(M v).det‖)) (Set.toFinite _) (by
      refine ⟨fun _ => none, ?_⟩
      change (1 : Matrix K K ℂ).det ≠ 0
      simp)
  change (M v).det ≠ 0 at hv
  have h (j) (hj : j ∈ t) k (hne : (M v).cramer (y j) k ≠ 0) :
      k ∈ s v ∧ ‖(M v).cramer (y j) k‖ ≤ ‖(M v).det‖ := by
    let w := Function.update v k (some ⟨j,hj⟩)
    have hw : (M v).cramer (y j) k = (M w).det := by
      rw [Matrix.cramer_apply]
      congr 1
      ext i l
      rcases eq_or_ne l k with rfl | hl
      · simp [M,w]
      · rw [Matrix.updateCol_ne hl]; simp [M,w,hl]
    rw [hw] at hne ⊢
    have hk : k ∈ s w := by simp [s,w]
    have hs : s v ⊆ s w := by
      intro l hl
      rcases eq_or_ne l k with rfl | ne
      · exact hk
      · simpa [s,w,ne] using hl
    rcases Prod.Lex.le_iff.mp (max w hne) with h | ⟨h,h'⟩
    · exact ((Finset.card_le_card hs).not_gt h).elim
    rw [Finset.eq_of_subset_of_card_le hs h.le]
    exact ⟨hk,h'⟩
  refine ⟨fun k => if k ∈ s v then fun i => M v i k else 0,
    fun j k => (M v).cramer (y j) k / (M v).det, ?_, ?_, ?_⟩
  · intro j hj i
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div]
    rw [eq_div_iff hv, mul_comm]
    refine (congrFun ((M v).mulVec_cramer (y j)).symm i).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (M v).cramer (y j) k = 0
    · simp [hk]
    rw [_root_.ite_eq_left (h j hj k hk).1]
  · intro j hj k
    by_cases hk : (M v).cramer (y j) k = 0
    · simp [hk]
    rw [norm_div]
    exact div_le_one_of_le₀ (h j hj k hk).2 (norm_nonneg _)
  · intro k
    cases eq : v k with
    | none => left; simp [s,eq]
    | some j => right; exact ⟨j,j.property,by simp [s,M,eq]⟩

private def gland {X : Type} (f : J → Sect X) : Sect (J → X) where
  toFun γ j := f j γ
  isLocallyConstant := by
    simp only [IsLocallyConstant.iff_eventually_eq,funext_iff,eventually_all]
    exact fun γ j ↦ (f j).isLocallyConstant.eventually_eq γ

private def twins {X Y : Type} (f : Sect X) (g : Sect Y) : Sect (X × Y) where
  toFun γ := (f γ,g γ)
  isLocallyConstant := f.isLocallyConstant.prodMk g.isLocallyConstant

theorem sect_sum {T : Type*} (s : Finset T) (f : T → Sect ℂ) γ :
    (∑ i ∈ s, f i) γ = ∑ i ∈ s, f i γ :=
  map_sum (LocallyConstant.evalRingHom (Y := ℂ) γ) _ _

variable [Fintype K] {D : Type}

private theorem interp (tag : J → Sect D) (y : K → J → Sect ℂ) :
    ∃ (U : K → K → Sect (D → ℂ)) (z : K → J → Sect ℂ),
    (∀ l j γ, y l j γ = ∑ k, U k l γ (tag j γ) * z k j γ) ∧
    (∀ k j γ, ‖z k j γ‖ ≤ 1) ∧
    (∀ γ t (ℓ : (K → ℂ) →ₗ[ℂ] ℂ) (C : ℝ), 0 ≤ C →
      (∀ j, tag j γ = t → ‖ℓ (fun l ↦ y l j γ)‖ ≤ C) →
      ∀ k, ‖ℓ (fun l ↦ U k l γ t)‖ ≤ C) := by
  let data := twins (gland tag) (gland fun j ↦ gland fun k ↦ y k j)
  choose U z rep hz hu using fun d : (J → D) × (J → K → ℂ) => fun t =>
    interp_aux {j | d.1 j = t} d.2
  refine ⟨fun k l ↦ data.map fun d t ↦ U d t k l,
    fun k j ↦ data.map fun d ↦ z d (d.1 j) j k, ?_,
    fun k j γ ↦ hz (data γ) (tag j γ) j rfl k, ?_⟩
  · intro l j γ
    exact rep (data γ) (tag j γ) j rfl l
  · intro γ t ℓ C hC h k
    change ‖ℓ (U (data γ) t k)‖ ≤ C
    rcases hu (data γ) t k with h₁ | ⟨j,hj,h₁⟩
    · simpa [h₁]
    rw [h₁]
    exact h j hj

end interp

end PathBand

namespace Ops

variable {I : Type} {n : I → ℕ} {r s : I → ℝ}

theorem Heavily.mul (hr : Heavily n r) (hs : Heavily n s) :
    Heavily n (fun i ↦ r i * s i) := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hs
  refine ⟨max a b + 1, ?_⟩
  filter_upwards [ha,hb,event_pow_add n a b] with i hr hs h
  rw [abs_mul]
  refine (mul_le_mul hr hs (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr h

theorem mord_eq (p : Nat.Primes) (n : ℕ) :
    (mord p n : ℝ) = Real.exp ((n : ℝ)^2 * Real.log p.val) := by
  rw [← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr p.prop.pos)]
  exact Nat.cast_pow ..

theorem heavily_mord (p : Nat.Primes) (n : I → ℕ) :
    Heavily n (fun i ↦ mord p (n i)) := by
  refine ⟨3, ?_⟩
  filter_upwards [event_nat n (Real.log p.val)] with i hi
  rw [abs_of_pos (Nat.cast_pos.mpr (mord_pos ..)), mord_eq, Real.exp_le_exp, pow_succ _ 2]
  gcongr

theorem heavily_quad (p : Nat.Primes) (n : I → ℕ) (C : ℝ) :
    Heavily n (fun i ↦ C * (mord p (n i) : ℝ)^2) := by
  simp only [sq]
  exact (Heavily.const ..).mul ((heavily_mord ..).mul (heavily_mord ..))

theorem cast_mord_pos (p : Nat.Primes) (n : ℕ) : (0:ℝ) < mord p n :=
  Nat.cast_pos.mpr (mord_pos ..)

theorem tiny_scalar {p : Nat.Primes} (O : Ops p) [Laws O] (n : I → ℕ)
    (S : Log.Shape) (C : ℝ) :
    O.Tiny n (fun i ↦ (C / Real.sqrt (mord p (n i))) • (1 : Matrix S S O.R)) := by
  simp only [div_eq_mul_inv,mul_smul]
  refine Tiny.rsmul ?_ (Cheaply.const ..)
  rw [Tiny.iff]
  refine ⟨Real.log p.val / 2, half_pos (Real.log_pos ?_), Achieves.scalar ?_⟩
  · exact_mod_cast p.prop.one_lt
  refine Eventually.of_forall fun i ↦ ?_
  have e : Real.sqrt (mord p (n i)) =
      Real.exp (Real.log p.val / 2 * (n i : ℝ)^2) := by
    rw [mord_eq, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
      ←Real.exp_add]
    congr 1; ring
  rw [e, neg_mul, Real.exp_neg, abs_of_pos (by positivity)]

end Ops

namespace PathBand
open Ops

variable {p : Nat.Primes} {O : Ops p} {V : Shape} {B : PathBand O V}
variable {rules : LabelRules V} {v : V → ℤ} {d k : ℕ}

section tables
variable {D : Log.Shape} {a : Table B D}

def Table.lm (a : Table B D) : (a.idx → Sect ℂ) →ₗ[ℝ] Matrix B.s B.s O.R where
  toFun := a.real
  map_add' := by intros; simp [Table.real, add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Table.real, Finset.smul_sum]

theorem Table.Good.lm_mul (ha : a.Good d) (x y : a.idx → Sect ℂ) :
    a.lm (x * y) = a.lm x * a.lm y := by
  simp only [Table.lm, LinearMap.coe_mk, AddHom.coe_mk, Table.real, Pi.mul_apply,
    map_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_assoc, fun t ↦ ((ha.mask i).theta t).left_comm, ← Rm_mul, ha.mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

end tables

def Chunk.rr (P : Chunk B) :
    (P.a.idx → P.b.idx → Sect ℂ) →ₗ[ℝ] Matrix B.s B.s O.R where
  toFun w := ∑ i, ∑ j, B.act.theta (w i j) * O.Rm (P.a.M i * P.b.M j)
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

theorem Chunk.rr_product (P : Chunk B) (ha : P.a.Good d)
    (x : P.a.idx → Sect ℂ) (y : P.b.idx → Sect ℂ) :
    P.rr (fun i j ↦ x i * y j) = P.a.lm x * P.b.lm y := by
  simp only [rr, Table.lm, LinearMap.coe_mk, AddHom.coe_mk, Table.real, map_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Rm_mul, mul_assoc]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [((ha.mask i).theta (y j)).left_comm]

private def Table.mark {D : Log.Shape} (a : Table B D) (u : Sect (D → ℂ)) (i : a.idx) : Sect ℂ :=
  (twins u (a.tag i)).map (fun s ↦ s.1 s.2)

private def Chunk.diff (P : Chunk B) (u : Sect (P.patch → ℂ)) :=
  P.a.lm (P.a.mark u) - P.a.lm 1 * P.b.lm (P.b.mark u)

private theorem rr_eq {K : Type} [Fintype K] (P : Chunk B)
    (ha : P.a.Good d) (hb : P.b.Good d)
    (w : P.a.idx → P.b.idx → Sect ℂ)
    (x : K → P.a.idx → Sect ℂ) (y z : K → P.b.idx → Sect ℂ)
    (U : K → K → Sect (P.patch → ℂ))
    (rep : ∀ i j, w i j = ∑ l, x l i * y l j)
    (hy : ∀ l j γ, y l j γ = ∑ k, U k l γ (P.b.tag j γ) * z k j γ) :
    P.rr w = ∑ k, (P.a.lm (∑ l, x l * P.a.mark (U k l))
      - ∑ l, P.a.lm (x l) * P.diff (U k l)) * P.b.lm (z k) := by
  have hw : w = ∑ l, fun i j ↦ x l i * y l j := by funext i j; simp [rep]
  have hy' l : y l = ∑ k, P.b.mark (U k l) * z k := by
    ext j γ : 2
    simp only [Finset.sum_apply, sect_sum]
    exact hy l j γ
  rw [hw, map_sum]
  simp only [fun l ↦ P.rr_product ha (x l) (y l)]
  simp_rw [hy', map_sum, hb.lm_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [←Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ha.lm_mul, Chunk.diff, mul_sub, sub_sub_cancel, ← mul_assoc _ (P.a.lm 1),
    ←ha.lm_mul, mul_one, mul_assoc]

variable {I : Type} {n : I → ℕ} {P : I → Chunk B} {D : I → Log.Shape}
variable {a : ∀ i, Table B (D i)}

private theorem normalized (ha : OnTable d n a)
    (x : ∀ i, (a i).idx → Sect ℂ) (g : I → ℝ)
    (hg : ∀ i, 0 < g i) (hx : ∀ i j γ, ‖x i j γ‖ ≤ g i) :
    ∃ X : I → Matrix B.s B.s O.R,
      O.Cheap n X ∧ ∀ i, (a i).lm (x i) = g i • X i := by
  refine ⟨_,ha.cheap (fun i ↦ (g i)⁻¹ • x i) ?_, ?_⟩
  · intro i j γ
    rw [Pi.smul_apply, LocallyConstant.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hg i).le), inv_mul_le_iff₀ (hg i), mul_one]
    exact hx i j γ
  · intro i
    change _ = _ • (a i).lm _
    rw [map_smul, smul_inv_smul₀ (hg i).ne']

variable [Laws O]

theorem OnTable.heavy (ha : OnTable d n a)
    (x : ∀ i, (a i).idx → Sect ℂ) (C : ℝ) (hC : 0 < C)
    (hx : ∀ i j γ, ‖x i j γ‖ ≤ C * (mord p (n i) : ℝ)^2) :
    O.Heavy n (fun i ↦ (a i).lm (x i)) := by
  obtain ⟨X,hX,eq⟩ := normalized ha x _ (fun i ↦ mul_pos hC (pow_pos (cast_mord_pos ..) _)) hx
  simp only [eq]
  exact hX.heavy.rsmul (heavily_quad ..)

theorem OnTable.tiny (ha : OnTable d n a)
    (x : ∀ i, (a i).idx → Sect ℂ) (C : ℝ) (hC : 0 < C)
    (hx : ∀ i j γ, ‖x i j γ‖ ≤ C / Real.sqrt (mord p (n i))) :
    O.Tiny n (fun i ↦ (a i).lm (x i)) := by
  obtain ⟨X,hX,eq⟩ := normalized ha x _
    (fun i ↦ div_pos hC (Real.sqrt_pos.mpr (cast_mord_pos ..))) hx
  simp only [eq]
  simpa only [smul_mul_assoc, one_mul] using (tiny_scalar O n B.s C).mul_cheap hX

private theorem diff_ultra (hp : OnChunk rules v d k n P)
    (u : ∀ i, Sect ((P i).patch → ℂ)) (C : ℝ) (hC : 0 < C)
    (hu : ∀ i γ t, ‖u i γ t‖ ≤ C * (mord p (n i) : ℝ)^2) :
    O.Ultra n (fun i ↦ (P i).diff (u i)) := by
  let g (i) := C * (mord p (n i) : ℝ)^2
  have hg i : 0 < g i := mul_pos hC (pow_pos (cast_mord_pos ..) _)
  have h : O.Ultra n (fun i ↦ (g i)⁻¹ • (P i).diff (u i)) := by
    simp_rw [Chunk.diff, smul_sub, ← mul_smul_comm, ← map_smul]
    apply hp.transfer (fun i ↦ (g i)⁻¹ • u i) _ _ _ (by intros; rfl) (by intros; rfl)
    intro i γ t
    rw [LocallyConstant.smul_apply, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hg i).le), inv_mul_le_iff₀ (hg i), mul_one]
    exact hu i γ t
  convert h.rsmul (r := g) (heavily_quad ..) using 1
  funext i
  rw [smul_inv_smul₀ (hg i).ne']

/-- A separated expansion of bounded rank, with global growth control. -/
def Low (n : I → ℕ) (P : I → Chunk B) (w : ∀ i, (P i).a.idx → (P i).b.idx → Sect ℂ) :
    Prop :=
  ∃ (K : Type) (_ : Fintype K) (x : ∀ i, K → (P i).a.idx → Sect ℂ)
    (y : ∀ i, K → (P i).b.idx → Sect ℂ) (C : ℝ), 0 < C ∧
    (∀ i l j γ, ‖x i l j γ‖ ≤ C * (mord p (n i) : ℝ)^2) ∧
    (∀ i l j γ, ‖y i l j γ‖ ≤ C * (mord p (n i) : ℝ)^2) ∧
    ∀ i s t, w i s t = ∑ l, x i l s * y i l t

private def dot {K : Type} [Fintype K] (c : K → ℂ) : (K → ℂ) →ₗ[ℂ] ℂ where
  toFun z := ∑ l, c l * z l
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intros r z; simp [mul_left_comm _ r,Finset.mul_sum]

theorem OnChunk.bilateral (hp : OnChunk rules v d k n P)
    (w : ∀ i, (P i).a.idx → (P i).b.idx → Sect ℂ)
    (hw : Low n P w) (D : ℝ) (hD : 0 < D)
    (patch : ∀ i s t γ, (P i).a.tag s γ = (P i).b.tag t γ →
      ‖w i s t γ‖ ≤ D / Real.sqrt (mord p (n i))) :
    O.Tiny n (fun i ↦ (P i).rr (w i)) := by
  obtain ⟨K,inst,x,y,C,hC,hx,hy,rep⟩ := hw
  choose U z repr hz hu using fun i ↦ interp (P i).b.tag (y i)
  simp only [fun i ↦ rr_eq (P i) (hp.a.good i) (hp.b.good i)
    _ _ _ _ _ (rep i) (repr i)]
  refine Tiny.sum fun r _ ↦ ?_
  apply Tiny.mul_cheap _ (hp.b.cheap _ (fun i ↦ hz i r))
  apply Tiny.sub
  · apply hp.a.tiny _ D hD
    intro i s γ
    simp only [Finset.sum_apply, sect_sum]
    apply hu i γ ((P i).a.tag s γ) (dot (fun l ↦ x i l s γ)) _
      (by positivity) _ r
    intro t ht
    have := patch i s t γ ht.symm
    rw [rep,sect_sum] at this
    exact this
  · apply Tiny.sum
    intro l _
    apply Ultra.tiny
    apply (hp.a.heavy _ _ hC (fun i ↦ hx i l)).mul_ultra
    apply diff_ultra hp _ C hC
    intro i γ t
    exact hu i γ t (LinearMap.proj l) _ (by positivity)
      (fun j _ ↦ hy i l j γ) r

omit [Laws O]
variable {w w' : ∀ i, (P i).a.idx → (P i).b.idx → Sect ℂ}

theorem Low.zero : Low n P (fun _ _ _ ↦ 0) :=
  ⟨Empty, inferInstance, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, 1, one_pos,
    fun _ ↦ Empty.elim, fun _ ↦ Empty.elim, by simp⟩

theorem Low.product (x : ∀ i, (P i).a.idx → Sect ℂ) (y : ∀ i, (P i).b.idx → Sect ℂ)
    (C D : ℝ)
    (hx : ∀ i j γ, ‖x i j γ‖ ≤ C * (mord p (n i) : ℝ)^2)
    (hy : ∀ i j γ, ‖y i j γ‖ ≤ D * (mord p (n i) : ℝ)^2) :
    Low n P (fun i s t ↦ x i s * y i t) := by
  refine ⟨Unit,inferInstance, fun i _ ↦ x i, fun i _ ↦ y i,
    max (max C D) 1, lt_max_of_lt_right one_pos, ?_, ?_, by simp⟩
  · exact fun i _ j γ ↦ (hx i j γ).trans (by gcongr; simp)
  · exact fun i _ j γ ↦ (hy i j γ).trans (by gcongr; simp)

theorem Low.neg (h : Low n P w) : Low n P (fun i s t ↦ -w i s t) := by
  obtain ⟨K,inst,x,y,C,hC,hx,hy,rep⟩ := h
  exact ⟨K,inst,fun i l j ↦ -x i l j,y,C,hC,by simpa using hx,hy,by simp [rep]⟩

theorem Low.add (h : Low n P w) (h' : Low n P w') :
    Low n P (fun i s t ↦ w i s t + w' i s t) := by
  obtain ⟨K,inst,x,y,C,hC,hx,hy,rep⟩ := h
  obtain ⟨K',inst',x',y',D,hD,hx',hy',rep'⟩ := h'
  refine ⟨K ⊕ K',inferInstance,fun i ↦ Sum.elim (x i) (x' i),fun i ↦ Sum.elim (y i) (y' i),
    max C D,lt_max_of_lt_left hC, ?_, ?_, by simp [rep,rep',Fintype.sum_sum_type]⟩
  · rintro i (l|l) j γ
    · exact (hx ..).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
    · exact (hx' ..).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  · rintro i (l|l) j γ
    · exact (hy ..).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
    · exact (hy' ..).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))

theorem Low.sub (h : Low n P w) (h' : Low n P w') :
    Low n P (fun i s t ↦ w i s t - w' i s t) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Low.sum {J : Type*} (u : Finset J)
    (w : J → ∀ i, (P i).a.idx → (P i).b.idx → Sect ℂ)
    (h : ∀ j ∈ u, Low n P (w j)) :
    Low n P (fun i s t ↦ ∑ j ∈ u, w j i s t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun l hl ↦ h l (by simp [hl])))

end PathBand
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
