module

public import OAI.NumberTheory.BSD.AG.FMat.Vec

/-!
# Positivity for finite-support matrices

The basic positive semidefinite and definite calculus over ordered star
rings, including the criterion `In.psd_iff` on a finite slice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.FMat

open scoped Classical

variable {m n R S : Type*} {s s' : Finset m} {t : Finset n}

/-! ## Quadratic evaluation -/

section quadratic
variable [Ring R] [StarRing R]

/-- Evaluate against a column. -/
def quad (A : FMat m m R) (x : m →₀ R) : R :=
  ((col x).adj * A * col x) () ()

theorem quad_eq_sum (A : FMat m m R) (x : m →₀ R) :
    A.quad x = x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj := by
  have h : (col x).Rows x.support := .col (Finset.Subset.refl _)
  rw [quad, FMat.mul_assoc, h.adj.mul_apply]
  simp only [h.mul_apply, col_apply, adj_apply, Finset.mul_sum, ← mul_assoc, Finsupp.sum]

theorem In.quad_eq_slice {A : FMat m m R} (h : A.In s) (x : m →₀ R) :
    A.quad x = let y : s → R := fun i => x i
               dotProduct (Star.star y) ((A.slice s s).mulVec y) := by
  rw [quad, FMat.mul_assoc, h.1.mul.mul_apply, ← Finset.sum_attach]
  dsimp only
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.2.mul_apply, ← Finset.sum_attach]
  rfl

theorem quad_congr (A : FMat m m R) (B : FMat m n R) (x : n →₀ R) :
    (B.adj * A * B).quad x = A.quad (B.mulVec x) := by
  simp [quad, FMat.mul_assoc]

theorem quad_restrict (A : FMat m m R) (s : Finset m) (x : m →₀ R) :
    (A.restrict s s).quad x = A.quad ((proj s).mulVec x) := by
  simpa only [restrict, adj_proj] using quad_congr A (proj s) x

@[simp] theorem quad_single (A : FMat m m R) (i : m) (r : R) :
    A.quad (Finsupp.single i r) = star r * A i i * r := by
  rw [quad_eq_sum, Finsupp.sum_single_index]
  · exact Finsupp.sum_single_index (mul_zero _)
  · simp

@[simp] theorem quad_zero (A : FMat m m R) : A.quad 0 = 0 := by simp [quad]
@[simp] theorem zero_quad (x : m →₀ R) : (0 : FMat m m R).quad x = 0 := by simp [quad]

@[simp] theorem add_quad (A B : FMat m m R) (x : m →₀ R) :
    (A + B).quad x = A.quad x + B.quad x := by
  simp [quad, FMat.add_mul, FMat.mul_add]

@[simp] theorem sub_quad (A B : FMat m m R) (x : m →₀ R) :
    (A - B).quad x = A.quad x - B.quad x := by
  simp [quad, FMat.sub_mul, FMat.mul_sub]

@[simp] theorem smul_quad [Semiring S] [Module S R] [IsScalarTower S R R] [SMulCommClass S R R]
    (c : S) (A : FMat m m R) (x : m →₀ R) :
    (c • A).quad x = c • A.quad x := by simp [quad]

end quadratic

section PSD
variable [Ring R] [StarRing R] [PartialOrder R]
  {A B : FMat m m R}

theorem PSD.star_eq (h : A.PSD) : star A = A := h.adj_eq

theorem PSD.quad_nonneg (h : A.PSD) (x : m →₀ R) : 0 ≤ A.quad x := by
  rw [quad_eq_sum]
  exact h.2 x

theorem psd_iff_quad :
    A.PSD ↔ A.adj = A ∧ ∀ x, 0 ≤ A.quad x := by
  refine ⟨fun h => ⟨h.adj_eq, h.quad_nonneg⟩, fun h => ⟨congrArg mat h.1, fun x => ?_⟩⟩
  rw [← quad_eq_sum]
  exact h.2 x

theorem In.psd_iff (h : A.In s) : A.PSD ↔ (A.slice s s).PosSemidef := by
  refine ⟨PSD.slice, fun hp => psd_iff_quad.mpr ⟨h.adj.ext_slice h hp.1, fun x => ?_⟩⟩
  rw [h.quad_eq_slice]
  exact hp.dotProduct_mulVec_nonneg _

theorem In.le_iff (h : A.In s) (k : B.In s) :
    A ≤ B ↔ (B.slice s s - A.slice s s).PosSemidef := by
  rw [FMat.le_iff, (k.sub h).psd_iff, slice_sub]

theorem PSD.pad {M : Matrix s s R} (h : M.PosSemidef) : (pad M).PSD :=
  In.pad.psd_iff.mpr (by simpa using h)

theorem restrict_psd_iff :
    (A.restrict s s).PSD ↔ (A.slice s s).PosSemidef := by
  rw [In.restrict.psd_iff, slice_restrict]

theorem PSD.restrict (h : A.PSD) (s : Finset m) : (A.restrict s s).PSD :=
  restrict_psd_iff.mpr h.slice

theorem PSD.conj (h : A.PSD) (M : FMat m n R) :
    (M.adj * A * M).PSD :=
  psd_iff_quad.mpr ⟨by simp [h.adj_eq, FMat.mul_assoc],
    fun x => by rw [quad_congr]; exact h.quad_nonneg _⟩

theorem PSD.conj' (h : A.PSD) (M : FMat n m R) :
    (M * A * M.adj).PSD := by simpa using h.conj M.adj

theorem conj_le_conj (h : A ≤ B) (M : FMat m n R) :
    M.adj * A * M ≤ M.adj * B * M := by
  rw [le_iff, ← FMat.sub_mul, ← FMat.mul_sub]
  exact (le_iff.mp h).conj M

theorem conj_le_conj' (h : A ≤ B) (M : FMat n m R) :
    M * A * M.adj ≤ M * B * M.adj := by simpa using conj_le_conj h M.adj

theorem conj_nonneg (h : 0 ≤ A) (M : FMat m n R) :
    0 ≤ M.adj * A * M := ((nonneg_iff.mp h).conj M).nonneg

theorem restrict_le_restrict (h : A ≤ B) (s : Finset m) :
    A.restrict s s ≤ B.restrict s s := by
  simpa [restrict] using conj_le_conj h (proj s)

theorem PSD.diag_nonneg (h : A.PSD) (i : m) : 0 ≤ A i i :=
  Matrix.PosSemidef.diag_nonneg h

theorem diag_le_diag [AddLeftMono R] (h : A ≤ B) (i : m) : A i i ≤ B i i :=
  sub_nonneg.mp ((le_iff.mp h).diag_nonneg i)

theorem quad_le_quad [AddLeftMono R] (h : A ≤ B) (x : m →₀ R) :
    A.quad x ≤ B.quad x :=
  sub_nonneg.mp (sub_quad B A x ▸ (le_iff.mp h).quad_nonneg x)

theorem PSD.sum [AddLeftMono R] {ι : Type*} {l : Finset ι} {f : ι → FMat m m R}
    (h : ∀ i ∈ l, (f i).PSD) : (∑ i ∈ l, f i).PSD :=
  nonneg_iff.mp (Finset.sum_nonneg fun i hi => (h i hi).nonneg)

theorem PSD.trace_nonneg [AddLeftMono R] (h : A.PSD) : 0 ≤ A.trace := by
  obtain ⟨_, k⟩ := A.exists_in
  rw [k.trace_eq]
  exact h.slice.trace_nonneg

section scalar
variable [CommSemiring S] [PartialOrder S] [StarRing S] [StarOrderedRing S]
  [Algebra S R] [StarModule S R] [PosSMulMono S R]

theorem PSD.smul (h : A.PSD) {c : S} (hc : 0 ≤ c) : (c • A).PSD :=
  Matrix.PosSemidef.smul h hc

instance [AddLeftMono R] : PosSMulMono S (FMat m m R) where
  smul_le_smul_of_nonneg_left _ hc _ _ h := by
    rw [le_iff, ← smul_sub]
    exact (le_iff.mp h).smul hc

end scalar

variable [StarOrderedRing R]

theorem psd_diag_iff {f : m → R} :
    (diag s f).PSD ↔ ∀ i ∈ s, 0 ≤ f i := by
  rw [In.diag.psd_iff, slice_diag, Matrix.posSemidef_diagonal_iff]
  exact Subtype.forall

theorem PSD.diag {f : m → R} (h : ∀ i ∈ s, 0 ≤ f i) : (diag s f).PSD :=
  psd_diag_iff.mpr h

theorem PSD.proj : (proj (R := R) s).PSD := .diag fun _ _ => zero_le_one

theorem PSD.single {i : m} {x : R} (h : 0 ≤ x) : (single i i x).PSD := by
  simpa [FMat.diag] using PSD.diag (s := {i}) (f := fun _ => x) (fun _ _ => h)

theorem PSD.adj_mul_self (M : FMat m n R) : (M.adj * M).PSD := by
  obtain ⟨s, h⟩ := M.exists_rows
  simpa only [FMat.mul_assoc, h.proj_mul] using (PSD.proj (s := s)).conj M

theorem PSD.mul_adj_self (M : FMat m n R) : (M * M.adj).PSD := by
  simpa using PSD.adj_mul_self M.adj

theorem PSD.outer (v : m →₀ R) : (outer v).PSD := .adj_mul_self _

theorem adj_mul_self_nonneg (M : FMat m n R) : 0 ≤ M.adj * M :=
  (PSD.adj_mul_self M).nonneg

theorem mul_adj_self_nonneg (M : FMat m n R) : 0 ≤ M * M.adj :=
  (PSD.mul_adj_self M).nonneg

theorem outer_nonneg (v : m →₀ R) : 0 ≤ outer v := (PSD.outer v).nonneg

theorem proj_nonneg (s : Finset m) : 0 ≤ proj (R := R) s := PSD.proj.nonneg

theorem proj_le_proj (h : s ⊆ s') :
    proj (R := R) s ≤ proj s' := by
  apply le_iff.mpr
  have he : proj (R := R) s' - proj s = proj (s' \ s) := by
    ext i j
    by_cases hi : i ∈ s
    · simp [proj_apply, hi, h hi]
    · simp [proj_apply, hi]
  rw [he]; exact .proj

end PSD

/-! ## Strict positivity -/

section PD
variable [Ring R] [StarRing R] [PartialOrder R]
  {A B : FMat m m R}

theorem PD.psd (h : A.PD s) : A.PSD :=
  h.supp.psd_iff.mpr h.slice.posSemidef

theorem PD.nonneg (h : A.PD s) : 0 ≤ A := h.psd.nonneg

theorem PD.adj_eq (h : A.PD s) : A.adj = A := h.psd.adj_eq

theorem PD.star_eq (h : A.PD s) : star A = A := h.adj_eq

/-- Positive if restriction of x to the scope is nonzero. -/
theorem PD.quad_pos (h : A.PD s) {x : m →₀ R}
    (hx : ∃ i ∈ s, x i ≠ 0) : 0 < A.quad x := by
  rw [h.supp.quad_eq_slice]
  apply h.slice.dotProduct_mulVec_pos
  obtain ⟨i, hi, hn⟩ := hx
  exact fun e => hn (congrFun e ⟨i,hi⟩)

theorem PD.quad_pos' (h : A.PD s) {x : m →₀ R}
    (hs : x.support ⊆ s) (hx : x ≠ 0) : 0 < A.quad x := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact h.quad_pos ⟨i, hs hi, Finsupp.mem_support_iff.mp hi⟩

private theorem extend_vec {D : Type*} [Zero D] (y : s → D) :
    ∃ x : m →₀ D, x.support ⊆ s ∧ (fun i : s => x i) = y := by
  let f (i : m) := if h : i ∈ s then y ⟨i,h⟩ else 0
  have hs : Function.support f ⊆ ↑s := fun i hi => by
    by_contra e
    exact hi (dite_eq_right e)
  exact ⟨.ofSupportFinite f (s.finite_toSet.subset hs),
    fun _ hi => hs (Finsupp.mem_support_iff.mp hi),
    funext fun i => dite_eq_left i.property⟩

theorem PD.of_quad (hs : A.In s) (ha : A.adj = A)
    (hq : ∀ x : m →₀ R, x.support ⊆ s → x ≠ 0 → 0 < A.quad x) :
    A.PD s := by
  refine ⟨hs, Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨congrArg (fun X : FMat m m R => X.slice s s) ha, ?_⟩⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := extend_vec y
  have H := hq x hx (by rintro rfl; exact hy rfl)
  rw [hs.quad_eq_slice] at H
  exact H

theorem PD.empty : (0 : FMat m m R).PD ∅ :=
  .of_quad .zero adj_zero fun _ hx hn =>
    let ⟨_, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
    False.elim (Finset.notMem_empty _ (hx hi))

theorem restrict_pd_iff :
    (A.restrict s s).PD s ↔ (A.slice s s).PosDef := by
  rw [← slice_restrict (s := s) (t := s) A]
  exact ⟨PD.slice, fun h => ⟨.restrict, h⟩⟩

theorem PD.pad {M : Matrix s s R} (h : M.PosDef) : (pad M).PD s :=
  ⟨.pad, by simpa using h⟩

theorem PD.slice_mono (h : A.PD s) (hs : s' ⊆ s) : (A.slice s' s').PosDef :=
  h.slice.submatrix (Set.inclusion_injective (Finset.coe_subset.mpr hs))

theorem PD.restrict (h : A.PD s) (hs : s' ⊆ s) :
    (A.restrict s' s').PD s' :=
  restrict_pd_iff.mpr (h.slice_mono hs)

theorem PD.diag_pos [Nontrivial R] (h : A.PD s) {i : m} (hi : i ∈ s) :
    0 < A i i :=
  h.slice.diag_pos (i := (⟨i,hi⟩ : s))

/-- Congruence by a matrix injective on scoped columns. -/
theorem PD.conj (h : A.PD s) {M : FMat m n R} (hM : M.On s t)
    (hinj : ∀ x : n →₀ R, x.support ⊆ t → x ≠ 0 → M.mulVec x ≠ 0) :
    (M.adj * A * M).PD t := by
  refine .of_quad ((hM.adj.mul h.supp).mul hM) (h.psd.conj M).adj_eq ?_
  intro x hx hn
  rw [quad_congr]
  exact h.quad_pos' (hM.1.support_mulVec x) (hinj x hx hn)

theorem PD.conj_of_left_inverse (h : A.PD s) {M : FMat m n R} (hM : M.On s t)
    {L : FMat n m R} (hl : L * M = proj t) : (M.adj * A * M).PD t := by
  refine h.conj hM fun x hx hn he => hn ?_
  rw [← proj_mulVec hx, ← hl, ← mulVec_mulVec, he, mulVec_zero]

theorem PD.smul [CommSemiring S] [PartialOrder S] [StarRing S] [StarOrderedRing S]
    [Algebra S R] [StarModule S R] [PosSMulStrictMono S R]
    (h : A.PD s) {c : S} (hc : 0 < c) : (c • A).PD s :=
  ⟨h.supp.smul c, h.slice.smul hc⟩

section diag
variable [StarOrderedRing R] [NoZeroDivisors R]

theorem PD.diag {f : m → R} (h : ∀ i ∈ s, 0 < f i) : (diag s f).PD s := by
  refine ⟨.diag, ?_⟩
  rw [slice_diag]
  exact .diagonal fun i => h i i.property

theorem PD.proj : (proj (R := R) s).PD s :=
  ⟨.proj, by rw [slice_proj]; exact .one⟩

theorem PD.single {i : m} {x : R} (h : 0 < x) : (single i i x).PD {i} := by
  simpa [FMat.diag] using PD.diag (s := {i}) (f := fun _ => x) (fun _ _ => h)

end diag

section add
variable [AddLeftMono R]

theorem PD.add_psd (h : A.PD s) (hs : B.In s) (hB : B.PSD) : (A + B).PD s :=
  ⟨h.supp.add hs, h.slice.add_posSemidef hB.slice⟩

theorem PD.mono (h : A.PD s) (hs : B.In s) (hle : A ≤ B) : B.PD s := by
  simpa using h.add_psd (hs.sub h.supp) (le_iff.mp hle)

theorem PD.restrict_of_le (h : A.PD s) (hle : A ≤ B) : (B.restrict s s).PD s :=
  h.mono .restrict (by simpa only [h.supp.restrict_eq] using restrict_le_restrict hle s)

theorem PD.add (h : A.PD s) (k : B.PD s) : (A + B).PD s :=
  h.add_psd k.supp k.psd

/-- No disjointness requirement. -/
theorem PD.add_union [DecidableEq m] (h : A.PD s) (k : B.PD s') :
    (A + B).PD (s ∪ s') := by
  refine .of_quad
    ((h.supp.mono Finset.subset_union_left).add (k.supp.mono Finset.subset_union_right))
    (h.psd.add k.psd).adj_eq ?_
  intro x hx hn
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  rw [add_quad]
  rcases Finset.mem_union.mp (hx hi) with hs | hs
  · exact add_pos_of_pos_of_nonneg
      (h.quad_pos ⟨i, hs, Finsupp.mem_support_iff.mp hi⟩) (k.psd.quad_nonneg x)
  · exact add_pos_of_nonneg_of_pos (h.psd.quad_nonneg x)
      (k.quad_pos ⟨i, hs, Finsupp.mem_support_iff.mp hi⟩)

theorem PD.sum_union [DecidableEq m] {ι : Type*} {l : Finset ι}
    {f : ι → FMat m m R} {u : ι → Finset m}
    (h : ∀ i ∈ l, (f i).PD (u i)) :
    (∑ i ∈ l, f i).PD (l.biUnion u) := by
  induction l using Finset.induction_on with
  | empty => simpa using (PD.empty (m := m) (R := R))
  | @insert i l hi ih =>
    rw [Finset.sum_insert hi, Finset.biUnion_insert]
    exact (h i (Finset.mem_insert_self ..)).add_union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end add
end PD

end OAI.NumberTheory.BSD.FMat
