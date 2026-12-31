module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# Orthogonal projection and hypersurface splittings

`proj g A` stands for projection onto the span of columns of `A`, expressed
in that basis. Use for nondegenerate `pull g A`.
`projPerp g A` projects onto the orthogonal complement.

`IsUnitNormal g A u` says `u` is a negative unit normal in codimension one.
This yields, among other things, the decomposition of the inverse metric.
Existence for spacelike hypersurfaces follows by projecting any timelike
vector onto the orthogonal complement (also in higher codimension).

Also: `prependCol u A` for adjoining a column; `sliceIncl m` for the standard
inclusion at zeroth coordinate zero.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open Extensions

open _root_.Filter Set _root_.Matrix
open scoped Topology

variable {k m n : ℕ}

lemma mat_ext_mulVec {A B : Mat n m} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  ext_of_mulVec_single fun _ => h _

lemma mat_prod_col (A : Mat n m) (B : Mat m k) (i : Fin k) :
    (A * B).col i = A *ᵥ B.col i := rfl

lemma vecMulVec_mulVec_real (u : V n) (v w : V m) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

lemma mat_inv_real_smul (r : ℝ) (g : Mat n n) : (r • g)⁻¹ = r⁻¹ • g⁻¹ := by
  obtain rfl | hr := eq_or_ne r 0
  · rw [zero_smul, _root_.inv_zero, zero_smul, Matrix.inv_zero]
  have hi : (r • (1 : Mat n n))⁻¹ = r⁻¹ • 1 :=
    inv_eq_left_inv (by rw [smul_mul, Matrix.one_mul, inv_smul_smul₀ hr])
  rw [show r • g = (r • (1 : Mat n n)) * g by rw [smul_mul, Matrix.one_mul],
      Matrix.mul_inv_rev, hi, Matrix.mul_smul, Matrix.mul_one]

section Projection

variable {g : Mat n n} {A : Mat n m} {u : V n}

lemma proj_mulVec (g : Mat n n) (A : Mat n m) (u : V n) :
    proj g A *ᵥ u = (pull g A)⁻¹ *ᵥ Aᵀ *ᵥ g *ᵥ u := by
  rw [proj, ← mulVec_mulVec, ← mulVec_mulVec]

lemma proj_left_inv (ha : (pull g A).det ≠ 0) : proj g A * A = 1 := by
  rw [proj, Matrix.mul_assoc _ _ g, Matrix.mul_assoc]
  exact mat_inv_mul ha

lemma proj_mulVec_mulVec (ha : (pull g A).det ≠ 0) (v : V m) :
    proj g A *ᵥ A *ᵥ v = v := by
  rw [mulVec_mulVec, proj_left_inv ha, one_mulVec]

lemma proj_eq_inv {B : Mat n n} (ha : (pull g B).det ≠ 0) : proj g B = B⁻¹ :=
  (inv_eq_left_inv (proj_left_inv ha)).symm

lemma pull_mul_proj (ha : (pull g A).det ≠ 0) :
    pull g A * proj g A = Aᵀ * g := by
  rw [proj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mat_mul_inv ha, Matrix.one_mul]

lemma bil_proj (ha : (pull g A).det ≠ 0) (v : V m) (u : V n) :
    bil (pull g A) v (proj g A *ᵥ u) = bil g (A *ᵥ v) u := by
  rw [bil, mulVec_mulVec, pull_mul_proj ha, ← mulVec_mulVec, dot_transpose_mulVec]; rfl

lemma bil_proj_left (hg : g.IsSymm) (ha : (pull g A).det ≠ 0) (u : V n) (v : V m) :
    bil (pull g A) (proj g A *ᵥ u) v = bil g u (A *ᵥ v) := by
  rw [bil_comm (hg.pull _), bil_proj ha, bil_comm hg]

lemma perp_iff_zero : (∀ v, bil g (A *ᵥ v) u = 0) ↔ Aᵀ *ᵥ g *ᵥ u = 0 := by
  simp only [bil, ← dot_transpose_mulVec]
  refine ⟨fun h => funext fun i => ?_, fun h v => by rw [h, dotProduct_zero]⟩
  simpa only [single_one_dotProduct, Pi.zero_apply] using h (Pi.single i 1)

lemma perp_iff_col : (∀ v, bil g (A *ᵥ v) u = 0) ↔ ∀ i, bil g (A.col i) u = 0 := by
  rw [perp_iff_zero]
  exact funext_iff

lemma perp_iff_zero' (hg : g.IsSymm) :
    (∀ v, bil g u (A *ᵥ v) = 0) ↔ Aᵀ *ᵥ g *ᵥ u = 0 := by
  simp only [bil_comm hg u, perp_iff_zero]

lemma proj_zero_of_perp (h : ∀ v, bil g (A *ᵥ v) u = 0) : proj g A *ᵥ u = 0 := by
  rw [proj_mulVec, perp_iff_zero.mp h, mulVec_zero]

lemma proj_zero_iff (ha : (pull g A).det ≠ 0) :
    proj g A *ᵥ u = 0 ↔ ∀ v, bil g (A *ᵥ v) u = 0 :=
  ⟨fun h v => by rw [← bil_proj ha, h, bil_zero_right], proj_zero_of_perp⟩

lemma proj_mul (ha : (pull g A).det ≠ 0) (B : Mat m k) :
    proj g (A * B) = proj (pull g A) B * proj g A := by
  rw [proj, proj, Matrix.mul_assoc _ (pull g A), pull_mul_proj ha, pull_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Change ambient coordinates (or pullback to an intermediate subspace). -/
lemma proj_pull (g : Mat n n) (A : Mat n m) (B : Mat m k) :
    proj (pull g A) B = proj g (A * B) * A := by
  rw [proj, proj, pull_mul, transpose_mul]
  simp only [pull, Matrix.mul_assoc]

/-- Reparametrize. -/
lemma proj_mul_square (g : Mat n n) (A : Mat n m) {B : Mat m m} (hB : B.det ≠ 0) :
    proj g (A * B) = B⁻¹ * proj g A := by
  rw [proj, proj, pull_mul, inv_pull, transpose_mul, ← Matrix.mul_assoc _ Bᵀ,
      Matrix.mul_assoc _ _ Bᵀ, ← transpose_mul, mat_mul_inv hB, transpose_one, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

lemma proj_metric_smul {r : ℝ} (hr : r ≠ 0) (g : Mat n n) (A : Mat n m) :
    proj (r • g) A = proj g A := by
  rw [proj, smul_pull, mat_inv_real_smul, smul_mul, smul_mul, Matrix.mul_smul, inv_smul_smul₀ hr]
  rfl

/-- Orthogonal projection onto the orthogonal complement. -/
def projPerp (g : Mat n n) (A : Mat n m) : Mat n n := 1 - A * proj g A

lemma projPerp_mulVec (g : Mat n n) (A : Mat n m) (u : V n) :
    projPerp g A *ᵥ u = u - A *ᵥ proj g A *ᵥ u := by
  rw [projPerp, sub_mulVec, one_mulVec, mulVec_mulVec]

lemma projPerp_mul (ha : (pull g A).det ≠ 0) :
    projPerp g A * A = 0 := by
  rw [projPerp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, proj_left_inv ha, Matrix.mul_one,
      sub_self]

lemma proj_perp_mul (ha : (pull g A).det ≠ 0) :
    proj g A * projPerp g A = 0 := by
  rw [projPerp, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, proj_left_inv ha,
      Matrix.one_mul, sub_self]

lemma projPerp_idem (ha : (pull g A).det ≠ 0) :
    projPerp g A * projPerp g A = projPerp g A := by
  conv_lhs => lhs; rw [projPerp]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, proj_perp_mul ha, Matrix.mul_zero, sub_zero]

lemma bil_projPerp_zero (ha : (pull g A).det ≠ 0) (v : V m) (u : V n) :
    bil g (A *ᵥ v) (projPerp g A *ᵥ u) = 0 := by
  rw [← bil_proj ha, mulVec_mulVec, proj_perp_mul ha, zero_mulVec, bil_zero_right]

lemma bil_projPerp (ha : (pull g A).det ≠ 0) (u w : V n) :
    bil g (projPerp g A *ᵥ u) (projPerp g A *ᵥ w) = bil g u (projPerp g A *ᵥ w) := by
  rw [projPerp_mulVec, bil_sub_left, bil_projPerp_zero ha, sub_zero]

lemma bil_projPerp_eq_sub (hg : g.IsSymm) (ha : (pull g A).det ≠ 0) (u w : V n) :
    bil g u (projPerp g A *ᵥ w) =
    bil g u w - bil (pull g A) (proj g A *ᵥ u) (proj g A *ᵥ w) := by
  rw [projPerp_mulVec, bil_sub_right, bil_proj_left hg ha]

lemma bil_projPerp_le (hg : g.IsSymm) (ha : (pull g A).PosDef) (u : V n) :
    bil g (projPerp g A *ᵥ u) (projPerp g A *ᵥ u) ≤ bil g u u := by
  rw [bil_projPerp ha.det_ne, bil_projPerp_eq_sub hg ha.det_ne]
  exact sub_le_self _ (ha.bil_nonneg _)

lemma bil_projPerp_neg (hg : g.IsSymm) (ha : (pull g A).PosDef) (hu : bil g u u < 0) :
    bil g (projPerp g A *ᵥ u) (projPerp g A *ᵥ u) < 0 :=
  (bil_projPerp_le hg ha _).trans_lt hu

lemma projPerp_eq (h : ∀ v, bil g (A *ᵥ v) u = 0) :
    projPerp g A *ᵥ u = u := by
  rw [projPerp_mulVec, proj_zero_of_perp h, mulVec_zero, sub_zero]

lemma projPerp_pull (g : Mat n n) (A : Mat n m) (B : Mat m k) :
    A * projPerp (pull g A) B = projPerp g (A * B) * A := by
  rw [projPerp, projPerp, proj_pull, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.one_mul]
  simp only [Matrix.mul_assoc]

lemma projPerp_mul_square (g : Mat n n) (A : Mat n m) {B : Mat m m} (hB : B.det ≠ 0) :
    projPerp g (A * B) = projPerp g A := by
  rw [projPerp, proj_mul_square _ _ hB, Matrix.mul_assoc, ← Matrix.mul_assoc B, mat_mul_inv hB,
      Matrix.one_mul]
  rfl

lemma Lorentz.posDef_pull_iff (h : Lorentz g) :
    (pull g A).PosDef ↔ Function.Injective A.mulVec ∧
      ∃ u, bil g u u < 0 ∧ ∀ v, bil g u (A *ᵥ v) = 0 := by
  refine ⟨fun ha => ?_, fun ⟨ha, _, hu, hp⟩ => h.posDef_pull ha hu hp⟩
  obtain ⟨u, hu⟩ := h.exists_neg
  refine ⟨injective_of_pull_det_ne ha.det_ne, _, bil_projPerp_neg h.isSymm ha hu, fun v => ?_⟩
  rw [h.bil_comm, bil_projPerp_zero ha.det_ne]

end Projection

section Prepend

/-- Adjoin a zeroth column. -/
def prependCol (u : V n) (A : Mat n m) : Mat n (m+1) :=
  of fun i => tx (u i) (A i)

variable (u : V n) (A : Mat n m)

lemma prependCol_apply_zero (i : Fin n) : prependCol u A i 0 = u i := rfl

lemma prependCol_apply_succ (i : Fin n) (j : Fin m) :
    prependCol u A i j.succ = A i j := rfl

lemma prependCol_col_zero : (prependCol u A).col 0 = u := rfl

lemma prependCol_col_succ (j : Fin m) :
    (prependCol u A).col j.succ = A.col j :=
  rfl

lemma prependCol_mulVec (v : V (m+1)) :
    prependCol u A *ᵥ v = v 0 • u + A *ᵥ sp v := by
  funext i
  change (∑ j, prependCol u A i j * v j) = v 0 * u i + ∑ j, A i j * sp v j
  rw [Fin.sum_univ_succ, prependCol_apply_zero, mul_comm (u i)]
  simp only [prependCol_apply_succ, sp_apply]

lemma prependCol_mulVec_tx (r : ℝ) (v : V m) :
    prependCol u A *ᵥ tx r v = r • u + A *ᵥ v := by
  rw [prependCol_mulVec, tx_zero, sp_tx]

lemma transpose_prependCol_mulVec (v : V n) :
    (prependCol u A)ᵀ *ᵥ v = tx (u ⬝ᵥ v) (Aᵀ *ᵥ v) := by
  refine funext (Fin.cases rfl fun i => ?_)
  rw [tx_succ]
  change (prependCol u A).col i.succ ⬝ᵥ v = _
  rw [prependCol_col_succ]
  rfl

lemma mul_prependCol (B : Mat k n) :
    B * prependCol u A = prependCol (B *ᵥ u) (B * A) := by
  refine mat_ext_mulVec fun v => ?_
  rw [← mulVec_mulVec, prependCol_mulVec, prependCol_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec]

variable {u A}

lemma prependCol_injective_iff :
    Function.Injective (prependCol u A).mulVec ↔
      Function.Injective A.mulVec ∧ u ∉ range A.mulVec := by
  constructor
  · intro h
    constructor
    · intro v w e
      have hv : tx 0 v = tx 0 w := h (by rw [prependCol_mulVec_tx, prependCol_mulVec_tx, e])
      simpa only [sp_tx] using congrArg sp hv
    · rintro ⟨v, hv⟩
      have e : tx 0 v = tx 1 0 := h (by
        rw [prependCol_mulVec_tx, prependCol_mulVec_tx, mulVec_zero, hv, zero_smul, one_smul,
            add_zero, zero_add])
      exact (zero_ne_one' ℝ) (congrFun e 0)
  · rintro ⟨ha, hu⟩
    refine mulVec_injective_iff.mpr fun v hv => ?_
    rw [prependCol_mulVec, add_eq_zero_iff_eq_neg] at hv
    have h0 : v 0 = 0 := by
      refine by_contra fun hn => hu ⟨(v 0)⁻¹ • -sp v, ?_⟩
      rw [mulVec_smul, mulVec_neg, ← hv, inv_smul_smul₀ hn]
    rw [h0, zero_smul] at hv
    have hs := mulVec_injective_iff.mp ha _ (neg_eq_zero.mp hv.symm)
    exact funext (Fin.cases h0 (congrFun hs))

lemma prependCol_det_ne_iff {u : V (m+1)} {A : Mat (m+1) m} :
    (prependCol u A).det ≠ 0 ↔ Function.Injective A.mulVec ∧ u ∉ range A.mulVec :=
  mulVec_injective_iff_det_ne.symm.trans prependCol_injective_iff

lemma prependCol_surjective {u : V (m+1)} {A : Mat (m+1) m}
    (h : (prependCol u A).det ≠ 0) (v : V (m+1)) :
    ∃ r : ℝ, ∃ w, r • u + A *ᵥ w = v := by
  obtain ⟨z, hz⟩ := mulVec_surjective_iff_det_ne.mpr h v
  rw [prependCol_mulVec] at hz
  exact ⟨_, _, hz⟩

end Prepend

section Hypersurface

/-- Unit timelike normal to a nondegenerate hyperplane (either orientation). -/
structure IsUnitNormal (g : Mat (m+1) (m+1)) (A : Mat (m+1) m) (u : V (m+1)) : Prop where
  isSymm : g.IsSymm
  pull_det_ne : (pull g A).det ≠ 0
  unit : bil g u u = -1
  perp : ∀ v, bil g u (A *ᵥ v) = 0

variable {g : Mat (m+1) (m+1)} {A : Mat (m+1) m} {u v : V (m+1)}

namespace IsUnitNormal

variable (h : IsUnitNormal g A u)
include h

lemma perp' (w : V m) : bil g (A *ᵥ w) u = 0 := by
  rw [bil_comm h.isSymm, h.perp]

lemma perp_col (i : Fin m) : bil g u (A.col i) = 0 := by
  rw [← mulVec_single_one, h.perp]

lemma perp_zero : Aᵀ *ᵥ g *ᵥ u = 0 := perp_iff_zero.mp h.perp'

lemma bil_neg : bil g u u < 0 := h.unit.trans_lt (neg_lt_zero.mpr one_pos)

lemma injective : Function.Injective A.mulVec := injective_of_pull_det_ne h.pull_det_ne

lemma not_range : u ∉ range A.mulVec := by
  rintro ⟨w, rfl⟩
  exact h.bil_neg.ne (h.perp w)

lemma prependCol_det_ne : (prependCol u A).det ≠ 0 :=
  prependCol_det_ne_iff.mpr ⟨h.injective, h.not_range⟩

lemma proj_zero : proj g A *ᵥ u = 0 := proj_zero_of_perp h.perp'

lemma decomp (v : V (m+1)) :
    A *ᵥ proj g A *ᵥ v - bil g u v • u = v := by
  obtain ⟨r, w, rfl⟩ := prependCol_surjective h.prependCol_det_ne v
  rw [mulVec_add, mulVec_smul, h.proj_zero, smul_zero, zero_add,
      proj_mulVec_mulVec h.pull_det_ne,
      bil_add_right, bil_smul_right, h.unit, h.perp, add_zero, mul_neg_one, neg_smul,
      sub_neg_eq_add, add_comm (A *ᵥ w)]

lemma projPerp_eq (v : V (m+1)) :
    projPerp g A *ᵥ v = -bil g u v • u := by
  rw [projPerp_mulVec, sub_eq_iff_eq_add, neg_smul, add_comm _ (A *ᵥ _), ← sub_eq_add_neg, h.decomp]

lemma mem_range_iff : v ∈ range A.mulVec ↔ bil g u v = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact h.perp w
  · intro hv
    exact ⟨proj g A *ᵥ v, by simpa only [hv, zero_smul, sub_zero] using h.decomp v⟩

lemma perp_smul (hv : ∀ w, bil g v (A *ᵥ w) = 0) : v = -bil g u v • u := by
  rw [← h.projPerp_eq, SmoothBranching.projPerp_eq]
  intro w
  rw [bil_comm h.isSymm, hv]

lemma bil_decomp (v w : V (m+1)) :
    bil g v w =
      bil (pull g A) (proj g A *ᵥ v) (proj g A *ᵥ w) - bil g u v * bil g u w := by
  rw [bil_proj h.pull_det_ne, ← bil_smul_left, ← bil_sub_left, h.decomp]

lemma metric_decomp :
    g = pull (pull g A) (proj g A) - vecMulVec (g *ᵥ u) (g *ᵥ u) := by
  refine bil_ext fun v w => ?_
  rw [sub_bil, bil_pull, bil_vecMulVec, ← bil_eq_dot h.isSymm, ← bil_eq_dot h.isSymm]
  exact h.bil_decomp ..

private lemma left_inv :
    (A * (pull g A)⁻¹ * Aᵀ - vecMulVec u u) * g = 1 := by
  refine mat_ext_mulVec fun v => ?_
  rw [← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec_real,
      ← proj_mulVec, one_mulVec]
  exact h.decomp v

lemma det_ne : g.det ≠ 0 := (isUnit_det_of_left_inverse h.left_inv).ne_zero

lemma inv_decomp :
    g⁻¹ = A * (pull g A)⁻¹ * Aᵀ - vecMulVec u u :=
  inv_eq_left_inv h.left_inv

lemma bil_inv_decomp (p q : V (m+1)) :
    bil g⁻¹ p q =
      bil (pull g A)⁻¹ (Aᵀ *ᵥ p) (Aᵀ *ᵥ q) - (p ⬝ᵥ u) * (q ⬝ᵥ u) := by
  rw [← bil_pull, pull, transpose_transpose, h.inv_decomp, sub_bil, bil_vecMulVec,
      dotProduct_comm u p, dotProduct_comm u q]

lemma lorentz (ha : (pull g A).PosDef) : Lorentz g := by
  refine Lorentz.of_perp_pos h.isSymm h.bil_neg fun v hv hv0 => ?_
  obtain ⟨w, rfl⟩ := h.mem_range_iff.mpr hv
  rw [← bil_pull]
  exact ha.bil_pos (by rintro rfl; exact hv0 (mulVec_zero _))

lemma lorentz_iff : Lorentz g ↔ (pull g A).PosDef :=
  ⟨fun hg => hg.posDef_pull h.injective h.bil_neg h.perp, h.lorentz⟩

lemma eq_or_neg (hv : IsUnitNormal g A v) : v = u ∨ v = -u := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, v = r • u := ⟨_, h.perp_smul hv.perp⟩
  have e := hv.unit
  rw [bil_smul_smul, h.unit, mul_neg_one, neg_inj, sq_eq_one_iff] at e
  rcases e with rfl | rfl
  · exact Or.inl (one_smul ..)
  · exact Or.inr (neg_one_smul ..)

protected lemma neg : IsUnitNormal g A (-u) :=
  ⟨h.isSymm, h.pull_det_ne, (bil_neg_neg ..).trans h.unit,
   fun w => by rw [bil_neg_left, h.perp, neg_zero]⟩

lemma precomp {B : Mat m m} (hB : B.det ≠ 0) : IsUnitNormal g (A * B) u :=
  ⟨h.isSymm, by rw [pull_mul]; exact SmoothBranching.pull_det_ne h.pull_det_ne hB,
   h.unit, fun w => by rw [← mulVec_mulVec, h.perp]⟩

end IsUnitNormal

lemma isUnitNormal_pull_iff {B : Mat (m+1) (m+1)} (hB : B.det ≠ 0) :
    IsUnitNormal (pull g B) A u ↔ IsUnitNormal g (B * A) (B *ᵥ u) := by
  constructor
  · intro h
    exact ⟨pull_pull_inv g hB ▸ h.isSymm.pull B⁻¹,
      by rw [pull_mul]; exact h.pull_det_ne,
      (bil_pull ..).symm.trans h.unit,
      fun w => by rw [← mulVec_mulVec, ← bil_pull]; exact h.perp w⟩
  · intro h
    exact ⟨h.isSymm.pull B, by rw [← pull_mul]; exact h.pull_det_ne,
      (bil_pull ..).trans h.unit,
      fun w => by rw [bil_pull, mulVec_mulVec]; exact h.perp w⟩

lemma isUnitNormal_proj (hg : g.IsSymm) (ha : (pull g A).PosDef) (hu : bil g u u < 0) :
    IsUnitNormal g A (timeUnit g (projPerp g A *ᵥ u)) := by
  refine ⟨hg, ha.det_ne, bil_timeUnit (bil_projPerp_neg hg ha hu), fun w => ?_⟩
  rw [bil_comm hg, timeUnit, bil_smul_right, bil_projPerp_zero ha.det_ne, mul_zero]

lemma lorentz_of_spacelike (hg : g.IsSymm) (ha : (pull g A).PosDef) (hu : bil g u u < 0) :
    Lorentz g :=
  (isUnitNormal_proj hg ha hu).lorentz ha

lemma Lorentz.exists_unitNormal (hg : Lorentz g) (ha : (pull g A).PosDef) :
    ∃ u, IsUnitNormal g A u :=
  let ⟨_, hu⟩ := hg.exists_neg
  ⟨_, isUnitNormal_proj hg.isSymm ha hu⟩

lemma transversality_of_spacelike (ha : (pull g A).PosDef) (hu : bil g u u ≤ 0) (hu0 : u ≠ 0) :
    (prependCol u A).det ≠ 0 := by
  refine prependCol_det_ne_iff.mpr ⟨injective_of_pull_det_ne ha.det_ne, ?_⟩
  rintro ⟨w, rfl⟩
  rw [← bil_pull] at hu
  exact (ha.bil_pos (by rintro rfl; exact hu0 (mulVec_zero _))).not_ge hu

lemma Lorentz.spacelike_of_covector (hg : Lorentz g) (ha : Function.Injective A.mulVec)
    {p : V (m+1)} (hp : bil g⁻¹ p p < 0) (he : Aᵀ *ᵥ p = 0) : (pull g A).PosDef := by
  rw [← hg.bil_raise] at hp
  exact hg.posDef_pull ha hp fun w => by
    rw [hg.bil_raise_left, ← transpose_mulVec_dot, he, zero_dotProduct]

lemma Lorentz.covector_of_spacelike (hg : Lorentz g) (ha : (pull g A).PosDef)
    {p : V (m+1)} (hp0 : p ≠ 0) (he : Aᵀ *ᵥ p = 0) : bil g⁻¹ p p < 0 := by
  obtain ⟨u, h⟩ := hg.exists_unitNormal ha
  rw [h.bil_inv_decomp, he, bil_zero_left, zero_sub, neg_lt_zero, ← sq]
  refine sq_pos_of_ne_zero fun hz => hp0 ?_
  apply mulVec_injective_iff_det_ne.mpr hg.inv.det_ne
  rw [h.perp_smul (v := g⁻¹ *ᵥ p), hg.bil_raise_right, hz, neg_zero, zero_smul, mulVec_zero]
  intro w
  rw [hg.bil_raise_left, ← transpose_mulVec_dot, he, zero_dotProduct]

end Hypersurface

section SliceIncl

/-- Inclusion of the spatial slice. -/
def sliceIncl (m : ℕ) : Mat (m+1) m :=
  (1 : Mat (m+1) (m+1)).submatrix id Fin.succ

lemma sliceIncl_apply_zero (j : Fin m) : sliceIncl m 0 j = 0 :=
  one_apply_ne (Ne.symm j.succ_ne_zero)

lemma sliceIncl_apply_succ (i j : Fin m) :
    sliceIncl m i.succ j = (1 : Mat m m) i j := by
  simp only [sliceIncl, submatrix_apply, id_eq, one_apply, Fin.succ_inj]

lemma sliceIncl_col (j : Fin m) :
    (sliceIncl m).col j = Pi.single j.succ 1 := by
  change (1 : Mat (m+1) (m+1)).col j.succ = _
  rw [← mulVec_single_one, one_mulVec]

lemma sliceIncl_mulVec (v : V m) : sliceIncl m *ᵥ v = tx 0 v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [tx_zero]
    change sliceIncl m 0 ⬝ᵥ v = 0
    rw [show sliceIncl m 0 = 0 from funext sliceIncl_apply_zero, zero_dotProduct]
  · rw [tx_succ]
    change sliceIncl m j.succ ⬝ᵥ v = _
    rw [show sliceIncl m j.succ = _ from funext (sliceIncl_apply_succ j)]
    exact congrFun (one_mulVec v) j

lemma sliceIncl_transpose_mulVec (v : V (m+1)) :
    (sliceIncl m)ᵀ *ᵥ v = sp v := by
  funext j
  change (sliceIncl m).col j ⬝ᵥ v = v j.succ
  rw [sliceIncl_col, single_one_dotProduct]

lemma sliceIncl_injective : Function.Injective (sliceIncl m).mulVec := by
  intro v w e
  simpa only [sliceIncl_mulVec, sp_tx] using congrArg sp e

lemma sliceIncl_mulVec_sp {v : V (m+1)} (h : v 0 = 0) :
    sliceIncl m *ᵥ sp v = v := by
  rw [sliceIncl_mulVec]
  exact (congrArg (fun r => tx r (sp v)) h.symm).trans (tx_sp v)

lemma sliceIncl_range {v : V (m+1)} :
    v ∈ range (sliceIncl m).mulVec ↔ v 0 = 0 := by
  refine ⟨?_, fun h => ⟨_, sliceIncl_mulVec_sp h⟩⟩
  rintro ⟨w, rfl⟩
  rw [sliceIncl_mulVec, tx_zero]

lemma mul_sliceIncl_apply (A : Mat n (m+1)) (i : Fin n) (j : Fin m) :
    (A * sliceIncl m) i j = A i j.succ := by
  change A i ⬝ᵥ (sliceIncl m).col j = _
  rw [sliceIncl_col, dotProduct_single_one]

lemma sliceIncl_transpose_mul_apply (A : Mat (m+1) n) (i : Fin m) (j : Fin n) :
    ((sliceIncl m)ᵀ * A) i j = A i.succ j := by
  change (sliceIncl m).col i ⬝ᵥ A.col j = _
  rw [sliceIncl_col, single_one_dotProduct]; rfl

lemma sliceIncl_transpose_mul_self : (sliceIncl m)ᵀ * sliceIncl m = 1 := by
  ext i j
  rw [sliceIncl_transpose_mul_apply, sliceIncl_apply_succ]

lemma mul_sliceIncl (A : Mat n (m+1)) :
    A * sliceIncl m = A.submatrix id Fin.succ :=
  Matrix.ext (mul_sliceIncl_apply A)

lemma sliceIncl_transpose_mul (A : Mat (m+1) n) :
    (sliceIncl m)ᵀ * A = A.submatrix Fin.succ id :=
  Matrix.ext (sliceIncl_transpose_mul_apply A)

lemma prependCol_mul_sliceIncl (u : V n) (A : Mat n m) :
    prependCol u A * sliceIncl m = A := by
  ext i j
  rw [mul_sliceIncl_apply, prependCol_apply_succ]

lemma prependCol_mul_sliceIncl_self (A : Mat n (m+1)) :
    prependCol (A.col 0) (A * sliceIncl m) = A := by
  ext i j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => rw [prependCol_apply_succ, mul_sliceIncl_apply]

lemma pull_sliceIncl (g : Mat (m+1) (m+1)) :
    pull g (sliceIncl m) = sliceMetric g := by
  ext i j
  rw [pull, mul_sliceIncl_apply, sliceIncl_transpose_mul_apply]
  rfl

lemma sliceMetric_apply (g : Mat (m+1) (m+1)) (i j : Fin m) :
    sliceMetric g i j = g i.succ j.succ := rfl

lemma bil_sliceMetric (g : Mat (m+1) (m+1)) (v w : V m) :
    bil (sliceMetric g) v w = bil g (tx 0 v) (tx 0 w) := by
  rw [← pull_sliceIncl, bil_pull, sliceIncl_mulVec, sliceIncl_mulVec]

lemma sliceMetric_pull (g : Mat n n) (A : Mat n (m+1)) :
    sliceMetric (pull g A) = pull g (A * sliceIncl m) := by
  rw [pull_mul, pull_sliceIncl]

end SliceIncl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
