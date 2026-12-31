module

public import OAI.LinearAlgebra.CrossProduct.Adjugate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.MatrixNorm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# One stroke at fixed labels and angles

* `DB`: the rank-one algebra of the child update. Works at a
  single point or with whole fields (any base ring).
* `Stroke`: the projector inverse, stroke identities along a
  path; in particular the instantaneous solve of (RD4), and
  its carry/pass transmission adjunction (RD6).
-/

open OAI.Analysis AsymptoticField.GaugeSpace
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Rank-one algebra

With a single angle and its phase covector `k`, all frozen correction
Jacobians are outer products with `k`. This gives

* an exact simplification of the determinant rows of both frozen
  equations;
* formulas for the transmission of pulled-back curl, including for the
  linearization;
* simplifications in the tangential projections used to solve those
  equations.
-/

@[expose] public noncomputable section

namespace PressureFeedback.DB

open DifferentialLayer Matrix

variable {R : Type} [CommRing R]

private lemma row_adj (M : Mat3 R) (k : Vec R) (i) :
    (k ᵥ* M.adjugate) i = (M.updateRow i k).det := by
  rw [← mulVec_transpose, adjugate_transpose, ← cramer_eq_adjugate_mulVec, cramer_apply,
    updateCol_transpose, det_transpose]

private lemma row_adj_rank (M : Mat3 R) (k z : Vec R) :
    k ᵥ* (M + vecMulVec z k).adjugate = k ᵥ* M.adjugate := by
  funext i
  rw [row_adj, row_adj]
  refine det_eq_of_forall_row_eq_smul_add_const
    (fun j => if j = i then 0 else z j) i (ite_eq_left rfl) ?_
  intro j r
  by_cases h : j = i <;> simp [h, vecMulVec]

lemma row_adjugate (k z : Vec R) : k ᵥ* (1 + vecMulVec z k).adjugate = k := by
  rw [row_adj_rank, adjugate_one, vecMul_one]

lemma row_ladj (M : Mat3 R) (k z : Vec R) :
    k ᵥ* ladj M (vecMulVec z k) = 0 := by
  have h : k ᵥ* (vecMulVec z k).adjugate = 0 := by simpa using row_adj_rank 0 k z
  rw [ladj, vecMul_sub, vecMul_sub, row_adj_rank, sub_self, h, sub_zero]

lemma trace_vec (M : Mat3 R) (k z : Vec R) :
    trace (M * vecMulVec z k) = (k ᵥ* M) ⬝ᵥ z := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

/-- Skew matrix of a wedge. -/
def wedge (z k : Vec R) : Mat3 R := vecMulVec z k - vecMulVec k z

private theorem wedge_test {u v k : Vec R}
    (h : ∀ w, k ⬝ᵥ w = 0 → w ⬝ᵥ u = w ⬝ᵥ v) :
    wedge u k = wedge v k := by
  ext i j
  have hz := h (k j • Pi.single i 1 - k i • Pi.single j 1) (by
    simp [dotProduct_sub, dotProduct_smul, mul_comm])
  simpa [sub_dotProduct, smul_dotProduct, wedge, vecMulVec, mul_comm] using hz

lemma wedge_parallel (k : Vec R) (a : R) : wedge (a • k) k = 0 := by
  rw [wedge, smul_vecMulVec, vecMulVec_smul, sub_self]

lemma wedge_add (z z' k : Vec R) : wedge (z + z') k = wedge z k + wedge z' k := by
  rw [wedge, add_vecMulVec, vecMulVec_add, add_sub_add_comm]
  rfl

private def extend (F : Defo R) (k a b : Vec R) : Defo R :=
  (F.1 + vecMulVec a k, F.2 + vecMulVec b k)

private lemma beta_extend (F : Defo R) (k a b : Vec R) :
    beta (extend F k a b) = beta F + wedge (F.1ᵀ *ᵥ b - F.2ᵀ *ᵥ a) k := by
  simp only [beta, extend, wedge, transpose_add, transpose_vecMulVec, add_mul, mul_add]
  simp only [mul_vecMulVec, GramTriple.outer_mulVec, vecMulVec_mul, dotProduct_comm b a,
    sub_vecMulVec, vecMulVec_sub, mulVec_transpose]
  abel

private lemma linBeta_extend (F dF : Defo R) (k a b da db : Vec R) :
    Cell.linBeta (extend F k a b) (extend dF k da db) =
      Cell.linBeta F dF +
        wedge ((F.1ᵀ *ᵥ db - F.2ᵀ *ᵥ da) + (dF.1ᵀ *ᵥ b - dF.2ᵀ *ᵥ a)) k := by
  have : extend F k a b + extend dF k da db = extend (F + dF) k (a + da) (b + db) := by
    simp only [extend, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_vecMulVec]
    exact Prod.ext (add_add_add_comm ..) (add_add_add_comm ..)
  have w : (F + dF).1ᵀ *ᵥ (b + db) - (F + dF).2ᵀ *ᵥ (a + da) =
        F.1ᵀ *ᵥ b - F.2ᵀ *ᵥ a + (dF.1ᵀ *ᵥ db - dF.2ᵀ *ᵥ da) +
        ((F.1ᵀ *ᵥ db - F.2ᵀ *ᵥ da) + (dF.1ᵀ *ᵥ b - dF.2ᵀ *ᵥ a)) := by
    simp only [Prod.fst_add, Prod.snd_add, transpose_add, mulVec_add, add_mulVec]
    abel
  unfold Cell.linBeta
  rw [this, beta_extend, beta_extend, beta_extend, w, wedge_add, wedge_add]
  abel

/-- The rank-one shear `I+l⊗k`. -/
def shear (l k : Vec R) : Mat3 R := 1 + vecMulVec l k

/-- Updated parent and rate; `l` is the phase derivative of displacement,
`n` that of the rate. -/
def child (F : Defo R) (k l n : Vec R) : Defo R :=
  (F.1 * shear l k,
   F.2 * shear l k + F.1 * vecMulVec n k)

def tangent (F dF : Defo R) (k l n dl dn : Vec R) : Defo R :=
  child dF k l n + (F.1 * vecMulVec dl k, F.2 * vecMulVec dl k + F.1 * vecMulVec dn k)

section
variable (F dF : Defo R) (k l n dl dn : Vec R)

private lemma child_extend :
    child F k l n = extend F k (F.1 *ᵥ l) (F.2 *ᵥ l + F.1 *ᵥ n) := by
  simp only [child, shear, mul_add, mul_one, mul_vecMulVec, extend, add_vecMulVec, add_assoc]

lemma beta_child :
    beta (child F k l n) = beta F + wedge (gram F *ᵥ n + beta F *ᵥ l) k := by
  rw [child_extend, beta_extend]
  congr 2
  rw [gram, beta, sub_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  abel

lemma linBeta_tangent :
    Cell.linBeta (child F k l n) (tangent F dF k l n dl dn) =
      Cell.linBeta F dF + wedge (gram F *ᵥ dn + beta F *ᵥ dl +
        (Cell.linGram F dF *ᵥ n + Cell.linBeta F dF *ᵥ l)) k := by
  have t : tangent F dF k l n dl dn =
      extend dF k (dF.1 *ᵥ l + F.1 *ᵥ dl)
        (dF.2 *ᵥ l + dF.1 *ᵥ n + (F.2 *ᵥ dl + F.1 *ᵥ dn)) := by
    simp only [tangent, child_extend, mul_vecMulVec, extend, Prod.mk_add_mk, add_vecMulVec, add_assoc]
  rw [t, child_extend, linBeta_extend]
  congr 2
  simp only [gram, Cell.linBeta, Cell.linGram, beta, Prod.fst_add, Prod.snd_add,
    transpose_add, add_mul, mul_add, add_mulVec, sub_mulVec, mulVec_add, mulVec_mulVec]
  abel

lemma beta_dot (u w : Vec R) : u ⬝ᵥ (beta F *ᵥ w) =
    (F.1 *ᵥ u) ⬝ᵥ (F.2 *ᵥ w) - (F.2 *ᵥ u) ⬝ᵥ (F.1 *ᵥ w) := by
  rw [beta, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_sub,
    dotProduct_mulVec, dotProduct_mulVec u, vecMul_transpose, vecMul_transpose]

lemma beta_skew (u w : Vec R) : u ⬝ᵥ (beta F *ᵥ w) = -(w ⬝ᵥ (beta F *ᵥ u)) := by
  rw [beta_dot, beta_dot, neg_sub, dotProduct_comm, dotProduct_comm (F.2 *ᵥ u)]

end

end PressureFeedback.DB

/-! ## Inverse metric on the tangent plane; instantaneous strokes -/

namespace PressureFeedback

open AsymptoticField PlaneKinematics Matrix
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

variable [Scale]

namespace Stroke
open Set
variable {D : Set 𝓡} {a b e t : 𝓡}
variable {s : Stroke} {ν M S : 𝓡 → AsymptoticMatrix3}

lemma Good.prim_reg {f : 𝓡 → AsymptoticVector3}
    (h : s.Good D) (ha : a ∈ D) (hf : RegularOn f D) :
    RegularOn (fun t => intervalIntegral a t f) D :=
  RegularOn.ci (hf.comp RegularOn.id.snd fun _ z => h.ord.uIcc_subset ha z.1 z.2)
    (.const _) .id (.of_convex h.ord.convex) h.unique

lemma dot_intervalIntegral (v : AsymptoticVector3)
    {f : 𝓡 → AsymptoticVector3} (hf : NearlyInternalOn f (uIcc a b)) :
    v ⬝ᵥ intervalIntegral a b f = intervalIntegral a b fun t => v ⬝ᵥ f t :=
  (intervalIntegral_clm hf (dotBiLinear v)).symm

lemma dot_intervalIntegral_zero {k : AsymptoticVector3}
    {v : 𝓡 → AsymptoticVector3} (ord : D.OrdConnected)
    (ha : a ∈ D) (hb : b ∈ D) (hv : NearlyInternalOn v D) (ht : ∀ t ∈ D, k ⬝ᵥ v t = 0) :
    k ⬝ᵥ intervalIntegral a b v = 0 := by
  have hs := ord.uIcc_subset ha hb
  rw [dot_intervalIntegral k (hv.mono hs)]
  exact intervalIntegral_eq_zero_of_uIcc fun x hx => ht x (hs hx)

lemma dot_ext {u v : AsymptoticVector3} (h : ∀ w : AsymptoticVector3, w ⬝ᵥ u = w ⬝ᵥ v) : u = v :=
  dotProduct_eq u v fun w => by rw [dotProduct_comm u, h, dotProduct_comm w]

lemma projector_tan (v w : AsymptoticVector3) : v ⬝ᵥ (projector v *ᵥ w) = 0 := by
  by_cases z : v = 0
  · rw [z, zero_dotProduct]
  rw [projector, sub_mulVec, one_mulVec, smul_mulVec, GramTriple.outer_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination -(v ⬝ᵥ w) * inv_mul_cancel₀ (asymptoticVector_dot_self_pos z).ne'

lemma projector_fix {v w : AsymptoticVector3} (h : v ⬝ᵥ w = 0) : projector v *ᵥ w = w := by
  rw [projector, sub_mulVec, one_mulVec, smul_mulVec, GramTriple.outer_mulVec,
    h, zero_smul, smul_zero, sub_zero]

theorem L_symm (s : Stroke) (t : 𝓡) : (s.L t)ᵀ = s.L t := by
  simp [L, projector, Matrix.mul_assoc]

theorem G_symm (s : Stroke) (t : 𝓡) : (s.G t)ᵀ = s.G t := by simp [G]

theorem L_pair (s : Stroke) (t : 𝓡) (v w : AsymptoticVector3) :
    v ⬝ᵥ (s.L t *ᵥ w) = (s.L t *ᵥ v) ⬝ᵥ w := by
  conv_rhs => rw [← L_symm, dotProduct_comm, dotProduct_transpose_mulVec]

theorem L_tan (s : Stroke) (t : 𝓡) (v : AsymptoticVector3) : s.k ⬝ᵥ (s.L t *ᵥ v) = 0 := by
  rw [L, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [← dotProduct_transpose_mulVec, dotProduct_comm]
  exact projector_tan ..

section
variable (h : (s.F t).det = 1)
include h

theorem K_dot (v : AsymptoticVector3) : s.K t ⬝ᵥ (s.F t *ᵥ v) = s.k ⬝ᵥ v :=
  GramTriple.duality h s.k v

theorem trans_K : (s.F t)ᵀ *ᵥ s.K t = s.k :=
  mulVec_invT _ (by simp [h]) _

theorem L_G {v : AsymptoticVector3} (hv : s.k ⬝ᵥ v = 0) : s.L t *ᵥ (s.G t *ᵥ v) = v := by
  have hd : IsUnit (s.F t).det := by simp [h]
  rw [L, G, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec v,
    invT_mulVec _ hd, projector_fix ((K_dot h v).trans hv), AsymptoticField.inv_mulVec _ hd]

theorem test_L {u : AsymptoticVector3} (hu : s.k ⬝ᵥ u = 0) (v : AsymptoticVector3) :
    u ⬝ᵥ (s.G t *ᵥ (s.L t *ᵥ v)) = u ⬝ᵥ v := by
  rw [← G_symm, dotProduct_transpose_mulVec, ← L_pair, L_G h hu, dotProduct_comm]

/-- General tangential right inverse. -/
theorem eq_L {v r : AsymptoticVector3} (hv : s.k ⬝ᵥ v = 0)
    (hr : ∀ u : AsymptoticVector3, s.k ⬝ᵥ u = 0 → u ⬝ᵥ (s.G t *ᵥ v) = u ⬝ᵥ r) :
    v = s.L t *ᵥ r := dot_ext fun w => by
  rw [L_pair, ← hr _ (L_tan ..), ← L_pair, L_G h hv]

end

namespace Good

variable (h : s.Good D)
include h

theorem inv_reg : RegularOn (fun t => (s.F t)⁻¹) D :=
  h.reg.matInv (fun _ ht => by simp [h.det _ ht])

theorem K_reg : RegularOn s.K D := h.inv_reg.transpose.mulVec (.const _)

theorem N_reg : RegularOn s.N D := h.reg.mulVec h.nreg

theorem l_reg (ha : a ∈ D) : RegularOn (s.l a) D := h.prim_reg ha h.nreg

theorem L_reg : RegularOn s.L D := by
  refine (h.inv_reg.matMul ?_).matMul h.inv_reg.transpose
  by_cases z : s.k = 0
  · simp only [K, z, mulVec_zero]
    exact .const _
  · refine (.sub (.const _) (.smul ((h.K_reg.dot h.K_reg).inv ?_)
      (h.K_reg.vecMulVec h.K_reg)))
    intro t ht
    apply ne_of_gt
    apply asymptoticVector_dot_self_pos
    intro hz
    exact z (by rw [← trans_K (h.det t ht), hz, mulVec_zero])

theorem KN (ht : t ∈ D) : s.K t ⬝ᵥ s.N t = 0 :=
  (K_dot (h.det _ ht) _).trans (h.tan _ ht)

lemma intervalIntegral_tan {v : 𝓡 → AsymptoticVector3} (ha : a ∈ D) (hb : b ∈ D)
    (hv : NearlyInternalOn v D) (ht : ∀ t ∈ D, s.k ⬝ᵥ v t = 0) :
    s.k ⬝ᵥ intervalIntegral a b v = 0 :=
  dot_intervalIntegral_zero h.ord ha hb hv ht

lemma l_tan (ha : a ∈ D) (ht : t ∈ D) : s.k ⬝ᵥ s.l a t = 0 :=
  h.intervalIntegral_tan ha ht h.nreg.ni h.tan

end Good

theorem good_flash (hu : UniqueDiffOn 𝓡 D) (ho : D.OrdConnected)
    {F : 𝓡 → AsymptoticMatrix3} (hf : RegularOn F D) (hd : ∀ t ∈ D, (F t).det = 1)
    (k g : AsymptoticVector3) : (flash F k g).Good D := by
  have dummy : Good ⟨F, k, 0⟩ D := ⟨hu, ho, hf, hd, .const _, fun _ _ => dotProduct_zero _⟩
  exact ⟨hu, ho, hf, hd, dummy.L_reg.mulVec (.const _),
    fun t _ => L_tan ⟨F, k, 0⟩ t _⟩

theorem flash_flash (D) (F k g) : (flash F k g).Flash D g := fun _ _ => rfl

section
variable {r v : 𝓡 → AsymptoticVector3}

section
variable {small : 𝓡 → AsymptoticMatrix3}
variable (ord : D.OrdConnected) (ha : a ∈ D) (det : ∀ t ∈ D, (s.F t).det = 1)
variable (hv : RegularOn v D)
include ord ha det hv

/-- Convert testing to Picard form with tangential agreement.
Also covers the static curl version of the test. -/
theorem test_iff {spin : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (agree : ∀ t ∈ D, ∀ x y, s.k ⬝ᵥ x = 0 → s.k ⬝ᵥ y = 0 →
      x ⬝ᵥ (small t *ᵥ y) = x ⬝ᵥ spin t y) :
    ((∀ t ∈ D, s.k ⬝ᵥ v t = 0) ∧
      ∀ t ∈ D, ∀ u, s.k ⬝ᵥ u = 0 →
        u ⬝ᵥ (s.G t *ᵥ v t + spin t (intervalIntegral a t v)) = u ⬝ᵥ r t) ↔
    ∀ t ∈ D, v t = s.L t *ᵥ (r t - small t *ᵥ intervalIntegral a t v) := by
  have e t (ht : t ∈ D) u (hu : s.k ⬝ᵥ u = 0) tan :=
    agree t ht u _ hu (dot_intervalIntegral_zero ord ha ht hv.ni tan)
  constructor
  · rintro ⟨tan, test⟩ t ht
    refine eq_L (det _ ht) (tan _ ht) fun u hu => ?_
    rw [dotProduct_sub, e t ht u hu tan, ← test _ ht u hu, dotProduct_add, add_sub_cancel_right]
  · intro p
    have tan t (ht : t ∈ D) : s.k ⬝ᵥ v t = 0 := by rw [p _ ht, L_tan]
    refine ⟨tan, fun t ht u hu => ?_⟩
    rw [dotProduct_add, p _ ht, test_L (det _ ht) hu, dotProduct_sub, e t ht u hu tan,
      sub_add_cancel]

theorem tangent_iff
    (agree : ∀ t ∈ D, ∀ x y, s.k ⬝ᵥ x = 0 → s.k ⬝ᵥ y = 0 →
      x ⬝ᵥ (small t *ᵥ y) = x ⬝ᵥ (s.B ν t *ᵥ y)) :
    s.Tangent D a ν r v ↔ ∀ t ∈ D, v t = s.L t *ᵥ (r t - small t *ᵥ intervalIntegral a t v) := by
  rw [← test_iff ord ha det hv agree]
  exact ⟨fun h => ⟨h.tan, h.test⟩, fun h => ⟨hv, h.1, h.2⟩⟩
end

namespace Flat

variable (z : s.Flat D ν) (h : s.Good D) (ha : a ∈ D)
include z h ha

theorem instant_iff (hv : RegularOn v D) :
    s.Tangent D a ν r v ↔ ∀ t ∈ D, v t = s.L t *ᵥ r t := by
  rw [tangent_iff (small := fun _ => 0) h.ord ha h.det hv (by
    intro t ht x y hx hy
    rw [z _ ht x y hx hy, zero_mulVec, dotProduct_zero])]
  simp only [zero_mulVec, sub_zero]

theorem instant_eq (hv : s.Tangent D a ν r v) : EqOn v (s.instant r) D :=
  fun _ => (z.instant_iff h ha hv.reg).mp hv _

theorem solver : s.Solver D a ν s.instant :=
  ⟨fun hr => (z.instant_iff h ha (h.L_reg.mulVec hr)).mpr (fun _ _ => rfl),
    fun hv hw => (z.instant_eq h ha hv).trans (z.instant_eq h ha hw).symm⟩

theorem tangent_n_iff (g : AsymptoticVector3) :
    s.Tangent D a ν (fun _ => g) s.n ↔ s.Flash D g :=
  z.instant_iff h ha h.nreg

end Flat
end

/-!
## Carrying tests through a stroke

The instantaneous pointwise pass and its endpoint adjoint (RD6).
Pairing identity needs neither symmetry nor trace hypotheses.
-/

namespace Good

variable (h : s.Good D)
include h

theorem column_ni (hS : NearlyInternalOn S D) : NearlyInternalOn (s.column S) D :=
  h.reg.ni.transpose.mulVec (hS.mulVec h.K_reg.ni)

theorem feed_ni (he : e ∈ D) (hS : NearlyInternalOn S D) : NearlyInternalOn (s.feed e S) D :=
  (h.column_ni hS).intervalIntegral_right h.ord he

theorem pass_ni (he : e ∈ D) (hS : NearlyInternalOn S D) : NearlyInternalOn (s.pass e S) D :=
  let hf := h.reg.ni.mulVec (h.L_reg.ni.mulVec (h.feed_ni he hS))
  hS.add ((h.N_reg.ni.vecMulVec hf).add (hf.vecMulVec h.N_reg.ni))

theorem dn_ni (hM : NearlyInternalOn M D) : NearlyInternalOn (s.dn M) D :=
  (h.L_reg.ni.mulVec (h.reg.ni.transpose.mulVec ((hM.add hM.transpose).mulVec h.N_reg.ni))).neg

theorem dl_ni (he : e ∈ D) (hM : NearlyInternalOn M D) : NearlyInternalOn (s.dl e M) D :=
  (h.dn_ni hM).intervalIntegral_right h.ord he

theorem carry_ni (he : e ∈ D) (hM : NearlyInternalOn M D) : NearlyInternalOn (s.carry e M) D :=
  hM.add ((h.reg.ni.mulVec (h.dl_ni he hM)).vecMulVec h.K_reg.ni)

omit h in
theorem dn_tan (s : Stroke) (M t) : s.k ⬝ᵥ s.dn M t = 0 := by
  rw [dn, dotProduct_neg, L_tan, neg_zero]

theorem dl_tan (he : e ∈ D) (hM : NearlyInternalOn M D) (ht : t ∈ D) :
    s.k ⬝ᵥ s.dl e M t = 0 :=
  h.intervalIntegral_tan he ht (h.dn_ni hM) (fun t _ => dn_tan s M t)

theorem trace_carry (he : e ∈ D) (hM : NearlyInternalOn M D) (ht : t ∈ D) :
    (s.carry e M t).trace = (M t).trace := by
  rw [carry, trace_add, trace_vecMulVec, dotProduct_comm,
      K_dot (h.det _ ht), h.dl_tan he hM ht, add_zero]

end Good

theorem trace_pair_outer (A : AsymptoticMatrix3) (u v : AsymptoticVector3) :
    (Aᵀ * vecMulVec u v).trace = u ⬝ᵥ (A *ᵥ v) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_transpose_mulVec]

theorem trace_outer_pair (u v : AsymptoticVector3) (A : AsymptoticMatrix3) :
    ((vecMulVec u v)ᵀ * A).trace = u ⬝ᵥ (A *ᵥ v) := by
  rw [transpose_vecMulVec, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem trace_pair_odot (A : AsymptoticMatrix3) (u v : AsymptoticVector3) :
    (Aᵀ * DifferentialLayer.odot u v).trace = v ⬝ᵥ ((A + Aᵀ) *ᵥ u) := by
  rw [DifferentialLayer.odot, Matrix.mul_add, trace_add, trace_pair_outer, trace_pair_outer,
    add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, add_comm]

private theorem trace_pass (s : Stroke) (M S a t) :
    ((M t)ᵀ * s.pass a S t).trace =
      ((M t)ᵀ * S t).trace - s.dn M t ⬝ᵥ s.feed a S t := by
  rw [pass, via, instant, Matrix.mul_add, trace_add, trace_pair_odot,
    dn, neg_dotProduct, sub_neg_eq_add, ← L_pair, dotProduct_comm _ (s.L t *ᵥ _),
    dotProduct_transpose_mulVec, dotProduct_comm]

private theorem trace_carry_pair (s : Stroke) (M S b t) :
    ((s.carry b M t)ᵀ * S t).trace =
      ((M t)ᵀ * S t).trace + s.dl b M t ⬝ᵥ s.column S t := by
  rw [carry, transpose_add, Matrix.add_mul, trace_add, trace_outer_pair, column,
    dotProduct_transpose_mulVec, dotProduct_comm]

namespace Good

variable (h : s.Good D) (ha : a ∈ D) (hb : b ∈ D)
include h ha

lemma dirDerivWithin_prim {f : 𝓡 → AsymptoticVector3} (hf : RegularOn f D) (ht : t ∈ D) :
    dirDerivWithin D 1 (fun t => intervalIntegral a t f) t = f t :=
  (hasDerivWithinAt_intervalIntegral h.ord hf.ni ha ht).derivWithin (h.unique _ ht)

include hb
variable (hM : NearlyInternalOn M D) (hS : NearlyInternalOn S D)
include hM hS

/-- Adjoint rule (RD6), instantaneous tangential solve. -/
theorem pair_pass :
    pair a b M (s.pass a S) = pair a b (s.carry b M) S := by
  have sub := h.ord.uIcc_subset ha hb
  have hf := h.feed_ni ha hS
  have hl := h.dl_ni hb hM
  have hd := hl.dot hf
  symm
  rw [← sub_eq_zero, pair, pair, ← intervalIntegral_sub,
    intervalIntegral_eq_sub_of_derivWithin h.ord hd _ ha hb]
  · simp [feed, dl]
  · intro t ht
    rw [trace_pass, trace_carry_pair]
    have dl : HasDerivWithinAt (s.dl b M) (s.dn M t) D t :=
      hasDerivWithinAt_intervalIntegral h.ord (h.dn_ni hM) hb ht
    have df : HasDerivWithinAt (s.feed a S) (s.column S t) D t :=
      hasDerivWithinAt_intervalIntegral h.ord (h.column_ni hS) ha ht
    rw [show ∀ x y z : 𝓡, x + y - (x - z) = y + z by intros; abel]
    exact dotBiLinear.hasDerivWithinAt_of_bilinear dl df
  · exact ((h.carry_ni hb hM).transpose.matMul hS).trace.mono sub
  · exact (hM.transpose.matMul (h.pass_ni ha hS)).trace.mono sub

theorem pair_pass' :
    pair a b M (s.pass b S) = pair a b (s.carry a M) S := by
  have k {f g : 𝓡 → AsymptoticMatrix3} (hf : NearlyInternalOn f D) (hg : NearlyInternalOn g D) :
      pair a b f g = -pair b a f g :=
    intervalIntegral_symm ((hf.transpose.matMul hg).trace.mono (h.ord.uIcc_subset hb ha))
  rw [k hM (h.pass_ni hb hS), k (h.carry_ni ha hM) hS, h.pair_pass hb ha hM hS]

end Good

/-! ## Curl and gradient updates -/

theorem wedge_mulVec (u k v : AsymptoticVector3) :
    DB.wedge u k *ᵥ v = (k ⨯₃ u) ⨯₃ v := by
  rw [DB.wedge, sub_mulVec, GramTriple.outer_mulVec, GramTriple.outer_mulVec,
    cross_cross_eq_smul_sub_smul]

theorem Tangent.beta_child {g : 𝓡 → AsymptoticVector3}
    (h : s.Tangent D a ν g s.n) (ht : t ∈ D) :
    DifferentialLayer.beta (s.child a t, s.rate a ν t) = s.B ν t + DB.wedge (g t) s.k := by
  have hp : (s.child a t, s.rate a ν t) =
      DB.child (s.F t, ν t) s.k (s.l a t) (s.n t) := by
    rw [DB.child, mul_vecMulVec]; rfl
  rw [hp, DB.beta_child]
  exact congrArg _ (DB.wedge_test (h.test _ ht))

theorem G_dot (s : Stroke) (t) (u v : AsymptoticVector3) :
    u ⬝ᵥ (s.G t *ᵥ v) = (s.F t *ᵥ u) ⬝ᵥ (s.F t *ᵥ v) := by
  rw [G, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

theorem child_vec (s : Stroke) (a t) (u : AsymptoticVector3) :
    s.child a t *ᵥ u = s.F t *ᵥ u + (s.k ⬝ᵥ u) • (s.F t *ᵥ s.l a t) := by
  rw [child, H, Matrix.mul_add, mul_one, mul_vecMulVec, add_mulVec, GramTriple.outer_mulVec]

theorem child_tangent (s : Stroke) (a t) {u : AsymptoticVector3} (hu : s.k ⬝ᵥ u = 0) :
    s.child a t *ᵥ u = s.F t *ᵥ u := by rw [child_vec, hu, zero_smul, add_zero]

@[simp] theorem child_start (s : Stroke) (a) : s.child a a = s.F a := by
  simp [child, H, l]

namespace Good

variable (h : s.Good D) (ha : a ∈ D)
include h ha

theorem H_reg : RegularOn (s.H a) D :=
  .add (.const _) ((h.l_reg ha).vecMulVec (.const _))

theorem child_reg : RegularOn (s.child a) D := h.reg.matMul (h.H_reg ha)

theorem rate_reg (hν : RegularOn ν D) : RegularOn (s.rate a ν) D :=
  (hν.matMul (h.H_reg ha)).add (h.N_reg.vecMulVec (.const _))

variable (ht : t ∈ D)
include ht

theorem dirDerivWithin_l : dirDerivWithin D 1 (s.l a) t = s.n t := h.dirDerivWithin_prim ha h.nreg ht

theorem dirDerivWithin_H : dirDerivWithin D 1 (s.H a) t = vecMulVec (s.n t) s.k := by
  have cl := (h.l_reg ha).cdr h.unique ht
  have ck := (RegularOn.const s.k).cdr h.unique ht
  have c1 := (RegularOn.const (1 : AsymptoticMatrix3)).cdr h.unique ht
  unfold H
  rw [c1.dirDerivWithin_add (cl.vecMulVec ck),
    cl.dirDerivWithin_vecMulVec ck, h.dirDerivWithin_l ha ht]
  simp [dirDerivWithin_const]

theorem dirDerivWithin_child : dirDerivWithin D 1
    (s.child a) t = s.rate a (dirDerivWithin D 1 s.F) t := by
  unfold child
  rw [(h.reg.cdr h.unique ht).dirDerivWithin_matMul ((h.H_reg ha).cdr h.unique ht),
    h.dirDerivWithin_H ha ht, mul_vecMulVec]
  rfl

theorem H_det : (s.H a t).det = 1 := by
  rw [H, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    h.l_tan ha ht, add_zero]

theorem child_det : (s.child a t).det = 1 := by
  rw [child, det_mul, h.det _ ht, h.H_det ha ht, mul_one]

theorem child_K_dot (v : AsymptoticVector3) :
    s.K t ⬝ᵥ (s.child a t *ᵥ v) = s.k ⬝ᵥ v := by
  rw [child_vec, dotProduct_add, dotProduct_smul, K_dot (h.det _ ht),
    K_dot (h.det _ ht), h.l_tan ha ht, smul_zero, add_zero]

theorem child_trans_K : (s.child a t)ᵀ *ᵥ s.K t = s.k :=
  dot_ext fun v => by rw [dotProduct_transpose_mulVec, h.child_K_dot ha ht, dotProduct_comm]

theorem child_K : (s.child a t)⁻¹ᵀ *ᵥ s.k = s.K t := by
  conv_lhs => rw [← h.child_trans_K ha ht]
  exact invT_mulVec _ (by simp [h.child_det ha ht]) _

theorem gradient (ν : 𝓡 → AsymptoticMatrix3) :
    s.rate a ν t * (s.child a t)⁻¹ =
      ν t * (s.F t)⁻¹ + vecMulVec (s.N t) (s.K t) := by
  rw [rate, Matrix.add_mul, vecMulVec_mul, ← mulVec_transpose, h.child_K ha ht,
    child, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (s.H a t),
    mul_inv_of_det_one (h.H_det ha ht), one_mul]

/-- Relative variation action after stroke times new deformation. -/
theorem carry_mul_child (e M) :
    s.carry e M t * s.child a t =
      M t * s.F t * s.H a t + s.F t * vecMulVec (s.dl e M t) s.k := by
  rw [carry, Matrix.add_mul, vecMulVec_mul, ← mulVec_transpose, h.child_trans_K ha ht,
    child, mul_vecMulVec, Matrix.mul_assoc]

end Good
end Stroke
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
