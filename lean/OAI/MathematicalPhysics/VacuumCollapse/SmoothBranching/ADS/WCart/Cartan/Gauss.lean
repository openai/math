module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Cartan.Projection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Frame.Chiral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# The Cartan Gauss formula

Hyperboloid coupled to an ambient metric-compatible connection; compute
the curvature defect of the induced 4-metric in terms of the curvature
of the connection.

This is over a ring with commuting derivations so also furnishes the
linearized calculation (dual numbers). This gives the identity for a
seed of a metric perturbation from any 1-form primitive of horizontal
curvature, and conversely for the canonical primitive computed from
a metric perturbation.

We conclude with the calculation of Weyl at the corner in terms of
the FG cubic coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Cartan

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped TensorRing.Gen

section
namespace Gauss

open Matrix Ext Ext.EE
open Collar (M4 V4)
open Hyp (M5 V5)

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable (D : CoordD (Fin 4) R) (m : M5 R) (a : Fin 4 → M5 R)

omit [Algebra ℚ R] in
def bracket (u v : V5 R) := u ⬝ᵥ (m *ᵥ v)

/-- Coupled derivative on ambient vectors; ambient metric matrix `m` is
its own inverse, connection coefficient `a` has both indices lowered. -/
def P (i : Fin 4) (v : V5 R) : V5 R :=
  (D i ∘ v) + m *ᵥ (a i *ᵥ v)

def exterior (i j : Fin 4) : M5 R :=
  (a j).map (D i) - (a i).map (D j)

def curv (i j : Fin 4) : M5 R :=
  exterior D a i j + a i * m * a j - a j * m * a i

structure Model (x : V5 R) (e : Fin 4 → V5 R) (g : M4 R) : Prop where
  sym : m.IsSymm
  invol : m * m = 1
  const (i b c) : D i (m b c) = 0
  skew (i) : (a i)ᵀ = -a i
  norm : bracket m x x = -1
  deriv (i) : P D m a i x = e i
  gram (i j) : bracket m (e i) (e j) = g i j
  metric : IsMetric g
  horizontal (i j) : curv D m a i j *ᵥ x = 0

theorem curv_zero (i j) : curv D m 0 i j = 0 := by
  ext; simp [curv, exterior]

/-! ## Nonlinear calculation -/

theorem P_comm (hc : ∀ i b c, D i (m b c) = 0)
    (i j : Fin 4) (v : V5 R) :
    P D m a i (P D m a j v) - P D m a j (P D m a i v) =
      m *ᵥ (curv D m a i j *ᵥ v) := by
  ext b
  simp only [P, curv, exterior]
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, mulVec, dotProduct,
    Matrix.sub_apply, Matrix.add_apply, mul_apply, map_apply, map_add, map_sum,
    Derivation.leibniz, hc]
  rw [D.commute]
  tensor_ring over ℚ

namespace Model
variable {D m a} {x : V5 R} {e : Fin 4 → V5 R} {g : M4 R} (h : Model D m a x e g)
include h

lemma br_sym (u v) : bracket m u v = bracket m v u := by
  unfold bracket
  cartan_slots
  tensor_ring over ℚ [h.sym.apply]

lemma inv (b c) : ∑ r, m b r * m r c = if b = c then 1 else 0 := by
  simpa only [mul_apply, one_apply] using congrArg (fun M => M b c) h.invol

lemma deriv_br (i u v) : D i (bracket m u v) =
    bracket m (P D m a i u) v + bracket m u (P D m a i v) := by
  have s (b c) : a i c b = -a i b c := congrArg (fun A => A b c) (h.skew i)
  simp only [bracket, P, mulVec, dotProduct, Pi.add_apply, Function.comp_apply, map_sum,
    Derivation.leibniz, h.const]
  tensor_ring over ℚ [s, h.sym.apply, h.inv]

lemma orth (i) : bracket m (e i) x = 0 := by
  apply (isUnit_two (R := R)).mul_right_inj.mp
  rw [two_mul]
  nth_rw 2 [h.br_sym (e i)]
  rw [← h.deriv, ← h.deriv_br, h.norm]
  simp

lemma normal (i j) : bracket m x (P D m a i (e j)) = -g i j := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h.gram, ← h.deriv i, ← h.deriv_br,
    h.br_sym, h.orth, map_zero]

lemma torsion (i j) : P D m a i (e j) = P D m a j (e i) := by
  rw [← h.deriv, ← h.deriv, ← sub_eq_zero, P_comm D m a h.const, h.horizontal, mulVec_zero]

lemma koszul (i j k) : D.christ g k i j =
    ∑ r, g⁻¹ k r * bracket m (e r) (P D m a i (e j)) := by
  have d (b c r) : D.dm g b c r =
      bracket m (e r) (P D m a b (e c)) + bracket m (e c) (P D m a b (e r)) := by
    rw [D.dm_apply, ← h.gram, h.deriv_br, h.br_sym]
  have t (b c r) : bracket m (e r) (P D m a b (e c)) =
      bracket m (e r) (P D m a c (e b)) := by rw [h.torsion]
  simp only [CoordD.christ, EE.christ, half, d]
  tensor_ring! over ℚ [t]

/-- The columns consisting of x and its derivatives are a basis.
We can use the Gram formula for the expansion on it. -/
lemma expand (v : V5 R) :
    v = -bracket m x v • x + ∑ i, (∑ j, g⁻¹ i j * bracket m (e j) v) • e i := by
  let f : Fin 5 → V5 R := Fin.cases x e
  let A := (of f)ᵀ
  let B : M5 R := of (Fin.cases (-(x ᵥ* m)) fun i c => ∑ j, g⁻¹ i j * (e j ᵥ* m) c)
  have bz (v) : (B *ᵥ v) 0 = -bracket m x v := by
    change (-(x ᵥ* m)) ⬝ᵥ v = _
    rw [neg_dotProduct, ← dotProduct_mulVec]; rfl
  have bs (v) (i : Fin 4) : (B *ᵥ v) i.succ = ∑ j, g⁻¹ i j * bracket m (e j) v := by
    simp only [B, bracket, mulVec, vecMul, dotProduct, of_apply, Fin.cases_succ]
    tensor_ring over ℚ
  have ab : A * B = 1 := by
    apply mul_eq_one_comm.mp
    ext b c
    rw [one_apply]
    change (B *ᵥ f c) b = _
    cases b using Fin.cases <;> cases c using Fin.cases
      <;> simp [bz, bs, f, h.gram, h.norm, h.orth, h.br_sym x,
        h.metric.inv_mul', Ne.symm (Fin.succ_ne_zero _)]
  calc
    v = A *ᵥ (B *ᵥ v) := by rw [mulVec_mulVec, ab, one_mulVec]
    _ = _ := by
      ext c
      change ∑ b, f b c * (B *ᵥ v) b = _
      rw [Fin.sum_univ_succ]
      simp [bz, bs, f, mul_comm]

theorem gauss (i j) :
    P D m a i (e j) = g i j • x + ∑ k, (D.christ g k i j) • e k := by
  simpa only [h.normal, neg_neg, h.koszul] using h.expand (P D m a i (e j))

end Model

/-- Derivative of a linear combination, paired with a vector. -/
lemma deriv_sum (i : Fin 4) (u x : V5 R) (e : Fin 4 → V5 R)
    (c : R) (b : Fin 4 → R) :
    bracket m u (P D m a i (c • x + ∑ k, b k • e k)) =
      D i c * bracket m u x + c * bracket m u (P D m a i x) +
      ∑ k, (D i (b k) * bracket m u (e k) + b k * bracket m u (P D m a i (e k))) := by
  simp only [bracket, P, mulVec, dotProduct, Pi.add_apply, Function.comp_apply,
    map_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz]
  tensor_ring over ℚ

namespace Model
variable {D m a} {x : V5 R} {e : Fin 4 → V5 R} {g : M4 R} (h : Model D m a x e g)
include h

lemma tang (i j k) :
    bracket m (e k) (P D m a i (e j)) = ∑ b, g k b * D.christ g b i j := by
  simp only [h.koszul]
  tensor_ring! over ℚ [h.metric.mul_inv']

theorem curvature (i j k l) :
    D.riemann g i j k l + (g i k * g j l - g i l * g j k) =
      e i ⬝ᵥ (curv D m a k l *ᵥ e j) := by
  have s (u v w) : bracket m u (v - w) = bracket m u v - bracket m u w := by
    simp [bracket, mulVec_sub]
  have p := congrArg (bracket m (e i)) (P_comm D m a h.const k l (e j))
  rw [s, h.gauss l j, h.gauss k j, deriv_sum, deriv_sum] at p
  simp only [h.deriv, h.tang, h.orth, h.gram, D.deriv_christ h.metric.isUnit_det] at p
  rw [bracket, mulVec_mulVec, h.invol, one_mulVec] at p
  rw [← p]
  simp only [CoordD.riemann, EE.riemann, EE.riemannUp, Pi.add_apply, EE.curl,
    wedge, CoordD.dChrist, CoordD.christ]
  tensor_ring! over ℚ [h.metric.isSymm.apply]

end Model

/-! ## Algebraic Ricci decomposition -/

/-- Riemann block corresponding to the given Einstein tensor. -/
def block (g b : M4 R) : R4 R :=
  kul g ((half : R) • b - (algebraMap ℚ R 6⁻¹ * pair g⁻¹ b) • g)

lemma contract_block {g : M4 R} (hg : IsMetric g) (b : M4 R) (j l) :
    ∑ i, ∑ k, g⁻¹ i k * block g b i j k l = rev g g⁻¹ b j l := by
  rw [block, hg.contract_kul]
  simp only [rev, pair_sub, pair_smul, hg.pair_inv_self, Fintype.card_fin, Nat.cast_ofNat, half]
  cartan_slots
  tensor_ring! over ℚ

lemma decomp {g : M4 R} (hg : IsMetric g) (i j k l) :
    D.weyl g i j k l + block g (D.einstein (-3) g) i j k l =
      D.riemann g i j k l + (g i k * g j l - g i l * g j k) := by
  simp only [CoordD.weyl, EE.weyl, block, CoordD.einstein, EE.einstein, pair_add,
    pair_smul, hg.pair_inv_self, Fintype.card_fin, Nat.cast_ofNat,
    schouten, Pi.sub_apply, EE.scalar, CoordD.riemann, kul, half]
  cartan_slots
  tensor_ring! over ℚ

lemma block_zero (g : M4 R) : block g 0 = 0 := by
  funext i j k l; simp [block, pair, kul]

lemma block_dual {g : M4 R} (hg : IsMetric g) (h b : M4 R) (i j k l) :
    block (duoM g h) (duoM 0 b) i j k l = duo 0 (block g b i j k l) := by
  have f : algebraMap ℚ (DualNumber R) 6⁻¹ = duo (algebraMap ℚ R 6⁻¹) 0 := rfl
  rw [block, inv_duoM hg.isUnit_det, pair_duo, f, duo_mul, half_duo,
    duoM_smul, duoM_smul, duoM_sub, kul_duo]
  simp [kul, pair, block]

lemma trace_weyl {g : M4 R} (hg : IsMetric g) (j l) :
    ∑ i, ∑ k, g⁻¹ i k * D.weyl g i j k l = 0 :=
  hg.weyl_trace (Fintype.card_fin _) _ _ j l

lemma weyl_dual {g : M4 R} (hg : IsMetric g) (h : M4 R) (i j k l) :
    D.dual.weyl (duoM g h) i j k l =
      duo (D.weyl g i j k l) (D.linWeyl g h i j k l) := by
  rw [CoordD.weyl, inv_duoM hg.isUnit_det, D.dm_duoM, D.ddm_duoM, weyl_duo]
  rfl

namespace Model

variable {D m} {x : V5 R} {e : Fin 4 → V5 R} {g : M4 R} (p : Model D m 0 x e g)
include p

lemma flat : D.einstein (-3) g = 0 ∧ D.weyl g = 0 := by
  let b := D.einstein (-3) g
  have q (i j k l) : block g b i j k l = -D.weyl g i j k l := by
    rw [eq_neg_iff_add_eq_zero, add_comm, decomp D p.metric, p.curvature, curv_zero]
    simp
  have v : rev g g⁻¹ b = 0 := by
    ext j l
    simp only [← contract_block p.metric, q, mul_neg, Finset.sum_neg_distrib,
      trace_weyl D p.metric, neg_zero, Matrix.zero_apply]
  have b0 : b = 0 := by rw [← p.metric.rev_rev (Fintype.card_fin _) b, v, rev_zero]
  refine ⟨b0, ?_⟩
  funext i j k l
  rw [← neg_neg (D.weyl g i j k l), ← q, b0, block_zero, Pi.zero_apply]
  simp

lemma trace_linear {h : M4 R} (hh : h.IsSymm) (j l) :
    ∑ i, ∑ k, g⁻¹ i k * D.linWeyl g h i j k l = 0 := by
  have v := trace_weyl D.dual (p.metric.duo hh) j l
  simp only [inv_duoM p.metric.isUnit_det, duoM_apply, weyl_dual D p.metric, p.flat.2,
    Pi.zero_apply, duo_mul, mul_zero, add_zero, sum_duo] at v
  exact congrArg (fun z : DualNumber R => z.snd) v

end Model

/-! ## Dual calculation -/

def pert (i : Fin 4) : M5 (DualNumber R) := duoM 0 (a i)

lemma curv_pert (i j) : curv D.dual (duoM m 0) (pert a) i j =
    duoM 0 (exterior D a i j) := by
  simp [curv, pert, duoM_mul, duoM_zero]
  ext b c : 1
  simp only [exterior, pert, Matrix.sub_apply, map_apply, duoM_apply, Matrix.zero_apply,
    D.dual_duo, map_zero, duo_sub, sub_self]

omit [Algebra ℚ R] in
lemma duo_mulVec (m' : M5 R) (v v' : V5 R) :
    duoM m m' *ᵥ duoV v v' = duoV (m *ᵥ v) (m *ᵥ v' + m' *ᵥ v) := by
  funext b
  simp only [duoV_apply, mulVec, dotProduct, duoM_apply, duo_mul, sum_duo,
    Finset.sum_add_distrib, Pi.add_apply]

omit [Algebra ℚ R] in
lemma duo_dot (u u' v v' : V5 R) :
    duoV u u' ⬝ᵥ duoV v v' = duo (u ⬝ᵥ v) (u ⬝ᵥ v' + u' ⬝ᵥ v) := by
  simp [dotProduct, duo_mul, sum_duo, Finset.sum_add_distrib]

omit [Algebra ℚ R] in
lemma duo_br (u u' v v' : V5 R) :
    bracket (duoM m 0) (duoV u u') (duoV v v') =
      duo (bracket m u v) (bracket m u v' + bracket m u' v) := by
  rw [bracket, duo_mulVec, zero_mulVec, add_zero, duo_dot]
  rfl

lemma P_zero (i v) : P D m 0 i v = D i ∘ v := by simp [P]

namespace Model

variable {D m a} {x : V5 R} {e : Fin 4 → V5 R} {g h : M4 R} (p : Model D m 0 x e g)
  (sk : ∀ i, (a i)ᵀ = -a i) (ho : ∀ i j, exterior D a i j *ᵥ x = 0)
  (hh : ∀ i j, h i j = e j ⬝ᵥ (a i *ᵥ x) + e i ⬝ᵥ (a j *ᵥ x))
include p sk ho hh

theorem dual : Model D.dual (duoM m 0) (pert a) (duoV x 0)
    (fun i => duoV (e i) (m *ᵥ (a i *ᵥ x))) (duoM g h) where
  sym := duoM_isSymm p.sym isSymm_zero
  invol := by simp [duoM_mul, p.invol, duoM_one]
  const i b c := by simp [D.dual_duo, p.const, ← zero_duo]
  skew i := by simp [pert, duoM_transpose, duoM_neg, sk]
  norm := by
    rw [duo_br, p.norm]
    simp [bracket, one_duo, duo_neg]
  deriv i := by
    rw [P, pert, duo_mulVec, duo_mulVec, ← p.deriv, P_zero]
    funext b
    simp [D.dual_duo, duo_add]
  gram i j := by
    rw [duo_br, p.gram, p.br_sym (_ *ᵥ _), duoM_apply, hh, add_comm]
    simp only [bracket]
    rw [mulVec_mulVec, p.invol, one_mulVec, mulVec_mulVec, p.invol, one_mulVec]
  metric := p.metric.duo (by ext; rw [transpose_apply, hh, hh, add_comm])
  horizontal i j := by
    rw [curv_pert, duo_mulVec, zero_mulVec, zero_mulVec, ho, add_zero]
    rfl

theorem linear (i j k l) :
    D.linWeyl g h i j k l + block g (D.linEinstein (-3) g h) i j k l =
      e i ⬝ᵥ (exterior D a k l *ᵥ e j) := by
  have q := p.dual sk ho hh
  have s := q.curvature i j k l
  have three : (-3 : DualNumber R) = duo (-3) 0 := by ext <;> simp <;> rfl
  rw [← decomp _ q.metric, weyl_dual D p.metric, three,
    D.einstein_duo _ p.metric.isUnit_det, p.flat.1, block_dual p.metric,
    duo_add, curv_pert, duo_mulVec, duo_dot, zero_mulVec, zero_mulVec, zero_add,
    dotProduct_zero, add_zero, dotProduct_zero, add_zero] at s
  exact congrArg (fun z : DualNumber R => z.snd) s

end Model

end Gauss
end

section

open Matrix Cal Ext FG WAction Filter
open Collar (V4 M4 z put tail)
open Hyp (V5 M5 eta η4)

open Gauss Ext.EE.Spot Ext.EE.Spot.Fiber
variable {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra ℚ E]

/-! ## At a spacetime point -/

omit [Algebra ℚ E] in
lemma scale_eq (h : Disk F E) : scale (Z E) h = phys z h := by
  funext x
  rw [scale, phys, Z, ← algebraMap_smul E ((z x ^ 2)⁻¹), map_inv₀, map_pow, inv_pow]

omit [Algebra ℚ E] in
lemma G_phys : G (F := F) E = phys z (base E) := by
  funext x
  rw [G_eq, ← scale_eq, scale, inv_pow]

lemma block_base (x : V4 F) (H : M4 E) :
    block (base E x) H = ricBlock x H := by
  rw [block, ric_eq, sch]
  simp [EE.half, div_eq_mul_inv, mul_comm]

omit [Algebra ℚ E] in
lemma eta_sq : (eta (F := E)) * eta = 1 := by
  rw [eta, diagonal_mul_diagonal]
  refine Eq.trans (congrArg diagonal ?_) diagonal_one
  ext i; fin_cases i <;> simp [Hyp.pair, Collar.put] <;> exact one_mul _

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Spots F E] [Laws F E] {x : V4 F}

omit [Laws F F] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
lemma rep_block {g h : Disk F E} {A B : M4 (Fiber x E)} (hg : Frame A g) (hh : RepM B h)
    (i j k l) :
    Rep (block A B i j k l) (fun y => block (g y) (h y) i j k l) := by
  have v := (hh.smul Rep.half).sub
    (hg.rep.smul ((Rep.alg 6⁻¹).mul (hg.inv.pair hh)))
  have e (i j k l) := (hg.rep i k).mul (v j l)
  exact (((e i j k l).sub (e j i k l)).sub (e i j l k)).add (e j i l k)

omit [Laws F F] in
lemma rep_exterior {a : V4 F → Form1 E} {A : Fin 4 → M5 (Fiber x E)}
    (ha : ∀ i, RepM (A i) (fun y => a y i)) (i j) :
    RepM (exterior (coord x) A i j) (fun y => d1 a y i j) :=
  fun b c => ((ha j b c).deriv i).sub ((ha i b c).deriv j)

variable [Collar.Theory] (hz : z x ≠ 0)
include hz

omit [Algebra ℚ E] in
lemma metric_G : IsMetricAt (G E) x := by
  rw [G_phys]; exact metric_phys (Collar.nice_z _) hz metric_base

omit [Algebra ℚ E] in
lemma inv_G : (G E x)⁻¹ = Z E x ^ 2 • (base E x)⁻¹ := by
  apply inv_eq_left_inv
  rw [G_eq, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ (pow_ne_zero _ (Z_ne E hz))]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr metric_base.det_ne)

lemma block_G (B : M4 E) : block (G E x) B = (Z E x ^ 2)⁻¹ • ricBlock x B := by
  let := Algebra.charZero_of_charZero F E
  rw [← block_base, block, inv_G hz, G_eq, EE.pair_comm, EE.pair_smul,
    EE.pair_comm, ← inv_pow]
  funext i j k l
  simp only [block, Pi.smul_apply, EE.kul]
  cartan_slots
  tensor_ring! [mul_inv_cancel₀ (Z_ne E hz)]

variable {h : Disk F E}

lemma weyl_phys [EE.Theory] (hh : SymAt h x) :
    linWeyl (G E) (phys z h) x = (Z E x ^ 2)⁻¹ • curvature h x := by
  rw [G_phys, ← scale_eq, ← scale_eq, ← inv_pow]
  exact linWeyl_scale (nice_map (Collar.nice_z _)) (Z_ne E hz) metric_base
    (Fintype.card_fin 4) ⟨hh.nice, hh.symm⟩

lemma einstein_phys [WAction.Theory] (hh : niceM h x) :
    linEinstein (-3) (G E) (phys z h) x = (Z E x ^ 2)⁻¹ • dB z (base E) h x := by
  have b := Theory.interior (Fintype.card_fin 4) (Collar.nice_z x) (metric_base (E := E)) hz
  rw [G_phys, b.phys_dB hh, ← algebraMap_smul E (z x ^ 2), map_pow]
  exact (inv_smul_smul₀ (pow_ne_zero _ (Z_ne E hz)) _).symm

variable [Cal.Circle F] [CircleLaw F] [Hyp.API]

section
omit [Collar.Theory] [Algebra ℚ E]

lemma nice_X : niceV (X E) x := fun b => nice_map (Hyp.nice_X hz b)

lemma nice_ee : niceM (ee E) x := fun b i => nice_map (Hyp.nice_ee hz b i)

lemma D_X (i b) : D i (fun y => X E y b) x = ee E x b i := by
  exact (D_map (Hyp.nice_X hz b) i).trans (congrArg _ (congrArg (fun M => M b i) (Hyp.jac_X hz)))

end

lemma space :
    Model (coord x) (eta.map (C x)) 0 (germV x (X E))
      (germM x (ee E))ᵀ (germM x (G E)) := by
  have hX := repV (nice_X (E := E) hz)
  have he := repM (nice_ee (E := E) hz)
  have hg := metric_G (E := E) hz
  have hm : RepM (eta.map (C x)) (fun _ => eta (F := E)) :=
    fun b c => rep_C _ _
  have hn := (Collar.nice_z x).eventually_ne hz
  refine ⟨(eta_symm E).map _, ?_, fun i b c => isConst_C x _ i, by simp, ?_, ?_, ?_,
    hg.germMetric, by simp [curv_zero]⟩
  · exact (((hm.mul hm).iff RepM.one).mpr (Eventually.of_forall fun _ => eta_sq))
  · exact ((hX.dot (hm.mulVec hX)).iff Rep.one.neg).mpr (hn.mono fun _ => X_dot E)
  · intro i
    rw [P_zero]
    funext b
    exact (((hX b).deriv i).iff (he b i)).mpr (hn.mono fun _ hv => D_X hv i b)
  · intro i j
    exact (((he.transpose.mul (hm.mul he)) i j).iff (hg.frame.rep i j)).mpr
      (hn.mono fun y hv => congrArg (fun m => m i j)
        ((Matrix.mul_assoc ..).symm.trans (ee_metric E hv)))

lemma D_ee (i j b) :
    D i (fun y => ee E y b j) x =
      G E x i j * X E x b + ∑ k, christ (G E) x k i j * ee E x b k := by
  have h := congrFun ((space (E := E) hz).gauss i j) b
  simp only [P_zero, Function.comp_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at h
  have he := repM (nice_ee (E := E) hz)
  have f := (metric_G (E := E) hz).frame
  exact ((he b j).deriv i).eq (((f.rep i j).mul (repV (nice_X hz) b)).add
    (Rep.sum fun k => (f.christ k i j).mul (he b k))) h

lemma trace_curvature [EE.Theory] (hh : SymAt h x) :
    traceR (base E x)⁻¹ (curvature h x) = 0 := by
  have hp : IsSymmAt (phys z h) x :=
    have s := hh.phys (Collar.nice_z x) hz
    ⟨s.nice, s.symm⟩
  have f := (metric_G (E := E) hz).frame
  ext j l
  have q : (∑ i, ∑ k, (G E x)⁻¹ i k * linWeyl (G E) (phys z h) x i j k l) = 0 :=
    (Rep.sum fun i => Rep.sum fun k => (f.inv i k).mul (f.linWeyl hp.rep i j k l)).eq
      Rep.zero ((space hz).trace_linear hp.germSymm _ _)
  rw [inv_G hz, weyl_phys hz hh] at q
  refine Eq.trans ?_ q
  rw [traceR, of_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm (Z E x ^ 2), mul_inv_cancel₀ (pow_ne_zero _ (Z_ne E hz)), one_mul]

omit [Algebra ℚ E] [Streets F] [Spots F F] [City F] [Laws F F]
  [Spots F E] [Laws F E] [Collar.Theory] [CircleLaw F] [Hyp.API] in
lemma pitch_phys {b : M5 E} (hb : Skew b) :
    (z x ^ 2)⁻¹ • pitch x b = (ee E x)ᵀ *ᵥ (b *ᵥ X E x) := by
  rw [pitch_X hz hb, ← algebraMap_smul E ((z x ^ 2)⁻¹), map_inv₀, map_pow]
  exact inv_smul_smul₀ (pow_ne_zero _ (Z_ne E hz)) _

section
variable {a : V4 F → Form1 E} (hh : SymAt h x) (ha : nice1 a x)
  (sk : ∀ᶠ y in hood x, Skew1 (a y)) (hs : seed a =ᶠ[hood x] h)
  (ho : ∀ᶠ y in hood x, ∀ k l, d1 a y k l *ᵥ X E y = 0)

include hh ha sk hs ho

lemma space_eq_phys (i j k l) :
    linWeyl (G E) (phys z h) x i j k l +
      block (G E x) (linEinstein (-3) (G E) (phys z h) x) i j k l =
    ((ee E x)ᵀ * (d1 a x k l * ee E x)) i j := by
  have hp := repM (hh.phys (Collar.nice_z x) hz).nice
  have he := repM (nice_ee (E := E) hz)
  have hX := repV (nice_X (E := E) hz)
  have f := (metric_G (E := E) hz).frame
  have b := f.linEinstein (-3) hp
  rw [map_neg, map_ofNat] at b
  have A (i) := repM (ha i)
  refine ((f.linWeyl hp i j k l).add (rep_block f b i j k l)).eq
    ((he.transpose.mul ((rep_exterior A k l).mul he)) i j)
    ((space hz).linear ?_ ?_ ?_ i j k l)
  · exact fun r => ((A r).transpose.iff (A r).neg).mpr (sk.mono fun _ h => h r)
  · exact fun r s => (((rep_exterior A r s).mulVec hX).iff RepV.zero).mpr (ho.mono fun _ h => h r s)
  · intro r s
    have p (r s) := (he.transpose.mulVec ((A r).mulVec hX)) s
    apply ((hp r s).iff ((p r s).add (p s r))).mpr
    filter_upwards [sk, hs, (Collar.nice_z x).eventually_ne hz] with y sk' hs' hy
    rw [← pitch_phys hy (sk' r), ← pitch_phys hy (sk' s), phys, ← hs',
      Matrix.smul_apply, seed, seedAt, of_apply, smul_add]
    rfl

lemma space_eq [WAction.Theory] [EE.Theory] (i j k l) :
    curvature h x i j k l +
      ricBlock x ((Z E x ^ 2)⁻¹ • dB z (base E) h x) i j k l =
      ((e E x)ᵀ * d1 a x k l * e E x) i j := by
  have s := space_eq_phys hz hh ha sk hs ho i j k l
  rw [weyl_phys hz hh, einstein_phys hz hh.nice, block_G hz, ee_eq, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← sq, inv_pow] at s
  rw [Matrix.mul_assoc]
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 (Z_ne E hz)))
  rw [mul_add]
  exact s

end

/-! ## The correspondence -/

omit hz [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F] [Laws F F] [Spots F E] [Laws F E]
  [Cal.Circle F] [CircleLaw F] [Collar.Theory] [Hyp.API] in
lemma trace_ric (hg : EE.IsMetric (base E x)) (H : M4 E) :
    EE.rev (base E x) (base E x)⁻¹ (traceR (base E x)⁻¹ (ricBlock x H)) = H := by
  have c : traceR (base E x)⁻¹ (ricBlock x H) = EE.rev (base E x) (base E x)⁻¹ H := by
    rw [← block_base]
    ext j l; exact contract_block hg H j l
  rw [c, hg.rev_rev (Fintype.card_fin _)]

section
omit hz [Algebra ℚ E] [Cal.Circle F] [CircleLaw F] [Collar.Theory] [Hyp.API]
  [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]

lemma skew_d0 {b : V4 F → M5 E} (hb : niceM b x) (sk : ∀ᶠ y in hood x, Skew (b y)) :
    Skew1 (d0 b x) := by
  intro i
  ext r s
  exact (D_congr (hb s r) (sk.mono fun _ h => skew_entry h s r) i).trans (D_neg (hb r s) i)

lemma skew_d1 {a : V4 F → Form1 E} (ha : nice1 a x)
    (sk : ∀ᶠ y in hood x, Skew1 (a y)) (i j) :
    Skew (d1 a x i j) := by
  have s (i) := skew_d0 (ha i) (sk.mono fun _ h => h i)
  rw [Skew, d1, of_apply, transpose_sub, s, s]
  abel

end

omit [Spots F E] [Laws F E] [Collar.Theory] [Algebra ℚ E] in
lemma flux_X (H : M4 E) {W} (hw : IsW W) (i j) :
    fluxAt x H W i j *ᵥ X E x = 0 := by
  let := Algebra.charZero_of_charZero F E
  exact push_X hz (full_left x H hw i j)

lemma decomp_iff [EE.Theory] (hh : SymAt h x) (H : M4 E) {W} (hw : IsW W) :
    curvature h x + ricBlock x ((Z E x ^ 2)⁻¹ • dB z (base E) h x) =
        Z E x • full x H W ↔
    dB z (base E) h x = (z x)^4 • H ∧ curvature h x = z x • disk x W := by
  let := Algebra.charZero_of_charZero F E
  have t := trace_curvature hz hh
  have u : traceR (base E x)⁻¹ (disk x W) = 0 := by
    change traceR _ (pull (cofr E x) W) = 0
    rw [trace_pull, cofr_inv, ((isW_iff W).mp hw).2]; simp
  have b : dB z (base E) h x = (z x)^4 • H ↔
      (Z E x ^ 2)⁻¹ • dB z (base E) h x = Z E x ^ 2 • H := by
    rw [inv_smul_eq_iff₀ (pow_ne_zero _ (Z_ne E hz)), smul_smul, ← pow_add, Z, ← map_pow,
      algebraMap_smul]
  rw [fullZ, smul_add, smul_smul, ← sq, ← ricBlock_smul, b,
    ← algebraMap_smul E (z x) (disk x W)]
  constructor
  · intro s
    have d := congrArg (traceR (base E x)⁻¹) s
    rw [trace_add, trace_add, t, trace_smul, u, smul_zero, zero_add, zero_add] at d
    have r := congrArg (EE.rev (base E x) (base E x)⁻¹) d
    rw [trace_ric (good E x), trace_ric (good E x)] at r
    refine ⟨r, ?_⟩
    rw [r] at s
    exact add_right_cancel s
  · rintro ⟨d, c⟩
    rw [d, c]
    rfl

lemma gauss_iff [EE.Theory] [WAction.Theory] {a : V4 F → Form1 E}
    (hh : SymAt h x) (ha : nice1 a x)
    (sk : ∀ᶠ y in hood x, Skew1 (a y)) (hs : seed a =ᶠ[hood x] h)
    (ho : ∀ᶠ y in hood x, ∀ k l, d1 a y k l *ᵥ X E y = 0)
    (H : M4 E) {W} (hw : IsW W) :
    d1 a x = fluxAt x H W ↔
      dB z (base E) h x = (z x)^4 • H ∧ curvature h x = z x • disk x W := by
  let := Algebra.charZero_of_charZero F E
  rw [← decomp_iff hz hh H hw]
  have f (k l) : (e E x)ᵀ * fluxAt x H W k l * e E x =
      Z E x • of fun i j => full x H W i j k l :=
    push_e hz (full_left x H hw k l)
  constructor
  · intro d
    funext i j k l
    simp only [Pi.add_apply, space_eq hz hh ha sk hs ho, d, f]
    rfl
  · intro d
    ext k l : 1
    apply skew_ext hz (skew_d1 ha sk k l) (show Skew (fluxAt x H W k l) from push_skew _ _)
    · rw [hood_self ho, flux_X hz H hw]
    · rw [f]
      ext i j
      rw [← space_eq hz hh ha sk hs ho]
      exact congrArg (fun R => R i j k l) d

omit hz in
lemma seed_result [EE.Theory] [WAction.Theory]
    {a} {H : Disk F E} {W} (hx : 0 ≤ z x)
    (ha : nice1 a x) (hh : SymSide H x) (hw : niceR W x)
    (sk : ∀ᶠ y in side x, Skew1 (a y))
    (we : ∀ᶠ y in side x, IsW (W y))
    (da : ∀ᶠ y in side x, d1 a y = flux H W y) :
    dB z (base E) (seed a) x = (z x)^4 • H x ∧
      curvature (seed a) x = z x • disk x (W x) := by
  have ho : ∀ᶠ y in side x, ∀ k l, d1 a y k l *ᵥ X E y = 0 := by
    filter_upwards [side_pos, we, da] with y yp w d k l
    rw [d]; exact flux_X yp.ne' _ w k l
  have p : ∀ᶠ y in side x, dB z (base E) (seed a) y = (z y)^4 • H y ∧
      curvature (seed a) y = z y • disk y (W y) := by
    filter_upwards [side_pos, we, da, side_hood sk, side_hood ho,
      ha.eventually.filter_mono side_le] with y yp w d s o n
    exact (gauss_iff yp.ne' ⟨nice_seed n, Eventually.of_forall (seed_symm _)⟩ n s
      EventuallyEq.rfl o _ w).mp d
  constructor
  · exact side_eqM (nice_dB (Collar.nice_z x) nice_base metric_base.det_ne (nice_seed ha))
      (hh.nice.smul_base ((Collar.nice_z x).pow _)) hx (p.mono fun _ h => h.1)
  · funext i j k l
    exact side_eq (metric_base.nice_linWeyl (nice_seed ha) i j k l)
      ((Collar.nice_z x).smul (nice_disk hw i j k l)) hx
      (p.mono fun _ h => congrArg (fun R => R i j k l) h.2)

lemma extract_regular [EE.Theory] (hh : SymAt h x) :
    curvature h x = z x • disk x (extract h x) ∧ IsW (extract h x) := by
  let := Algebra.charZero_of_charZero F E
  have hc : EE.IsCurv (curvature h x) := metric_base.linWeyl_isCurv ⟨hh.nice, hh.symm⟩
  have pe : extract h x = frameR x ((Z E x)⁻¹ • curvature h x) := by
    rw [extract, Z, ← map_inv₀, algebraMap_smul]
    simp only [strip_of_ne hz, pow_one]
    rfl
  rw [pe]
  constructor
  · rw [disk_frameR, ← algebraMap_smul E (z x)]
    exact (smul_inv_smul₀ (Z_ne E hz) _).symm
  · rw [isW_iff]
    change EE.IsCurv (pull (fr E x) _) ∧ traceR η4 (pull (fr E x) _) = _
    rw [trace_pull, ← inv_base, trace_smul, trace_curvature hz hh,
      smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    exact ⟨pull_curv (curv_smul hc _) _, rfl⟩

/-! ## Derivative of the mixed block -/

lemma deriv_mixed {b : V4 F → M5 E} (hb : niceM b x) (sk : Skew (b x)) {v}
    (hv : ∀ᶠ y in hood x, (ee E y)ᵀ *ᵥ (b y *ᵥ X E y) = v y) (i j) :
    nablaCov (G E) v x i j =
      ((ee E x)ᵀ *ᵥ (d0 b x i *ᵥ X E x)) j + ((ee E x)ᵀ * b x * ee E x) j i := by
  let := Algebra.charZero_of_charZero F E
  have ht := (nice_ee (E := E) hz).transpose
  have hv' := hb.mulVec (nice_X hz)
  rw [nablaCov, EE.nablaCov, ← dv_congr (ht.mulVec hv') hv, ← hood_self hv,
    dv_mulVec ht hv', dv_mulVec hb (nice_X hz)]
  simp only [d0, dm]
  cartan_slots
  simp only [dv, D_ee hz, D_X hz]
  tensor_ring! [skew_entry sk]

variable [EE.Theory]

lemma christ_G (i j k) :
    Z E x * christ (G E) x i j k =
      Z E x * christ (base E) x i j k -
      (if i = j then 1 else 0) * v E x k -
      (if i = k then 1 else 0) * v E x j + base E x j k * s E x i := by
  have n : nice (Z E) x := nice_map (Collar.nice_z x)
  have vv : ds (Z E) x = v E x := dz_eq E x
  rw [G_phys, ← scale_eq, christ_conformal n (Z_ne E hz) metric_base,
    vv, sharp, one_apply, one_apply]

lemma beta_curl (ha : IsSymmAt (alpha h) x) (i j k) :
    Z E x * (nablaCov (G E) (fun y => alpha h y j) x i k -
      nablaCov (G E) (fun y => alpha h y i) x j k) =
    beta h x j k i - beta h x i k j := by
  let := Algebra.charZero_of_charZero F E
  have hb (i j k) :
      beta h x i j k =
      (Z E x * nabla (base E) (alpha h) x k i j + v E x k * alpha h x i j -
        base E x k i * (alpha h x *ᵥ s E x) j) -
      (Z E x * nabla (base E) (alpha h) x j i k + v E x j * alpha h x i k -
        base E x j i * (alpha h x *ᵥ s E x) k) := rfl
  have hg := (metric_base (E := E) (x := x)).jet
  have sΓ (i j k) : christ (base E) x i j k = christ (base E) x i k j :=
    EE.christ_symm _ hg.d_symm i j k
  have dj (i j k) : dv (fun y => alpha h y j) x i k = dm (alpha h) x i j k := rfl
  simp only [hb, nablaCov, EE.nablaCov, dj, nabla, EE.nabla]
  cartan_slots
  tensor_ring! [christ_G (E := E) hz, ha.jet.isSymm.apply, hg.isSymm.apply, sΓ,
    fun i => (ha.jet.d_symm i).apply]

lemma form_horizontal (hh : SymAt h x) (i j) :
    d1 (form h) x i j *ᵥ X E x = 0 := by
  let := Algebra.charZero_of_charZero F E
  have hn := (Collar.nice_z x).eventually_ne hz
  have o : OrderM 3 h x := OrderM.of_ne hz hh.nice _
  have ha : IsSymmAt (alpha h) x := by
    refine ⟨(order_alpha o).nice, ?_⟩
    filter_upwards [hn, hh.symm] with y hy s
    rw [alpha, stripM_of_ne hy]
    exact (s.smul _).smul _
  have hd := (form_regular o).1
  have sk := skew_d1 hd (Eventually.of_forall (skew1_form h)) i j
  apply column_zero hz _ (sk.self _)
  ext k
  have r (i j) :
      Z E x * nablaCov (G E) (fun y => alpha h y j) x i k =
        ((e E x)ᵀ *ᵥ (d0 (fun y => form h y j) x i *ᵥ X E x)) k + beta h x j k i := by
    rw [deriv_mixed hz (hd j) (skew1_form h x j) (hn.mono fun _ hy => form_X hy h j),
      form_ee hz, ee_eq, transpose_smul, smul_mulVec, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_add, mul_inv_cancel_left₀ (Z_ne E hz)]
  have t := beta_curl hz ha i j k
  rw [mul_sub, r, r, add_sub_add_comm, add_eq_right] at t
  rw [d1, of_apply, sub_mulVec, mulVec_sub]
  exact t

lemma identity_regular [WAction.Theory] (hh : SymAt h x) {H : M4 E}
    (d : dB z (base E) h x = (z x)^4 • H) :
    d1 (form h) x = fluxAt x H (extract h x) := by
  have hd := (form_regular (OrderM.of_ne hz hh.nice 3)).1
  have hn := (Collar.nice_z x).eventually_ne hz
  have w := extract_regular hz hh
  exact (gauss_iff hz hh hd (Eventually.of_forall (skew1_form h))
    ((hn.and hh.symm).mono fun _ p => seed_form_regular p.1 h p.2)
    ((hn.and hh.eventually).mono fun _ p => form_horizontal p.1 p.2)
    H w.2).mpr ⟨d, w.1⟩

omit hz in
lemma identity_result [WAction.Theory]
    {H : Disk F E} (hx : 0 ≤ z x) (ho : OrderM 3 h x) (hh : SymSide h x)
    (hH : SymSide H x) (eqn : ∀ᶠ y in side x, dB z (base E) h y = (z y)^4 • H y)
    (he : niceR (extract h) x) :
    d1 (form h) x = flux H (extract h) x := by
  ext i j : 1
  apply side_eqM (nice_d1 (form_regular ho).1 i j) (nice_flux hH.nice he i j) hx
  filter_upwards [side_pos, hh.nice.eventually.filter_mono side_le, side_hood hh.symm, eqn]
    with y hy hn hs d
  exact congrArg (fun b => b i j) (identity_regular hy.ne' ⟨hn, hs⟩ d)

/-! ## Infinitesimal gauges -/

variable {b : V4 F → M5 E}

omit [EE.Theory] in
lemma wLie_eq :
    wLie .ric (generator b) (rate b) (base E) x =
      Z E x ^ 2 • lieCov (generator b) (G E) x := by
  let := Algebra.charZero_of_charZero F E
  have t : ∑ i, ds (Z E) x i * generator b x i = Z E x * rate b x := by
    change dz E z x ⬝ᵥ _ = _
    rw [rate_eq, Algebra.smul_def]; rfl
  have n : nice (Z E) x := nice_map (Collar.nice_z x)
  ext
  simp only [wLie, G_phys, ← scale_eq, lieCov,
    dm_scale n (Z_ne E hz) nice_base, EE.lieCov]
  simp only [scale, weightOne, EE.weightOne, Pi.smul_apply]
  cartan_slots
  tensor_ring! [mul_inv_cancel₀ (Z_ne E hz), t]

omit [EE.Theory] [Algebra ℚ E] [Spots F E] [Laws F E] [Collar.Theory] in
lemma low_generator (sk : Skew (b x)) :
    (ee E x)ᵀ *ᵥ (b x *ᵥ X E x) = G E x *ᵥ generator b x := by
  rw [← pitch_phys hz sk, generator, G_eq, smul_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ (good E x).isUnit_det, one_mulVec, Z, ← map_pow, ← map_inv₀,
    algebraMap_smul]

lemma gauge_regular (hb : niceM b x) (sk : ∀ᶠ y in hood x, Skew (b y)) :
    seed (d0 b) x = wLie .ric (generator b) (rate b) (base E) x := by
  have sk' := hood_self sk
  have d := deriv_mixed hz hb sk'
    (v := fun y => G E y *ᵥ generator b y)
    ((((Collar.nice_z x).eventually_ne hz).and sk).mono fun _ p => low_generator p.1 p.2)
  have s : ((ee E x)ᵀ * b x * ee E x)ᵀ = -((ee E x)ᵀ * b x * ee E x) := by
    rw [transpose_mul, transpose_mul, sk']; simp [Matrix.mul_assoc]
  rw [wLie_eq hz, (metric_G hz).lieCov_eq (nice_generator hb)]
  ext i j
  rw [Matrix.smul_apply, deform, of_apply, d, d, skew_entry s i j, add_add_add_comm,
    add_neg_cancel, add_zero, seed, seedAt, of_apply, smul_add,
    pitch_X hz (skew_d0 hb sk i), pitch_X hz (skew_d0 hb sk j)]
  rfl

omit hz in
lemma gauge_result (hx : 0 ≤ z x) (hb : niceM b x) (sk : ∀ᶠ y in side x, Skew (b y)) :
    seed (d0 b) x = wLie .ric (generator b) (rate b) (base E) x := by
  apply side_eqM (nice_seed (nice_d0 hb))
    (nice_wLie _ (nice_generator hb) (nice_rate hb) nice_base) hx
  filter_upwards [side_pos, hb.eventually.filter_mono side_le, side_hood sk] with y hy h s
  exact gauge_regular hy.ne' h s

end

/-!
# Weyl corner law

Compute the leading Weyl coefficient. The normal Hessian determines
the full Weyl; it has reflection symmetry and by reading it on
(normal, tangent) bivectors we can recover the cubic metric coefficient
from either chirality.
-/

open scoped TensorLinear

open Matrix Cal Ext FG WAction Filter
open Collar (V4 M4 z put tail)
open Hyp (V5 M5 eta η4)

open Collar (nn proj)
open Ext.EE.Spot

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-! ## Taylor division -/

section
variable [Algebra ℚ E] [Spots F E]

/-- Candidate for linearized Weyl divided by z. -/
def slim (h : Disk F E) (x : V4 F) : R4 E :=
  EE.linWeyl (base E x) (base E x)⁻¹ (dm (base E) x) (ddm (base E) x)
    (stripM 1 h x)
    (fun i => stripM 1 (fun y => dm h y i) x)
    (fun i j => stripM 1 (fun y => ddm h y i j) x)

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Laws F E] [Collar.Theory]
  {x : V4 F} {h : Disk F E}

omit [Algebra ℚ E] in
lemma order_dm {n} (ho : OrderM (n+1) h x) (i) :
    OrderM n (fun y => dm h y i) x :=
  fun j k => (ho j k).diff i

omit [Algebra ℚ E] in
lemma order_ddm (ho : OrderM 3 h x) (i j) :
    OrderM 1 (fun y => ddm h y i j) x :=
  order_dm (order_dm ho j) i

open Ext.EE.Spot.Fiber in
lemma nice_slim (ho : OrderM 3 h x) : niceR (slim h) x := by
  have f := (metric_base (E := E) (x := x)).frame
  intro i j k l
  exact Rep.nice ((rel x).linWeyl_pi (p := 0) (twelfths_rel x) f.rep f.inv f.rep.dm f.rep.ddm
    (repM (ho.mono (by decide)).strip)
    (fun a => repM ((order_dm ho a).mono (by decide)).strip)
    (fun a b => repM (order_ddm ho a b).strip) i j k l)

lemma slim_factor (ho : OrderM 3 h x) : curvature h x = z x • slim h x := by
  rw [← algebraMap_smul E, slim, ← (EE.linWeyl_linear ..).smul]
  have e (g : Disk F E) (o : OrderM 1 g x) :
      g x = Z E x • stripM 1 g x := by
    rw [hood_self o.eqn, Z, algebraMap_smul]
    simp only [pow_one]
  unfold curvature; dsimp only
  congr 1
  · exact e h (ho.mono (by decide))
  · exact funext (fun i => e _ ((order_dm ho i).mono (by decide)))
  · exact funext (fun i => funext fun j => e _ (order_ddm ho i j))

lemma slim_eq (ho : OrderM 3 h x) : extract h x = frameR x (slim h x) := by
  apply congrArg (frameR x)
  funext i j k l
  apply strip_factor (n := 1) (nice_slim ho i j k l)
  filter_upwards [ho.eventually] with y o
  rw [pow_one, slim_factor o]; rfl

lemma extract_smooth [Cal.Circle F] [CircleLaw F] [Hyp.API] (ho : OrderM 3 h x) :
    (∀ i j k l, Order 1 (fun y => curvature h y i j k l) x) ∧
    niceR (extract h) x ∧ curvature h x = z x • disk x (extract h x) := by
  have ord (i j k l) : Order 1 (fun y => curvature h y i j k l) x := by
    apply Order.of_factor (nice_slim ho i j k l)
    filter_upwards [ho.eventually] with y o
    rw [pow_one, slim_factor o]; rfl
  refine ⟨ord, nice_frameR (fun i j k l => (ord i j k l).strip), ?_⟩
  rw [slim_eq ho, disk_frameR, slim_factor ho]

omit [Algebra ℚ E] in
lemma isW_side {W : V4 F → R4 E} (hx : 0 ≤ z x) (hn : niceR W x)
    (hw : ∀ᶠ y in side x, IsW (W y)) : IsW (W x) where
  skew₁ _ _ _ _ := side_eq (hn ..) (hn ..).neg hx (hw.mono fun _ h => h.skew₁ ..)
  skew₂ _ _ _ _ := side_eq (hn ..) (hn ..).neg hx (hw.mono fun _ h => h.skew₂ ..)
  swap _ _ _ _ := side_eq (hn ..) (hn ..) hx (hw.mono fun _ h => h.swap ..)
  cyclic _ _ _ _ := side_eq (((hn ..).add (hn ..)).add (hn ..)) (nice_const 0) hx
    (hw.mono fun _ h => h.cyclic ..)
  trace _ _ := side_eq ((hn ..).neg.add (nice_sum fun _ => hn ..)) (nice_const 0) hx
    (hw.mono fun _ h => h.trace ..)

lemma extract_w [Cal.Circle F] [CircleLaw F] [Hyp.API] [EE.Theory] (hx : 0 ≤ z x)
    (ho : OrderM 3 h x) (hs : SymSide h x) : IsW (extract h x) := by
  apply isW_side hx (extract_smooth ho).2.1
  filter_upwards [side_pos, hs.nice.eventually.filter_mono side_le, side_hood hs.symm]
    with y hy hn hs
  exact (extract_regular hy.ne' ⟨hn,hs⟩).2

section
omit [Algebra ℚ E]

lemma strip_deriv {n} {f : V4 F → E} (hf : Order (n+1) f x)
    (hx : z x = 0) (i) :
    strip n (D i f) x = (↑(n+1) : E) * dz E z x i * strip (n+1) f x := by
  have hz := Collar.nice_z x
  refine (strip_factor ((Spots.nice.smul ((nice_const (↑(n+1) : F)).mul (hz.diff i))
    hf.strip).add (Spots.nice.smul hz (hf.strip.diff i))) ?_).trans ?_
  · filter_upwards [hf.eventually] with y hy
    have hz' := Collar.nice_z y
    rw [D_congr hy.nice hy.eqn, D_smul (hz'.pow _) hy.strip, D_pow hz',
      Nat.add_sub_cancel, pow_succ, mul_comm _ ((z y) ^ n), mul_assoc, smul_add,
      mul_smul, mul_smul (z y ^ n)]
  · simp only [hx, zero_smul, add_zero, dz, D_map hz]
    rw [Algebra.smul_def, map_mul, map_natCast]

lemma strip_one_zero (ho : OrderM 2 h x) (hx : z x = 0) :
    stripM 1 h x = 0 := by
  ext i j
  exact ((ho i j).strip_lower (n := 1) (m := 1)).eq_zero hx (by decide)

end

lemma slim_wall (ho : OrderM 3 h x) (hx : z x = 0) :
    slim h x = EE.linWeyl (base E x) (base E x)⁻¹ (dm (base E) x) (ddm (base E) x)
      0 0 (fun i j => (6 * dz E z x i * dz E z x j) • stripM 3 h x) := by
  rw [slim, strip_one_zero (ho.mono (by decide)) hx]
  congr 1
  · exact funext fun i => strip_one_zero (order_dm ho i) hx
  · ext i j k l
    change strip 1 (D i (D j (fun y => h y k l))) x = _ * strip 3 (fun y => h y k l) x
    rw [strip_deriv ((ho k l).diff j) hx, strip_deriv (ho k l) hx]
    norm_num
    ring

end

/-! ## Leading Weyl -/

/-- Corner algebraic Weyl of a cubic coefficient p. -/
def normal (g : M4 E) (q : V4 E) (p : M4 E) : R4 E :=
  (3/2 : E) • EE.kul (g - (2 : E) • vecMulVec q q) p

section
variable [CharZero E]

lemma normal_pull (A g : M4 E) (q : V4 E) (p : M4 E) :
    pull A (normal g q p) = normal (Aᵀ*g*A) (Aᵀ *ᵥ q) (Aᵀ*p*A) := by
  rw [normal, pull_smul, pull_kul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]; rfl

lemma normal_symbol [Algebra ℚ E] {g : M4 E} (hg : EE.IsMetric g) (dg ddg)
    {p : M4 E} (hp : p.IsSymm) {q : V4 E}
    (hu : q ⬝ᵥ (g⁻¹ *ᵥ q) = 1) (hn : p *ᵥ (g⁻¹ *ᵥ q) = 0)
    (ht : EE.pair g⁻¹ p = 0) :
    EE.linWeyl g g⁻¹ dg ddg 0 0 (fun i j => (6 * q i * q j) • p) =
      normal g q p := by
  have half : (EE.half : E) = 2⁻¹ := by simp [EE.half]
  have r : EE.linRicci g⁻¹ dg ddg 0 0 (fun i j => (6 * q i * q j) • p) =
      (-3 : E) • p := by
    rw [EE.linRicci_dd]
    unfold EE.contract EE.curl EE.christ
    rw [half]
    tensor_linear unfolding [EE.pair] [hu, hn, ht, hg.inv_isSymm.apply, hp.apply]
  rw [EE.linWeyl, EE.linSchouten, EE.linScalar_dd, r, EE.pair_smul, ht]
  funext i j k l
  simp only [normal, Pi.sub_apply, Pi.smul_apply, EE.linRiemann, EE.linRiemannUp_dd, EE.curl,
    EE.christ, EE.kul, half]
  cartan_slots
  tensor_ring! [hp.apply, hg.mul_inv']

/-- Reading with the normal. -/
def face (q : V4 E) (W : R4 E) : M4 E :=
  of fun j l => ∑ i, ∑ k, q i * q k * W i j k l

lemma frame_normal (w : V3 E) (q : V4 E) (hq : q = -put 0 w)
    (hw : w ⬝ᵥ w = 1) (p : M4 E) (hp : p.IsSymm) (hn : p *ᵥ q = 0) :
    Reflects w (normal η4 q p) ∧ face q (normal η4 q p) = (-3/2 : E) • p := by
  have hu : q ⬝ᵥ q = 1 := by simp [hq, Collar.dot_put, hw]
  have hn' : q ᵥ* p = 0 := by rw [← mulVec_transpose, hp.eq, hn]
  have he : η4 *ᵥ q = q := by
    rw [hq, mulVec_neg]
    congr 1
    ext i
    cases i using Fin.cases <;> simp [η4, mulVec_diagonal, Collar.put_succ]
  have eh : q ᵥ* η4 = q := by rw [← mulVec_transpose, eta4_symm.eq, he]
  constructor
  · rw [Reflects, flip_matrix, normal_pull]
    have eq : put 0 w = -q := by rw [hq, neg_neg]
    rw [eq]
    let R := 1 - (2 : E) • vecMulVec (-q) (-q)
    have g : Rᵀ * η4 * R = η4 := by unfold R; tensor_linear [he, eh, hu]
    have k : Rᵀ * p * R = p := by unfold R; tensor_linear [hn, hn']
    have v : Rᵀ *ᵥ q = -q := by unfold R; tensor_linear [hu]
    rw [g, k, v]
    simp [normal]
  · tensor_linear unfolding [normal, face, EE.kul] [hn, hn', he, hu]

/-! ## Reading the normal in terms of the chiral components -/

open WCart.Frame

/-- FG tangential columns at the wall, in the right frame. -/
def tangent (w : V3 E) : Matrix (Fin 4) (Fin 3) E :=
  of (Fin.cons w (ax w))

set_option backward.isDefEq.respectTransparency.types false in
lemma tangent_biv {w : V3 E} (hw : w ⬝ᵥ w = 1) (a b : V3 E) (r) :
    ∑ i, ∑ j, (-put 0 w) i * tangent w j r * biv a b i j =
      (nn w *ᵥ a) r + (proj w *ᵥ b) r := by
  have x (i j : Fin 3) : biv a b i.succ j.succ = ∑ k, eps E k i j * b k := by
    simpa only [biv_space] using skew_space (fun i j => biv a b i.succ j.succ)
      (fun _ _ => biv_skew ..) i j
  have y (i : Fin 3) : biv a b i.succ 0 = -a i := by rw [biv_skew, biv_time]
  simp [sum4, tangent, Collar.put_succ, x, y]
  tensor_linear unfolding [ax, nn, proj] [eps_rot E, eps_eps E, hw]

variable {w : V3 E} (hw : w ⬝ᵥ w = 1)
include hw

def readout (w : V3 E) (W : R4 E) :=
  (tangent w)ᵀ * face (-put 0 w) W * tangent w

lemma read_pack (A B : M3 E) :
    readout w (WCart.pack A B) =
      nn w * A * (nn w)ᵀ + nn w * B * (proj w)ᵀ +
      proj w * B * (nn w)ᵀ - proj w * A * (proj w)ᵀ := by
  have hp (r k l) :
      ∑ i, ∑ j, (-put 0 w) i * tangent w j r * WCart.pack A B i j k l =
        (nn w *ᵥ fun p => biv (A p) (B p) k l) r +
        (proj w *ᵥ fun p => biv (B p) (-A p) k l) r :=
    tangent_biv hw ..
  tensor_linear unfolding [readout, face] [hp,
    fun i => tangent_biv hw (A i) (B i), fun i => tangent_biv hw (B i) (-A i)]

lemma parity {W : R4 E} (h : IsW W) (hr : Reflects w W) :
    proj w * electric W * nn w = 0 ∧ nn w * electric W * proj w = 0 ∧
    nn w * magnetic W * nn w = 0 ∧ proj w * magnetic W * proj w = 0 := by
  obtain ⟨he,hb⟩ := (reflects_blocks hw h).mp hr
  rw [pullC, refM_t] at he hb
  have pp : refM w * proj w = proj w := by tensor_linear unfolding [proj, nn, refM] [hw]
  have pp' : proj w * refM w = proj w := by tensor_linear unfolding [proj, nn, refM] [hw]
  have nn' : nn w * refM w = -nn w := by tensor_linear unfolding [nn, refM] [hw]
  have n' : refM w * nn w = -nn w := by tensor_linear unfolding [nn, refM] [hw]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> apply neg_eq_self.mp <;> symm
  · nth_rw 1 [← he]
    tensor_linear [pp', n']
  · nth_rw 1 [← he]
    tensor_linear [nn', pp]
  · nth_rw 1 [← hb]
    tensor_linear [nn', n']
  · nth_rw 1 [← hb]
    tensor_linear [pp', pp]

lemma read_chiral {W : R4 E} (h : IsW W) (hr : Reflects w W) (χ : E) :
    (χ ^ 2 = -1 →
      readout w W = (nn w + χ • proj w)ᵀ * chiral χ W * (nn w + χ • proj w)) ∧
    proj w * readout w W * proj w = -(proj w * chiral χ W * proj w) := by
  obtain ⟨a,b,c,d⟩ := parity hw h hr
  have ns : (nn w)ᵀ = nn w := by rw [nn, transpose_vecMulVec]
  have ps : (proj w)ᵀ = proj w := by simp [proj, ns]
  have r := read_pack hw (electric W) (magnetic W)
  rw [(decompose h).2.2, ns, ps] at r
  rw [r, transpose_add, transpose_smul, ns, ps]
  constructor
  · intro hc; tensor_linear unfolding [chiral] [a,b,c,d,hc]
  · have s : proj w * proj w = proj w := by tensor_linear unfolding [proj, nn] [hw]
    have pn : proj w * nn w = 0 := by tensor_linear unfolding [proj, nn] [hw]
    have np : nn w * proj w = 0 := by tensor_linear unfolding [proj, nn] [hw]
    tensor_linear unfolding [chiral] [s,pn,np,d]

end

/-! ## Frame transition -/

open WCart.Frame

lemma cm_cross (w : V3 F) :
    cm E (Hyp.crossMat w) = ax (cv E w) := by
  ext i j
  have spin (w x : V3 F) :
      Collar.spin w x i = w (fstC i) * x (sndC i) - w (sndC i) * x (fstC i) := by
    fin_cases i <;> rfl
  simp [Hyp.crossMat, cm, spin, Pi.single_apply, ax, eps_eq, cv,
    sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_irrel, apply_ite (algebraMap F E)]
  simp only [eq_comm]

lemma cross_eq (w : V3 E) : Hyp.crossMat w = ax w := cm_cross w

lemma cm_ax (w : V3 F) : cm E (ax w) = ax (cv E w) := by rw [← cross_eq, cm_cross]

lemma turn_base [CharZero F] (t : F) (w : V3 F) (hw : w ⬝ᵥ w = 1) (hz : z (put t w) = 0) :
    Hyp.coframe (put t w) * Collar.frame 0 w = Collar.block 0 w (-w) (ax w) := by
  have f : Collar.factor (tail (put t w)) = 1 := sub_eq_zero.mp hz
  have s : Collar.slope (0 : F) = -1 := by norm_num [Collar.slope]
  have r : Collar.rad (0 : F) = 1 := by norm_num [Collar.rad]
  have a : (nn w + ax w) *ᵥ w = w := by
    tensor_linear unfolding [nn, ax] [hw, eps_skew F]
  have b : (nn w + ax w) * proj w = ax w := by
    tensor_linear unfolding [proj, nn, ax] [hw, eps_skew F]
  rw [Hyp.coframe, Hyp.axes, f, hz, cross_eq, Collar.frame, Collar.border, Collar.block_mul]
  simp [s, r, mulVec_neg, a, b]

lemma atf_congr (w : V3 F) (A B : M3 E)
    (h : proj (cv E w) * A * proj (cv E w) = proj (cv E w) * B * proj (cv E w)) :
    atf w A = atf w B := by
  let p := proj (cv E w)
  have s : pᵀ = p := by simp [p, proj, nn, transpose_vecMulVec]
  have t : p * Aᵀ * p = p * Bᵀ * p := by
    change p * A * p = p * B * p at h
    simpa only [transpose_mul, s, ← Matrix.mul_assoc] using congrArg transpose h
  unfold atf
  dsimp only
  rw [show ATF.tang (algebraMap F E ∘ w) = p from rfl]
  change p * A * p = p * B * p at h
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, t, h]

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API] {t : F} {w : V3 F}

set_option backward.isDefEq.respectTransparency.types false in
lemma wall_turn (hw : w ⬝ᵥ w = 1) (p : M4 E) :
    tg (box 0 w p) =
      (tangent (cv E w))ᵀ * ((fr E (put t w))ᵀ * p * fr E (put t w)) *
        tangent (cv E w) := by
  let B := cm E (Collar.frame 0 w)
  let C := cofr E (put t w) * B
  have h : C = cm E (Collar.block 0 w (-w) (ax w)) := by
    rw [← turn_base t w hw (z_put hw), cm_mul]; rfl
  have c (i) (j : Fin 3) : C i j.succ = tangent (cv E w) i j := by
    rw [h]
    cases i using Fin.cases <;>
      simp [cm, Collar.put_succ, Collar.block_succ, tangent, ← cm_ax]
    rfl
  have f : fr E (put t w) * C = B := by
    rw [show C = _ from rfl, ← Matrix.mul_assoc, fr_co, Matrix.one_mul]
  rw [box, show Collar.co (0 : F) = 1 by simp [Collar.co], one_pow, one_smul]
  change tg (Bᵀ * p * B) = _
  rw [← f, transpose_mul]
  simp only [Matrix.mul_assoc]
  ext
  simp only [tg, submatrix_apply, mul_apply, transpose_apply, c]

/-! ## Wall result -/

variable [Spots F E] [Laws F E] [Algebra ℚ E] [Collar.Theory] [EE.Theory]

theorem corner_law {h : Disk F E}
    (hw : w ⬝ᵥ w = 1) (ho : OrderM 3 h (put t w)) (hs : SymSide h (put t w))
    (hq : Quiet h t w) (htf : CubicTF (base E) h t w) :
    CornerLaw h (extract h (put t w)) t w := by
  let := Algebra.charZero_of_charZero F E
  let x := put t w
  have hz : z (put t w) = 0 := z_put hw
  have we := extract_w hz.ge ho hs
  have ww : cv E w ⬝ᵥ cv E w = 1 := by rw [← cv_dot, hw, map_one]

  let p := stripM 3 h x
  let k := (fr E x)ᵀ * p * fr E x
  have ps := hs.stripM hz.ge 3
  have pn : p *ᵥ sharpZ (base E) x = 0 := by
    unfold p x
    rw [radial_base.sharp hz side_base.det_ne, Collar.tail_put, mulVec_neg, stripM_put hw,
      ((quiet_iff hw ho.nice).mp hq).2, neg_zero]
  have pt : EE.pair (base E x)⁻¹ p = 0 := by
    unfold p x
    rw [stripM_put hw]
    exact hq.trace_zero htf hw ho.nice side_base radial_base

  have pe : slim h x = normal (base E x) (dz E z x) p := by
    rw [slim_wall ho hz]
    exact normal_symbol (good E x) _ _ ps (radial_base.unitNormal hz side_base.det_ne) pn pt
  have fe : extract h x = normal η4 (d E x) k := by
    rw [show extract h x = pull (fr E x) (slim h x) from slim_eq ho, pe, normal_pull,
      fr_metric, dz_eq]
    rfl
  have dq : d E x = -put 0 (cv E w) := by unfold x; rw [d_wall E hz, Collar.tail_put]
  have ks : k.IsSymm := by
    change p.IsSymm at ps
    unfold k
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, ps.eq, transpose_transpose, Matrix.mul_assoc]
  have kn : k *ᵥ d E x = 0 := by
    rw [sharpZ, dz_eq, sharp] at pn
    rw [← s_frame]
    rw [show k = _ from rfl, ← mulVec_mulVec, mulVec_mulVec (s E x), fr_co,
      one_mulVec, ← mulVec_mulVec, pn, mulVec_zero]
  obtain ⟨hr, hf⟩ := frame_normal _ _ dq ww k ks kn
  rw [← fe] at hr hf
  rw [dq] at hf
  have read : coef 3 h t w = (-2/3 : E) • readout (cv E w) (extract h x) := by
    rw [readout, hf, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      show (-2/3 : E) * (-3/2) = 1 by norm_num, one_smul]
    rw [coef_tg, packCoef_leading ho.nice (hq.vanish hw ho.nice), ← stripM_put hw]
    exact wall_turn (t := t) hw _
  change IsW (extract h x) at we
  refine ⟨hr, ?_, ?_⟩
  · intro χ hc
    rw [read, (read_chiral ww we hr χ).1 hc]; rfl
  · intro χ
    rw [← atf_smul, read]
    change _ = atf w ((2/3 : E) • chiral χ (extract h x))
    apply atf_congr
    simp only [Matrix.mul_smul, Matrix.smul_mul, (read_chiral ww we hr χ).2]
    rw [neg_div, neg_smul, smul_neg, neg_neg]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Cartan
