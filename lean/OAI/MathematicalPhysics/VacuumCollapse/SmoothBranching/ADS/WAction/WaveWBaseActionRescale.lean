module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Rescaling and compact fields over differential algebras

Part of the proof of `WAction.Theory`. Also: `divC_phys`, relating
the divergence of a compact covariant tensor to that of the
corresponding physical tensor (interior, dimension four).

The differential algebra setup is for identities involving
derivatives of the compact operators. We apply it to germs of fields
and also (iteratively) to their variations by adjoining dual numbers.

* `Formal`: versions of the operators with commuting derivations.
  Substitution, dual and scaling identities. `green_identity`: in the
  physical picture (no weights). Also regular statements include
  symmetry of the variations.
* `Formal.Context`: a compact background with volume and unit
  defining function (unit in the algebra), in dimension four.
  `tangent` forms a new context on the dual numbers. Here we prove
  the Ward identities, conservation laws and Lie identities in
  this framework.

Coordinate and defining-function covariance are handled separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped PlainSimp TensorRing.Gen

open Ext Ext.EE
open scoped Matrix DualNumber

/-! ## Divergence change -/

namespace Formal

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

section

variable {g h : Matrix ι ι R} {z w : R} (p : ι → R)
  (dg dh : ι → Matrix ι ι R)

private theorem weight_chr (hg : IsMetric g) (z : R) (i j k : ι) :
    christ g⁻¹ (weightOne z p g dg) i j k = z * christ g⁻¹ dg i j k +
      g j k * (g⁻¹ *ᵥ p) i -
      ((if i = j then 1 else 0) * p k + (if i = k then 1 else 0) * p j) := by
  plain simp only [christ, half, weightOne, Matrix.sub_apply, Matrix.smul_apply, Matrix.mulVec,
    dotProduct]
  tensor_ring over ℚ [hg.inv_mul', hg.isSymm.apply]

theorem divCov_rescale (hz : z * w = 1) (hg : IsMetric g) (hh : h.IsSymm) :
    z • divCov (z ^ 2 • g⁻¹) (w • christ g⁻¹ (weightOne z p g dg))
        (w ^ 2 • h) (w ^ 3 • weightOne z p h dh) =
      z • divCov g⁻¹ (christ g⁻¹ dg) h dh + pair g⁻¹ h • p -
      (Fintype.card ι : R) • (h *ᵥ (g⁻¹ *ᵥ p)) := by
  funext i
  plain simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, divCov, nabla, Matrix.of_apply,
    weight_chr _ _ hg, weightOne, Matrix.smul_apply, Matrix.sub_apply, pair, Matrix.mulVec,
    dotProduct]
  tensor_ring over ℚ [hz, hg.inv_mul', hh.apply, hg.isSymm.apply, hg.inv_isSymm.apply]

theorem divDen_rescale (hz : z * w = 1) (hg : IsMetric g) (hh : h.IsSymm) :
    z ^ 3 • divDen (w • christ g⁻¹ (weightOne z p g dg))
        (w ^ 2 • h) (w ^ 3 • weightOne z p h dh) =
      z • divDen (christ g⁻¹ dg) h dh + pair g h • (g⁻¹ *ᵥ p) - (4 : R) • (h *ᵥ p) := by
  funext i
  plain simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, divDen,
    weight_chr _ _ hg, weightOne, Matrix.smul_apply, Matrix.sub_apply, pair, Matrix.mulVec,
    dotProduct]
  tensor_ring over ℚ [hz, hh.apply]

end

end Formal

section

open Cal

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
  [Field F] [Field E] [Algebra F E]
  {z : (ι → F) → F} {g H : Tensor ι F E} {x : ι → F}

omit [Fintype ι] [DecidableEq ι] in
theorem phys_scale (z : (ι → F) → F) (g : Tensor ι F E) :
    phys z g = Spot.scale (fun y => algebraMap F E (z y)) g := by
  funext y
  rw [phys, Spot.scale, ← inv_pow, ← map_inv₀, ← map_pow, algebraMap_smul]

variable [Streets F] [Spots F F] [Spots F E] [Laws F E] [Algebra ℚ E]
  [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem divC_phys (hd : Fintype.card ι = 4)
    (hz : nice z x) (hn : z x ≠ 0) (hg : Spot.IsMetricAt g x)
    (hH : niceM H x) (hs : (H x).IsSymm) :
    divC z g H x - (4 : E) • (H x *ᵥ ((g x)⁻¹ *ᵥ dz E z x)) =
      z x • Spot.divCov (phys z g) (phys z H) x := by
  have ha := nice_map (E := E) hz
  have hb : algebraMap F E (z x) ≠ 0 := (map_ne_zero _).mpr hn
  have e := Formal.divCov_rescale (dz E z x) (Spot.dm g x) (Spot.dm H x)
    (mul_inv_cancel₀ hb) hg.isMetric hs
  rw [hd, Nat.cast_ofNat, algebraMap_smul, algebraMap_smul] at e
  rw [phys_scale, phys_scale, Spot.divCov, Spot.inv_scale, Spot.christ_scale ha hb hg.nice,
    Spot.dm_scale ha hb hH]
  · exact e.symm
  · exact hb

end

namespace Formal

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
variable (D : CoordD ι R)

section

variable (o : Kind) (z μ : R) (g : Matrix ι ι R)

def jet : Raw.MJ ι R :=
  (g, D.dm g, D.ddm g)

def data : Raw.State ι R :=
  (jet D g, g⁻¹, μ)

def green (h k : Matrix ι ι R) : ι → R :=
  Raw.W (data D μ g) (jet D h) (jet D k)

def wjet : Raw.MJ ι R :=
  Raw.weight z (D.ds z) (D.dds z) (jet D g)

def wdata : Raw.State ι R :=
  (wjet D z g, g⁻¹, μ)

def T : Matrix ι ι R :=
  Raw.T o (wdata D z μ g)

def dT (h : Matrix ι ι R) : Matrix ι ι R :=
  Raw.dT o (wdata D z μ g) (wjet D z h)

def d2T (h k : Matrix ι ι R) : Matrix ι ι R :=
  Raw.d2T o (wdata D z μ g) (wjet D z h) (wjet D z k)

def d3T (h k l : Matrix ι ι R) : Matrix ι ι R :=
  Raw.d3T o (wdata D z μ g) (wjet D z h) (wjet D z k) (wjet D z l)

def J (h : Matrix ι ι R) : ι → R :=
  Raw.J (wdata D z μ g) (wjet D z h)

def dJ (h k : Matrix ι ι R) : ι → R :=
  Raw.dJ (wdata D z μ g) (wjet D z h) (wjet D z k)

def W (h k : Matrix ι ι R) : ι → R :=
  Raw.W (wdata D z μ g) (wjet D z h) (wjet D z k)

def dW (l h k : Matrix ι ι R) : ι → R :=
  Raw.dW (wdata D z μ g) (wjet D z l) (wjet D z h) (wjet D z k)

def d2W (l m h k : Matrix ι ι R) : ι → R :=
  Raw.d2W (wdata D z μ g) (wjet D z l) (wjet D z m) (wjet D z h) (wjet D z k)

def p2T (h k c : Matrix ι ι R) : Matrix ι ι R :=
  Raw.p2T o (wdata D z μ g) (wjet D z h) (wjet D z k) (wjet D z c)

def p3T (h k l a b c : Matrix ι ι R) : Matrix ι ι R :=
  Raw.p3T o (wdata D z μ g) (wjet D z h) (wjet D z k) (wjet D z l) (wjet D z a)
    (wjet D z b) (wjet D z c)

def divW (V : ι → R) : R :=
  z * D.div V - 3 * (D.ds z ⬝ᵥ V)

def divC (H : Matrix ι ι R) : ι → R :=
  z • D.divCov g H + pair g⁻¹ H • D.ds z

def divB (H : Matrix ι ι R) : ι → R :=
  z • D.divDen g H + pair g H • (g⁻¹ *ᵥ D.ds z)

/-- Conservation residual (the `.ric` case is a dummy). -/
def balance (H : Matrix ι ι R) : ι → R :=
  match o with
  | .ein => divC D z g H - (4 : R) • (H *ᵥ (g⁻¹ *ᵥ D.ds z))
  | .den => divB D z g H - (4 : R) • (H *ᵥ D.ds z)
  | .ric => 0

def wLie (X : ι → R) (a : R) (h : Matrix ι ι R) : Matrix ι ι R :=
  match o with
  | .ric | .ein => D.lieCov X h - (2 * a) • h
  | .den => D.lieDen X h - (2 * a) • h

end

/-! ## Dual numbers

Variation of the metric `g` by `h` means moving to the dual numbers,
using `duoM g h` for the metric, `duoVol` for the volume. We can then
literally apply the same differential identities in this new setting.
Their interpretation as equations for the higher variations is by
our algebraic results in `Raw`.
-/

def duoVol (μ : R) (g h : Matrix ι ι R) : R[ε] :=
  duo μ (Raw.dvol μ g⁻¹ h)

variable {g : Matrix ι ι R}

attribute [local instance] Raw.dualRing Raw.dualAlg

lemma duoVol_eq (hg : IsMetric g) (μ : R) (h : Matrix ι ι R) :
    duoVol μ g h = duo μ (linVol μ g⁻¹ h) := by
  rw [duoVol, Raw.dvol_eq hg.inv_isSymm]

section
omit [Fintype ι] [DecidableEq ι]

lemma jet_zero : jet D 0 = 0 := by
  ext <;> simp [jet, CoordD.ddm_apply, CoordD.dm_apply]

lemma jet_duo (g h : Matrix ι ι R) :
    jet D.dual (duoM g h) = Raw.duoJ (jet D g) (jet D h) := rfl

lemma ds_duo (z : R) : D.dual.ds (duo z 0) = duoV (D.ds z) 0 := by
  funext i
  rw [CoordD.ds, D.dual_duo, map_zero]
  rfl

lemma dds_duo (z : R) : D.dual.dds (duo z 0) = duoM (D.dds z) 0 := by
  refine Matrix.ext fun _ _ => ?_
  rw [CoordD.dds, Matrix.of_apply, CoordD.dv, CoordD.ds, D.dual_duo, D.dual_duo,
    map_zero, map_zero]
  rfl

lemma wjet_duo (z : R) (g h : Matrix ι ι R) :
    wjet D.dual (duo z 0) (duoM g h) = Raw.duoJ (wjet D z g) (wjet D z h) := by
  rw [wjet, jet_duo, ds_duo, dds_duo, Raw.weight_duo]
  rfl

end

omit [Fintype ι] [DecidableEq ι] in
lemma wjet_zero (z : R) : wjet D z 0 = 0 := by
  rw [wjet, jet_zero, (Raw.weight_linear ..).map_zero]

lemma data_duo (hg : IsUnit g.det) (μ : R) (h : Matrix ι ι R) :
    data D.dual (duoVol μ g h) (duoM g h) =
      Raw.tangent (data D μ g) (jet D h) := by
  rw [data, inv_duoM hg]
  rfl

lemma wdata_duo (hg : IsUnit g.det) (z μ : R) (h : Matrix ι ι R) :
    wdata D.dual (duo z 0) (duoVol μ g h) (duoM g h) =
      Raw.tangent (wdata D z μ g) (wjet D z h) := by
  rw [wdata, inv_duoM hg, wjet_duo]
  rfl

section
variable (hg : IsUnit g.det) (o : Kind) (z μ : R)
include hg

lemma T_duo (h : Matrix ι ι R) :
    T D.dual o (duo z 0) (duoVol μ g h) (duoM g h) =
      duoM (T D o z μ g) (dT D o z μ g h) := by
  rw [T, wdata_duo D hg, Raw.T_tangent]
  rfl

lemma dT_duo (h k k' : Matrix ι ι R) :
    dT D.dual o (duo z 0) (duoVol μ g h) (duoM g h) (duoM k k') =
      duoM (dT D o z μ g k) (d2T D o z μ g h k + dT D o z μ g k') := by
  rw [dT, wdata_duo D hg, wjet_duo, Raw.dT_tangent]
  rfl

lemma d2T_duo (h k l k' l' : Matrix ι ι R) :
    d2T D.dual o (duo z 0) (duoVol μ g h) (duoM g h) (duoM k k') (duoM l l') =
      duoM (d2T D o z μ g k l)
        (d3T D o z μ g h k l + d2T D o z μ g k' l + d2T D o z μ g k l') := by
  rw [d2T, wdata_duo D hg, wjet_duo, wjet_duo, Raw.d2T_tangent]
  rfl

lemma p2T_duo (h k l a b c : Matrix ι ι R) :
    p2T D.dual o (duo z 0) (duoVol μ g h) (duoM g h) (duoM k c) (duoM l b) (duoM a 0) =
      duoM (p2T D o z μ g k l a) (p3T D o z μ g h k l a b c) := by
  rw [p2T, wdata_duo D hg, wjet_duo, wjet_duo, wjet_duo, wjet_zero]
  exact Raw.p2T_tangent_p3 ..

lemma dT_duo_const (h k : Matrix ι ι R) :
    dT D.dual o (duo z 0) (duoVol μ g h) (duoM g h) (duoM k 0) =
      duoM (dT D o z μ g k) (d2T D o z μ g h k) := by
  rw [dT, wdata_duo D hg, wjet_duo, wjet_zero]
  exact Raw.dT_tangent_const ..

lemma d2T_duo_const (h k l : Matrix ι ι R) :
    d2T D.dual o (duo z 0) (duoVol μ g h) (duoM g h) (duoM k 0) (duoM l 0) =
      duoM (d2T D o z μ g k l) (d3T D o z μ g h k l) := by
  rw [d2T, wdata_duo D hg, wjet_duo, wjet_duo, wjet_zero]
  exact Raw.d2T_tangent_const ..

lemma J_duo_const (h k : Matrix ι ι R) :
    J D.dual (duo z 0) (duoVol μ g h) (duoM g h) (duoM k 0) =
      duoV (J D z μ g k) (dJ D z μ g h k) := by
  rw [J, wdata_duo D hg, wjet_duo, wjet_zero]
  exact Raw.J_tangent_const ..

lemma W_duo_const (l h k : Matrix ι ι R) :
    W D.dual (duo z 0) (duoVol μ g l) (duoM g l) (duoM h 0) (duoM k 0) =
      duoV (W D z μ g h k) (dW D z μ g l h k) := by
  rw [W, wdata_duo D hg, wjet_duo, wjet_duo, wjet_zero]
  exact Raw.W_tangent_const ..

lemma dW_duo_const (l m h k : Matrix ι ι R) :
    dW D.dual (duo z 0) (duoVol μ g l) (duoM g l) (duoM m 0) (duoM h 0) (duoM k 0) =
      duoV (dW D z μ g m h k) (d2W D z μ g l m h k) := by
  rw [dW, wdata_duo D hg, wjet_duo, wjet_duo, wjet_duo, wjet_zero]
  exact Raw.dW_tangent_const ..

end

/-! ## Scaling

If `z` is a unit with inverse `w`, the physical fields corresponding to
`g`, `μ` are `w ^ 2 • g`, `w ^ 4 * μ`. The scaling factors here are
chosen for dimension four. The formulas relating physical and compact
`T`, `J`, etc., are scaling identities on jets; they don't even require
symmetry of the metric.
-/

variable {z w : R}

section

variable (hz : z * w = 1)
section

include hz

omit [Algebra ℚ R] in
lemma pow_inv (n : ℕ) : z ^ n * w ^ n = 1 := by
  rw [← mul_pow, hz, one_pow]

omit [Algebra ℚ R] in
lemma unit : IsUnit z := ⟨⟨z, w, hz, (mul_comm ..).trans hz⟩, rfl⟩

variable (hg : IsUnit g.det)
include hg

omit [Algebra ℚ R] in
lemma unit_scale : IsUnit (w ^ 2 • g).det := by
  rw [Matrix.det_smul]
  exact (((unit ((mul_comm ..).trans hz)).pow _).pow _).mul hg

omit [Algebra ℚ R] in
lemma inv_scale : (w ^ 2 • g)⁻¹ = z ^ 2 • g⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm, Matrix.nonsing_inv_mul g hg, pow_inv hz, one_smul]

lemma T_scale (o : Kind) (μ : R) :
    w ^ 2 • T D o z μ g = Raw.T o (data D (w ^ 4 * μ) (w ^ 2 • g)) := by
  symm
  rw [data, jet, inv_scale hz hg, D.dm_scale hz, D.ddm_scale hz]
  -- Scaling parameters a=w², b=z², c=w, r=w⁴.
  have h₁ := pow_inv hz 2
  have h₂ := (mul_comm ..).trans h₁
  cases o with
  | ric =>
    simp only [T, Raw.T, pow_succ w 2, show w ^ 4 = w ^ 2 * w ^ 2 from pow_add w 2 2]
    rw [ricci_rescale h₂, smul_add, smul_comm (3 : R)]
    rfl
  | ein =>
    have e := einstein_rescale h₂ w (-3) g g⁻¹ (D.weightOne z g) (D.weightTwo z g)
    rw [h₁, one_mul, ← pow_succ, ← pow_add] at e
    exact e
  | den =>
    have e := density_rescale h₂ w (w ^ 4) (-3) μ g g⁻¹ (D.weightOne z g) (D.weightTwo z g)
    rw [h₁, one_mul, ← pow_succ, ← pow_add, ← pow_mul, show 2*2 = 4 from rfl,
      mul_comm (w^4) (z^4), pow_inv hz, one_mul] at e
    exact e

lemma J_scale (μ : R) (k : Matrix ι ι R) :
    w ^ 3 • J D z μ g k = Raw.J (data D (w ^ 4 * μ) (w ^ 2 • g)) (jet D (w ^ 2 • k)) := by
  change _ = boundary (w ^ 4 * μ) (w ^ 2 • g)⁻¹ (D.dm _) (w ^ 2 • k) (D.dm _)
  rw [inv_scale hz hg, D.dm_scale hz, D.dm_scale hz, pow_succ w 2,
    boundary_rescale ((mul_comm ..).trans (pow_inv hz 2))]
  have : w ^ 4 * z ^ 2 = w ^ 2 := by tensor_ring over ℚ [hz]
  rw [this]
  rfl

lemma duoVol_scale (μ : R) (h : Matrix ι ι R) :
    duo (w ^ 4) 0 * duoVol μ g h =
      duoVol (w ^ 4 * μ) (w ^ 2 • g) (w ^ 2 • h) := by
  rw [duoVol, duoVol, inv_scale hz hg, duo_mul, zero_mul, add_zero,
    Raw.dvol, Raw.dvol, smul_mul_smul_comm, pow_inv hz, one_smul]
  congr 1
  ring

end

section
omit [Fintype ι] [DecidableEq ι] [Algebra ℚ R]

omit [CommRing R] in
lemma duoM_snd {a b c d : Matrix ι ι R} (e : duoM a b = duoM c d) : b = d :=
  congrArg (·.map TrivSqZeroExt.snd) e

omit [CommRing R] in
lemma duoV_snd {a b c d : ι → R} (e : duoV a b = duoV c d) : b = d :=
  congrArg (TrivSqZeroExt.snd ∘ ·) e

lemma duoV_smul (a b : R) (x y : ι → R) :
    duo a b • duoV x y = duoV (a • x) (a • y + b • x) := rfl

end

section
variable (hg : IsUnit g.det)
include hz hg

lemma dT_scale (o : Kind) (μ : R) (h : Matrix ι ι R) :
    w ^ 2 • dT D o z μ g h =
      Raw.dT o (data D (w ^ 4 * μ) (w ^ 2 • g)) (jet D (w ^ 2 • h)) := by
  have e := T_scale D.dual (duo_mul_eq_one hz) (isUnit_det_duoM hg h) o (duoVol μ g h)
  rw [T_duo D hg, duo_pow, duo_pow, duoM_smul, duoM_smul, zero_smul, zero_smul, add_zero, add_zero,
    duoVol_scale hz hg, data_duo D (unit_scale hz hg), Raw.T_tangent] at e
  exact duoM_snd e

lemma dJ_scale (μ : R) (h k : Matrix ι ι R) :
    w ^ 3 • dJ D z μ g h k =
      Raw.dJ (data D (w ^ 4 * μ) (w ^ 2 • g))
        (jet D (w ^ 2 • h)) (jet D (w ^ 2 • k)) := by
  have e := J_scale D.dual (duo_mul_eq_one hz) (isUnit_det_duoM hg h)
    (duoVol μ g h) (duoM k 0)
  simp only [J_duo_const D hg, duo_pow, duoM_smul, duoV_smul, smul_zero, zero_smul, add_zero,
    duoVol_scale hz hg, data_duo D (unit_scale hz hg), jet_duo, jet_zero] at e
  rw [← Raw.constJ, Raw.J_tangent_const] at e
  exact duoV_snd e

lemma W_scale (μ : R) (h k : Matrix ι ι R) :
    w ^ 3 • W D z μ g h k =
      green D (w ^ 4 * μ) (w ^ 2 • g) (w ^ 2 • h) (w ^ 2 • k) := by
  change _ • (dJ D z μ g h k - dJ D z μ g k h) = _
  rw [smul_sub, dJ_scale D hz hg, dJ_scale D hz hg]
  rfl

end

end

lemma dN_scale (hz : z * w = 1) (hg : IsUnit g.det) (μ : R) (h : Matrix ι ι R) :
    w ^ 2 • dT D .ric z μ g h =
      D.linRicci (w ^ 2 • g) (w ^ 2 • h) + (3 : R) • (w ^ 2 • h) :=
  (dT_scale D hz hg ..).trans (Raw.dN_eq ..)

lemma dB_scale (hz : z * w = 1) (hg : IsUnit g.det) (μ : R) (h : Matrix ι ι R) :
    w ^ 2 • dT D .ein z μ g h = D.linEinstein (-3) (w ^ 2 • g) (w ^ 2 • h) :=
  (dT_scale D hz hg ..).trans (Raw.dB_eq ..)

lemma dS_scale (hz : z * w = 1) (hg : IsMetric g) (μ : R) (h : Matrix ι ι R) :
    w ^ 2 • dT D .den z μ g h =
      D.linDensity (-3) (w ^ 4 * μ) (w ^ 2 • g) (w ^ 2 • h) :=
  (dT_scale D hz hg.isUnit_det ..).trans
    (Raw.dS_eq _ _ (hg.isSymm.smul _).inv)

/-! ## The Green current

The antisymmetrized second derivative of the Lagrangian is zero.
We see this by interchanging two dual parameters.
-/

section

omit [DecidableEq ι] in
lemma mixed_symm (s : Raw.State ι R) (h k : Raw.MJ ι R)
    (f : Raw.State ι R[ε][ε] → R[ε][ε])
    (hf : ∀ t, Raw.swap (f t) = f (Raw.mapState Raw.swap t)) :
    (f (Raw.tangent (Raw.tangent s h) (Raw.constJ k))).snd.snd =
      (f (Raw.tangent (Raw.tangent s k) (Raw.constJ h))).snd.snd := by
  rw [← Raw.swap_tangent _ h k, ← hf]
  rfl

private def lag (Λ : R) (s : Raw.State ι R) : R :=
  lagr Λ s.2.2 s.2.1 s.1.2.1 s.1.2.2

private lemma lag_var (hg : IsMetric g) (Λ μ : R) (k : Matrix ι ι R) :
    (lag (duo Λ 0) (Raw.tangent (data D μ g) (jet D k))).snd =
      D.linLagr Λ μ g k := by
  rw [← data_duo D hg.isUnit_det, duoVol_eq hg]
  exact congrArg TrivSqZeroExt.snd (D.lagr_duo Λ μ hg.isUnit_det k)

omit [DecidableEq ι] in
lemma div_duo (X Y : ι → R) :
    D.dual.div (duoV X Y) = duo (D.div X) (D.div Y) := by
  simp only [CoordD.div, duoV, D.dual_duo, sum_duo]

omit [DecidableEq ι] in
lemma div_sub (X Y : ι → R) : D.div (X - Y) = D.div X - D.div Y := by
  simp only [CoordD.div, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

lemma volume_dual {μ : R} (hg : IsMetric g) (hμ : D.IsVolume g μ)
    (h : Matrix ι ι R) :
    D.dual.IsVolume (duoM g h) (duoVol μ g h) := by
  rw [duoVol_eq hg]
  exact hμ.dual hg h

omit [Fintype ι] [DecidableEq ι] in
lemma jet_duo_zero (k : Matrix ι ι R) : jet D.dual (duoM k 0) = Raw.constJ (jet D k) := by
  rw [jet_duo, jet_zero]
  rfl

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ R] in
lemma duoSym {h : Matrix ι ι R} (hh : h.IsSymm) : (duoM h 0).IsSymm :=
  duoM_isSymm hh rfl

lemma boundary_duo (hg : IsUnit g.det) (μ : R) (h k : Matrix ι ι R) :
    D.dual.boundary (duoVol μ g h) (duoM g h) (duoM k 0) =
      duoV (D.boundary μ g k) (Raw.dJ (data D μ g) (jet D h) (jet D k)) := by
  change Raw.J (data D.dual (duoVol μ g h) (duoM g h)) (jet D.dual (duoM k 0)) = _
  rw [data_duo D hg, jet_duo_zero, Raw.J_tangent_const]
  rfl

variable [EE.Theory] (Λ : R) {μ : R} (hg : IsMetric g) (hμ : D.IsVolume g μ)
  {h k : Matrix ι ι R} (hh : h.IsSymm) (hk : k.IsSymm)
include hg hμ hh hk

private lemma lag_second :
    (lag (duo (duo Λ 0) 0) (Raw.tangent (Raw.tangent (data D μ g) (jet D h))
       (Raw.constJ (jet D k)))).snd.snd =
      pair (D.linDensity Λ μ g h) k +
      D.div (Raw.dJ (data D μ g) (jet D h) (jet D k)) := by
  rw [← data_duo D hg.isUnit_det, ← jet_duo_zero, lag_var D.dual (hg.duo hh),
    (D.dual.facts (hg.duo hh)).first_variation _ (volume_dual D hg hμ h) (duoSym hk),
    boundary_duo D hg.isUnit_det, div_duo, duoVol_eq hg, D.density_duo _ _ hg.isUnit_det,
    pair_duo, pair_zero, zero_add]
  rfl

theorem green_identity :
    D.div (green D μ g h k) =
      pair (D.linDensity Λ μ g k) h - pair (D.linDensity Λ μ g h) k := by
  have e := mixed_symm (data D μ g) (jet D h) (jet D k) (lag (duo (duo Λ 0) 0))
    (fun _ => map_lagr ..)
  rw [lag_second D Λ hg hμ hh hk, lag_second D Λ hg hμ hk hh] at e
  rw [green, Raw.W, div_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm ..).trans e)

end

/-! ## Compact Green identity -/

omit [DecidableEq ι] in
lemma divW_cube (z : R) (V : ι → R) :
    divW D z (z ^ 3 • V) = z ^ 4 * D.div V := by
  simp only [divW, dotProduct, CoordD.div, CoordD.ds, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, Derivation.leibniz_pow]
  norm_num
  tensor_ring over ℚ

omit [DecidableEq ι] in
lemma divW_duo (z : R) (V V' : ι → R) :
    divW D.dual (duo z 0) (duoV V V') =
      duo (divW D z V) (divW D z V') := by
  rw [divW, div_duo, ds_duo]
  have : (3 : R[ε]) = duo 3 0 := rfl
  simp only [dotProduct, duoV, Pi.zero_apply, duo_mul, zero_mul, add_zero, sum_duo, this]
  rfl

/-!
Use `Context` for a metric over a differential algebra with invertible
defining function, and with a compatible volume.
-/

structure Context (D : CoordD ι R) (z w μ : R) (g : Matrix ι ι R) : Prop where
  hd : Fintype.card ι = 4
  inv : z * w = 1
  met : IsMetric g
  vol : D.IsVolume g μ

namespace Context
variable {D} {μ : R} (c : Context D z w μ g)
include c

lemma det : IsUnit g.det := c.met.isUnit_det

lemma unit_w : IsUnit w := unit ((mul_comm ..).trans c.inv)

variable {h k l m : Matrix ι ι R}

lemma tangent (hh : h.IsSymm) :
    Context D.dual (duo z 0) (duo w 0) (duoVol μ g h) (duoM g h) :=
  ⟨c.hd, duo_mul_eq_one c.inv, c.met.duo hh, volume_dual D c.met c.vol h⟩

variable [EE.Theory]

lemma met_scale : IsMetric (w ^ 2 • g) :=
  (D.scaleFacts c.met c.inv).isMetric

lemma vol_scale : D.IsVolume (w ^ 2 • g) (w ^ 4 * μ) := by
  rw [← c.hd]
  exact (D.scaleFacts c.met c.inv).isVolume c.vol

theorem ward (hh : h.IsSymm) (hk : k.IsSymm) :
    divW D z (W D z μ g h k) =
      pair (dT D .den z μ g k) h - pair (dT D .den z μ g h) k := by
  rw [← one_smul R (W D z μ g h k), ← pow_inv c.inv 3, mul_smul, divW_cube, W_scale D c.inv c.det,
    green_identity D (-3) c.met_scale c.vol_scale (hh.smul _) (hk.smul _),
    ← dS_scale D c.inv c.met, ← dS_scale D c.inv c.met]
  simp only [smul_pair, pair_smul]
  tensor_ring over ℚ [c.inv]

theorem ward1 (hl : l.IsSymm) (hh : h.IsSymm) (hk : k.IsSymm) :
    divW D z (dW D z μ g l h k) =
      pair (d2T D .den z μ g l k) h - pair (d2T D .den z μ g l h) k := by
  have e := (c.tangent hl).ward (duoSym hh) (duoSym hk)
  simp only [W_duo_const D c.det, dT_duo_const D c.det, divW_duo, pair_duo,
    pair_zero, zero_add] at e
  exact congrArg TrivSqZeroExt.snd e

theorem ward2 (hl : l.IsSymm) (hm : m.IsSymm) (hh : h.IsSymm) (hk : k.IsSymm) :
    divW D z (d2W D z μ g l m h k) =
      pair (d3T D .den z μ g l m k) h - pair (d3T D .den z μ g l m h) k := by
  have e := (c.tangent hl).ward1 (duoSym hm) (duoSym hh) (duoSym hk)
  simp only [dW_duo_const D c.det, d2T_duo_const D c.det, divW_duo, pair_duo,
    pair_zero, zero_add] at e
  exact congrArg TrivSqZeroExt.snd e

end Context

/-! ## Regular statements, valid up to the wall -/

section

variable {H : Matrix ι ι R}

lemma divB_pow (hH : H.IsSymm) (n : ℕ) :
    divB D z g (z ^ n • H) =
      z ^ n • (divB D z g H + (n : R) • (H *ᵥ D.ds z)) := by
  cases n with
  | zero => simp
  | succ n =>
    funext i
    plain simp only [divB, CoordD.divDen, divDen, Pi.smul_apply, Pi.add_apply, pair_smul,
      CoordD.dm_apply, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz,
      Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, Matrix.mulVec, dotProduct,
      CoordD.ds]
    rw [pow_succ]
    tensor_ring over ℚ [hH.apply]

lemma divC_pow (hg : IsMetric g) (hH : H.IsSymm) (n : ℕ) :
    divC D z g (z ^ n • H) =
      z ^ n • (divC D z g H + (n : R) • (H *ᵥ (g⁻¹ *ᵥ D.ds z))) := by
  cases n with
  | zero => simp
  | succ n =>
    funext i
    plain simp only [divC, CoordD.divCov, divCov, nabla, Matrix.of_apply,
      Pi.smul_apply, Pi.add_apply, pair_smul,
      CoordD.dm_apply, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz,
      Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, Matrix.mulVec, dotProduct,
      CoordD.ds]
    rw [pow_succ]
    tensor_ring over ℚ [hH.apply, hg.inv_isSymm.apply]

variable [EE.Theory] (hg : IsMetric g)
include hg

lemma divB_raise {μ : R} (hμ : D.IsVolume g μ) :
    divB D z g (μ • raise g⁻¹ H) = μ • (g⁻¹ *ᵥ divC D z g H) := by
  have hr : pair g (raise g⁻¹ H) = pair g⁻¹ H := by
    plain simp only [pair, raise, Matrix.mul_apply]
    tensor_ring over ℚ [hg.inv_mul', hg.inv_isSymm.apply, hg.isSymm.apply]
  rw [divB, divC, (D.facts hg).divDen_raise hμ, pair_smul, hr,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add,
    smul_comm z, mul_smul]

variable (o : Kind) (z μ : R) {h k l : Matrix ι ι R}

lemma symm_T : (T D o z μ g).IsSymm := by
  have hs := ((D.isMetricJet hg).weightFacts z (D.ds z) (D.dds_isSymm z)).isMetricJet
  have hi := hg.inv_isSymm
  cases o with
  | ric => exact (hs.ricci_isSymm hi).add (hg.isSymm.smul _)
  | ein => exact hs.einstein_isSymm hi _
  | den => exact hs.density_isSymm hi _ _

lemma symm_dT (hh : h.IsSymm) : (dT D o z μ g h).IsSymm := by
  have e := symm_T D.dual (hg.duo hh) o (duo z 0) (duoVol μ g h)
  rw [T_duo D hg.isUnit_det] at e
  exact e.map TrivSqZeroExt.snd

lemma symm_d2T (hh : h.IsSymm) (hk : k.IsSymm) : (d2T D o z μ g h k).IsSymm := by
  have e := symm_dT D.dual (hg.duo hh) o (duo z 0) (duoVol μ g h) (duoSym hk)
  rw [dT_duo_const D hg.isUnit_det] at e
  exact e.map TrivSqZeroExt.snd

lemma symm_d3T (hh : h.IsSymm) (hk : k.IsSymm) (hl : l.IsSymm) :
    (d3T D o z μ g h k l).IsSymm := by
  have e := symm_d2T D.dual (hg.duo hh) o (duo z 0) (duoVol μ g h) (duoSym hk) (duoSym hl)
  rw [d2T_duo_const D hg.isUnit_det] at e
  exact e.map TrivSqZeroExt.snd

end

/-! ## Bianchi and descendant conservation laws

These can all be proved from the order-zero identity, because it
still applies over dual numbers (including for the density version:
the lifted volume is compatible in this setting too). For instance,
for order three apply order two over the dual numbers: the assumptions
lift by the hypotheses at orders one and two, and on taking tangent
part of the conclusion, we only need consider the simple differentiation
of balance on a field with zero base value. That tangent part gives
balance of the next obstruction (`p3T`).
-/

omit [Fintype ι] [DecidableEq ι] in
lemma const_neg_three : D.IsConst (-3) := by
  intro i
  rw [show (3 : R) = 1+1+1 by ring]
  simp

namespace Context

variable {D} {μ : R} (c : Context D z w μ g) [EE.Theory]
include c

lemma balance_cov {H : Matrix ι ι R} (hH : H.IsSymm) :
    balance D .ein z g H = z • D.divCov (w ^ 2 • g) (w ^ 2 • H) := by
  have sf := D.scaleFacts c.met c.inv
  have e := divCov_rescale (D.ds z) (D.dm g) (D.dm H) c.inv c.met hH
  rw [c.hd, Nat.cast_ofNat] at e
  rw [CoordD.divCov, sf.inv_scale, sf.christ_scale, D.dm_scale c.inv]
  exact e.symm

lemma balance_den {H : Matrix ι ι R} (hH : H.IsSymm) :
    balance D .den z g H = z ^ 3 • D.divDen (w ^ 2 • g) (w ^ 2 • H) := by
  rw [CoordD.divDen, (D.scaleFacts c.met c.inv).christ_scale, D.dm_scale c.inv]
  exact (divDen_rescale (D.ds z) (D.dm g) (D.dm H) c.inv c.met hH).symm

theorem conserve (o : Kind) : balance D o z g (T D o z μ g) = 0 := by
  have hs := symm_T D c.met o z μ
  have hx := T_scale D c.inv c.det o μ
  have fp := D.facts c.met_scale
  cases o with
  | ric => rfl
  | ein =>
    change _ = D.einstein (-3) (w ^ 2 • g) at hx
    rw [c.balance_cov hs, hx, fp.divCov_einstein (const_neg_three D), smul_zero]
  | den =>
    change _ = D.density (-3) (w ^ 4 * μ) (w ^ 2 • g) at hx
    rw [c.balance_den hs, hx, fp.divDen_density (const_neg_three D) c.vol_scale, smul_zero]

end Context

section

variable (hg : IsUnit g.det) (h H : Matrix ι ι R)
include hg

private lemma divCov_duo :
    D.dual.divCov (duoM g h) (duoM 0 H) = duoV 0 (D.divCov g H) := by
  have hz : D.dm 0 = 0 := by ext; simp [CoordD.dm_apply]
  funext i
  plain simp only [CoordD.divCov, divCov, nabla, D.dm_duoM, hz, D.christ_duo hg, inv_duoM hg,
    Matrix.of_apply, duoM_apply, duoV, duo_add, duo_sub, duo_mul, sum_duo,
    Matrix.zero_apply, Pi.zero_apply, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]

private lemma divDen_duo :
    D.dual.divDen (duoM g h) (duoM 0 H) = duoV 0 (D.divDen g H) := by
  have hz : D.dm 0 = 0 := by ext; simp [CoordD.dm_apply]
  funext i
  simp only [CoordD.divDen, divDen, D.dm_duoM, hz, D.christ_duo hg,
    duoM_apply, duoV, duo_add, duo_mul, sum_duo, Matrix.zero_apply, Pi.zero_apply,
    mul_zero, add_zero, Finset.sum_const_zero]

lemma balance_duo (o : Kind) :
    balance D.dual o (duo z 0) (duoM g h) (duoM 0 H) =
      duoV 0 (balance D o z g H) := by
  have : (4 : R[ε]) = duo 4 0 := rfl
  cases o
  · rfl
  all_goals
    funext i
    plain simp only [balance, divC, divB, divCov_duo D hg, divDen_duo D hg,
      ds_duo, inv_duoM hg, pair_duo, pair_zero, this, Matrix.mulVec, dotProduct,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, duoV, duoM_apply,
      duo_mul, duo_add, duo_sub, sum_duo, Pi.zero_apply, Matrix.zero_apply, zero_mul, mul_zero,
      zero_add, add_zero, sub_zero, Finset.sum_const_zero]

end

namespace Context

variable {D} {μ : R} (c : Context D z w μ g)
include c

private lemma dT_tangent (o : Kind) (h k r : Matrix ι ι R) :
    dT D.dual o (duo z 0) (duoVol μ g h) (duoM g h) (duoM k r) =
      duoM (dT D o z μ g k) (p2T D o z μ g h k r) :=
  dT_duo D c.det o z μ h k r

variable [EE.Theory] {o : Kind} {h k l a b r : Matrix ι ι R}

theorem conserve1 (hh : h.IsSymm) (e : T D o z μ g = 0) :
    balance D o z g (dT D o z μ g h) = 0 := by
  have ht := (c.tangent hh).conserve o
  rw [T_duo D c.det, e, balance_duo D c.det] at ht
  exact duoV_snd ht

theorem conserve2 (hh : h.IsSymm) (hk : k.IsSymm) (hr : r.IsSymm)
    (e : T D o z μ g = 0)
    (eh : dT D o z μ g h = 0) (ek : dT D o z μ g k = 0) :
    balance D o z g (p2T D o z μ g h k r) = 0 := by
  have ht := (c.tangent hh).conserve1 (o := o) (duoM_isSymm hk hr)
    (by rw [T_duo D c.det, e, eh, duoM_zero])
  rw [c.dT_tangent, ek, balance_duo D c.det] at ht
  exact duoV_snd ht

theorem conserve3 (hh : h.IsSymm) (hk : k.IsSymm) (hl : l.IsSymm)
    (ha : a.IsSymm) (hb : b.IsSymm) (hr : r.IsSymm)
    (e : T D o z μ g = 0)
    (eh : dT D o z μ g h = 0) (ek : dT D o z μ g k = 0)
    (el : dT D o z μ g l = 0)
    (ehk : p2T D o z μ g h k r = 0) (ehl : p2T D o z μ g h l b = 0)
    (ekl : p2T D o z μ g k l a = 0) :
    balance D o z g (p3T D o z μ g h k l a b r) = 0 := by
  have ht := (c.tangent hh).conserve2 (o := o) (duoM_isSymm hk hr) (duoM_isSymm hl hb)
    (duoSym ha) (by rw [T_duo D c.det, e, eh, duoM_zero])
    (by rw [c.dT_tangent, ek, ehk, duoM_zero]) (by rw [c.dT_tangent, el, ehl, duoM_zero])
  rw [p2T_duo D c.det, ekl, balance_duo D c.det] at ht
  exact duoV_snd ht

end Context

/-! ## Lie variations -/

variable {a : R} {X : ι → R}

omit [DecidableEq ι] in
lemma transport_pair (H h : Matrix ι ι R) :
    pair (wLie D .den X a H) h + pair H (wLie D .ric X a h) =
      D.div (pair H h • X) - 4 * a * pair H h := by
  plain simp only [pair, wLie, CoordD.lieCov, CoordD.lieDen, lieCov, lieDen, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, CoordD.div, Pi.smul_apply, smul_eq_mul, map_sum,
    Derivation.leibniz, CoordD.dm_apply, CoordD.dv_apply]
  tensor_ring over ℚ

section
omit [DecidableEq ι]

lemma lieCov_scale (hz : z * w = 1) (hr : X ⬝ᵥ D.ds z = z * a) (h : Matrix ι ι R) :
    D.lieCov X (w ^ 2 • h) = w ^ 2 • wLie D .ric X a h := by
  unfold dotProduct at hr
  ext
  plain simp only [CoordD.lieCov, D.dm_scale hz, lieCov, Matrix.of_apply, CoordD.weightOne,
    weightOne, wLie, Matrix.smul_apply, Matrix.sub_apply, Pi.smul_apply]
  tensor_ring over ℚ [hz, hr]

lemma lieDen_scale (hz : z * w = 1) (hr : X ⬝ᵥ D.ds z = z * a) (h : Matrix ι ι R) :
    D.lieDen X (w ^ 2 • h) = w ^ 2 • wLie D .den X a h := by
  unfold dotProduct at hr
  ext
  plain simp only [CoordD.lieDen, D.dm_scale hz, lieDen, Matrix.of_apply, CoordD.weightOne,
    weightOne, wLie, Matrix.smul_apply, Matrix.sub_apply, Pi.smul_apply]
  tensor_ring over ℚ [hz, hr]

lemma rate_duo (hr : X ⬝ᵥ D.ds z = z * a) :
    duoV X 0 ⬝ᵥ D.dual.ds (duo z 0) = duo z 0 * duo a 0 := by
  unfold dotProduct at hr ⊢
  simp only [ds_duo, duoV, Pi.zero_apply, duo_mul, zero_mul, mul_zero, add_zero, sum_duo,
    Finset.sum_const_zero, hr]

lemma wLie_duo (o : Kind) (X : ι → R) (a : R) (g h : Matrix ι ι R) :
    wLie D.dual o (duoV X 0) (duo a 0) (duoM g h) =
      duoM (wLie D o X a g) (wLie D o X a h) := by
  refine Matrix.ext fun i j => ?_
  cases o
  all_goals
    plain simp only [wLie, CoordD.lieCov, CoordD.lieDen, lieCov, lieDen,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, two_duo,
      CoordD.dv_apply, CoordD.dm_apply, duoV, duoM_apply, Pi.zero_apply, D.dual_duo, map_zero,
      duo_mul, duo_add, duo_sub, sum_duo, zero_mul, mul_zero, add_zero]

lemma wLie_zero (o : Kind) (X : ι → R) (a : R) :
    wLie D o X a 0 = 0 := by
  cases o <;> ext <;>
    simp [wLie, CoordD.lieCov, CoordD.lieDen, lieCov, lieDen, CoordD.dm_apply]

lemma wLie_duo_zero (o : Kind) (X : ι → R) (a : R) (g : Matrix ι ι R) :
    wLie D.dual o (duoV X 0) (duo a 0) (duoM g 0) = duoM (wLie D o X a g) 0 := by
  rw [wLie_duo, wLie_zero]

end

omit [DecidableEq ι] in
private lemma d3T_top (o : Kind) (s : Raw.State ι R) (h k l m : Raw.MJ ι R) :
    Raw.d3T o (Raw.tangent s m) (Raw.duoJ 0 h) (Raw.duoJ k 0) (Raw.duoJ l 0) =
      duoM 0 (Raw.d3T o s h k l) := by
  have e : Raw.duoJ 0 h = duo (0 : R) 1 • Raw.constJ h := by
    rw [Raw.constJ, Raw.duoJ_smul, zero_smul, one_smul, zero_smul, zero_add]
  let v := Raw.d3T o (Raw.tangent s m) (Raw.constJ h) (Raw.duoJ k 0) (Raw.duoJ l 0)
  have hv : v.map Raw.base = Raw.d3T o s h k l :=
    Raw.map_d3T Raw.base o (Raw.tangent s m) (Raw.constJ h) (Raw.duoJ k 0) (Raw.duoJ l 0)
  rw [e, ← hv]
  refine ((Raw.d3T_linear1 ..).map_smul ..).trans ?_
  change duo (0 : R) 1 • v = _
  have f : v = duoM (v.map Raw.base) (v.map TrivSqZeroExt.snd) := rfl
  conv_lhs => rhs; rw [f]
  rw [duoM_smul, zero_smul, zero_smul, one_smul, zero_add]

lemma d3T_duo_nil (hg : IsUnit g.det) (o : Kind) (z μ : R) (h k l m : Matrix ι ι R) :
    d3T D.dual o (duo z 0) (duoVol μ g m) (duoM g m) (duoM 0 h) (duoM k 0) (duoM l 0) =
      duoM 0 (d3T D o z μ g h k l) := by
  simp only [d3T, wdata_duo D hg, wjet_duo, wjet_zero, d3T_top]

namespace Context
variable [EE.Theory] {D} {μ : R} (c : Context D z w μ g) (hr : X ⬝ᵥ D.ds z = z * a)
include c hr

lemma gauge_pair {H : Matrix ι ι R} (hH : H.IsSymm) :
    pair H (wLie D .ric X a g) =
      2 * (D.div (H *ᵥ (g *ᵥ X)) - w * (divB D z g H ⬝ᵥ (g *ᵥ X))) := by
  rw [wLie, pair_sub, pair_smul, (D.facts c.met).pair_lieCov hH,
    divB, add_dotProduct, smul_dotProduct, smul_dotProduct, pair_comm H]
  have e : (g⁻¹ *ᵥ D.ds z) ⬝ᵥ (g *ᵥ X) = z * a := by
    rw [← hr]
    simp only [Matrix.mulVec, dotProduct]
    tensor_ring over ℚ [c.met.inv_mul', c.met.inv_isSymm.apply]
  rw [e]
  tensor_ring! over ℚ [c.inv]

omit c hr [EE.Theory] [DecidableEq ι] in
private lemma lie_ric (D : CoordD ι R) (X : ι → R) (A B : Matrix ι ι R) :
    D.lieCov X (A + (3 : R) • B) = D.lieCov X A + (3 : R) • D.lieCov X B := by
  rw [show (3 : R) = 1 + 1 + 1 by ring]
  simp only [add_smul, one_smul]
  ext
  plain simp only [CoordD.lieCov, lieCov, CoordD.dm_apply, Matrix.of_apply, Matrix.add_apply,
    map_add]
  tensor_ring over ℚ

theorem lie_T (o : Kind) :
    wLie D o X a (T D o z μ g) =
      dT D o z μ g (wLie D .ric X a g) := by
  have f := D.facts c.met_scale
  apply (c.unit_w.pow 2).smul_left_cancel.mp
  cases o with
  | ric =>
    rw [dN_scale D c.inv c.det, ← lieCov_scale D c.inv hr, ← lieCov_scale D c.inv hr,
      f.linRicci_lie, T_scale D c.inv c.det]
    exact lie_ric D X (D.ricci _) _
  | ein =>
    change _ • wLie D .ric X a (T D .ein z μ g) = _
    rw [dB_scale D c.inv c.det, ← lieCov_scale D c.inv hr, ← lieCov_scale D c.inv hr,
      f.linEinstein_lie (const_neg_three D), T_scale D c.inv c.det]
    rfl
  | den =>
    rw [dS_scale D c.inv c.met, ← lieDen_scale D c.inv hr, ← lieCov_scale D c.inv hr,
      f.linDensity_lie (const_neg_three D) c.vol_scale, T_scale D c.inv c.det]
    rfl

variable (o : Kind) {h k l : Matrix ι ι R}

theorem lie_dT (hh : h.IsSymm) :
    wLie D o X a (dT D o z μ g h) =
      d2T D o z μ g (wLie D .ric X a g) h +
      dT D o z μ g (wLie D .ric X a h) := by
  have e := (c.tangent hh).lie_T (rate_duo D hr) o
  rw [T_duo D c.det, wLie_duo, wLie_duo, dT_duo D c.det] at e
  rw [duoM_snd e]
  exact congrArg (· + _) (Raw.d2T_comm ..)

theorem lie_d2T (hh : h.IsSymm) (hk : k.IsSymm) :
    wLie D o X a (d2T D o z μ g h k) =
      d3T D o z μ g (wLie D .ric X a g) h k +
      d2T D o z μ g (wLie D .ric X a h) k +
      d2T D o z μ g h (wLie D .ric X a k) := by
  have e := (c.tangent hh).lie_dT (rate_duo D hr) o (duoSym hk)
  rw [dT_duo_const D c.det, wLie_duo, wLie_duo_zero, wLie_duo,
    dT_duo_const D c.det, d2T_duo D c.det, duoM_add] at e
  have hz : d2T D o z μ g (wLie D .ric X a g) 0 = 0 := by
    rw [d2T, wjet_zero]
    exact (Raw.d2T_linear2 ..).map_zero
  rw [duoM_snd e, hz, add_zero]
  exact congrArg (fun M => M + _ + _) (Raw.d3T_comm12 ..)

theorem lie_d3T (hh : h.IsSymm) (hk : k.IsSymm) (hl : l.IsSymm)
    (hz : wLie D .ric X a g = 0) :
    wLie D o X a (d3T D o z μ g h k l) =
      d3T D o z μ g (wLie D .ric X a h) k l +
      d3T D o z μ g h (wLie D .ric X a k) l +
      d3T D o z μ g h k (wLie D .ric X a l) := by
  have e := (c.tangent hh).lie_d2T (rate_duo D hr) o (duoSym hk) (duoSym hl)
  rw [wLie_duo_zero, wLie_duo_zero, d2T_duo_const D c.det, wLie_duo, wLie_duo, hz,
    d3T_duo_nil D c.det, d2T_duo_const D c.det, d2T_duo_const D c.det, duoM_add, duoM_add] at e
  exact duoM_snd e

end Context
end Formal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction
