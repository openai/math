module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.SlabFGSheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFGWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
Computations at the level of fields, then transport and estimates.

# Ray identities

We give transport formulas in terms of Lie derivatives and the expansion
of the *compact* metric. These are for a null phase gradient, both
divergence on the residual slots and the light-light / light-transverse
Einstein variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith TensorLinear

section

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

open Filter Cal EE.Spot
open EE (sym)

abbrev Tone := KV 4 → K
abbrev Vec := KV 4 → KV 4

/-- Divergence of a covector. -/
def expansion (g : Field4) (u : Vec) (x : KV 4) : K :=
  ∑ i, ∑ j, (g x)⁻¹ i j * nablaCov g u x i j

def drive (L : Vec) (a : Tone) (x : KV 4) : K :=
  ∑ i, L x i * D i a x

def blow (L : Vec) (θ a : Tone) (x : KV 4) : K :=
  drive L a x + θ x * a x

def breeze (L : Vec) (θ : Tone) (u : Vec) (x : KV 4) : KV 4 :=
  (Jac u x *ᵥ L x + (Jac L x)ᵀ *ᵥ u x) + θ x • u x

def bracket (L Y : Vec) (x : KV 4) : KV 4 :=
  Jac Y x *ᵥ L x - Jac L x *ᵥ Y x

structure RayAt (g : Field4) (l L : Vec) (θ : Tone) (x : KV 4) : Prop where
  metric : IsMetricAt g x
  form : niceV l x
  ray : niceV L x
  closed : ∀ᶠ y in hood x, ∀ i j, dv l y i j = dv l y j i
  dual : ∀ᶠ y in hood x, g y *ᵥ L y = l y
  null : ∀ᶠ y in hood x, l y ⬝ᵥ L y = 0
  theta : expansion g l =ᶠ[hood x] θ

variable [Tools]
variable {g h : Field4} {l L Y c u v : Vec} {θ a b z' : Tone} {x : KV 4}

theorem pair_drive (L : Vec) (θ : Tone) (hu : niceV u x) (hY : niceV Y x) :
    blow L θ (fun y => u y ⬝ᵥ Y y) x =
      breeze L θ u x ⬝ᵥ Y x + u x ⬝ᵥ bracket L Y x := by
  tensor_linear unfolding [blow, drive, breeze, bracket, Jac, dv] [D_dotProduct hu hY]

theorem pair_self (θ : Tone) (hu : niceV u x) (hL : niceV L x) :
    blow L θ (fun y => u y ⬝ᵥ L y) x =
      breeze L θ u x ⬝ᵥ L x := by
  rw [pair_drive _ _ hu hL, bracket, sub_self, dotProduct_zero, add_zero]

theorem drive_congr (L : Vec) (ha : nice a x) (e : a =ᶠ[hood x] b) :
    drive L a x = drive L b x := by
  unfold drive; simp only [D_congr ha e]

theorem blow_congr (L : Vec) (θ : Tone) (ha : nice a x) (e : a =ᶠ[hood x] b) :
    blow L θ a x = blow L θ b x := by
  rw [blow, drive_congr L ha e, hood_self e]; rfl

theorem blow_sub (L : Vec) (θ : Tone) (ha : nice a x) (hb : nice b x) :
    blow L θ (fun y => a y - b y) x = blow L θ a x - blow L θ b x := by
  tensor_linear unfolding [blow, drive] [D_sub ha hb]

theorem drive_mul (L : Vec) (ha : nice a x) (hb : nice b x) :
    drive L (fun y => a y * b y) x = drive L a x * b x + a x * drive L b x := by
  tensor_linear unfolding [drive] [D_mul ha hb]

theorem drive_sq (L : Vec) (ha : nice a x) :
    drive L (fun y => a y ^ 2) x = 2 * a x * drive L a x := by
  simp only [sq, drive_mul L ha ha]; karith

theorem breeze_smul (L : Vec) (θ : Tone) (ha : nice a x) (hu : niceV u x) :
    breeze L θ (fun y => a y • u y) x =
      drive L a x • u x + a x • breeze L θ u x := by
  tensor_linear unfolding [breeze, Jac, dv, drive] [dv_smul ha hu]

theorem bracket_self (hL : niceV L x) (ha : nice a x) :
    bracket L (fun y => a y • L y) x = drive L a x • L x := by
  tensor_linear unfolding [bracket, Jac, dv, drive] [dv_smul ha hL]

theorem breeze_add (L : Vec) (θ : Tone) (hu : niceV u x) (hv : niceV v x) :
    breeze L θ (fun y => u y + v y) x =
      breeze L θ u x + breeze L θ v x := by
  tensor_linear unfolding [breeze, Jac, dv] [dv_add hu hv]

theorem expansion_add (g : Field4) (hu : niceV u x) (hv : niceV v x) :
    expansion g (fun y => u y + v y) x =
      expansion g u x + expansion g v x := by
  tensor_linear unfolding [expansion, nablaCov, EE.nablaCov] [dv_add hu hv]

theorem breeze_sub (L : Vec) (θ : Tone) (hu : niceV u x) (hv : niceV v x) :
    breeze L θ (fun y => u y - v y) x =
      breeze L θ u x - breeze L θ v x := by
  tensor_linear unfolding [breeze, Jac, dv] [dv_sub hu hv]

theorem expansion_sub (g : Field4) (hu : niceV u x) (hv : niceV v x) :
    expansion g (fun y => u y - v y) x =
      expansion g u x - expansion g v x := by
  tensor_linear unfolding [expansion, nablaCov, EE.nablaCov] [dv_sub hu hv]

theorem nice_drive (hL : niceV L x) (ha : nice a x) :
    nice (drive L a) x :=
  nice_sum fun i => (hL i).mul (ha.diff i)

theorem nice_jac (hu : niceV u x) : niceM (Jac u) x :=
  fun i j => (hu i).diff j

theorem nice_bracket (hL : niceV L x) (hY : niceV Y x) :
    niceV (bracket L Y) x :=
  .sub ((nice_jac hY).mulVec hL) ((nice_jac hL).mulVec hY)

omit [Tools] in
theorem sym_symm (v w : KV 4) : (sym v w).IsSymm := by
  unfold Matrix.IsSymm; tensor_linear unfolding [sym]

theorem nice_sym (hu : niceV u x) (hv : niceV v x) :
    niceM (fun y => sym (u y) (v y)) x :=
  fun i j => ((hu i).mul (hv j)).add ((hv i).mul (hu j))

theorem dm_sym (hu : niceV u x) (hv : niceV v x) (i) :
    dm (fun y => sym (u y) (v y)) x i = sym (dv u x i) (v x) + sym (u x) (dv v x i) := by
  ext j k
  simp only [dm_apply, sym, Matrix.of_apply, D_add ((hu _).mul (hv _)) ((hv _).mul (hu _)),
    D_mul (hu _) (hv _), D_mul (hv _) (hu _), Matrix.add_apply, dv_apply]
  karith

theorem torsionfree (hg : IsMetricAt g x) (i j k) :
    christ g x i j k = christ g x i k j := by
  tensor_linear unfolding [christ, EE.christ]
    [fun a => (dm_isSymm hg.nice hg.eventually_isSymm a).eq]

theorem compatible_metric (hg : IsMetricAt g x) (i j k) :
    dm g x i j k =
      ∑ t, (christ g x t i j * g x t k + christ g x t i k * g x j t) := by
  tensor_linear over ℚ unfolding [christ, EE.christ, EE.half]
    [hg.isSymm.eq, hg.isMetric.mul_inv,
      fun a => (dm_isSymm hg.nice hg.eventually_isSymm a).eq]

theorem nabla_mulVec (hg : IsMetricAt g x) (hY : niceV Y x)
    (dual : (fun y => g y *ᵥ Y y) =ᶠ[hood x] c) (i) :
    nablaCov g c x i = g x *ᵥ nablaVec g Y x i := by
  tensor_linear unfolding [nablaCov, EE.nablaCov, nablaVec, EE.nablaVec]
    [(dv_congr (hg.nice.mulVec hY) dual).symm, (hood_self dual).symm,
      dv_mulVec hg.nice hY, compatible_metric hg]

omit [Tools] in
theorem bracket_nabla (hg : ∀ i j k, christ g x i j k = christ g x i k j) (L Y : Vec) (i) :
    bracket L Y x i =
      ∑ j, (nablaVec g Y x j i * L x j - nablaVec g L x j i * Y x j) := by
  tensor_linear unfolding [bracket, Jac, nablaVec, EE.nablaVec, dv] [hg]

theorem nabla_dot_zero (g : Field4) (hu : niceV u x) (hY : niceV Y x)
    (e : ∀ᶠ y in hood x, u y ⬝ᵥ Y y = 0) (i) :
    nablaCov g u x i ⬝ᵥ Y x = - (u x ⬝ᵥ nablaVec g Y x i) := by
  have k := D_congr (hu.dot hY) (g := fun _ => 0) e i
  rw [D_dotProduct hu hY, D_const] at k
  tensor_linear unfolding [nablaCov, nablaVec, EE.nablaCov, EE.nablaVec] [k]

theorem nabla_sym (g : Field4) (hu : niceV u x) (hv : niceV v x) (i) :
    nabla g (fun y => sym (u y) (v y)) x i =
      sym (nablaCov g u x i) (v x) + sym (u x) (nablaCov g v x i) := by
  tensor_linear unfolding [nabla, EE.nabla, nablaCov, EE.nablaCov, sym] [dm_sym hu hv]

namespace RayAt

variable (s : RayAt g l L θ x)
include s

theorem eventually : ∀ᶠ y in hood x, RayAt g l L θ y := by
  filter_upwards [s.metric.eventually, s.form.eventually, s.ray.eventually, hood_hood s.closed,
    hood_hood s.dual, hood_hood s.null, hood_hood s.theta]
  exact fun _ => RayAt.mk

theorem base : g x *ᵥ L x = l x :=
  (hood_self s.dual :)

theorem isotropic : l x ⬝ᵥ L x = 0 :=
  hood_self s.null

theorem trace : expansion g l x = θ x :=
  hood_self s.theta

theorem raised : (g x)⁻¹ *ᵥ l x = L x := by
  tensor_linear [s.base.symm, s.metric.isMetric.inv_mul]

theorem shape (i) :
    nablaCov g l x i = g x *ᵥ nablaVec g L x i :=
  nabla_mulVec s.metric s.ray s.dual i

theorem symmetric (i j) :
    nablaCov g l x i j = nablaCov g l x j i := by
  tensor_linear unfolding [nablaCov, EE.nablaCov] [hood_self s.closed, torsionfree s.metric]

theorem shape_zero (i) : nablaCov g l x i ⬝ᵥ L x = 0 := by
  have e : nablaCov g l x i ⬝ᵥ L x = l x ⬝ᵥ nablaVec g L x i := by
    tensor_linear [s.shape, s.metric.isSymm.eq, s.base]
  karith [e, nabla_dot_zero g s.form s.ray s.null i]

theorem geodesic (i) : ∑ j, L x j * nablaVec g L x j i = 0 := by
  have e (j) : nablaVec g L x j = (g x)⁻¹ *ᵥ nablaCov g l x j := by
    tensor_linear [s.shape, s.metric.isMetric.inv_mul]
  tensor_linear [e, s.symmetric, s.shape_zero]

theorem trace_vec :
    (∑ i, nablaVec g L x i i) = θ x := by
  tensor_linear unfolding [expansion] [s.trace.symm, s.shape, s.metric.isMetric.inv_mul]

theorem breeze_nabla (u : Vec) (i) :
    breeze L θ u x i =
      (∑ j, (L x j * nablaCov g u x j i + nablaVec g L x i j * u x j)) +
        θ x * u x i := by
  tensor_linear unfolding [breeze, Jac, dv, nablaVec, nablaCov, EE.nablaVec, EE.nablaCov]
    [torsionfree s.metric]

theorem breeze_l :
    breeze L θ l x = θ x • l x := by
  have van (i) : l x ⬝ᵥ nablaVec g L x i = 0 := by
    tensor_linear [nabla_dot_zero g s.form s.ray s.null i => [1], s.shape_zero]
  tensor_linear [s.breeze_nabla l, s.symmetric, s.shape_zero, van]

theorem breeze_line (ha : nice a x) :
    breeze L θ (fun y => a y • l y) x = blow L θ a x • l x := by
  tensor_linear unfolding [blow] [breeze_smul L θ ha s.form, s.breeze_l]

theorem bracket_l (hY : niceV Y x) :
    drive L (fun y => l y ⬝ᵥ Y y) x = l x ⬝ᵥ bracket L Y x := by
  tensor_linear unfolding [blow] [pair_drive L θ s.form hY, s.breeze_l]

theorem expansion_line (ha : nice a x) :
    expansion g (fun y => a y • l y) x = blow L θ a x := by
  tensor_linear unfolding [blow, drive, expansion, nablaCov, EE.nablaCov]
    [dv_smul ha s.form, s.trace.symm, s.raised]

/-! ## Divergence -/

theorem divCov_line (hc : niceV c x) :
    divCov g (fun y => sym (l y) (c y)) x =
      breeze L θ c x + expansion g c x • l x := by
  have n (i j) : ∑ k, (g x)⁻¹ i k * nablaCov g l x j k = nablaVec g L x j i := by
    tensor_linear [s.shape, s.metric.isMetric.inv_mul]
  tensor_linear unfolding [expansion, divCov, EE.divCov, nabla, sym]
    [nabla_sym g s.form hc, s.breeze_nabla c, s.trace.symm, s.raised, s.symmetric, n,
     s.metric.isMetric.inv_isSymm.eq]

open WAction

theorem res_div (hz : nice z' x) (hc : niceV c x) {w : K}
    (e : c x ⬝ᵥ L x = z' x * w) :
    resDiv z' g (fun y => z' y ^ 4 • sym (l y) (c y)) x =
      z' x ^ 5 • (breeze L θ c x + expansion g c x • l x + (2*w) • dz K z' x) := by
  have hc' : SymAt (fun y => sym (l y) (c y)) x :=
    ⟨nice_sym s.form hc, .of_forall (fun _ => sym_symm ..)⟩
  rw [resDiv, (Theory.regular (by simp) hz s.metric).divC_pow hc', Nat.cast_ofNat,
    divC, s.divCov_line hc]
  tensor_linear unfolding [EE.pair, sym] [s.metric.isMetric.inv_isSymm.eq, s.raised, e]

end RayAt

open WAction

theorem blow_sq (L : Vec) (θ : Tone) (hz : nice z' x) (ha : nice a x) :
    blow L θ (fun y => z' y ^ 2 * a y) x =
      z' x ^ 2 * blow L θ a x + 2 * z' x * drive L z' x * a x := by
  tensor_linear unfolding [blow] [drive_mul L (hz.pow 2) ha, drive_sq L hz]

omit [Tools] in
theorem drive_dz (L : Vec) (z' : Tone) (x : KV 4) :
    drive L z' x = L x ⬝ᵥ dz K z' x := rfl

theorem blow_cube (L : Vec) (θ : Tone) (hz : nice z' x) (ha : nice a x) :
    blow L θ (fun y => z' y ^ 3 * a y) x =
      z' x ^ 2 * (blow L θ (fun y => z' y * a y) x +
        ((2 * a x) • dz K z' x) ⬝ᵥ L x) := by
  rw [show (fun y => z' y ^ 3 * a y) = (fun y => z' y ^ 2 * (z' y * a y)) from
    funext fun _ => by karith, blow_sq L θ hz (hz.mul ha)]
  tensor_linear [drive_dz L z' x]

/-! ## From compact to plain Ricci variation in cross slots -/

namespace Jet
omit [Tools] [Zoom]

open EE
open scoped DualNumber

variable {R : Type} [CommRing R] [Algebra ℚ R]
local notation "M" R:max => Matrix (Fin 4) (Fin 4) R
variable {g h r : M R} {dg dh : Fin 4 → M R} {ddg ddh : Fin 4 → Fin 4 → M R}

private theorem crossRic [EE.Theory]
    (hg : IsMetricJet g dg ddg) (z : R) (p : Fin 4 → R) (hr : r.IsSymm) :
    ∃ c : R, EE.ricci g⁻¹ (weightOne z p g dg) (weightTwo z p r g dg ddg) =
      z^2 • EE.ricci g⁻¹ dg ddg +
      (2*z) • EE.hess (EE.christ g⁻¹ dg) p r + c • g := by
  rw [(EE.Theory.weightFacts hg z p hr).ricci_weight, Fintype.card_fin, Nat.cast_ofNat]
  unfold EE.conformalTerm
  rw [smul_sub, smul_smul, smul_smul, ← add_sub_assoc, sub_add_eq_add_sub, add_sub_assoc,
    ← sub_smul, show (4:R)-2=2 by ring]
  exact ⟨_, rfl⟩

section
omit [Algebra ℚ R]

private theorem weightOne_duo (z : R) (p : Fin 4 → R) :
    weightOne (duo z 0) (duoV p 0) (duoM g h) (fun i => duoM (dg i) (dh i)) =
      (fun i => duoM (weightOne z p g dg i) (weightOne z p h dh i)) := by
  funext i
  simp only [EE.weightOne, duoV_apply, Pi.zero_apply, two_duo, duo_mul, duoM_smul, zero_mul, mul_zero,
    zero_smul, add_zero, duoM_sub]

private theorem weightTwo_duo (z : R) (p : Fin 4 → R) :
    weightTwo (duo z 0) (duoV p 0) (duoM r 0) (duoM g h) (fun i => duoM (dg i) (dh i))
        (fun i j => duoM (ddg i j) (ddh i j)) =
      (fun i j => duoM (weightTwo z p r g dg ddg i j) (weightTwo z p r h dh ddh i j)) := by
  have k : (6 : R[ε]) = duo 6 0 := rfl
  funext i j
  simp only [EE.weightTwo, duoV_apply, duoM_apply, Matrix.zero_apply, Pi.zero_apply, two_duo, k,
    sq, duo_mul, duoM_smul, zero_mul, mul_zero, zero_smul, add_zero, duoM_sub, duoM_add]

/-- The Hessian variation contracted with p. -/
def tip (C : Fin 4 → Fin 4 → Fin 4 → R) (p : Fin 4 → R) : M R :=
  Matrix.of fun i j => ∑ k, C k i j * p k

private theorem hess_duo (C D : Fin 4 → Fin 4 → Fin 4 → R) (p : Fin 4 → R) :
    EE.hess (fun k i j => duo (C k i j) (D k i j)) (duoV p 0) (duoM r 0) =
      duoM (EE.hess C p r) (-tip D p) := by
  refine Matrix.ext fun i j => ?_
  simp only [EE.hess, Matrix.of_apply, EE.nablaCov, duoV_apply, duoM_apply, Matrix.zero_apply,
    Pi.zero_apply, duo_mul, mul_zero, zero_add, sum_duo, duo_sub, zero_sub]
  rfl

private theorem duo_mj (hg : IsMetricJet g dg ddg) (hh : IsSymmJet h dh ddh) :
    IsMetricJet (duoM g h) (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) :=
  ⟨⟨duoM_isSymm hg.isSymm hh.isSymm,
    fun i => duoM_isSymm (hg.d_symm i) (hh.d_symm i),
    fun i j => duoM_isSymm (hg.dd_symm i j) (hh.dd_symm i j),
    fun i j => congrArg₂ duoM (hg.comm i j) (hh.comm i j)⟩, isUnit_det_duoM hg.isUnit_det h⟩

omit [CommRing R] in
private theorem of_duo {g' h' : M R} (e : duoM g h = duoM g' h') : h = h' :=
  Matrix.ext fun i j => congrArg (fun f => (f i j).snd) e

end

theorem crossRic_lin [EE.Theory]
    (hg : IsMetricJet g dg ddg) (hh : IsSymmJet h dh ddh)
    (z : R) (p : Fin 4 → R) (hr : r.IsSymm) :
    ∃ a b : R,
      EE.linRicci g⁻¹ (weightOne z p g dg) (weightTwo z p r g dg ddg)
          h (weightOne z p h dh) (weightTwo z p r h dh ddh) =
      z^2 • EE.linRicci g⁻¹ dg ddg h dh ddh +
      (2*z) • -tip (EE.linChrist g⁻¹ dg h dh) p +
      (a • h + b • g) := by
  obtain ⟨c, k⟩ := crossRic (duo_mj hg hh) (duo z 0) (duoV p 0)
    (duoM_isSymm hr Matrix.isSymm_zero)
  rw [weightOne_duo, weightTwo_duo, inv_duoM hg.isUnit_det, ricci_duo, ricci_duo, christ_duo,
      hess_duo, ← duo_fst_snd c] at k
  simp only [sq, two_duo, duo_mul, mul_zero, zero_mul, duoM_smul, duoM_add, zero_smul, add_zero] at k
  rw [sq]
  exact ⟨_, _, (of_duo k :)⟩

end Jet

theorem symJet (hh : SymAt h x) : EE.IsSymmJet (h x) (dm h x) (ddm h x) :=
  ⟨hh.isSymm, dm_isSymm hh.nice hh.symm, ddm_isSymm hh.nice hh.symm, ddm_comm hh.nice⟩

theorem cross (hz : nice z' x) (hg : IsMetricAt g x) (hh : SymAt h x)
    {v w : KV 4} (gvw : v ⬝ᵥ (g x *ᵥ w) = 0) (hvw : v ⬝ᵥ (h x *ᵥ w) = 0) :
    v ⬝ᵥ (dB z' g h x *ᵥ w) =
      z' x ^ 2 * (v ⬝ᵥ (linRicci g h x *ᵥ w)) -
      2 * z' x * (v ⬝ᵥ (Jet.tip (linChrist g h x) (dz K z' x) *ᵥ w)) := by
  obtain ⟨a, b, e⟩ := Jet.crossRic_lin
    ⟨symJet (.of_metric hg), hg.isMetric.isUnit_det⟩ (symJet hh) (z' x) (dz K z' x)
    (r := ddz K z' x) (.ext fun i j => D_comm hz j i)
  have k : dB z' g h x = EE.linEinstein (-3) (g x) (g x)⁻¹
        (EE.weightOne (z' x) (dz K z' x) (g x) (dm g x))
        (EE.weightTwo (z' x) (dz K z' x) (ddz K z' x) (g x) (dm g x) (ddm g x))
        (h x)
        (EE.weightOne (z' x) (dz K z' x) (h x) (dm h x))
        (EE.weightTwo (z' x) (dz K z' x) (ddz K z' x) (h x) (dm h x) (ddm h x)) :=
    (Raw.dB_eq (data z' 0 g x) (wjet z' h x) :)
  rw [k, EE.linEinstein, e]
  unfold linRicci linChrist
  tensor_linear [gvw, hvw]

/-! ## The mixed Ricci component via a connection submatrix

`buckle` is the connection variation applied to L in one slot.
We write Ric(L, −)' in terms of its derivative; in own examples
the buckle has the form scalar + two rank-one terms.
-/

def buckle (g h : Field4) (L : Vec) (x : KV 4) : Sq 4 K :=
  Matrix.of fun i j => ∑ k, linChrist g h x i j k * L x k

theorem nice_buckle (hg : IsMetricAt g x) (hh : niceM h x) (hL : niceV L x) :
    niceM (buckle g h L) x :=
  fun i j => nice_sum (s := Finset.univ) fun k => (hg.nice_linChrist hh i j k).mul (hL k)

theorem dm_buckle (hg : IsMetricAt g x) (hh : niceM h x) (hL : niceV L x) (a i j) :
    dm (buckle g h L) x a i j =
      ∑ k, (linDChrist g h x a i j k * L x k + linChrist g h x i j k * dv L x a k) := by
  unfold buckle
  simp only [dm_apply, Matrix.of_apply]
  rw [D_sum (fun k => (hg.nice_linChrist hh i j k).mul (hL k))]
  simp only [D_mul (hg.nice_linChrist hh i j _) (hL _), hg.D_linChrist hh, dv_apply]

def twist (g : Field4) (K' : Field4) (x : KV 4) (j : Fin 4) : K :=
  ∑ i, (dm K' x i i j +
    ∑ k, (christ g x i i k * K' x k j - christ g x k i j * K' x i k))

def burr (g h : Field4) (L : Vec) (x : KV 4) (j : Fin 4) : K :=
  ∑ i, ∑ k, (linChrist g h x i i k * nablaVec g L x j k -
    linChrist g h x i j k * nablaVec g L x i k)

theorem ric_buckle (hg : IsMetricAt g x) (hh : niceM h x) (hL : niceV L x) (j) :
    (∑ k, L x k * linRicci g h x k j) =
      twist g (buckle g h L) x j - (∑ i, dm (buckle g h L) x j i i) + burr g h L x j := by
  tensor_linear unfolding [linRicci, EE.linRicci, EE.contract, EE.linRiemannUp, EE.wedge, EE.curl,
    twist, burr, nablaVec, EE.nablaVec, buckle, linDChrist, linChrist, christ]
    [dm_buckle hg hh hL, torsionfree hg]

/-- Special form of buckle. Both r and t can vanish (transverse case). -/
structure Tie (g h : Field4) (l L : Vec) (r t : Tone) (c W : Vec) (x : KV 4) : Prop where
  hn : niceM h x
  rn : nice r x
  cn : niceV c x
  wn : niceV W x
  trace : ∀ᶠ y in hood x, (∑ i, buckle g h L y i i) = t y
  shape : ∀ᶠ y in hood x, ∀ i j, buckle g h L y i j =
    r y * (1 : Sq 4 K) i j + L y i * c y j + W y i * l y j

variable {r t : Tone} {W : Vec}

namespace Tie

variable (k : Tie g h l L r t c W x) (s : RayAt g l L θ x)
include k s

theorem dtrace (j) :
    (∑ i, dm (buckle g h L) x j i i) = D j t x := by
  have n := nice_buckle s.metric k.hn s.ray
  exact (D_sum (fun i => n i i) j).symm.trans
    (D_congr (nice_sum (fun i => n i i)) k.trace j)

theorem diff (a i j) :
    dm (buckle g h L) x a i j =
      D a r x * (1 : Sq 4 K) i j + (dv L x a i * c x j + L x i * dv c x a j) +
        (dv W x a i * l x j + W x i * dv l x a j) := by
  have n := k.rn.mul (nice_const ((1 : Sq 4 K) i j))
  have m := (s.ray i).mul (k.cn j)
  have f := (k.wn i).mul (s.form j)
  refine ((D_congr ((n.add m).add f) (g := fun y => buckle g h L y i j)
    (k.shape.mono fun _ e => (e i j).symm) a).symm.trans ?_)
  rw [D_add (n.add m) f, D_add n m, D_mul k.rn (nice_const _), D_const, mul_zero, add_zero,
    D_mul (s.ray i) (k.cn j), D_mul (k.wn i) (s.form j)]
  rfl

theorem spin (j) :
    twist g (buckle g h L) x j = D j r x +
      (θ x * c x j + ∑ i, L x i * nablaCov g c x i j) +
      ((∑ i, nablaVec g W x i i) * l x j + ∑ i, W x i * nablaCov g l x i j) := by
  tensor_linear unfolding [twist, nablaVec, EE.nablaVec, nablaCov, EE.nablaCov]
    [k.diff s, hood_self k.shape, s.trace_vec.symm]

/-- The zeroth-order term besides `burr`. -/
def tug (g : Field4) (l L c W : Vec) (x : KV 4) (j : Fin 4) : K :=
  ∑ i, (W x i * nablaCov g l x i j - nablaVec g L x j i * c x i)

theorem ric {v} (vl : l x ⬝ᵥ v = 0) :
    L x ⬝ᵥ (linRicci g h x *ᵥ v) =
      dz K r x ⬝ᵥ v - dz K t x ⬝ᵥ v +
      breeze L θ c x ⬝ᵥ v +
      (tug g l L c W x + burr g h L x) ⬝ᵥ v := by
  have d (f : Tone) : dz K f x = fun i => D i f x := rfl
  rw [d, d]
  tensor_linear unfolding [tug]
    [ric_buckle s.metric k.hn s.ray, k.spin s, k.dtrace s, vl, s.breeze_nabla c]

end Tie

theorem lin_symm (hg : IsMetricAt g x) (hh : SymAt h x) (i j k) :
    linChrist g h x i j k = linChrist g h x i k j := by
  tensor_linear unfolding [linChrist, EE.linChrist, EE.christ]
    [fun a => (dm_isSymm hg.nice hg.eventually_isSymm a).eq,
      fun a => (dm_isSymm hh.nice hh.symm a).eq]

theorem Tie.tip (k : Tie g h l L r t c W x) (s : RayAt g l L θ x)
    (hh : SymAt h x) {v} (vl : l x ⬝ᵥ v = 0) (z' : Tone) :
    L x ⬝ᵥ (Jet.tip (linChrist g h x) (dz K z' x) *ᵥ v) =
      r x * (dz K z' x ⬝ᵥ v) + drive L z' x * (c x ⬝ᵥ v) := by
  tensor_linear unfolding [Jet.tip, buckle]
    [lin_symm s.metric hh, hood_self k.shape, drive_dz L z' x, vl]

namespace Tie

variable (k : Tie g h l L r t c W x) (s : RayAt g l L θ x)
include k s

theorem burr_self (hh : SymAt h x) :
    burr g h L x ⬝ᵥ L x = -(θ x * r x) := by
  have e (i) : l x ⬝ᵥ nablaVec g L x i = 0 := by
    tensor_linear [nabla_dot_zero g s.form s.ray s.null i => [1], s.shape_zero]
  tensor_linear unfolding [burr, buckle]
    [lin_symm s.metric hh, s.geodesic, hood_self k.shape, e, s.trace_vec]

theorem ll (hh : SymAt h x)
    (e : (fun y => c y ⬝ᵥ L y) =ᶠ[hood x] r) :
    L x ⬝ᵥ (linRicci g h x *ᵥ L x) =
      2 * drive L r x - drive L t x := by
  rw [k.ric s s.isotropic, ← pair_self θ k.cn s.ray,
    blow_congr L θ (k.cn.dot s.ray) e]
  tensor_linear unfolding [blow, tug]
    [k.burr_self s hh, s.geodesic, s.shape_zero, drive_dz L r x, drive_dz L t x]

end Tie

omit [Tools] in
theorem half : (EE.half : K) = 1/2 := by
  rw [EE.half, map_inv₀, map_ofNat, one_div]

omit [Tools] in
theorem dz_eq (a : Tone) (x : KV 4) :
    dz K a x = fun i => D i a x := rfl

theorem drive_const_mul (L : Vec) (k : K) (ha : nice a x) :
    drive L (fun y => k * a y) x = k * drive L a x := by
  tensor_linear unfolding [drive] [D_const_mul k ha]

/-! ## Conformal variation -/

theorem nabla_color (hg : IsMetricAt g x) (ha : nice a x) (i) :
    nabla g (fun y => a y • g y) x i = D i a x • g x := by
  tensor_linear unfolding [nabla, EE.nabla]
    [dm_smul ha hg.nice, compatible_metric hg]

theorem lin_color (hg : IsMetricAt g x) (ha : nice a x) (i j k) :
    linChrist g (fun y => a y • g y) x i j k =
      (1/2) * ((1 : Sq 4 K) i k * dz K a x j + (1 : Sq 4 K) i j * dz K a x k -
        g x j k * ((g x)⁻¹ *ᵥ dz K a x) i) := by
  have hh := (SymAt.of_metric hg).smul ha
  rw [hg.linChrist_eq ⟨hh.nice, hh.symm⟩]
  tensor_linear unfolding [EE.christ] [nabla_color hg ha, half, dz_eq a x,
    hg.isSymm.eq, hg.isMetric.inv_mul]

namespace RayAt

variable (s : RayAt g l L θ x)
include s

theorem tie_color (ha : nice a x) :
    Tie g (fun y => a y • g y) l L
      (fun y => 1/2 * drive L a y)
      (fun y => 2 * drive L a y)
      (fun y => (1/2 : K) • dz K a y)
      (fun y => (-(1/2) : K) • ((g y)⁻¹ *ᵥ dz K a y)) x where
  hn := s.metric.nice.smul ha
  rn := (nice_const _).mul (nice_drive s.ray ha)
  cn := (nice_dz ha).smul (nice_const _)
  wn := ((s.metric.nice.inv s.metric.det_ne).mulVec (nice_dz ha)).smul (nice_const _)
  trace := by
    filter_upwards [ha.eventually, s.metric.eventually] with y ha hg
    tensor_linear unfolding [buckle] [lin_color hg ha, drive_dz L a y, hg.isSymm.eq,
      hg.isMetric.mul_inv]
  shape := by
    filter_upwards [ha.eventually, s.eventually] with y ha r
    tensor_linear unfolding [buckle] [lin_color r.metric ha, drive_dz L a y, r.base]

theorem tangent_g {v} (vl : l x ⬝ᵥ v = 0) :
    L x ⬝ᵥ (g x *ᵥ v) = 0 := by
  tensor_linear [s.metric.isSymm.eq, s.base, vl]

theorem color (hz : nice z' x) (ha : nice a x) :
    L x ⬝ᵥ (dB z' g (fun y => a y • g y) x *ᵥ L x) =
      -drive L (fun y => z' y ^ 2 * drive L a y) x := by
  have k := s.tie_color ha
  have hh := (SymAt.of_metric s.metric).smul ha
  have gv := s.tangent_g s.isotropic
  have hv : L x ⬝ᵥ ((a x • g x) *ᵥ L x) = 0 := by tensor_linear [gv]
  have e : (fun y => ((1/2 : K) • dz K a y) ⬝ᵥ L y) =ᶠ[hood x]
      (fun y => 1/2 * drive L a y) :=
    .of_forall fun y => by tensor_linear [drive_dz L a y]
  have n := nice_drive s.ray ha
  rw [cross hz s.metric hh gv hv, k.ll s hh e, k.tip s hh s.isotropic,
    drive_const_mul L _ n, drive_const_mul L _ n, drive_mul L (hz.pow 2) n, drive_sq L hz]
  tensor_linear [drive_dz L a x, drive_dz L z' x]

end RayAt

/-! ## Transverse variation -/

/-- A variation of the form `sym l u`, with `u=gY` transverse.
Track the covector `c` corresponding to half the commutator. -/
structure Flute (g : Field4) (l L : Vec) (θ : Tone) (Y u c : Vec) (x : KV 4) : Prop
    extends RayAt g l L θ x where
  yn : niceV Y x
  transverse : ∀ᶠ y in hood x, l y ⬝ᵥ Y y = 0
  slot : (fun y => g y *ᵥ Y y) =ᶠ[hood x] u
  half_bracket : (fun y => (1/2 : K) • (g y *ᵥ bracket L Y y)) =ᶠ[hood x] c

def rib (l u : Vec) (x : KV 4) := sym (l x) (u x)

def counter (g : Field4) (L Y c : Vec) (x : KV 4) : KV 4 :=
  (g x)⁻¹ *ᵥ c x + fun i => ∑ j, nablaVec g L x j i * Y x j

namespace Flute

variable (f : Flute g l L θ Y u c x)
include f

theorem eventually : ∀ᶠ y in hood x, Flute g l L θ Y u c y := by
  filter_upwards [f.toRayAt.eventually, f.yn.eventually, hood_hood f.transverse,
    hood_hood f.slot, hood_hood f.half_bracket]
  exact fun _ => Flute.mk

theorem un : niceV u x :=
  (f.metric.nice.mulVec f.yn).congr f.slot

theorem cn : niceV c x :=
  ((f.metric.nice.mulVec (nice_bracket f.ray f.yn)).smul (nice_const _)).congr f.half_bracket

theorem vv : SymAt (rib l u) x :=
  ⟨nice_sym f.form f.un, .of_forall fun _ => sym_symm ..⟩

theorem lift_u : (g x)⁻¹ *ᵥ u x = Y x := by
  tensor_linear [(hood_self f.slot).symm, f.metric.isMetric.inv_mul]

theorem curve (i) : nablaCov g u x i = g x *ᵥ nablaVec g Y x i :=
  nabla_mulVec f.metric f.yn f.slot i

theorem transverse_curve (i) :
    nablaCov g u x i ⬝ᵥ L x = - (nablaCov g l x i ⬝ᵥ Y x) := by
  tensor_linear [f.curve, f.metric.isSymm.eq, f.base,
    nabla_dot_zero g f.form f.yn f.transverse]

def push (g : Field4) (u : Vec) (x : KV 4) (j k : Fin 4) : K :=
  (1/2) * (nablaCov g u x j k + nablaCov g u x k j)

def kick (g : Field4) (u : Vec) (x : KV 4) (i j : Fin 4) : K :=
  ∑ k, (g x)⁻¹ i k * (nablaCov g u x j k - push g u x k j)

theorem push_c (j) :
    (∑ k, push g u x j k * L x k) = c x j := by
  tensor_linear unfolding [push]
    [(hood_self f.half_bracket).symm, bracket_nabla (torsionfree f.metric) L Y,
      f.transverse_curve, f.symmetric, f.shape, f.curve]

theorem kick_counter (i) :
    (∑ j, kick g u x i j * L x j) = counter g L Y c x i := by
  have e (k) : ∑ j, nablaCov g u x j k * L x j =
      2 * c x k + nablaCov g l x k ⬝ᵥ Y x := by
    tensor_linear unfolding [push] [f.push_c => [1], f.transverse_curve]
  tensor_linear unfolding [kick, counter] [e, f.shape, f.symmetric, f.metric.isMetric.inv_mul,
    f.push_c]

theorem strain (i j k) :
    linChrist g (rib l u) x i j k =
      nablaCov g l x j k * Y x i + L x i * push g u x j k +
      l x j * kick g u x i k + l x k * kick g u x i j := by
  rw [f.metric.linChrist_eq ⟨f.vv.nice, f.vv.symm⟩]
  unfold rib
  tensor_linear unfolding [EE.christ, sym, push, kick]
    [nabla_sym g f.form f.un, half, f.symmetric, f.raised, f.lift_u]

theorem free (k) :
    ∑ i, linChrist g (rib l u) x i i k = 0 := by
  rw [f.metric.linChrist_eq ⟨f.vv.nice, f.vv.symm⟩]
  unfold rib
  tensor_linear unfolding [EE.christ, sym]
    [nabla_sym g f.form f.un, f.metric.isMetric.inv_isSymm.eq,
      f.raised, f.lift_u, f.transverse_curve]

theorem tie : Tie g (rib l u) l L (fun _ => 0) (fun _ => 0) c (counter g L Y c) x where
  hn := f.vv.nice
  rn := nice_const _
  cn := f.cn
  wn := ((f.metric.nice.inv f.metric.det_ne).mulVec f.cn).add
    (fun i => nice_sum (s := Finset.univ)
      (fun j => (f.metric.nice_nablaVec f.ray j i).mul (f.yn j)))
  trace := by
    filter_upwards [f.eventually] with y t
    tensor_linear unfolding [buckle] [t.free]
  shape := by
    filter_upwards [f.eventually] with y t
    tensor_linear unfolding [buckle]
      [t.strain, t.push_c, t.kick_counter, t.shape_zero, t.isotropic]

theorem pull {v} (vl : l x ⬝ᵥ v = 0) :
    (Tie.tug g l L c (counter g L Y c) x + burr g (rib l u) L x) ⬝ᵥ v = 0 := by
  have e (i) : l x ⬝ᵥ nablaVec g L x i = 0 := by
    tensor_linear [nabla_dot_zero g f.form f.ray f.null i => [1], f.shape_zero]
  tensor_linear unfolding [Tie.tug, counter, burr]
    [f.free, f.strain, e, vl, f.geodesic, f.symmetric, f.shape,
      f.metric.isMetric.inv_isSymm.eq, f.metric.isMetric.inv_mul]

theorem cross_x (hz : nice z' x) {v} (vl : l x ⬝ᵥ v = 0) :
    L x ⬝ᵥ (dB z' g (rib l u) x *ᵥ v) =
      z' x ^ 2 * (breeze L θ c x ⬝ᵥ v) - 2 * z' x * drive L z' x * (c x ⬝ᵥ v) := by
  have hv : L x ⬝ᵥ (rib l u x *ᵥ v) = 0 := by
    tensor_linear unfolding [rib, sym] [vl, f.isotropic]
  rw [cross hz f.metric f.vv (f.tangent_g vl) hv, f.tie.ric f.toRayAt vl,
    f.pull vl, f.tie.tip f.toRayAt f.vv vl, sub_self, zero_add, add_zero, zero_mul, zero_add, mul_assoc
      (2 * z' x)]

end Flute

namespace RayAt

variable (s : RayAt g l L θ x)
include s

theorem immune_rib (hz : nice z' x) (ha : nice a x) {v} (vl : l x ⬝ᵥ v = 0) :
    L x ⬝ᵥ (dB z' g (rib l (fun y => a y • l y)) x *ᵥ v) = 0 := by
  have f : Flute g l L θ (fun y => a y • L y) (fun y => a y • l y)
      (fun y => (1/2 * drive L a y) • l y) x := {
    toRayAt := s
    yn := s.ray.smul ha
    transverse := s.null.mono fun _ h => by tensor_linear [h]
    slot := s.dual.mono fun _ h => by tensor_linear [h]
    half_bracket := by
      filter_upwards [ha.eventually, s.eventually] with y hy r
      tensor_linear [bracket_self r.ray hy, r.base] }
  rw [f.cross_x hz vl, s.breeze_line ((nice_const _).mul (nice_drive s.ray ha))]
  tensor_linear [vl]

theorem immune (hz : nice z' x) (ha : nice a x) {v} (vl : l x ⬝ᵥ v = 0) :
    L x ⬝ᵥ (dB z' g (fun y => a y • KerrK.square (l y)) x *ᵥ v) = 0 := by
  rw [show (fun y => a y • KerrK.square (l y)) = rib l (fun y => (1/2 * a y) • l y) from
    funext fun _ => by tensor_linear unfolding [KerrK.square, rib, sym]]
  exact s.immune_rib hz ((nice_const _).mul ha) vl

theorem cut_ray (hz : nice z' x) (hY : niceV Y x) (hc : niceV c x)
    (e : ∀ᶠ y in hood x, l y ⬝ᵥ Y y = 0)
    (j : bracket L Y =ᶠ[hood x] fun y => (2 * z' y ^ 2) • ((g y)⁻¹ *ᵥ c y))
    {v} (vl : l x ⬝ᵥ v = 0) :
    L x ⬝ᵥ (dB z' g (rib l (fun y => g y *ᵥ Y y)) x *ᵥ v) =
      z' x ^ 4 * (breeze L θ c x ⬝ᵥ v) := by
  have f : Flute g l L θ Y (fun y => g y *ᵥ Y y) (fun y => z' y ^ 2 • c y) x :=
    ⟨s, hY, e, .rfl, by
      filter_upwards [j, s.metric.eventually] with y hy r
      tensor_linear [hy, r.isMetric.mul_inv]⟩
  rw [f.cross_x hz vl, breeze_smul L θ (hz.pow 2) hc, drive_sq L hz]
  tensor_linear

end RayAt

/-! ## Moving coframe

A coframe whose rows are Lie-invariant is useful for trivializing
the transports. It gives an integrating factor through its determinant.
-/

theorem drive_eq (L : Vec) (ha : nice a x) :
    drive L a x = difZ a x (L x) :=
  (difZ_eq_sum_D ha (L x)).symm

theorem jac_eq (hu : niceV u x) (w : KV 4) :
    Jac u x *ᵥ w = difZ u x w := by
  rw [difZ_eq_sum_D (show nice u x from niceV_zoom.mp hu)]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, ZoomTheory.D_pi hu, smul_eq_mul]
  tensor_linear unfolding [Jac]

def Steady (L : Vec) (N : Field4) (x : KV 4) :=
  ∀ i j, ∑ k, L x k * dm N x k i j = - (N x * Jac L x) i j

def factor (g N : Field4) (x : KV 4) : K :=
  vol g x / (N x).det

variable {N : Field4}

def coframe (u v : Vec) (a : Tone) (x : KV 4) :=
  Jac u x + Matrix.vecMulVec (v x) (dz K a x)

theorem steady_coframe (hL : niceV L x) (hu : niceV u x) (hv : niceV v x) (ha : nice a x)
    (lu : ∀ᶠ y in hood x, Jac u y *ᵥ L y = 0) (lv : Jac v x *ᵥ L x = 0)
    (la : ∀ᶠ y in hood x, drive L a y = 1) :
    Steady L (coframe u v a) x := by
  have du (i) := dv_mulVec (nice_jac hu) hL i
  rw [dv_congr ((nice_jac hu).mulVec hL) (g := fun _ => 0) lu, dv_const] at du
  have da (i) := D_dotProduct hL (nice_dz (E := K) ha) i
  simp only [D_congr (hL.dot (nice_dz ha)) (g := fun _ => 1) la, D_const] at da
  have uj (k i j) : dm (Jac u) x k i j = dm (Jac u) x j i k := D_comm (hu i) k j
  have aj (i j) : dv (dz K a) x i j = dv (dz K a) x j i := D_comm ha i j
  have diff (k i j) :
      dm (coframe u v a) x k i j =
        dm (Jac u) x k i j + (dv v x k i * dz K a x j + v x i * dv (dz K a) x k j) :=
    (D_add (nice_jac hu i j) ((hv i).mul (nice_dz (E := K) ha j)) k).trans
      (congrArg (_ + ·) (D_mul (hv i) (nice_dz ha j) k))
  intro i j
  tensor_linear unfolding [coframe, dv, Jac] [diff, lv, du, da => [1], uj, aj]

theorem drive_det (hN : niceM N x) (d : (N x).det ≠ 0) (e : Steady L N x) :
    drive L (fun y => (N y).det) x = -(N x).det * ∑ i, dv L x i i := by
  let p : Field4 := fun y => (N y)ᵀ * N y
  have h : IsMetricAt p x := ⟨hN.transpose.mul hN,
    .of_forall fun y => Matrix.isSymm_transpose_mul_self (N y), by
      rw [show p x = (N x)ᵀ * N x from rfl, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero d d⟩
  have k := h.isVolumeAt_of_sq hN.det
    (.of_forall fun _ => by simp only [sq, p, Matrix.det_mul, Matrix.det_transpose])
  have t (i j) : ∑ k, L x k * dm p x k i j =
      -((Jac L x)ᵀ * p x) i j - (p x * Jac L x) i j := by
    dsimp only [p]
    unfold Steady at e
    tensor_linear [dm_mul hN.transpose hN, dm_transpose N x, e]
  tensor_linear unfolding [drive, EE.linVol, EE.pair, dv, Jac]
    [k.D_eq, t, h.isMetric.inv_mul, h.isMetric.inv_isSymm.eq, h.isSymm.eq, half]

theorem RayAt.drive_vol (s : RayAt g l L θ x) :
    drive L (vol g) x = vol g x * (θ x - ∑ i, dv L x i i) := by
  tensor_linear unfolding [drive, EE.linVol, EE.pair, nablaVec, EE.nablaVec]
    [s.metric.D_vol, compatible_metric s.metric, s.trace_vec.symm,
      s.metric.isMetric.inv_mul, s.metric.isMetric.inv_isSymm.eq, s.metric.isSymm.eq,
      torsionfree s.metric, half]

structure Steered (g : Field4) (l L : Vec) (θ : Tone) (N : Field4) (x : KV 4) : Prop
    extends RayAt g l L θ x where
  coframe : niceM N x
  det : (N x).det ≠ 0
  steady : Steady L N x

namespace Steered

variable (s : Steered g l L θ N x)
include s

theorem factor_n : nice (factor g N) x :=
  s.metric.nice_vol.div s.coframe.det s.det

theorem factor_drive :
    drive L (factor g N) x = θ x * factor g N x := by
  have e : (fun y => factor g N y * (N y).det) =ᶠ[hood x] vol g :=
    (s.coframe.det.eventually_ne s.det).mono fun _ d => div_mul_cancel₀ _ d
  have a := drive_congr L (s.factor_n.mul s.coframe.det) e
  rw [drive_mul L s.factor_n s.coframe.det, drive_det s.coframe s.det s.steady, s.drive_vol,
    ← hood_self e] at a
  apply mul_right_cancel₀ s.det
  karith [a]

theorem blast (ha : nice a x) :
    difZ (fun y => factor g N y * a y) x (L x) = factor g N x * blow L θ a x := by
  rw [← drive_eq _ (s.factor_n.mul ha), drive_mul L s.factor_n ha, s.factor_drive]
  unfold blow
  karith

theorem gust (hY : niceV Y x) :
    difZ (fun y => N y *ᵥ Y y) x (L x) = N x *ᵥ bracket L Y x := by
  rw [← jac_eq (s.coframe.mulVec hY)]
  tensor_linear unfolding [Jac, dv, bracket]
    [dv_mulVec s.coframe hY, fun i j => s.steady i j]

theorem gust_cov (hu : niceV u x) :
    difZ (fun y => factor g N y • (((N y)⁻¹)ᵀ *ᵥ u y)) x (L x) =
      factor g N x • (((N x)⁻¹)ᵀ *ᵥ breeze L θ u x) := by
  have n := (s.coframe.inv s.det).transpose
  rw [← jac_eq ((n.mulVec hu).smul s.factor_n)]
  tensor_linear unfolding [drive, Jac, dv, breeze, EE.linInv, EE.raise]
    [dv_smul s.factor_n (n.mulVec hu), dv_mulVec n hu,
      dm_transpose (fun y => (N y)⁻¹) x, dm_inv s.coframe s.det,
      fun i j => s.steady i j, s.factor_drive,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr s.det)]

end Steered

end

/-!
# Transport from the wall

The ruling chart trivializes several transports, with loss controlled
by its low-order regularity. We keep track of a 'mute region' for
support; it may be empty in the estimate itself.
-/

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

open scoped RealLinear

open Cal

variable {d : Day} {c : Lace} {s t m : Set (KV 4)} {x : KV 4}
variable {p q : ℝ} {L : Vec} {B : Type}

def Silent [Zero B] (m : Set (KV 4)) (f : KV 4 → B) := EqOn f 0 m

def Root [Zero B] (s : Set (KV 4)) (f : KV 4 → B) :=
  ∀ x ∈ s, z x = 0 → f x = 0

structure Timed [Zero B] [Prices B] [Arcs B] {R : Type} [Reps B R]
    (c : Lace) (s m : Set (KV 4)) (cost : ℝ)
    (op : (KV 4 → B) → KV 4 → B) : Prop where
  fromRoot {p : ℝ} {f : KV 4 → B} :
    Fringe (c.pad s) p f →
      ∃ v, Fringe (c.pad s) (p-cost) v ∧ Root s v ∧ EqOn (op v) f s ∧
        (Silent m f → Silent m v)
  estimate {p q : ℝ} {v : KV 4 → B} :
    Fringe (c.pad s) p v → Root s v → Fringe (c.pad s) q (op v) →
      Fringe (c.pad s) (q-cost) v

/-- Chart P: ruling → events; Q inverse. Only the push-forward
of L is needed. The mute region is stable under ruling contraction. -/
structure Laneway (d : Day) (c : Lace) (s m : Set (KV 4)) (L : Vec) where
  reach : Reach d c s
  mute : Brim c m
  sub : m ⊆ s
  t : Set (KV 4)
  zone : Zone c t
  P : Vec
  Q : Vec
  send : (c.pad t).Map (c.pad s) P
  recv : (c.pad s).Map (c.pad t) Q
  pq ⦃x : KV 4⦄ : x ∈ s → P (Q x) = x
  qp ⦃x : KV 4⦄ : x ∈ t → Q (P x) = x
  zq ⦃x : KV 4⦄ : x ∈ s → z (Q x) = z x
  stable ⦃x : KV 4⦄ ⦃a : K⦄ : x ∈ m → a ∈ Icc 0 1 → P (contract a (Q x)) ∈ m
  speed : Tone
  fr : Fringe (c.pad s) 0 speed
  low ⦃x : KV 4⦄ : x ∈ s → Low 0 (speed x)
  hq ⦃x : KV 4⦄ : x ∈ s → HolAt Q x
  push ⦃x : KV 4⦄ : x ∈ s → difZ Q x (L x) = speed x • inward (Q x)

def walk [Sub B] [SMul K B] [Prices B] (L : Vec) (v : KV 4 → B) (x : KV 4) :=
  difZ v x (L x)

section

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R]
variable {op : (KV 4 → B) → KV 4 → B} {cost : ℝ}
variable {f v : KV 4 → B}

theorem Timed.zero (sol : Timed c s m cost op)
    (hv : Fringe (c.pad s) p v) (root : Root s v) (e : EqOn (op v) 0 s) :
    EqOn v 0 s := by
  intro x hx
  by_contra ne
  obtain ⟨w, pw⟩ := exists_exact ne
  exact pw.low (((sol.estimate (q := w+cost+1) hv root
    (Fringe.zero.congr e.symm)).price hx).high (by rlinear))

variable [Tools]

theorem Timed.encode (br : Brim c s) (sub : m ⊆ s)
    (enc dec : KV 4 → B → B)
    (left : ∀ x ∈ s, ∀ b, dec x (enc x b) = b)
    (right : ∀ x ∈ s, ∀ b, enc x (dec x b) = b)
    (zero : ∀ x, enc x 0 = 0)
    (lower : ∀ p f, Fringe (c.pad s) p f → Fringe (c.pad s) (p-cost) (fun x => enc x (f x)))
    (upper : ∀ p f, Fringe (c.pad s) p f → Fringe (c.pad s) (p-cost) (fun x => dec x (f x)))
    (conj : ∀ u x, x ∈ s → HolAt u x →
      walk L (fun y => enc y (u y)) x = enc x (op u x))
    (sol : Timed c s m 0 (walk (B := B) L)) :
    Timed c s m (2 * cost) op := by
  have z' (x) (hx : x ∈ s) : dec x 0 = 0 := by rw [← zero x, left x hx, zero]
  constructor
  · intro p f hf
    obtain ⟨v, hv, r, e, sil⟩ := sol.fromRoot (lower _ _ hf)
    have h := upper _ _ hv
    refine ⟨_, h.mono (by rlinear), fun x hx hz => by dsimp; rw [r x hx hz, z' x hx], ?_, ?_⟩
    · intro x hx
      apply (Function.LeftInverse.injective (left x hx))
      rw [← conj _ _ hx (h.holAt br.cozy hx)]
      refine Eq.trans ?_ (e hx)
      exact difZ_congr ((br.evs hx).mono fun _ hy => right _ hy _) _
    · intro M x hx
      have k := sil (fun y hy => (congrArg (enc y) (M hy)).trans (zero y))
      exact (congrArg (dec x) (k hx)).trans (z' x (sub hx))
  · intro p q v hv r h
    have k := sol.estimate (lower _ _ hv) (fun x hx hz => by rw [r x hx hz, zero])
      ((lower _ _ h).congr (fun x hx => (conj _ _ hx (hv.holAt br.cozy hx)).symm))
    exact ((upper _ _ k).congr (fun _ hx => left _ hx _)).mono (by rlinear)

end

variable [Tools]

namespace Laneway

variable (w : Laneway d c s m L)

omit [Tools] in
theorem zp (hx : x ∈ w.t) : z (w.P x) = z x := by
  rw [← w.zq (w.send.maps hx), w.qp hx]

theorem inv_speed : Fringe (c.pad s) 0 (fun x => (w.speed x)⁻¹) :=
  (w.fr.inv fun _ hx => w.low hx).mono (by rw [neg_zero])

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R]
variable {f g : KV 4 → B}

theorem key (hx : x ∈ s) (hf : Fringe (c.pad w.t) p f) :
    walk L (fun y => f (w.Q y)) x = w.speed x • rad f (w.Q x) := by
  have h := hf.holAt w.zone.cozy (w.recv.maps hx)
  rw [walk, h.difZ_comp (w.hq hx), w.push hx, h.difZ_dir_smul]
  rfl

variable [AddCommGroup R] [Module ℝ R] [RepsCart B R]

include w
theorem plain : Timed c s m 0 (walk (B := B) L) := by
  constructor
  · intro p f hf
    have r := (w.inv_speed.smul hf).zleft.comp w.send
    have k := fr_prim w.zone r
    refine ⟨_, (k.comp w.recv).mono (by rw [sub_zero]), ?_, ?_, ?_⟩
    · intro x hx hz
      dsimp only
      rw [prim, w.zq hx, hz, zero_smul]
    · intro x hx
      rw [w.key hx k, rad_prim w.zone r (w.recv.maps hx)]
      dsimp only
      rw [w.pq hx, smul_inv_smul₀ (w.low hx).ne_zero]
    · intro h x hx
      rw [Pi.zero_apply]
      apply smul_eq_zero_of_right
      refine Eq.trans (integralZ_congr ?_) (integralZ_zero _)
      intro t ht
      rw [unitZ_set_k] at ht
      dsimp only
      rw [h (w.stable hx ht), Pi.zero_apply, smul_zero, smul_zero]
  · intro p q v hv r a
    have h := hv.comp w.send
    have k : Fringe (c.pad w.t) q (rad (fun x => v (w.P x))) := by
      refine ((w.inv_speed.smul a).zleft.comp w.send).congr fun x hx => ?_
      have e := w.key (w.send.maps hx) h
      have j : walk L (fun y => v (w.P (w.Q y))) (w.P x) = walk L v (w.P x) :=
        difZ_congr ((w.reach.evs (w.send.maps hx)).mono fun _ hy => congrArg v (w.pq hy)) _
      rw [j, w.qp hx] at e
      dsimp only
      rw [e, inv_smul_smul₀ (w.low (w.send.maps hx)).ne_zero]
    rw [sub_zero]
    refine ((fr_prim w.zone k).comp w.recv).congr fun x hx => ?_
    dsimp only
    rw [prim_rad w.zone h (w.recv.maps hx), ← contract_zero]
    have z₀ := left_mem_Icc.mpr (show (0:K) ≤ 1 from zero_le_one)
    have i := w.zone.contract (w.recv.maps hx) z₀
    rw [w.pq hx, r _ (w.send.maps i) (by rw [w.zp i, w.zone.z_contract (w.recv.maps hx) z₀,
      zero_mul]), sub_zero]

end Laneway

theorem Laneway.timed_drive (w : Laneway d c s m L) :
    Timed c s m 0 (drive L) := by
  have sol := w.plain (B := K)
  have k {p} {f : Tone} (hf : Fringe (c.pad s) p f) :
      EqOn (drive L f) (walk L f) s :=
    fun _ hx => drive_eq L (hf.holAt w.reach.cozy hx)
  constructor
  · intro _ _ hf
    obtain ⟨v, hv, r, e, h⟩ := sol.fromRoot hf
    exact ⟨_, hv, r, (k hv).trans e, h⟩
  · exact fun hv r h => sol.estimate hv r (h.congr (k hv))

open EE.Spot

/-- A framed route has a commuting frame with a controlled (not
necessarily price-zero) Jacobian. -/
structure Framed (d : Day) (c : Lace) (s m : Set (KV 4)) (l L : Vec)
    extends Laneway d c s m L where
  N : Field4
  fr_l : Fringe (c.pad s) 0 l
  fr_L : Fringe (c.pad s) 0 L
  upper : Fringe (c.pad s) (-c.c) N
  lower : Fringe (c.pad s) (-c.c) (fun x => (N x)⁻¹)
  steer ⦃x : KV 4⦄ : x ∈ s → Steered d.g l L (expansion d.g l) N x

theorem price_volume (w : Reach d c s) (hx : x ∈ s) :
    ExactPrice 0 (vol d.g x) :=
  zero_div (2:ℝ) ▸ (w.firm (w.sub hx)).det.abs.sqrt (abs_nonneg _)

theorem fr_volume (w : Reach d c s) :
    Fringe (c.pad s) 0 (vol d.g) := by
  have k := (w.fr_g.restrict w.pad).det.neg.mono (show 0 ≤ _ by rw [mul_zero])
  refine ((k.sqrt (fun x hx => (w.firm (w.sub hx)).det.neg.low)).mono
    (by rw [zero_div])).congr (fun x hx => ?_)
  have a := (w.firm (w.sub hx)).det_bound.1
  exact congrArg K.sqrt (abs_of_nonpos (by karith [a])).symm

namespace Framed

variable {l : Vec}
variable (f : Framed d c s m l L)
include f

theorem fringe_factor :
    Fringe (c.pad s) (-(4*c.c)) (factor d.g f.N) := by
  have k := (fr_volume f.reach).mul f.lower.det
  rw [zero_add, Fintype.card_fin, Nat.cast_ofNat, mul_neg] at k
  refine k.congr (fun x _ => ?_)
  dsimp only [factor]
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]

theorem inverse_factor :
    Fringe (c.pad s) (-(4*c.c)) (fun x => (factor d.g f.N x)⁻¹) := by
  have k := f.upper.det.div (fr_volume f.reach) (fun _ hx => (price_volume f.reach hx).low)
  rw [sub_zero, Fintype.card_fin, Nat.cast_ofNat, mul_neg] at k
  exact k.congr (fun _ _ => (inv_div _ _).symm)

theorem factor_ne (hx : x ∈ s) : factor d.g f.N x ≠ 0 :=
  div_ne_zero (price_volume f.reach hx).ne_zero (f.steer hx).det

theorem timed_blow : Timed c s m (8*c.c) (blow L (expansion d.g l)) := by
  rw [show 8*c.c = 2*(4*c.c) by rlinear]
  exact Timed.encode f.reach.toBrim f.sub
    (fun x a => factor d.g f.N x * a)
    (fun x a => (factor d.g f.N x)⁻¹ * a)
    (fun _ hx => inv_mul_cancel_left₀ (f.factor_ne hx))
    (fun _ hx => mul_inv_cancel_left₀ (f.factor_ne hx))
    (fun _ => mul_zero _)
    (fun _ _ h => (f.fringe_factor.mul h).mono (by rlinear))
    (fun _ _ h => (f.inverse_factor.mul h).mono (by rlinear))
    (fun _ _ hx h => (f.steer hx).blast h)
    f.plain

omit [Tools] in
theorem left (hx : x ∈ s) : (f.N x)⁻¹ * f.N x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (f.steer hx).det)
omit [Tools] in
theorem right (hx : x ∈ s) : f.N x * (f.N x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (f.steer hx).det)

theorem timed_bracket : Timed c s m (2*c.c) (bracket L) :=
  Timed.encode f.reach.toBrim f.sub
    (fun x a => f.N x *ᵥ a)
    (fun x a => (f.N x)⁻¹ *ᵥ a)
    (fun _ hx _ => by tensor_linear [f.left hx])
    (fun _ hx _ => by tensor_linear [f.right hx])
    (fun _ => Matrix.mulVec_zero _)
    (fun _ _ h => (f.upper.mulVec h).mono (by rlinear))
    (fun _ _ h => (f.lower.mulVec h).mono (by rlinear))
    (fun _ _ hx h => (f.steer hx).gust (niceV_zoom.mpr h))
    f.plain

theorem timed_breeze : Timed c s m (10*c.c) (breeze L (expansion d.g l)) := by
  rw [show 10*c.c = 2*(5*c.c) by rlinear]
  exact Timed.encode f.reach.toBrim f.sub
    (fun x a => factor d.g f.N x • (((f.N x)⁻¹)ᵀ *ᵥ a))
    (fun x a => (factor d.g f.N x)⁻¹ • ((f.N x)ᵀ *ᵥ a))
    (fun _ hx _ => by tensor_linear [f.left hx, inv_mul_cancel₀ (f.factor_ne hx)])
    (fun _ hx _ => by tensor_linear [f.right hx, inv_mul_cancel₀ (f.factor_ne hx)])
    (fun _ => by tensor_linear)
    (fun _ _ h => (f.fringe_factor.smul (f.lower.transpose.mulVec h)).mono (by rlinear))
    (fun _ _ h => (f.inverse_factor.smul (f.upper.transpose.mulVec h)).mono (by rlinear))
    (fun _ _ hx h => (f.steer hx).gust_cov (niceV_zoom.mpr h))
    f.plain

end Framed

/-! ## Division along rulings -/

theorem omega_ne (w : Reach d c s) (hx : x ∈ s) (hz : z x ≠ 0) : omega x ≠ 0 := by
  rw [w.omega_chord (w.sub hx)]
  exact mul_ne_zero hz (w.chord_exact (w.sub hx)).ne_zero

namespace Laneway
variable (w : Laneway d c s m L)
include w

theorem fr_defining : Fringe (c.pad s) 0 omega :=
  w.reach.fr_omega.restrict w.reach.pad

theorem fr_power (n : ℕ) : Fringe (c.pad s) 0 (fun x => omega x ^ n) :=
  (w.fr_defining.pow n).mono (by rw [mul_zero])

theorem invpow (n : ℕ) : Fringe (c.pad s) 0 (fun x => (chord x)⁻¹ ^ n) :=
  (w.reach.fr_ichord.pow n).mono (by rw [mul_zero])

theorem cancel (n : ℕ) (hx : x ∈ s) :
    omega x ^ n * (chord x)⁻¹ ^ n = z x ^ n := by
  rw [← mul_pow, w.reach.omega_chord (w.reach.sub hx),
    mul_inv_cancel_right₀ (w.reach.chord_exact (w.reach.sub hx)).ne_zero]

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R]
variable [AddCommGroup R] [Module ℝ R] [RepsCart B R]
variable {f : KV 4 → B}

theorem divide {n} (hf : Fringe (c.pad s) p f) (r : Rain s n q f) :
    ∃ g, Fringe (c.pad s) q g ∧ EqOn f (fun x => omega x ^ n • g x) s := by
  have a : Rain w.t n q (fun y => f (w.P y)) :=
    fun y hy i e => r _ (w.send.maps hy) i ((w.zp hy).symm ▸ e)
  obtain ⟨e, b⟩ := coat_peel w.zone (hf.comp w.send) a
  refine ⟨_, ((w.invpow n).smul (b.comp w.recv)).zleft, fun x hx => ?_⟩
  specialize e (w.recv.maps hx)
  dsimp only [coat] at e
  rw [w.zq hx, w.pq hx] at e
  dsimp only
  rw [smul_smul, w.cancel n hx, e]

theorem assess (n) (hf : Fringe (c.pad s) p f)
    (r : Fringe (c.pad s) q (fun x => omega x ^ n • f x)) :
    Fringe (c.pad s) (q - (n:ℕ)*c.c) f := by
  have k := ((w.invpow n).smul r).zleft
  have g : Fringe (c.pad w.t) (q-n*c.c) (fun y => f (w.P y)) := by
    refine fr_div_coat n w.zone (k.comp w.send) (hf.comp w.send) (fun y hy => ?_)
    dsimp only [coat]
    rw [smul_smul, mul_comm, w.cancel n (w.send.maps hy), w.zp hy]
  exact (g.comp w.recv).congr (fun _ hx => congrArg f (w.pq hx))

end Laneway

open WAction

variable {l u : Vec}

theorem fr_dz (b : Brim c s) {a : Tone} (h : Fringe (c.pad s) p a) :
    Fringe (c.pad s) (p-c.c) (dz K a) :=
  Fringe.pi fun i => h.diff b.cozy (basis_price i)

theorem fr_jac (b : Brim c s) (h : Fringe (c.pad s) p u) :
    Fringe (c.pad s) (p-c.c) (Jac u) :=
  Fringe.matrix fun i j => (fr_dz b (h.apply i)).apply j

omit [Tools] in
theorem c_pos (b : Brim c s) : 0 ≤ c.c :=
  b.fit.r0.trans b.fit.rc

theorem fr_expansion (b : Reach d c s) (h : Fringe (c.pad s) p u) :
    Fringe (c.pad s) (p-c.c) (expansion d.g u) := by
  have v := b.fr_inv.restrict b.pad
  have k : Fringe (c.pad s) 0 (christ d.g) :=
    fr_christ v (b.fr_dmg.restrict b.pad)
  have j := fr_jac b.toBrim h
  have u' := h.mono (sub_le_self _ (c_pos b.toBrim))
  refine Fringe.sum fun i _ => Fringe.sum fun m _ =>
    ((v.entry i m).mul ?_).zleft
  exact (j.entry m i).sub (Fringe.sum (s := Finset.univ) fun a _ =>
    ((((k.apply a).apply i).apply m).mul (u'.apply a)).zleft)

/-! ## The divergence hierarchy -/

def stress (l u : Vec) (x : KV 4) : Sq 4 K :=
  omega x ^ 4 • EE.sym (l x) (u x)

def fee (a : Tone) (x : KV 4) : KV 4 :=
  (2 * a x) • dz K omega x

def force (d : Day) (l L u : Vec) (a : Tone) (x : KV 4) : KV 4 :=
  breeze L (expansion d.g l) u x + expansion d.g u x • l x + fee a x

theorem fr_fee (b : Brim c s) {a : Tone} (h : Fringe (c.pad s) p a) :
    Fringe (c.pad s) p (fee a) :=
  ((((Fringe.const (show Price 0 (2:K) by zprice [])).mul h).zleft).smul
    (ring_dz.restrict b.ring)).zright

namespace Framed
variable {a : Tone} (f : Framed d c s m l L)
include f

local notation "θ" => expansion d.g l

theorem fr_breeze (h : Fringe (c.pad s) p u) :
    Fringe (c.pad s) (p-c.c) (breeze L θ u) := by
  have b := f.reach.toBrim
  exact (((fr_jac b h).mulVec f.fr_L).zright.add
    (((fr_jac b f.fr_L).transpose.mulVec h).mono (by rlinear))).add
    (((fr_expansion f.reach f.fr_l).smul h).mono (by rlinear))

theorem fr_stress (h : Fringe (c.pad s) p u) :
    Fringe (c.pad s) p (stress l u) :=
  ((f.fr_power 4).smul (fr_sym f.fr_l h)).zleft

theorem fr_force (h : Fringe (c.pad s) p u) (k : Fringe (c.pad s) p a) :
    Fringe (c.pad s) (p-c.c) (force d l L u a) :=
  ((f.fr_breeze h).add ((fr_expansion f.reach h).smul f.fr_l).zright).add
    ((fr_fee f.reach.toBrim k).mono (sub_le_self _ (c_pos f.reach.toBrim)))

theorem nice_v (h : Fringe (c.pad s) p u) (hx : x ∈ s) : niceV u x :=
  niceV_zoom.mpr (h.holAt f.reach.cozy hx)

theorem nice_a (h : Fringe (c.pad s) p a) (hx : x ∈ s) : nice a x :=
  h.holAt f.reach.cozy hx

theorem nice_omega (hx : x ∈ s) : nice omega x := f.nice_a f.fr_defining hx

theorem drain_stress (h : Fringe (c.pad s) p u)
    (e : ∀ x ∈ s, u x ⬝ᵥ L x = omega x * a x) (hx : x ∈ s) :
    drain d (stress l u) x = omega x ^ 5 • force d l L u a x :=
  (f.steer hx).res_div (f.nice_omega hx) (f.nice_v h hx) (e _ hx)

/-- The fee scalar is recovered from the force with a single transport. -/
theorem recover (h : Fringe (c.pad s) p u) (k : Fringe (c.pad s) p a)
    (e : ∀ x ∈ s, u x ⬝ᵥ L x = omega x * a x)
    (j : Fringe (c.pad s) q (force d l L u a)) :
    Fringe (c.pad s) (q-8*c.c-3*c.c) a := by
  have g : Fringe (c.pad s) q (blow L θ (fun x => omega x ^ 3 * a x)) := by
    refine ((f.fr_power 2).mul (j.dot f.fr_L).zright).zleft.congr (fun x hx => ?_)
    have w := f.steer hx
    have n := f.nice_v h hx
    rw [blow_cube L θ (f.nice_omega hx) (f.nice_a k hx),
      ← blow_congr L θ (n.dot w.ray) (b := fun y => omega y * a y)
        ((f.reach.evs hx).mono fun _ hy => e _ hy),
      pair_self θ n w.ray]
    tensor_linear unfolding [force, fee] [w.isotropic]
  have i := f.timed_blow.estimate ((f.fr_power 3).mul k).zleft
    (fun _ _ hz => by simp [omega_wall hz]) g
  exact (f.assess 3 k (by simpa only [smul_eq_mul] using i)).mono (by norm_num)

theorem recover_force (h : Fringe (c.pad s) p u) (k : Fringe (c.pad s) p a)
    (r : Root s u) (e : ∀ x ∈ s, u x ⬝ᵥ L x = omega x * a x)
    (j : Fringe (c.pad s) q (force d l L u a)) :
    Fringe (c.pad s) (q-30*c.c) u := by
  have c0 := c_pos f.reach.toBrim
  have ak := fr_fee f.reach.toBrim (f.recover h k e j)
  obtain ⟨b, hb, z', B, _⟩ := f.timed_blow.fromRoot (fr_expansion f.reach h)
  let v := fun x => u x + b x • l x
  have hv : Fringe (c.pad s) (p-c.c-8*c.c) v :=
    (h.mono (by rlinear [c0])).add (hb.smul f.fr_l).zright
  have rv : Root s v := fun x hx hz => by
    dsimp [v]; rw [r x hx hz, z' x hx hz, zero_smul, zero_add]
  have ev : Fringe (c.pad s) (q-8*c.c-3*c.c) (breeze L θ v) :=
    ((j.mono (by rlinear [c0])).sub ak).congr (fun x hx => by
      have n := f.nice_a hb hx
      have w := f.steer hx
      dsimp only [force, v]
      rw [breeze_add L θ (f.nice_v h hx) (w.form.smul n), w.breeze_line n, B hx,
        add_sub_cancel_right])
  have vp := f.timed_breeze.estimate hv rv ev
  -- div v is twice div u by triangularity.
  have vb : Fringe (c.pad s) (q-8*c.c-3*c.c-10*c.c-c.c) (blow L θ b) :=
    ((Fringe.const (show Price 0 (1/2:K) by zprice [])).mul
      (fr_expansion f.reach vp)).zleft.congr (fun x hx => by
        have n := f.nice_a hb hx
        have w := f.steer hx
        dsimp only [v]
        rw [expansion_add d.g (f.nice_v h hx) (w.form.smul n), w.expansion_line n, B hx]
        karith)
  have bp := (f.timed_blow.estimate hb z' vb).mono
    (show q-30*c.c ≤ _ from by rlinear)
  exact ((vp.mono (by rlinear [c0])).sub (bp.smul f.fr_l).zright).congr
    (fun _ _ => add_sub_cancel_right ..)

theorem stress_bound (h : Fringe (c.pad s) p u) (k : Fringe (c.pad s) p a)
    (r : Root s u) (e : ∀ x ∈ s, u x ⬝ᵥ L x = omega x * a x)
    (j : Fringe (c.pad s) q (drain d (stress l u))) :
    Fringe (c.pad s) (q-35*c.c) (stress l u) := by
  have i := f.assess 5 (f.fr_force h k) (j.congr (fun _ hx => f.drain_stress h e hx))
  rw [Nat.cast_ofNat] at i
  exact f.fr_stress ((f.recover_force h k r e i).mono (by rlinear))

end Framed

/-! ## Flux from the kernel slots -/

theorem dusk_zone (b : Brim c s) :
    Zone c (s ∩ {x | High c.c (z x)}) where
  fit := b.fit
  cl _ _ hx n := ⟨b.cl hx.1 n, n.share b.fit.u0 le_rfl hx.2⟩
  exact _ hx := b.exact hx.1
  contract x t h ht := by
    obtain ⟨hx, hz : High c.c (z x)⟩ := h
    have hd : Price 0 (dr x) := by
      have v := (b.fr_inward.price hx).neg
      simpa only [inward, neg_neg] using v
    have kt : High c.c (t * z x) := by zprice [price_t ht, hz]
    have u := b.z_contract hx ht
    refine ⟨b.cl hx ⟨?_, ?_⟩, show High _ _ by rwa [u]⟩
    · rw [contract, setZ, add_sub_cancel_left]
      zprice [hz, kt, hd, b.fit.rc]
    · exact fun le _ => by rw [u]; exact (kt.sub hz).mono le

variable {h : Field4}

theorem rain_fifth (b : Brim c s)
    (j : ∀ x ∈ s, z x = 0 → ∀ n ≤ 4, inwardJet n h x = 0)
    (hh : Fringe (c.pad s) p h) :
    Rain s 5 (p-5*c.c) h := by
  intro x hx a ha
  rcases le_or_gt a c.c with le|lt
  · exact (hh.price hx).mono (by norm_num; rlinear [le])
  have g := dusk_zone b
  have k := hh.restrict (Lace.pad_set
    (inter_subset_left (t := {x | High c.c (z x)})))
  have i : x ∈ s ∩ {x | High c.c (z x)} := ⟨hx, ha.price.high lt⟩
  rw [peel_jet 5 g k (fun x hx hz n hn => j x hx.1 hz n (Nat.le_of_lt_succ hn)) i]
  exact ((ha.price.pow 5).smul ((fr_peel g k 5).price i)).mono (by norm_num; rlinear)

def shell (l T : KV 4) (h : Sq 4 K) : KV 4 :=
  h *ᵥ T - ((1/2) * (T ⬝ᵥ (h *ᵥ T))) • l

omit [Tools] in
theorem shell_mul (l T : KV 4) (a : K) (h : Sq 4 K) :
    shell l T (a • h) = a • shell l T h := by
  tensor_linear unfolding [shell]

omit [Tools] in
theorem fill {l T : KV 4} {h : Sq 4 K} (hh : h.IsSymm) (e : l ⬝ᵥ T = 1)
    (k : ∀ v w, l ⬝ᵥ v = 0 → l ⬝ᵥ w = 0 → v ⬝ᵥ (h *ᵥ w) = 0) :
    h = EE.sym l (shell l T h) := by
  let v := fun i => (1 : Sq 4 K) i - (l i) • T
  have a (i) : l ⬝ᵥ v i = 0 := by unfold v; tensor_linear [e]
  have b (i j) := k _ _ (a i) (a j)
  unfold v at b
  tensor_linear unfolding [EE.sym, shell] [hh.eq, b]

omit [Tools] in
theorem fr_shell {T : Vec} (hl : Fringe (c.pad s) 0 l) (ht : Fringe (c.pad s) 0 T)
    (hh : Fringe (c.pad s) p h) :
    Fringe (c.pad s) p (fun x => shell (l x) (T x) (h x)) :=
  let m := (hh.mulVec ht).zright
  let a := (Fringe.const (show Price 0 (1/2:K) by zprice [])).mul (ht.dot m).zleft
  m.sub (a.zleft.smul hl).zright

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R]

theorem sun_price (b : Brim c s) (day : s ⊆ plus c.c) {f : KV 4 → B}
    (h : Fringe (c.pad s) p f) (e : ∀ x ∈ s, 0 < z x → Price q (f x)) :
    Fringe (c.pad s) q f := by
  have k := b.extend_plus h e
  rwa [inter_eq_self_of_subset_left day] at k

variable [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem sun_eq (b : Brim c s) (day : s ⊆ plus c.c) {f g : KV 4 → B}
    (h : Fringe (c.pad s) p f) (k : Fringe (c.pad s) q g)
    (e : ∀ x ∈ s, 0 < z x → f x = g x) :
    EqOn f g s := by
  intro x hx
  by_contra ne
  obtain ⟨a, v⟩ := exists_exact (sub_ne_zero.mpr ne)
  have i := sun_price b day
    ((h.mono (min_le_left p q)).sub (k.mono (min_le_right p q)))
    (q := a+1) (fun x hx hz => by rw [e x hx hz, sub_self]; exact .zero)
  exact v.low ((i.price hx).high (by rlinear))

end

theorem Framed.flux (f : Framed d c s m l L)
    (day : s ⊆ plus c.c)
    {T : Vec} (ht : Fringe (c.pad s) 0 T) (e : ∀ x ∈ s, l x ⬝ᵥ T x = 1)
    (hh : Fringe (c.pad s) p h)
    (sym : ∀ x ∈ s, (h x).IsSymm)
    (jet : ∀ x ∈ s, z x = 0 → ∀ n ≤ 4, inwardJet n h x = 0)
    (ker : ∀ x ∈ s, 0 < z x → ∀ v w,
      l x ⬝ᵥ v = 0 → l x ⬝ᵥ w = 0 → v ⬝ᵥ (h x *ᵥ w) = 0)
    (small : ∀ x ∈ s, 0 < z x → Price q (drain d h x)) :
    Fringe (c.pad s) (q-35*c.c) h := by
  have b := f.reach.toBrim
  obtain ⟨g, hg, k⟩ := f.divide hh (rain_fifth b jet hh)
  let j := fun x => shell (l x) (T x) (g x)
  let u := fun x => omega x • j x
  have hj : Fringe (c.pad s) (p-5*c.c) j := fr_shell f.fr_l ht hg
  have hu : Fringe (c.pad s) (p-5*c.c) u := (f.fr_defining.smul hj).zleft
  have hv := f.fr_stress hu
  have eq : EqOn h (stress l u) s := by
    refine sun_eq b day hh hv (fun x hx hz => ?_)
    rw [fill (sym x hx) (e x hx) (ker x hx hz), k hx]
    dsimp only [stress, u, j]
    rw [shell_mul]
    tensor_linear unfolding [EE.sym]
  have hd := sun_price b day (f.reach.fr_drain hh) small
  have m := hd.congr (f' := drain d (stress l u)) (fun _ hx =>
    (locally_drain d).congr (hh.holAt b.cozy hx) ((b.evs hx).mono (fun _ hy => eq hy)))
  exact (f.stress_bound hu (hj.dot f.fr_L).zright
    (fun x _ hz => by simp only [u, omega_wall hz, zero_smul])
    (fun _ _ => by dsimp only [u]; tensor_linear) m).congr eq.symm

/-! ## Solves with mute region -/

structure Wire [Zero B] [Prices B] [Arcs B] {R : Type} [Reps B R]
    (c : Lace) (s m : Set (KV 4)) (p : ℝ) (v : KV 4 → B) : Prop where
  fr : Fringe (c.pad s) p v
  mute : Silent m v

section
omit [Tools]

variable [Zero B] [Prices B] [Arcs B] {R : Type} [Reps B R] {v : KV 4 → B}

theorem Wire.mono (h : Wire c s m p v) (le : q ≤ p) :
    Wire c s m q v :=
  ⟨h.fr.mono le, h.mute⟩

theorem Wire.zero (h : Wire c s m p v) (hx : x ∈ m) : v x = 0 := h.mute hx

theorem Timed.solve {op cost} (t : Timed c s m cost op) (h : Wire c s m p v) :
    ∃ w, Wire c s m (p-cost) w ∧ EqOn (op w) v s := by
  obtain ⟨w, i, _, e, z⟩ := t.fromRoot h.fr
  exact ⟨_, ⟨i, z h.mute⟩, e⟩

end

structure Wired (d : Day) (c : Lace) (s m : Set (KV 4)) (l L : Vec) extends Framed d c s m l L where
  shut ⦃x : KV 4⦄ : x ∈ s → High c.c (z x) → x ∈ m

namespace Wired

variable (f : Wired d c s m l L)
include f

local notation "θ" => expansion d.g l

section

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R]
variable {v : KV 4 → B}

omit [Tools] [Module K B] [Cart B] in
theorem root (h : Wire c s m p v) : Root s v :=
  fun _ hx hz => h.zero (f.shut hx (hz.symm ▸ .zero))

variable [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem split (h : Wire c s m p v) (n : ℕ) :
    ∃ a, Wire c s m (p-n*c.c) a ∧ EqOn v (fun x => omega x ^ n • a x) s := by
  have r : Rain s n (p-n*c.c) v := by
    intro x hx w hw
    rcases le_or_gt w c.c with i|i
    · exact (h.fr.price hx).mono
        (by rlinear [mul_le_mul_of_nonneg_left i (Nat.cast_nonneg (α := ℝ) n)])
    · rw [h.zero (f.shut hx (hw.price.high i))]
      exact .zero
  obtain ⟨a, k, e⟩ := f.divide h.fr r
  refine ⟨_, ⟨k, f.mute.eq_off (k.restrict (Lace.pad_set f.sub))
    (Fringe.zero (p := 0)) (fun x hx hz => ?_)⟩, e⟩
  exact (smul_eq_zero.mp ((e (f.sub hx)).symm.trans (h.zero hx))).resolve_left
    (pow_ne_zero _ (omega_ne f.reach (f.sub hx) hz))

end

variable {a : Tone}

theorem kernel (h : Wire c s m p a)
    (e : EqOn (blow L θ a) 0 s) : EqOn a 0 s :=
  f.timed_blow.zero h.fr (f.root h) e

omit [Tools] in
theorem send_L (h : Wire c s m p u) :
    Wire c s m p (fun x => u x ⬝ᵥ L x) :=
  ⟨(h.fr.dot f.fr_L).zright, fun _ hx => by simp [h.zero hx]⟩

theorem ex (h : Wire c s m p u) :
    Wire c s m (p-c.c) (expansion d.g u) := by
  refine ⟨fr_expansion f.reach h.fr, fun x hx => ?_⟩
  have dv := dv_congr (f.nice_v h.fr (f.sub hx)) (g := fun _ => 0)
    ((f.mute.evs hx).mono fun _ hy => h.zero hy)
  rw [dv_const] at dv
  rw [Pi.zero_apply]
  tensor_linear unfolding [expansion, nablaCov, EE.nablaCov] [dv, h.zero hx]

theorem root_fee (h : Wire c s m p u) :
    ∃ a, Wire c s m (p-11*c.c) a ∧
      EqOn (blow L θ (fun x => omega x * a x)) (fun x => (u x - fee a x) ⬝ᵥ L x) s := by
  have j := f.send_L h
  have w : Wire c s m p (fun x => omega x ^ 2 * (u x ⬝ᵥ L x)) :=
    ⟨((f.fr_power 2).mul j.fr).zleft, fun _ hx => by simp [h.zero hx]⟩
  obtain ⟨v, hv, e⟩ := f.timed_blow.solve w
  obtain ⟨a, ha, k⟩ := f.split hv 3
  refine ⟨_, ha.mono (by rw [Nat.cast_ofNat]; rlinear), ?_⟩
  intro x hx
  beta_reduce
  have no := f.nice_omega hx
  have n := f.nice_a ha.fr hx
  by_cases hz : z x = 0
  · have i := f.shut hx (hz.symm ▸ .zero)
    unfold blow
    tensor_linear unfolding [drive, fee] [D_mul no n, omega_wall hz, ha.zero i, h.zero i]
  have g := blow_congr L θ (f.nice_a hv.fr hx) (b := fun y => omega y ^ 3 * a y)
    ((f.reach.evs hx).mono fun _ hy => k hy)
  rw [blow_cube L θ no n, e hx] at g
  have m := mul_left_cancel₀ (pow_ne_zero 2 (omega_ne f.reach hx hz)) g
  tensor_linear unfolding [fee] [m]

theorem solve_force (h : Wire c s m p u) :
    ∃ v a, Wire c s m (p-30*c.c) v ∧
      (∀ x ∈ s, v x ⬝ᵥ L x = omega x * a x) ∧ EqOn (force d l L v a) u s := by
  have c0 := c_pos f.reach.toBrim
  obtain ⟨a, ha, A⟩ := f.root_fee h
  have g : Wire c s m (p-11*c.c) (fun x => u x - fee a x) :=
    ⟨(h.fr.mono (by rlinear [c0])).sub (fr_fee f.reach.toBrim ha.fr),
      fun _ hx => by simp [fee, ha.zero hx, h.zero hx]⟩
  obtain ⟨v, hv, V⟩ := f.timed_breeze.solve g
  have e : ∀ x ∈ s, v x ⬝ᵥ L x = omega x * a x := by
    have w : Wire c s m (p-11*c.c-10*c.c) (fun x => v x ⬝ᵥ L x - omega x * a x) :=
      ⟨(f.send_L hv).fr.sub ((f.fr_defining.mul ha.fr).mono (by rlinear [c0])),
        fun _ hx => by simp [hv.zero hx, ha.zero hx]⟩
    intro x hx
    refine sub_eq_zero.mp (f.kernel w (fun y hy => ?_) hx)
    have n := f.nice_v hv.fr hy
    have r := (f.steer hy).ray
    rw [blow_sub L θ (n.dot r) ((f.nice_omega hy).mul (f.nice_a ha.fr hy)),
      pair_self θ n r, V hy, A hy]
    simp
  have i := f.ex hv
  have j : Wire c s m (p-11*c.c-10*c.c-c.c) (fun x => (1/2) * expansion d.g v x) :=
    ⟨((Fringe.const (show Price 0 (1/2:K) by zprice [])).mul i.fr).zleft,
      fun _ hx => by simp [i.zero hx]⟩
  obtain ⟨b, hb, B⟩ := f.timed_blow.solve j
  refine ⟨fun x => v x - b x • l x, a,
    ⟨(hv.fr.mono (by rlinear [c0])).sub ((hb.fr.smul f.fr_l).mono (by rlinear)),
      fun _ hx => by simp [hv.zero hx, hb.zero hx]⟩,
    fun _ hx => by tensor_linear [(f.steer hx).isotropic, e _ hx],
    fun x hx => ?_⟩
  have n := f.nice_a hb.fr hx
  have r := f.steer hx
  rw [force, breeze_sub L θ (f.nice_v hv.fr hx) (r.form.smul n),
    expansion_sub d.g (f.nice_v hv.fr hx) (r.form.smul n),
    r.breeze_line n, r.expansion_line n, V hx, B hx]
  tensor_linear

theorem pay (h : Wire c s m p u) :
    ∃ H : Field4, Wire c s m (p-35*c.c) H ∧ (∀ x ∈ s, (H x).IsSymm) ∧
      EqOn (drain d H) u s := by
  obtain ⟨g, hg, e⟩ := f.split h 5
  obtain ⟨v, a, hv, j, F⟩ := f.solve_force hg
  refine ⟨_, ⟨(f.fr_stress hv.fr).mono (by rw [Nat.cast_ofNat]; rlinear), fun _ hx => ?_⟩,
    fun _ _ => (sym_symm _ _).smul _, fun _ hx => ?_⟩
  · rw [stress, hv.zero hx, Pi.zero_apply]
    tensor_linear unfolding [EE.sym]
  · rw [f.drain_stress hv.fr j hx, F hx, e hx]

omit [Tools] in
theorem source (hh : Wire c s m p h) :
    Wire c s m p (fun x => (h x)ᵀ *ᵥ L x) :=
  ⟨(hh.fr.transpose.mulVec f.fr_L).zright, fun _ hx => by simp [hh.zero hx]⟩

theorem pale (hh : Wire c s m p h) :
    ∃ H : Field4, Wire c s m (p-2*c.c) H ∧ (∀ x ∈ s, (H x).IsSymm) ∧
      ∀ x ∈ s, L x ⬝ᵥ ((h x + vary d H x) *ᵥ L x) = 0 := by
  obtain ⟨u, hu, U⟩ := f.timed_drive.solve (f.send_L (f.source hh))
  obtain ⟨v, hv, k⟩ := f.split hu 2
  obtain ⟨a, ha, A⟩ := f.timed_drive.solve hv
  refine ⟨fun x => a x • d.g x,
    ⟨(ha.fr.smul (f.reach.fr_g.restrict f.reach.pad)).mono
      (by rw [Nat.cast_ofNat]; rlinear), fun _ hx => by simp [ha.zero hx]⟩,
    fun _ hx => (f.steer hx).metric.isSymm.smul _, fun x hx => ?_⟩
  have e : EqOn u (fun x => omega x ^ 2 * drive L a x) s := by
    intro y hy
    beta_reduce
    rw [k hy, A hy]
    rfl
  rw [Matrix.add_mulVec, dotProduct_add, vary, (f.steer hx).color (f.nice_omega hx)
    (f.nice_a ha.fr hx),
    ← drive_congr L (f.nice_a hu.fr hx) ((f.reach.evs hx).mono fun _ hy => e hy), U hx]
  tensor_linear

theorem release (w : Wire c s m p u) (t : ∀ x ∈ s, u x ⬝ᵥ L x = 0) :
    ∃ b, Wire c s m (p-14*c.c) b ∧ (∀ x ∈ s, b x ⬝ᵥ L x = 0) ∧
      ∀ x ∈ s, omega x ^ 4 • breeze L θ b x = - u x := by
  obtain ⟨v, hv, e⟩ := f.split w 4
  have i : Wire c s m (p-(4:ℕ)*c.c) (fun x => -v x) :=
    ⟨hv.fr.neg, fun _ hx => by simp [hv.zero hx]⟩
  obtain ⟨b, hb, B⟩ := f.timed_breeze.solve i
  refine ⟨_, hb.mono (by rw [Nat.cast_ofNat]; rlinear),
    fun _ hx => f.kernel (f.send_L hb) (fun y hy => ?_) hx,
    fun _ hx => by rw [B hx, e hx]; exact smul_neg ..⟩
  rw [pair_self θ (f.nice_v hb.fr hy) (f.steer hy).ray, B hy]
  by_cases hz : z y = 0
  · beta_reduce
    rw [f.root hv _ hy hz]
    simp
  · apply mul_left_cancel₀ (pow_ne_zero 4 (omega_ne f.reach hy hz))
    rw [Pi.zero_apply]
    tensor_linear [t _ hy, (e hy).symm]

theorem hoist (w : Wire c s m p u) (t : ∀ x ∈ s, u x ⬝ᵥ L x = 0) :
    ∃ Y, Wire c s m (p-2*c.c) Y ∧ (∀ x ∈ s, l x ⬝ᵥ Y x = 0) ∧
      EqOn (bracket L Y) (fun x => (2 * omega x ^ 2) • ((d.g x)⁻¹ *ᵥ u x)) s := by
  have i := ((Fringe.const (show Price 0 (2:K) by zprice [])).mul (f.fr_power 2)).zleft
  have j := f.reach.fr_inv.restrict f.reach.pad
  obtain ⟨Y, hY, E⟩ := f.timed_bracket.solve ⟨(i.smul (j.mulVec w.fr).zleft).zleft,
    fun _ hx => by simp [w.zero hx]⟩
  have k : Wire c s m (p-2*c.c) (fun x => l x ⬝ᵥ Y x) :=
    ⟨(f.fr_l.dot hY.fr).zleft, fun _ hx => by simp [hY.zero hx]⟩
  refine ⟨_, hY, fun _ hx => f.timed_drive.zero k.fr (f.root k) (fun y hy => ?_) hx, E⟩
  have r := f.steer hy
  rw [r.bracket_l (f.nice_v hY.fr hy), E hy, Pi.zero_apply]
  tensor_linear [r.metric.isMetric.inv_isSymm.eq, r.raised, t y hy]

theorem beam (hh : Wire c s m p h)
    (t : ∀ x ∈ s, L x ⬝ᵥ (h x *ᵥ L x) = 0) :
    ∃ H : Field4, Wire c s m (p-16*c.c) H ∧ (∀ x ∈ s, (H x).IsSymm) ∧
      ∀ x ∈ s, ∀ v, l x ⬝ᵥ v = 0 → L x ⬝ᵥ ((h x + vary d H x) *ᵥ v) = 0 := by
  obtain ⟨b, hb, tb, B⟩ := f.release (f.source hh) (fun x hx => by tensor_linear [t x hx])
  obtain ⟨Y, hY, e, k⟩ := f.hoist hb tb
  have g := f.reach.fr_g.restrict f.reach.pad
  refine ⟨rib l (fun x => d.g x *ᵥ Y x),
    ⟨(fr_sym f.fr_l (g.mulVec hY.fr).zleft).mono (by rlinear), fun _ hx => ?_⟩,
    fun _ _ => sym_symm .., fun x hx v vl => ?_⟩
  · dsimp only [rib]
    rw [hY.zero hx, Pi.zero_apply]
    tensor_linear unfolding [EE.sym]
  · have a := f.reach.evs hx
    rw [Matrix.add_mulVec, dotProduct_add, vary, (f.steer hx).cut_ray (f.nice_omega hx)
      (f.nice_v hY.fr hx) (f.nice_v hb.fr hx) (a.mono fun _ hy => e _ hy)
      (a.mono fun _ hy => k hy) vl]
    tensor_linear [B x hx]

theorem kill (hh : Wire c s m p h) :
    ∃ H : Field4, Wire c s m (p-20*c.c) H ∧ (∀ x ∈ s, (H x).IsSymm) ∧
      ∀ x ∈ s, ∀ v, l x ⬝ᵥ v = 0 → L x ⬝ᵥ ((h x + vary d H x) *ᵥ v) = 0 := by
  obtain ⟨a, ha, sa, e⟩ := f.pale hh
  have C := f.reach.cozy
  have c0 := c_pos f.reach.toBrim
  have r : Wire c s m (p-4*c.c) (h + vary d a) := by
    refine ⟨(hh.fr.mono (by rlinear [c0])).add ((f.reach.fr_vary ha.fr).mono ?_), fun x hx => ?_⟩
    · have b : c.fee ≤ c.c := max_le f.reach.fit.rc f.reach.fit.uc
      rlinear [b]
    · rw [Pi.add_apply, hh.zero hx, zero_add,
        (locally_vary d).congr (g := 0) (ha.fr.holAt C (f.sub hx))
          ((f.mute.evs hx).mono fun _ hy => ha.zero hy),
        (locally_vary d).zero]
      rfl
  obtain ⟨b, hb, sb, j⟩ := f.beam r e
  refine ⟨a+b, ⟨(ha.fr.mono (by rlinear [c0])).add (hb.fr.mono (by rlinear)),
    fun _ hx => by simp [ha.zero hx, hb.zero hx]⟩,
    fun _ hx => (sa _ hx).add (sb _ hx), fun x hx v vl => ?_⟩
  rw [(locally_vary d).add (ha.fr.holAt C hx) (hb.fr.holAt C hx), ← add_assoc]
  exact j x hx v vl

end Wired

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.Ray
