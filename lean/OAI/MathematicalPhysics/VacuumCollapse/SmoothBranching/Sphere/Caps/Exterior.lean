module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Cuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Boundary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Schwarzschild to both sides

For SB Io1.2. Complete the cut potentials through the bent exterior.
The matching on the cut fixes the Killing times to first derivative;
their additive constants can be chosen so the cut tips agree on a
horizontal. Here we use this for radius matching all along the outer
common cut, and through the divider as required for the Scri problem.

The `Static` exterior has coordinates a and y (we use the same symbols
also for the functions identifying these with the null labels): a
specifies the Killing-retarded time by the ray's isotropic radius at
Killing time zero, y is regular even through Scri. `Sheet` expresses
the resulting DN potential in labels u,v. For each cap, on the divider
a=L; we choose a(−u) with the correct Killing Jacobian near the divider
for the cut. And y(v) is chosen from a(v) of the *opposite* cap, via
static time reversal followed by the bending prescription used for the
quiet edge. We have a(t)=t outside a tiny interval around L (on the
range needed); in particular we have identity in isotropic radius as
required at the edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

section
namespace Schwarz

open _root_.Set _root_.Filter Static Static.Raw
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

/-! ## Static profiles in optical coordinates -/

/-- Isotropic label `a` of a ray; conformal coordinate `y` along it. -/
def chart (a y : ℝ) (θ : V 3) := tx (a*y) (a • θ)

structure Large (m a : ℝ) : Prop where
  mass : 0 ≤ m
  wide : 20000 * m < a

structure Box (m a y : ℝ) : Prop extends Large m a where
  strip : a*y ∈ Ioo (-1/4) (9/4)

def pole : V 3 := Pi.single 0 1

lemma unit : rad pole = 1 := rad_eq_one.mpr (by simp [pole])

/-- Killing-retarded time of this ray. -/
def U (m a : ℝ) := ret m (a • pole)

/-- Conformal coordinate on a bent cut. -/
def Y (m R a : ℝ) := B m R (a • pole) / a

/-- Reciprocal area radius (signed). -/
def D (m a y : ℝ) := y / L m (chart a y pole)

/-- y-derivative of D. -/
def density (m a y : ℝ) :=
  (1 - 2*m * D m a y) / ((1 - 2*m*y) * L m (chart a y pole) ^ 2)

@[simp] lemma sp_chart (a y θ) : sp (chart a y θ) = a • θ := sp_tx ..

@[simp] lemma chart_zero (a y θ) : chart a y θ 0 = a*y := rfl

variable {m R a b y : ℝ} {θ : V 3}

namespace Large

variable (h : Large m a)

include h

lemma pos : 0 < a := by rarith [h.mass, h.wide]

lemma eventually : ∀ᶠ x in 𝓝 a, Large m x :=
  (eventually_gt_nhds h.wide).mono fun _ hx => ⟨h.mass, hx⟩

lemma radius (hθ : rad θ = 1) : rad (a • θ) = a := by
  rw [rad_smul, hθ, abs_of_pos h.pos, mul_one]

lemma direction (hθ : rad θ = 1) : dir (a • θ) = θ := by
  rw [dir_smul h.pos, dir, hθ, inv_one, one_smul]

lemma outer (hθ : rad θ = 1) : Outer m (a • θ) :=
  ⟨h.mass, (h.radius hθ).symm ▸ h.wide⟩

lemma cd_U : ContDiffAt ℝ ∞ (U m) a :=
  (h.outer unit).ret_smooth.cd.comp a (contDiffAt_id.smul contDiffAt_const)

lemma d_U :
    deriv (U m) a = -alpha (2*m / a) := by
  have p := (hasDerivAt_id' a).smul_const pole
  rw [one_smul] at p
  have d := (h.outer unit).da_ret pole
  refine (d.diff.hasFDerivAt.comp_hasDerivAt a p).deriv.trans (d.eq.trans ?_)
  rw [h.direction unit, rad_eq_one.mp unit, mul_one, z, h.radius unit]

lemma neg : deriv (U m) a < 0 := by
  rw [h.d_U]
  simpa only [neg_neg_iff_pos, z, h.radius unit] using (h.outer unit).alpha_pos

lemma bend_time (y) (hθ : rad θ = 1) :
    bend m R (chart a y θ) 0 = a * (Y m R a - y) := by
  rw [bend_zero, sp_chart, chart_zero, mul_sub, Y, mul_div_cancel₀ _ h.pos.ne',
    B_eq ((h.radius hθ).trans (h.radius unit).symm)]

variable (y)

lemma sp_outer (hθ : rad θ = 1) : Outer m (sp (chart a y θ)) :=
  sp_chart .. ▸ h.outer hθ

lemma a_eq (hθ : rad θ = 1) : rad (sp (chart a y θ)) = a := by
  rw [sp_chart, h.radius hθ]

lemma y_eq (hθ : rad θ = 1) : Far.y (chart a y θ) = y := by
  rw [y_ratio (h.sp_outer _ hθ).ne_zero, h.a_eq _ hθ, chart_zero,
    mul_div_cancel_left₀ _ h.pos.ne']

lemma ang_eq (hθ : rad θ = 1) : ang (chart a y θ) = θ := by
  rw [ang, sp_chart, h.direction hθ]

lemma ret_eq (hθ : rad θ = 1) : ret m (sp (chart a y θ)) = U m a := by
  rw [ret, h.a_eq _ hθ, U, ret, h.radius unit]

lemma L_eq (hθ : rad θ = 1) : L m (chart a y θ) = L m (chart a y pole) := by
  simp only [L, z, chart_zero, h.a_eq _ hθ, h.a_eq _ unit]

lemma D_eq (hθ : rad θ = 1) :
    Far.y (chart a y θ) / L m (chart a y θ) = D m a y := by
  rw [h.y_eq _ hθ, h.L_eq _ hθ, D]

end Large

namespace Box

variable (h : Box m a y)

include h

lemma zone (hθ : rad θ = 1) : Zone m (chart a y θ) :=
  ⟨h.sp_outer _ hθ, h.strip⟩

lemma l_pos : 0 < L m (chart a y pole) := (h.zone unit).L_pos

lemma cd_D : ContDiffAt ℝ ∞ (Function.uncurry (D m)) (a, y) :=
  contDiffAt_snd.div ((h.zone unit).L_smooth.cd.comp (a, y)
    ((contDiffAt_fst.mul contDiffAt_snd).tx (contDiffAt_fst.smul contDiffAt_const)))
      h.l_pos.ne'

lemma lapse (hθ : rad θ = 1) :
    lap m (chart a y θ) =
      -deriv (U m) a * density m a y * L m (chart a y θ) ^ 2 := by
  rw [(h.zone hθ).lap_eq, h.y_eq _ hθ, h.L_eq _ hθ, h.d_U, z, h.a_eq _ hθ,
    density, D, ← div_div, mul_assoc (- -_), div_mul_cancel₀ _ (pow_ne_zero _ h.l_pos.ne')]
  rarith

lemma density_pos : 0 < density m a y := by
  have pos := (h.zone unit).lap_pos
  rwa [h.lapse unit, mul_pos_iff_of_pos_right (pow_pos h.l_pos 2),
    mul_pos_iff_of_pos_left (neg_pos.mpr h.neg)] at pos

lemma eventually : ∀ᶠ z in 𝓝 (a, y), Box m z.1 z.2 := by
  filter_upwards [continuousAt_fst.eventually h.toLarge.eventually,
    (continuousAt_fst.mul continuousAt_snd).eventually
      (isOpen_Ioo.mem_nhds h.strip)] with z large strip
  exact ⟨large, strip⟩

end Box

/-! ## Chart differentials -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A directional calculation in the optical chart. -/
structure Path (m : ℝ) (q v : E) (a y : E → ℝ) (θ : E → V 3)
    (a' y' : ℝ) (θ' : V 3) : Prop where
  large : Large m (a q)
  sphere : ∀ᶠ x in 𝓝 q, rad (θ x) = 1
  da : DA q v a a'
  dy : DA q v y y'
  dθ : DA q v θ θ'

def point (a y : E → ℝ) (θ : E → V 3) (q : E) := chart (a q) (y q) (θ q)

namespace Path

variable {q v : E} {a y : E → ℝ} {θ : E → V 3} {a' y' : ℝ} {θ' : V 3}
variable (h : Path m q v a y θ a' y' θ')

include h

local notation "p" => point a y θ q
local notation "p'" => fderiv ℝ (point a y θ) q v

lemma unit : rad (θ q) = 1 := h.sphere.self_of_nhds

lemma outer : Outer m (sp p) := h.large.sp_outer _ h.unit

lemma radius : rad (sp p) = a q := h.large.a_eq _ h.unit

lemma sp_ne : sp p ≠ 0 := h.outer.ne_zero

lemma eventually : ∀ᶠ x in 𝓝 q, Large m (a x) ∧ rad (θ x) = 1 :=
  (h.da.diff.continuousAt.eventually h.large.eventually).and h.sphere

lemma tangent : DA q v (point a y θ) p' :=
  DA.ofDiff ((h.da.mul h.dy).tx' (h.da.smul h.dθ)).diff v

lemma dt : -(a q) * (Far.dt p ⬝ᵥ p') = a' := by
  rw [← h.radius]
  exact (h.tangent.chain (da_rho h.sp_ne _)).unique h.da <|
    h.eventually.mono fun _ hx => hx.1.a_eq _ hx.2

lemma d_y : Far.dy p ⬝ᵥ p' = y' :=
  (h.tangent.chain (da_y h.sp_ne _)).unique h.dy <|
    h.eventually.mono fun _ hx => hx.1.y_eq _ hx.2

lemma d_ang : fderiv ℝ ang p p' = θ' :=
  (h.tangent.chain (DA.ofCd (ang_cd h.sp_ne) _)).unique h.dθ <|
    h.eventually.mono fun _ hx => hx.1.ang_eq _ hx.2

lemma d_U : fderiv ℝ (ret m ∘ sp) p p' = a' * deriv (U m) (a q) :=
  (h.tangent.chain (DA.ofDiff (h.outer.da_U p').diff _)).unique
    (h.da.unary (h.large.cd_U.differentiableAt (by simp)).hasDerivAt) <|
    h.eventually.mono fun _ hx => hx.1.ret_eq _ hx.2

lemma d_D (hb : Box m (a q) (y q)) :
    DA q v (fun x => D m (a x) (y x))
      (a' * deriv (U m) (a q) *
        ((1 - 2*m*D m (a q) (y q)) * D m (a q) (y q)^2 / 2) +
       y' * density m (a q) (y q)) := by
  have zone : Zone m p := hb.zone h.unit
  have d := DA.ofDiff ((da_y h.sp_ne p').div
    (DA.ofCd zone.L_smooth.cd _) zone.L_pos.ne').diff p'
  refine (h.tangent.chain (d.change ?_)).congr (h.eventually.mono fun _ hx =>
    hx.1.D_eq _ hx.2)
  change fderiv ℝ (fun u => Far.y u / L m u) p p' = _
  rw [zone.d_y_div_L, h.d_U, (da_y h.sp_ne _).eq, h.d_y]
  rw [point, hb.D_eq _ h.unit, hb.y_eq _ h.unit, hb.L_eq _ h.unit, density]
  rarith

end Path

lemma d_D {q v : E} {a y : E → ℝ} {a' y' : ℝ}
    (hb : Box m (a q) (y q)) (da : DA q v a a') (dy : DA q v y y') :
    fderiv ℝ (fun x => D m (a x) (y x)) q v =
      a' * deriv (U m) (a q) *
        ((1 - 2*m*D m (a q) (y q)) * D m (a q) (y q)^2 / 2) +
       y' * density m (a q) (y q) :=
  have path : Path m q v a y (fun _ => pole) a' y' 0 :=
    ⟨hb.toLarge, Eventually.of_forall (fun _ => unit), da, dy, DA.const _⟩
  (path.d_D hb).eq

end

/-! ## On the horizontal part -/

lemma Large.y_horizontal (h : Large m a) (ha : a ≤ 2*R) :
    Y m R a = F m (a • pole) / a := by
  rw [Y, B_eq_F (h.outer unit).rad_pos (by rw [h.radius unit]; exact ha)]

lemma diagonal (h : Large m a) (ha : a ≤ 2*R) :
    D m a (Y m R a) = (areal m a)⁻¹ := by
  have e : chart a (Y m R a) pole = bottom m (a • pole) := by
    rw [chart, h.y_horizontal ha, mul_div_cancel₀ _ h.pos.ne', bottom]
  rw [← h.D_eq _ unit, ← inv_div, e, ← r, (h.outer unit).r_bottom, h.radius unit]

private lemma horizontal (h : Box m a (Y m R b)) (g : Large m b) (hb : b ≤ 2*R) :
    2*m < (D m a (Y m R b))⁻¹ ∧
    star m (D m a (Y m R b))⁻¹ = -(U m a + U m b)/2 := by
  have pos : 0 < Y m R b := g.y_horizontal hb ▸ div_pos (g.outer unit).F_pos g.pos
  rw [← h.D_eq _ unit, inv_div, ← r]
  have z := h.zone unit
  have bul : Bulk _ _ := ⟨z, (mul_pos h.pos pos).ne'⟩
  refine ⟨z.r_lower (mul_pos h.pos pos), ?_⟩
  have e : 1 / Y m R b = rad (b • pole) / F m (b • pole) := by
    rw [g.y_horizontal hb, g.radius unit, one_div, inv_div]
  rw [bul.star_r, h.y_eq _ unit, h.ret_eq _ unit, e, (g.outer unit).starF]
  unfold U
  rarith

/-- Time reversal, from the star formula for the radius. -/
lemma symmetry (h : Box m a (Y m R b)) (g : Box m b (Y m R a))
    (ha : a ≤ 2*R) (hb : b ≤ 2*R) :
    D m a (Y m R b) = D m b (Y m R a) := by
  obtain ⟨l, e⟩ := horizontal h g.toLarge hb
  obtain ⟨l', e'⟩ := horizontal g h.toLarge ha
  exact inv_injective ((star_mono h.mass).injOn l l' (by rw [e, e', add_comm]))

/-! ## On the bent cut -/

namespace Large

variable [Static.API] (h : Large m a)

include h

lemma cd_Y : ContDiffAt ℝ ∞ (Y m R) a :=
  (((API.outerFacts (h.outer unit)).B_cd R).comp a
    (contDiffAt_id.smul contDiffAt_const)).div contDiffAt_id h.pos.ne'

lemma Y_pos : 0 < Y m R a ↔ a < 10*R := by
  rw [Y, div_pos_iff_of_pos_right h.pos,
    (API.outerFacts (h.outer unit)).B_pos, h.radius unit]

lemma Y_nonneg : 0 ≤ Y m R a ↔ a ≤ 10*R := by
  rw [Y, le_div_iff₀ h.pos, zero_mul,
    (API.outerFacts (h.outer unit)).B_nonneg, h.radius unit]

lemma Y_end (ha : a = 10*R) : Y m R a = 0 :=
  le_antisymm (not_lt.mp (fun hp => (h.Y_pos.mp hp).ne ha)) (h.Y_nonneg.mpr ha.le)

lemma cross_box (g : Large m b) (close : a ≤ (21/20) * b) (hb : b ≤ 10*R) :
    Box m a (Y m R b) := by
  have hy := g.Y_nonneg.mpr hb
  have upper : b * Y m R b < 21/10 := by
    rw [Y, mul_div_cancel₀ _ g.pos.ne']
    exact ((API.outerFacts (g.outer unit)).B_le_F R).trans_lt (g.outer unit).F_bounds.2
  exact ⟨h, (by rarith [h.pos * hy]), by rarith [close * hy, upper]⟩

/-- Strict decrease all the way to Scri, by differentiating the bend time. -/
lemma Y_neg (ha : a ≤ 10*R) : deriv (Y m R) a < 0 := by
  let f := Y m R
  let P := point id f (fun _ => pole)
  have path : Path m a 1 id f (fun _ => pole) 1 (deriv f a) 0 :=
    ⟨h, Eventually.of_forall (fun _ => unit), DA.self _ _, DA.ofCd h.cd_Y 1, DA.const _⟩
  let v := fderiv ℝ P a 1
  have du : -a * (Far.dt (P a) ⬝ᵥ v) = 1 := path.dt
  have dy : Far.dy (P a) ⬝ᵥ v = deriv f a := path.d_y
  have e : (fun u => bend m R (P u) 0) =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [h.eventually] with u hu
    change bend m R (chart u (Y m R u) _) 0 = 0
    rw [hu.bend_time _ unit, sub_self, mul_zero]
  have outer : Outer m (sp (P a)) := path.outer
  have radius : rad (sp (P a)) = a := path.radius
  have eq : jacmat (bend m R) (P a) 0 ⬝ᵥ v = 0 := by
    have d := DA.ofCd (API.bend_cd R outer) v
    exact (congrFun (jacmat_mulVec (bend m R) (P a) v) 0).trans
      ((path.tangent.chain (d.chain (da_zero _ _))).unique (DA.const _) e)
  obtain ⟨c, pos, j⟩ := API.d_bend outer (show 0 < R by rarith [ha, h.pos])
    (mul_nonneg h.pos.le (h.Y_nonneg.mpr ha))
    (sub_nonpos.mp e.eq_of_nhds.le)
  rw [j, radius, sub_dotProduct, smul_dotProduct, smul_dotProduct, dy,
    smul_eq_mul, smul_eq_mul] at eq
  apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
  change a^2 * deriv f a < _
  rarith [eq * a, du * c, pos]

end Large

/-! ## Double null coordinates on the exterior -/

lemma nat_bound (n : ℕ) : (n : ℕ∞ω) < ∞ := by exact_mod_cast (ENat.natCast_lt_top n)

structure Sheet where
  m : ℝ
  a : ℝ → ℝ
  y : ℝ → ℝ

namespace Sheet

variable (S : Sheet)

/-- From DN labels u, v to exterior coordinates a(−u), y(v). -/
def left (z : ℝ × ℝ) := S.a (-z.1)
def right (z : ℝ × ℝ) := S.y z.2

def k (t : ℝ) := -deriv (U S.m ∘ S.a) t

def area (z : ℝ × ℝ) := D S.m (S.left z) (S.right z)

def dn : DN := fun z =>
  ⟨-(S.k (-z.1)) * dv S.area z, S.area z, 0⟩

lemma lapse (z) : S.dn.h z = -(S.k (-z.1)) * dv S.dn.ρ z := rfl

/-- In the chart, and with enough regularity to work at order k as well
as to get 40 extra derivatives of the area. -/
structure Valid (k : ℕ) (z : ℝ × ℝ) : Prop where
  order : 10 ≤ k
  inc : Increasing (k+40) S.a (-z.1)
  cd_y : ContDiffAt ℝ (k+40 : ℕ) S.y z.2
  neg : deriv S.y z.2 < 0
  box : Box S.m (S.left z) (S.right z)

namespace Valid

-- Work with enough regularity to avoid losing order when taking the divider trace.

variable {S} {z : ℝ × ℝ} {k : ℕ} (h : S.Valid k z)

include h

lemma cd_left : ContDiffAt ℝ (k+40 : ℕ) S.left z :=
  h.inc.cd.comp z contDiffAt_fst.neg

lemma cd_right : ContDiffAt ℝ (k+40 : ℕ) S.right z :=
  h.cd_y.comp z contDiffAt_snd

lemma eventually : ∀ᶠ t in 𝓝 z, S.Valid k t := by
  have le : (k : ℕ∞ω) + 1 ≤ (k+40 : ℕ) := by exact_mod_cast (Nat.add_le_add_left (by decide) k)
  filter_upwards [continuousAt_fst.neg.eventually (h.inc.eventually (by omega)),
    continuousAt_snd.eventually (h.cd_y.eventually (nat_bound _).ne),
    ((cd_deriv h.cd_y le).continuousAt.comp continuousAt_snd).eventually
      (gt_mem_nhds h.neg),
    (h.cd_left.prodMk h.cd_right).continuousAt.eventually h.box.eventually]
    with t hi hy hn hb
  exact ⟨h.order, hi, hy, hn, hb⟩

lemma cd_area : ContDiffAt ℝ (k+40 : ℕ) S.dn.ρ z :=
  ContDiffAt.comp (f := fun t => (S.left t, S.right t)) (g := Function.uncurry (D S.m)) z
    (h.box.cd_D.of_le (nat_bound _).le) (h.cd_left.prodMk h.cd_right)

lemma area_pos (pos : 0 < S.y z.2) : 0 < S.dn.ρ z := div_pos pos h.box.l_pos

lemma cd_k : ContDiffAt ℝ k S.k (-z.1) :=
  (cd_deriv ((h.box.cd_U.of_le (nat_bound (k+40)).le).comp (f := S.a) (-z.1) h.inc.cd)
    (by exact_mod_cast (Nat.add_le_add_left (show 1 ≤ 40 by decide) k))).neg

lemma k_eq :
    S.k (-z.1) = -(deriv (U S.m) (S.left z) * deriv S.a (-z.1)) :=
  congrArg Neg.neg <| deriv_comp _ (h.box.cd_U.differentiableAt (by simp))
    h.inc.hasDerivAt.differentiableAt

lemma k_pos : 0 < S.k (-z.1) := by
  rw [h.k_eq]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos h.box.neg h.inc.pos)

lemma d_left (v : ℝ × ℝ) : DA z v S.left (-v.1 * deriv S.a (-z.1)) :=
  have f : DA z v Prod.fst v.1 := ⟨_, hasFDerivAt_fst, rfl⟩
  f.neg.unary h.inc.hasDerivAt

lemma d_right (v : ℝ × ℝ) : DA z v S.right (v.2 * deriv S.y z.2) :=
  have f : DA z v Prod.snd v.2 := ⟨_, hasFDerivAt_snd, rfl⟩
  f.unary (differentiableAt_of_deriv_ne_zero h.neg.ne).hasDerivAt

lemma du :
    du S.dn.ρ z = S.k (-z.1) * (1 - 2*S.m*S.dn.ρ z) * S.dn.ρ z ^ 2 / 2 := by
  refine (d_D h.box (h.d_left (1, 0)) (h.d_right (1, 0))).trans ?_
  simp only [zero_mul, add_zero, h.k_eq, DN.ρ, dn, area]
  rarith

lemma dv :
    dv S.dn.ρ z = deriv S.y z.2 * density S.m (S.left z) (S.right z) := by
  refine (d_D h.box (h.d_left (0, 1)) (h.d_right (0, 1))).trans ?_
  simp

lemma dv_neg : Caps.dv S.dn.ρ z < 0 := by
  rw [h.dv]
  exact mul_neg_of_neg_of_pos h.neg h.box.density_pos

lemma jac : S.dn.jac z = S.k (-z.1) := by
  rw [DN.jac, lapse, div_eq_iff h.dv_neg.ne, neg_mul, neg_neg]

lemma vacuum : S.dn.Vacuum k S.m z where
  cd_h :=
    have le : (k : ℕ∞ω) + 1 ≤ (k+40 : ℕ) := by
      exact_mod_cast (Nat.add_le_add_left (show 1 ≤ 40 by decide) k)
    ((h.cd_k.comp (g := S.k) z contDiffAt_fst.neg).neg).mul (cd_dv h.cd_area le)
  cd_ρ := h.cd_area.of_le (by exact_mod_cast (Nat.le_add_right k 40))
  pos := mul_pos_of_neg_of_neg (neg_neg_of_pos h.k_pos) h.dv_neg
  dv_neg := h.dv_neg
  dark := rfl
  du_eq := by rw [h.jac, h.du]
  dv_jac := dv_zero (c := S.k (-z.1)) <| ((continuousAt_const.prodMk_nhds continuousAt_id).eventually
    h.eventually).mono fun _ h' => h'.jac

lemma regular : S.dn.Regular k z :=
  ⟨h.dv_neg, .inr ⟨_, h.eventually.mono fun _ h' => h'.vacuum⟩⟩

lemma clear : S.dn.Clear S.m z :=
  DN.clear ((by decide : 2 ≤ 10).trans h.order)
    (h.eventually.mono fun _ h' => h'.vacuum)

end Valid

lemma zero {v} (h : S.y v = 0) (u) : S.dn.ρ (u, v) = 0 := by
  simp [dn, DN.ρ, area, D, right, h]

end Sheet

/-! ## Tuning the labels -/

open DeckStat

structure Routes where
  p : Pair
  R : ℝ
  a : Side → ℝ → ℝ

namespace Routes

variable (r : Routes)

def T := 10 * r.R

def sheet (i : Side) : Sheet :=
  ⟨r.p.m, r.a i, Y r.p.m r.R ∘ r.a (other i)⟩

def dn (i : Side) : DN := (r.sheet i).dn

structure Good (k : ℕ) : Prop where
  hk : 10 ≤ k
  inner : r.p.Inner (k+40)
  room : 20*r.p.D + 20000*r.p.m + 100 < r.R
  room_L : 4*r.p.L < r.R
  here (i) : r.a i r.p.L = r.p.L
  rise (i) {t} : r.p.L ≤ t → Increasing (k+40) (r.a i) t
  far (i) {t} : (21/20)*r.p.L ≤ t → r.a i =ᶠ[𝓝 t] id
  tuned (i) : (r.sheet i).k =ᶠ[𝓝 r.p.L] (r.p.cut i).jac (r.p.field i)

variable {k : ℕ}

theorem exists_routes (hk : 10 ≤ k) {p : Pair} (h : p.Inner (k+40)) :
    ∃ r : Routes, r.p = p ∧ r.Good k := by
  have lg : Large p.m p.L := ⟨h.mass.le, h.outer⟩
  have cp : p.L < (21/20) * p.L := by rarith [h.L_pos]
  have st (i) := (h.tip (by omega) i).self_of_nhds.1
  choose a here rise far tuned using fun i => retune (n := k+39) cp
    (lg.cd_U.of_le (nat_bound _).le) lg.neg ((st i).cd_jac le_rfl) (st i).jac_pos
  obtain ⟨R, w⟩ := exists_gt (max (20*p.D + 20000*p.m + 100) (4*p.L))
  obtain ⟨l, w⟩ := max_lt_iff.mp w
  exact ⟨⟨p, R, a⟩, rfl, hk, h, l, w, here, fun i {_} => rise i _, fun i {_} => far i _,
    fun i => (tuned i).mono fun _ ht => neg_eq_iff_eq_neg.mpr ht⟩

namespace Good

variable {r} (h : r.Good k)

include h

lemma L_pos : 0 < r.p.L := h.inner.L_pos

lemma large : Large r.p.m r.p.L := ⟨h.inner.mass.le, h.inner.outer⟩

lemma gap : r.p.L < r.R := by rarith [h.room_L, h.L_pos]

lemma R_pos : 0 < r.R := h.L_pos.trans h.gap

lemma R_lt : r.R < r.T := by rw [T]; rarith [h.R_pos]

lemma LT : r.p.L < r.T := h.gap.trans h.R_lt

lemma far_of_R {t} (ht : r.R / 3 ≤ t) (i) : r.a i =ᶠ[𝓝 t] id :=
  h.far i (by rarith [ht, h.room_L, h.L_pos])

variable (i : Side) {t : ℝ}

lemma at_R : r.a i r.R = r.R :=
  (h.far_of_R (by rarith [h.R_pos]) i).eq_of_nhds

lemma at_T : r.a i r.T = r.T :=
  (h.far_of_R (by rarith [h.R_pos, h.R_lt]) i).eq_of_nhds

lemma mono : StrictMonoOn (r.a i) (Ici r.p.L) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun _ ht => (h.rise i ht).cd.continuousAt.continuousWithinAt)
    (fun _ ht => (h.rise i (interior_subset ht)).pos)

lemma above (ht : r.p.L ≤ t) : r.p.L ≤ r.a i t :=
  (h.here i).symm.le.trans ((h.mono i).monotoneOn (le_refl r.p.L) ht ht)

lemma large_a (ht : r.p.L ≤ t) : Large r.p.m (r.a i t) :=
  ⟨h.large.mass, h.large.wide.trans_le (h.above i ht)⟩

lemma le_T (ht : t ∈ Icc r.p.L r.T) : r.a i t ≤ r.T :=
  ((h.mono i).monotoneOn ht.1 h.LT.le ht.2).trans (h.at_T i).le

lemma lt_T (ht : t ∈ Ico r.p.L r.T) : r.a i t < r.T :=
  (h.mono i ht.1 h.LT.le ht.2).trans_le (h.at_T i).le

lemma ratio (j) (ht : r.p.L ≤ t) : r.a i t ≤ (21/20) * r.a j t := by
  rcases le_total t ((21/20) * r.p.L) with near | far
  · have ht' : r.p.L ≤ (21/20) * r.p.L := by rarith [h.L_pos]
    exact le_trans (((h.mono i).monotoneOn ht ht' near).trans
      (h.far i le_rfl).eq_of_nhds.le)
      (mul_le_mul_of_nonneg_left (h.above j ht) (by norm_num))
  · have e (j) : r.a j t = t := (h.far j far).eq_of_nhds
    rw [e i, e j]
    rarith [h.L_pos, ht]

lemma inner_far (ht : t ∈ Icc r.p.L r.R) :
    ∀ᶠ s in 𝓝 t, r.a i s ≤ 2 * r.R :=
  have le : r.a i t ≤ r.R :=
    ((h.mono i).monotoneOn ht.1 h.gap.le ht.2).trans (h.at_R i).le
  (h.rise i ht.1).cd.continuousAt.eventually <|
    ge_mem_nhds (by rarith [h.R_pos, le])

lemma base :
    (r.dn i).ρ (diag r.p.L) = (areal r.p.m r.p.L)⁻¹ := by
  change D r.p.m (r.a i (- -r.p.L)) (Y r.p.m r.R (r.a (other i) r.p.L)) = _
  rw [neg_neg, h.here i, h.here (other i)]
  exact diagonal h.large (by rarith [h.gap, h.R_pos])

variable [Static.API]

lemma scri (u) : (r.dn i).ρ (u, r.T) = 0 :=
  (r.sheet i).zero ((h.large_a (other i) h.LT.le).Y_end (h.at_T (other i))) u

lemma y_pos (ht : t ∈ Ico r.p.L r.T) : 0 < (r.sheet i).y t :=
  (h.large_a (other i) ht.1).Y_pos.mpr (h.lt_T _ ht)

lemma valid {z : ℝ × ℝ} (hu : z.1 ≤ -r.p.L) (lo : -z.2 ≤ z.1) (hv : z.2 ≤ r.T) :
    (r.sheet i).Valid k z := by
  have lu : r.p.L ≤ -z.1 := by rarith [hu]
  have lv : r.p.L ≤ z.2 := by rarith [hu, lo]
  have a := h.rise (other i) lv
  have b := h.large_a (other i) lv
  have le := h.le_T (other i) ⟨lv, hv⟩
  refine ⟨h.hk, h.rise i lu,
    (b.cd_Y.of_le (nat_bound _).le).comp z.2 a.cd, ?_,
    (h.large_a i lu).cross_box b ?_ le⟩
  · exact (deriv_comp z.2 (b.cd_Y.differentiableAt (by simp))
      a.hasDerivAt.differentiableAt).trans_lt
      (mul_neg_of_neg_of_pos (b.Y_neg le) a.pos)
  · exact ((h.mono i).monotoneOn lu lv (neg_le.mp lo)).trans (h.ratio i _ lv)

lemma valid_diag (ht : t ∈ Icc r.p.L r.T) :
    (r.sheet i).Valid k (diag t) :=
  h.valid i (neg_le_neg ht.1) le_rfl ht.2

lemma good {z} (hz : Triangle (r.p.left i) r.T z) (hu : z.1 ≤ -r.p.L) :
    (r.dn i).Good k r.T z :=
  have v := h.valid i hu hz.lower hz.upper
  ⟨v.regular, fun l => v.area_pos (h.y_pos i ⟨by rarith [hu, hz.lower], l⟩),
    Eventually.of_forall (fun u _ => h.scri i u)⟩

lemma ray (ht : t ∈ Icc r.p.L r.T) : (r.sheet i).Valid k (-r.p.L, t) :=
  h.valid i le_rfl (neg_le_neg ht.1) ht.2

lemma jac : ∀ᶠ t in 𝓝 r.p.L,
    (r.dn i).jac (diag t) = (r.p.cut i).jac (r.p.field i) t := by
  have v := h.valid_diag i (left_mem_Icc.mpr h.LT.le)
  filter_upwards [(hasDerivAt_diag _).continuousAt.eventually v.eventually, h.tuned i]
    with t hx e
  refine hx.jac.trans ((congrArg _ ?_).trans e)
  exact neg_neg t

lemma mirror (ht : t ∈ Icc r.p.L r.R) :
    (r.dn i).Mirror (r.dn (other i)) r.p.m (diag t) := by
  have vi := h.valid_diag i ⟨ht.1, ht.2.trans h.R_lt.le⟩
  have vo : (r.sheet (other i)).Valid k (flip (diag t)) := by
    rw [flip_diag]
    exact h.valid_diag _ ⟨ht.1, ht.2.trans h.R_lt.le⟩
  refine ⟨vi.clear, vo.clear, ?_⟩
  have l : Tendsto (fun z : ℝ × ℝ => -z.1) (𝓝 (diag t)) (𝓝 t) := by
    simpa only [diag, Pi.neg_apply, neg_neg] using! continuous_fst.neg.tendsto (diag t)
  filter_upwards [vi.eventually,
    (cd_flip (k := 1)).continuous.continuousAt.eventually vo.eventually,
    l.eventually (h.inner_far i ht), continuousAt_snd.eventually (h.inner_far (other i) ht)]
    with z vi vo a b
  have e := vo.box
  change Box r.p.m (r.a (other i) (- -z.2))
    (Y r.p.m r.R (r.a (other (other i)) (-z.1))) at e
  change D r.p.m (r.a i (-z.1)) (Y r.p.m r.R (r.a (other i) z.2)) =
    D r.p.m (r.a (other i) (- -z.2)) (Y r.p.m r.R (r.a (other (other i)) (-z.1)))
  rw [other_other, neg_neg] at e ⊢
  exact symmetry vi.box e a b

lemma trace : (r.p.cut i).Trace (r.p.W i).p (k+40) r.p.L r.T
    (fun v => (r.dn i).ρ (-r.p.L, v)) :=
  h.inner.trace (by omega) i h.LT
    (fun _ ht => ⟨(h.ray i ht).cd_area, (h.ray i ht).clear⟩)
    (h.scri i _) (h.base i)
    (h.mirror i (left_mem_Icc.mpr h.gap.le)) (h.jac _)

lemma tail (edge : ∀ i x, rad x ∈ Icc (r.R/3) r.T → ∀ᶠ y in 𝓝 x,
    (Quiet.edge r.p.m r.R).Ω (tx 0 y) ≠ 0 →
    Coord.sliceData (r.dn i).metric 0 y =
      Coord.sliceData (Quiet.edge r.p.m r.R).physical 0 y) :
    r.p.Tail k r.R r.dn where
  room := h.room
  room_L := h.room_L
  trace i := h.trace i
  good i _ hz := h.good i hz
  clear i _ ht := (h.ray i ht).clear
  jac i := h.jac i
  seam i _ ht := (h.mirror i (Ioc_subset_Icc_self ht)).seam
  dark _ _ _ := Eventually.of_forall fun _ => rfl
  edge i x := edge i x

end Good
end Routes

end Schwarz
end

open _root_.Set _root_.Filter Static Static.Raw DeckStat
open scoped _root_.Matrix Topology _root_.ContDiff FastInstances FastInstances.Normed

/-! ## Cartesian metric in the exterior -/

variable {z : V 4}

lemma tx_dot {d} (s : ℝ) (u : V d) (v : V (d+1)) :
    tx s u ⬝ᵥ v = s * v 0 + u ⬝ᵥ sp v := by
  simp only [dotProduct, Fin.sum_univ_succ, tx_zero, tx_succ, sp_apply]

lemma u_dot (z v) : uCov z ⬝ᵥ v = v 0 - angle z ⬝ᵥ sp v := by
  rw [uCov, tx_dot, neg_dotProduct, one_mul, sub_eq_add_neg]

lemma v_dot (z v) : vCov z ⬝ᵥ v = v 0 + angle z ⬝ᵥ sp v := by
  rw [vCov, tx_dot, one_mul]

lemma block_bil (z h v w) :
    bil (block z h) v w =
      -h * ((uCov z ⬝ᵥ v)*(vCov z ⬝ᵥ w) + (vCov z ⬝ᵥ v)*(uCov z ⬝ᵥ w)) +
        (fderiv ℝ angle z v ⬝ᵥ fderiv ℝ angle z w) := by
  rw [block, add_bil, smul_bil, add_bil, bil_vecMulVec, bil_vecMulVec,
    bil, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    jacmat_mulVec, jacmat_mulVec, dotProduct_comm (fderiv ℝ angle z w)]

lemma cd_uv {k : ℕ∞ω} (hz : sp z ≠ 0) : ContDiffAt ℝ k uv z :=
  have r := (contDiffAt_rad (k := k) hz).comp z contDiff_sp.contDiffAt
  ((contDiffAt_apply ..).sub r).prodMk ((contDiffAt_apply ..).add r)

lemma cd_angle {k : ℕ∞ω} (hz : sp z ≠ 0) : ContDiffAt ℝ k angle z :=
  (contDiffAt_dir hz).comp z contDiff_sp.contDiffAt

lemma radius_angle (hz : sp z ≠ 0) : rad (angle z) = 1 := rad_dir hz

lemma off_axis (hz : sp z ≠ 0) : ∀ᶠ x in 𝓝 z, sp x ≠ 0 :=
  continuous_sp.continuousAt.eventually_ne hz

lemma da_uv (hz : sp z ≠ 0) (v) :
    DA z v uv (uCov z ⬝ᵥ v, vCov z ⬝ᵥ v) := by
  have r := (da_sp z v).chain (da_rad hz _)
  obtain ⟨_, h, e⟩ := (da_zero z v).sub r
  obtain ⟨_, h', e'⟩ := (da_zero z v).add r
  rw [u_dot, v_dot]
  exact ⟨_, h.prodMk h', Prod.ext e e'⟩

lemma d_uv (hz : sp z ≠ 0) (v) :
    fderiv ℝ uv z v = (uCov z ⬝ᵥ v, vCov z ⬝ᵥ v) := (da_uv hz v).eq

namespace Schwarz.Sheet

variable (S : Sheet)

/-- The cap as seen in the two static charts (straight and bent). -/
def toZone := point (S.left ∘ uv) (S.right ∘ uv) angle

def toEdge (R : ℝ) := bend S.m R ∘ S.toZone

structure Good (k : ℕ) (z : V 4) : Prop extends S.Valid k (uv z) where
  ne : sp z ≠ 0

namespace Good

variable {S} {k : ℕ} (h : S.Good k z)

include h

lemma eventually : ∀ᶠ x in 𝓝 z, S.Good k x := by
  filter_upwards [off_axis h.ne,
    continuous_uv.continuousAt.eventually h.toValid.eventually] with x hx hv
  exact ⟨hv, hx⟩

lemma zone : Zone S.m (S.toZone z) := h.box.zone (radius_angle h.ne)

lemma cd : ContDiffAt ℝ 2 S.toZone z := by
  have le : (2 : ℕ∞ω) ≤ (k + 40 : ℕ) := by exact_mod_cast (show 2 ≤ k+40 by omega)
  have a := (h.cd_left.of_le le).comp z (cd_uv h.ne)
  exact (a.mul ((h.cd_right.of_le le).comp z (cd_uv h.ne))).tx (a.smul (cd_angle h.ne))

lemma area : Far.y (S.toZone z) / L S.m (S.toZone z) = S.dn.ρ (uv z) :=
  h.box.D_eq _ (radius_angle h.ne)

lemma radius : rad (sp (S.toZone z)) = S.left (uv z) :=
  h.box.a_eq _ (radius_angle h.ne)

lemma path (v) :
    Path S.m z v (S.left ∘ uv) (S.right ∘ uv) angle
      (-(uCov z ⬝ᵥ v) * deriv S.a (-(uv z).1))
      ((vCov z ⬝ᵥ v) * deriv S.y (uv z).2)
      (fderiv ℝ angle z v) where
  large := h.box.toLarge
  sphere := (off_axis h.ne).mono fun _ => radius_angle
  da := (da_uv h.ne v).chain (h.d_left _)
  dy := (da_uv h.ne v).chain (h.d_right _)
  dθ := DA.ofCd (cd_angle h.ne) v

local notation "p" => S.toZone z
local notation "jac" => fderiv ℝ S.toZone z

lemma dt (v) :
    rad (sp p) * (Far.dt p ⬝ᵥ jac v) =
      deriv S.a (-(uv z).1) * (uCov z ⬝ᵥ v) := by
  rw [h.radius, mul_comm _ (uCov z ⬝ᵥ v)]
  apply neg_injective
  rw [← neg_mul, ← neg_mul]
  exact (h.path v).dt

lemma dy (v) :
    Far.dy p ⬝ᵥ jac v = (vCov z ⬝ᵥ v) * deriv S.y (uv z).2 :=
  (h.path v).d_y

lemma d_ang (v) :
    fderiv ℝ ang p (jac v) = fderiv ℝ angle z v :=
  (h.path v).d_ang

lemma lapse :
    lap S.m p * deriv S.a (-(uv z).1) * deriv S.y (uv z).2 =
      L S.m p ^ 2 * -S.dn.h (uv z) := by
  unfold toZone point
  simp only [Function.comp_apply]
  rw [h.box.lapse (radius_angle h.ne), Sheet.lapse, h.k_eq, h.dv]
  rarith

variable [Static.API]

lemma conformal (v w) :
    bil (Static.h S.m p) (jac v) (jac w) =
      L S.m p ^ 2 * bil (block z (S.dn.h (uv z))) v w := by
  rw [(API.zoneFacts h.zone).bil_h, h.dy v, h.dy w, h.d_ang v, h.d_ang w,
    block_bil, mul_assoc (lap S.m p), mul_add (rad _), ← mul_assoc (rad _),
    h.dt v, mul_left_comm (rad _) _ (Far.dt p ⬝ᵥ jac w), h.dt w]
  rarith [h.lapse * ((uCov z ⬝ᵥ v)*(vCov z ⬝ᵥ w) + (vCov z ⬝ᵥ v)*(uCov z ⬝ᵥ w))]

lemma physical :
    S.dn.metric z = Coord.pullback S.toZone (Far.phys (Static.h S.m)) z := by
  refine bil_ext fun v w => ?_
  rw [DN.metric, smul_bil, Coord.bil_pullback, jacmat_mulVec, jacmat_mulVec,
    Far.phys, smul_bil, h.conformal, ← h.area, div_pow, inv_div, inv_pow]
  rarith

lemma cd_edge (R) : ContDiffAt ℝ 2 (S.toEdge R) z :=
  ((API.bend_cd R h.zone.outer).of_le (by decide)).comp z h.cd

lemma edge [Quiet.EdgeAPI] {R} (hR : 0 < R) :
    S.dn.metric z = Coord.pullback (S.toEdge R) (Quiet.edge S.m R).physical z := by
  have b : Outer S.m (sp (S.toEdge R z)) := by
    rw [toEdge, Function.comp_apply, sp_bend]
    exact h.zone.outer
  have e : bend S.m R ∘ S.toEdge R = S.toZone := funext fun _ => bend_bend ..
  rw [Quiet.EdgeAPI.physical _ hR,
    ← Coord.pullback_comp ((API.bend_cd R b).differentiableAt (by simp))
      ((h.cd_edge R).differentiableAt (by decide)), e]
  exact h.physical

end Good

/-! ## The bent slice -/

/-- Where bottom labels match the static ones. -/
structure OnEdge (k : ℕ) (R : ℝ) (x : V 3) : Prop where
  good : S.Good k (tx 0 x)
  ra : S.a =ᶠ[𝓝 (rad x)] id
  ry : S.y =ᶠ[𝓝 (rad x)] Y S.m R

namespace OnEdge

variable {S} {k : ℕ} {R : ℝ} {x : V 3} (h : S.OnEdge k R x)
include h

lemma eventually : ∀ᶠ y in 𝓝 x, S.OnEdge k R y := by
  filter_upwards [(continuousAt_const.tx continuousAt_id).eventually h.good.eventually,
    continuous_rad.continuousAt.eventually h.ra.eventuallyEq_nhds,
    continuous_rad.continuousAt.eventually h.ry.eventuallyEq_nhds]
    with y g a b
  exact ⟨g, a, b⟩

lemma pos : 0 < rad x :=
  rad_pos_iff.mpr (by simpa using h.good.ne)

lemma formula :
    ∀ᶠ z in 𝓝 (tx 0 x),
      S.toEdge R z = tx (-(uv z).1 * (S.y (-(uv z).1) - S.y (uv z).2))
        ((-(uv z).1) • angle z) := by
  have t : Tendsto (fun z => -(uv z).1) (𝓝 (tx 0 x)) (𝓝 (rad x)) := by
    simpa only [uv_zero, diag, Pi.neg_apply, neg_neg] using! continuous_uv.fst.neg.tendsto (tx 0 x)
  filter_upwards [t.eventually h.ra, t.eventually h.ry, h.good.eventually] with z a b g
  have e := g.box.bend_time (R := R) (S.right (uv z)) (radius_angle g.ne)
  change S.toEdge R z 0 =
      S.left (uv z) * (Y S.m R (S.left (uv z)) - S.y (uv z).2) at e
  change S.left (uv z) = -(uv z).1 at a
  rw [← tx_sp (S.toEdge R z), e, a, b]
  rw [toEdge, Function.comp_apply, sp_bend, toZone, point, sp_chart, Function.comp_apply, a]

lemma slice : S.toEdge R (tx 0 x) = tx 0 x := by
  simp [h.formula.self_of_nhds, angle, diag, rad_smul_dir]

lemma neg : deriv S.y (rad x) < 0 := by
  simpa only [uv_zero, diag] using h.good.neg

variable [Static.API]

-- Bend time near the edge bottom is −u times (y(−u) − y(v)). Hence
-- its cap time derivative on the bottom is positive.

lemma forward : 0 < jacmat (S.toEdge R) (tx 0 x) 0 0 := by
  have dy := (differentiableAt_of_deriv_ne_zero h.neg.ne).hasDerivAt
  have d := (h.good.cd_edge R).differentiableAt (by decide)
  have eq : HasDerivAt (fun t => S.toEdge R (tx t x) 0)
      (jacmat (S.toEdge R) (tx 0 x) 0 0) 0 := by
    rw [jacmat_apply, ← pd_apply d]
    exact hasDerivAt_tx_left ((differentiableAt_apply (0 : Fin 4) _).comp _ d)
  have u := (hasDerivAt_id' (0:ℝ)).const_sub (rad x)
  have v := (hasDerivAt_id' (0:ℝ)).add_const (rad x)
  have d₁ := dy.comp_of_eq 0 u (by simp)
  have d₂ := dy.comp_of_eq 0 v (by simp)
  rw [eq.unique ((u.mul (d₁.sub d₂)).congr_of_eventuallyEq ?_)]
  · simp only [Pi.sub_apply, Function.comp_apply, sub_zero, zero_add]
    rarith [h.pos * h.neg]
  · filter_upwards [(continuousAt_id.tx continuousAt_const).eventually h.formula] with t ht
    simpa [uv] using congrFun ht 0

lemma data [Quiet.EdgeAPI] [SecondAPI]
    (hR : 0 < R) (v : (Quiet.edge S.m R).Vacuum ∞ (tx 0 x))
    (ne : (Quiet.edge S.m R).Ω (tx 0 x) ≠ 0) :
    Coord.sliceData S.dn.metric 0 x =
      Coord.sliceData (Quiet.edge S.m R).physical 0 x :=
  have e : S.toEdge R ∘ tx 0 =ᶠ[𝓝 x] tx 0 := h.eventually.mono fun _ hy => hy.slice
  (Coord.sliceData_congr (h.good.eventually.mono fun _ hy => hy.edge hR)).trans <|
    Coord.sliceData_pullback ((v.physical_isMetricAt ne).of_le (by decide))
      (v.physical_sliced ne) (h.good.cd_edge R) e h.forward

end OnEdge
end Schwarz.Sheet

namespace Schwarz.Routes.Good

variable [Static.API] {k : ℕ} {r : Routes} (h : r.Good k)
include h

lemma on_edge (i) {x} (hx : rad x ∈ Icc (r.R/3) r.T) :
    (r.sheet i).OnEdge k r.R x := by
  have lo : r.p.L < rad x := by rarith [hx.1, h.room_L, h.L_pos]
  constructor
  · constructor
    · rw [uv_zero]
      exact h.valid_diag i ⟨lo.le, hx.2⟩
    · simpa using rad_pos_iff.mp (h.L_pos.trans lo)
  · exact h.far_of_R hx.1 i
  · exact (h.far_of_R hx.1 (other i)).fun_comp (Y r.p.m r.R)

lemma ready [Quiet.EdgeAPI] [SecondAPI] : r.p.Tail k r.R r.dn := by
  apply h.tail
  intro i x hx
  have v := Quiet.EdgeAPI.vacuum_bottom (R := r.R) (h.large.wide.trans h.gap)
    (show Outer r.p.m x from ⟨h.large.mass, h.large.wide.trans (by
      rarith [hx.1, h.room_L, h.L_pos])⟩) hx.2
  filter_upwards [(continuousAt_const.tx continuousAt_id).eventually v,
    (h.on_edge i hx).eventually] with y vy e
  exact e.data h.R_pos vy

end Schwarz.Routes.Good

theorem completion [Static.API] [Quiet.EdgeAPI] [SecondAPI] [ScriAPI] :
    CompletionAPI where
  finish hk hp := by
    obtain ⟨r, rfl, h⟩ := Schwarz.Routes.exists_routes hk hp
    exact ⟨_, Pair.finish hp hk h.ready⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Caps.completion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
