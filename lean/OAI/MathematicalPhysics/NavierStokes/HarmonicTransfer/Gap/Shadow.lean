module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.AmbientLipschitzDisplacement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Translation
import Mathlib.Topology.MetricSpace.Contracting
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Exterior
import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Restoring the physical vacuum by continuation

Proof of the restoration criterion.

## Inverse registration and moved collars
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap

open Analysis.AsymptoticField MovingLoop Room Meridian Set Ribbon
open scoped FastCol
variable [Scale]
section
variable [Params] [MovingLoop] [Wind] [Room]
variable {B : Set Panel} {V : Vacuum} {H : Offset} {p : Panel}

def forward (D : Spot → AsymptoticVector3) (p : Panel) (x : AsymptoticVector3) := x + D (p, x)

/-- Base point to translate from. -/
def origin (D : Spot → AsymptoticVector3) (s : Spot) :
    Spot := (s.1, Function.invFun (forward D s.1) s.2)

/-- Point in the old tube corresponding to a point of the moved tube. -/
def start (H : Offset) (p : Panel) (x : AsymptoticVector3) :=
  coord (label x) (x 2 - tie H (p, label x))

omit [Params] [Room] in
theorem start_mem {x} (hx : (p, x) ∈ (moved B H).tube) :
    (p, start H p x) ∈ (reference B).tube :=
  tube_iff.mpr hx

namespace Registration
variable {D : Spot → AsymptoticVector3}
variable (R : Registration B H D)
include R

section
omit [Params] [Room]

theorem bij (hp : p ∈ B) : Function.Bijective (forward D p) := by
  let k : NNReal := ⟨‖slope‖, norm_nonneg _⟩
  let F (y x) := y - D (p, x)
  have c (y) : ContractingWith k (F y) := by
    refine ⟨norm_slope_lt, LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [F]
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact R.lip hp x z
  have eqn {x y} : Function.IsFixedPt (F y) x ↔ y = forward D p x :=
    sub_eq_iff_eq_add
  constructor
  · intro x z he
    exact Eq.trans ((c _).fixedPoint_unique (eqn.mpr rfl))
      ((c _).fixedPoint_unique (eqn.mpr he)).symm
  · intro y
    exact ⟨_, (eqn.mp (c y).fixedPoint_isFixedPt).symm⟩

theorem ni_origin : NearlyInternalOn (origin D) (B ×ˢ univ) := by
  have h : NearlyInternalOn (Function.uncurry (forward D))
    (B ×ˢ univ) := NearlyInternalOn.id.snd.add R.ni
  exact NearlyInternalOn.id.fst.prod (h.invFun_bounded (fun _ => R.bij)
    (A := tiny) (fun p hp x => by rw [forward, add_sub_cancel_left]; exact R.small hp x))

theorem eqn {s : Spot} (hs : s.1 ∈ B) :
    forward D s.1 (origin D s).2 = s.2 :=
  Function.rightInverse_invFun (R.bij hs).surjective _

theorem diff {s : Spot} (hs : s.1 ∈ B) :
    s - origin D s = (0, D (origin D s)) :=
  Prod.ext (sub_self _) (sub_eq_iff_eq_add'.mpr (R.eqn hs).symm)

theorem of_zero {s : Spot} (hs : s.1 ∈ B) (hz : D s = 0) : origin D s = s :=
  Prod.ext rfl ((R.bij hs).injective
    ((R.eqn hs).trans (by change s.2 = s.2 + D s; rw [hz, add_zero])))

theorem by_shift {z h} (ht : (p, coord z h) ∈ (reference B).tube) :
    forward D p (chart (p, coord z h)) = chart (p, coord z (h + tie H (p, z))) := by
  rw [forward, R.shift ht, by_tie]

end

theorem maps : MapsTo (origin D)
    ((moved B H).outside (tie H)) ((reference B).outside 0) := by
  intro s hs
  refine ⟨hs.1, fun z e => hs.2 z ?_⟩
  have h : chart (s.1, coord z 0) = (origin D s).2 := e
  have k := R.by_shift (center_tube hs.1 z)
  rw [h, R.eqn hs.1, zero_add] at k
  exact k.symm

omit [Params] [Room] in
theorem by_start {x} (hx : (p, x) ∈ (moved B H).tube) :
    forward D p (chart (p, start H p x)) = chart (p, x) := by
  simpa [start] using R.by_shift (start_mem hx)

theorem valid (C : Bank B V H) : (moved B H).Valid where
  open_base := C.clock.op
  per_pos := zero_lt_one
  center := C.tie_cut
  width := {
    ni := (Gap.valid C.clock.op).width.ni
    per := (Gap.valid C.clock.op).width.per
  }
  reg := regular_chart.mono (subset_univ _)
  nonsing := fun h => nonsing (moved_sub C.clock C.drift h)
  chart_eq_iff := by
    intro p x y hx hy
    change chart (p, x) = chart (p, y) ↔ Like 1 (label x) (label y) ∧ _
    rw [← R.by_start hx, ← R.by_start hy, (R.bij hx.1).injective.eq_iff,
      eq_chart (tube_thin (start_mem hx)) (tube_thin (start_mem hy))]
    simp only [start, label_coord, coord_height]
    exact and_congr_right fun h => by rw [C.tie_cut.per hx.1 h, sub_left_inj]

end Registration
end

/-!
## Exterior vacuum after bank displacement

Around each point of the displaced exterior we continue from
the registered point. Harmonicity and the agreement with the
branches persist. This proves the restoration criterion.
-/

open Filter Translation
open scoped Topology Matrix

theorem Fluid.continueVia {base : Spot → Spot} {w : Water} {U S q r A}
    (h : Fluid Prod.snd S w) (T : Ready base w U S q r A) :
    Fluid Prod.snd U (extend base w) := by
  refine (fluid_iff T.target).mpr ⟨T.regular, fun x hx => ?_⟩
  have hs : ∀ᶠ y in 𝓝 (base x), Still w y := (T.source.eventually_mem (T.maps hx)).mono
    fun y hy => ((fluid_iff T.source).mp h).2 y hy
  let d (a : AsymptoticVector3) := (dotBiLinear.flip a).comp
    (ContinuousLinearMap.snd 𝓡 𝓡 AsymptoticVector3)
  have word := T.brings_word hx
  -- Transport directional component equations.
  have l (a b) : Brings (base x) (x - base x) (fun y => (dirDerivWithin univ (0, a) w y).2 ⬝ᵥ b)
      ((dirDerivWithin univ (0, a) (extend base w) x).2 ⬝ᵥ b) := (word [(0, a)]).clm (d b)
  exact {
    grad a := ((word [(0, a)]).clm (ContinuousLinearMap.fst ..)).eqn
      ((T.brings hx).clm (d a)) (hs.mono fun _ hy => hy.grad a)
    symm a b := (l a b).eqn (l b a) (hs.mono fun _ hy => hy.symm a b)
    cyc a b c := (((l a (b ⨯₃ c)).add (l b (c ⨯₃ a))).add (l c (a ⨯₃ b))).eq_zero
      (hs.mono fun _ hy => hy.cyc a b c)
  }

namespace Shadow
open MovingLoop Ribbon

abbrev q := ns (-0.1)
abbrev ray := Prod.mk (0 : Panel) '' Metric.closedBall (0 : AsymptoticVector3) (scalePowerNorm (-0.7))

theorem factor : Small q := by
  refine ⟨(cpowN_pos _).ne', ?_⟩
  rw [q, ns, norm_cpowN]
  exact Real.exp_lt_one_iff.mpr (by norm_num [Ex.N])

theorem factor_tiny : ‖q⁻¹‖ * tiny = scalePowerNorm (-0.7) := by
  rw [norm_inv, q, ns, norm_cpowN, tiny, scalePowerNorm,
    scalePowerNorm, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

omit [Scale] in
theorem ray_size : scalePowerNorm (-0.7) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [Ex.N])

theorem ray_prism {ε} (h : 0 < ε) : ray ⊆ prism ε := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨norm_zero.trans_le h.le, (mem_closedBall_zero_iff.mp hx).trans ray_size⟩

variable [Params] [MovingLoop] [Wind] [Room]
variable {B : Set Panel} {V : Vacuum} {H : Offset} {D : Spot → AsymptoticVector3} {ε : ℝ}
variable {p : Panel}

abbrev source (B) := (reference B).outside 0
abbrev target (B H) := (moved B H).outside (tie H)
/-- Taylor translation from inverse registration. This expression need
only converge on the new exterior! -/
abbrev water (D) (V : Vacuum) := extend (origin D) V.1

omit [Params] [Room] in
theorem shifted (R : Registration B H D) {s : Spot} (hs : s.1 ∈ B) :
    q⁻¹ • (s - origin D s) ∈ ray := by
  rw [R.diff hs]
  refine ⟨q⁻¹ • D (origin D s), ?_, Prod.ext (smul_zero _).symm rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, ← factor_tiny]
  exact mul_le_mul_of_nonneg_left (R.small hs _) (norm_nonneg _)

variable (C : Bank B V H) (S : Store B V ε) (R : Registration B H D)
include C S R

/-- The expansion point is on the old exterior; where translation is
nontrivial we have **disk** caps. These can pay for the whole translation
vector since it has no component in expensive directions (time, parameter). -/
theorem ready :
    Ready (origin D) V.1 (target B H) (source B) q (min ε 1) (scalePowerNorm 1) := by
  have hs := valid C.clock.op
  have ht := R.valid C
  have cap : Metric.closedBall (0 : Spot) (min ε 1) ⊆ Metric.closedBall 0 ε :=
    Metric.closedBall_subset_closedBall (min_le_left ..)
  refine ⟨factor, lt_min S.pos zero_lt_one, (hs.open_outside hs.center).isOpen,
    (ht.open_outside ht.center).isOpen, R.maps, R.ni_origin.mono (fun _ h => ⟨h.1, trivial⟩),
    S.good.physical.reg, fun _ hx => (S.physical hx).mono_set cap, ?_⟩
  intro x hx
  rcases le_total x.1.1 ChargingGeometry.join with hd | hn
  · refine (S.physical_disk (R.maps hx) hd).pair.mono_set
      (insert_subset (ray_prism S.pos (shifted R hx.1)) ?_)
    intro v hv
    obtain ⟨a, b⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hv)
    exact ⟨(norm_fst_le v).trans a, (norm_snd_le v).trans b⟩
  · refine (S.physical (R.maps hx)).mono_set (insert_subset ?_ cap)
    rw [R.of_zero hx.1 (R.neck hx.1 hn _), sub_self, smul_zero]
    exact Metric.mem_closedBall_self S.pos.le

/-!
### Agreement of continued physical field with the branches

Translate from an old collar point to its moved point. In the old
chart these points are on a transversal, and evaluating the Taylor
series is the same as translating the branch vertically in the
chart by the tied displacement.
-/

omit C S [Params] [Room] in
theorem by_origin {z h} (ht : (p, coord z h) ∈ (reference B).tube) :
    origin D (p, chart (p, coord z (h + tie H (p, z)))) = (p, chart (p, coord z h)) :=
  Prod.ext rfl ((R.bij ht.1).injective
    ((R.eqn (s := (p, chart (p, coord z (h + tie H (p, z))))) ht.1).trans (R.by_shift ht).symm))

theorem by_series {z h i} (ht : (p, coord z h) ∈ (reference B).tube) (hi : onSide i 0 h) :
    water D V (p, chart (p, coord z (h + tie H (p, z)))) =
      tr (V.2 i) (p, coord z h) (tie H (p, z) • vertical) := by
  have g := valid C.clock.op
  have ho := g.open_half g.center.toLevel i
  have hp : (p, chart (p, coord z h)) ∈ source B :=
    (g.move_outside_iff g.center ht).mpr (by
      change h ≠ 0
      cases i
      · exact (show h < 0 from hi).ne
      · exact (show 0 < h from hi).ne')
  rw [water, extend, by_origin R ht, by_tie]
  refine line ((S.physical hp).reg)
    ⟨_, g.open_tube.isOpen, ht, (S.good.branch i).reg⟩ ?_
  let b := (p, coord z h)
  let v := tie H (p, z) • vertical
  have tend : Tendsto (fun t : 𝓡 => b + t • v) (𝓝 0) (𝓝 b) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [tend.eventually (ho.isOpen.eventually_mem ⟨ht, hi⟩)] with t ht'
  refine Eq.trans (congrArg V.1 ?_) (S.good.agree ht'.1 ht'.2)
  rw [smul_smul, vertical_line]
  apply Prod.ext <;> simp [Collar.move, reference, by_line]

omit R in
/-- Evaluate that same series on a branch, using jet bounds in the wide
region through which we can follow a vertical segment. -/
theorem up {z h} (ht : (p, coord z h) ∈ (reference B).tube) (i) :
    tr (V.2 i) (p, coord z h) (tie H (p, z) • vertical) =
      V.2 i (p, coord z (h + tie H (p, z))) := by
  by_cases hz : tie H (p, z) = 0
  · rw [hz, zero_smul, tr_zero, add_zero]
  have hd : p.1 ≤ ChargingGeometry.join :=
    le_of_not_ge fun hn => hz (tie_neck C.clock C.drift ht.1 hn z)
  have small : Small (tie H (p, z)) := ⟨hz, (tie_small C.clock C.drift ht.1 z).trans_lt tiny_lt⟩
  rw [← vertical_line]
  refine along small (P := {vertical}) ?_
    (isOpen_wide C.clock.op.isOpen) (S.branch i).reg (A := scalePowerNorm 1) ?_
  · rw [inv_smul_smul₀ hz]
    exact mem_singleton _
  intro t ht'
  rw [smul_smul, vertical_line]
  suffices hs : (p, coord z (h + t * tie H (p, z))) ∈ wide B from
    ⟨hs, (S.branch_disk i hs hd).pair.mono_set (singleton_subset_iff.mpr (vertical_cheap S.pos _))⟩
  have htn : ‖t‖ ≤ 1 := col_unit_le ht'
  refine ⟨ht.1, col_abs_lt (broad_pos _).le ?_⟩
  refine um_add_lt (x := h) ((tube_thin ht).trans_lt (norm_width_lt _)) ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) htn).trans_lt
    (tie_lt C.clock C.drift ht.1 z)

theorem good : (moved B H).Good (water D V, V.2) where
  physical := S.good.physical.continueVia (ready C S R)
  branch i := (S.branch i).mono (moved_sub C.clock C.drift)
  per i _ _ _ hx hy := S.per i (moved_sub C.clock C.drift hx) (moved_sub C.clock C.drift hy)
  agree := by
    rintro i ⟨p, x⟩ ht hi
    have h : onSide i 0 (x 2 - tie H (p, label x)) := by
      cases i
      · exact sub_neg.mpr hi
      · exact sub_pos.mpr hi
    have e := by_series C S R (start_mem ht) h
    rw [up C S (start_mem ht), sub_add_cancel, coord_label] at e
    exact e

theorem restored : Restored B V H (water D V) where
  drift := C.drift
  valid := R.valid C
  good := good C S R
  neck hp hn x := fixed (R.of_zero hp (R.neck hp hn x)) _
  far hp _ hf := fixed (R.of_zero hp (R.far hp hf)) _
  disk hx hd := by
    have h := S.physical_disk (R.maps hx) hd
    have k := (ready C S R).post_cap (ContinuousLinearMap.snd ..) hx
      (ray_prism S.pos (shifted R hx.1)) h.vel
    exact k.mono_set (fun _ m => ⟨m.1.trans S.pos.le, m.2⟩)
  lip hp hd _ _ := C.lip_bound hp hd

end Shadow

/-- Vacuum restoration (Paper II A4.9). -/
theorem restore [Params] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
    {B V ε H} (W : Window B) (S : Store B V ε) (d : Drift B V H) :
    ∃ v, Restored B V H v := by
  have C : Ribbon.Bank B V H := ⟨W, ⟨_, S⟩, d⟩
  obtain ⟨_, R⟩ := C.register
  exact ⟨_, Shadow.restored C S R⟩

end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes
