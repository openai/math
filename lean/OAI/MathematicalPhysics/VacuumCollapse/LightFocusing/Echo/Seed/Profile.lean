module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic.Optic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip.Emission
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Curvature profile on the marked null ray

We have physical affine-speed echo exponent `-(2-κ)` and curvature echo exponent
`4` in cylinder time. We reuse the abstract profile computation (`Tip.Pattern`) for this pair of
echoing functions, getting the exact profile and remaining length.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed

set_option autoImplicit false

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.First

open StableAttractors
open scoped StableAttractors.Price

variable {k : ℕ} (S : Seed k)

public theorem markDomain : MarkDomain (S.G .inner) S.L :=
  ⟨S.pos, S.G_periodic _, fun x hx => by
    have hx' : x ∈ tube 1 := (show rad x ≤ _ from hx).trans (by price)
    exact (S.good.good _ _ hx').of_le ((by decide : (3 : ℕ∞) ≤ 20).trans (le_max_left ..))⟩

@[expose] public def optic : Optic :=
  ⟨S.G .inner, S.m, S.L, S.markDomain, S.mark, S.slow⟩

theorem x_shift (t : ℝ) (n : ℕ) :
    S.m.x (t + n * S.L) = S.m.x t + X.cons (n * S.L) 0 :=
  S.optic.shift t n

public theorem ray_shift (t : ℝ) (n : ℕ) :
    S.ray (t + n * S.L) = exp (-(n * S.L)) • S.ray t := by
  rw [ray, S.x_shift]
  exact pun_echo .inner _ _

theorem K_eq (t : ℝ) : S.K t = kretsch (S.P .inner) (S.m.x t) := by
  rw [P, G, phys_toPair]
  exact (kretsch_pull ((S.metric (pun_ne_zero _ _)).metricAt.lower (by decide))
    (pun_cAt _ _ _) (pun_det _ (tube_subset_chart (S.marked t)))).symm

public theorem high : ∃ t, 0 < S.K t := by
  simp only [S.K_eq]
  exact S.signs.pos

public theorem low : ∃ t, S.K t < 0 := by
  simp only [S.K_eq]
  exact S.signs.neg

public theorem K_shift (t : ℝ) (n : ℕ) :
    S.K (t + n * S.L) = exp (4 * (n * S.L)) * S.K t := by
  have shift : (fun y => S.P .inner (y + X.cons (n * S.L) 0)) =
      exp (-2 * 1 * (n * S.L)) • S.P .inner :=
    funext ((ell_good 0 _).phys_echo ((S.G_periodic .inner).nat_mul n))
  rw [S.K_eq, S.K_eq, S.x_shift, ← Tip.kretsch_add, shift, kretsch_smul (exp_ne_zero _),
    Pi.smul_apply, smul_eq_mul]
  price +logs

theorem smooth_K : ContDiff ℝ 1 S.K := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  have hr : ContDiffAt ℝ 1 S.ray t :=
    (pun_cAt .inner 1 _).comp t S.optic.smooth_x.contDiffAt
  have hm := (S.metric (domain_ne (S.ray_mem t))).metricAt
  have hk : CAt 1 (kretsch S.g) (S.ray t) :=
    kretsch_jet.cAt (hm.lower (by decide)).1 hm.det
  exact hk.comp t hr

def pattern : Tip.Pattern where
  L := S.L
  z := 2 - S.optic.κ
  q := 4
  v t := exp (-(2 - S.optic.κ) * t) * S.optic.pulse t
  K := S.K

theorem pattern_good : S.pattern.Good where
  hL := S.pos
  hz := by
    change 0 < 2 - S.m.v.κ
    price only [S.slow]
  hq := by
    change 2 * (2 - S.optic.κ) < 4
    price only [S.optic.κ_pos]
  vpos t := mul_pos (exp_pos _) (S.optic.pulse_pos t)
  vCont := (continuous_const.mul continuous_id).rexp.mul S.optic.continuous_pulse
  smooth := S.smooth_K
  high := S.high
  low := S.low
  vEcho n t := by
    have shift : S.optic.pulse (t + n * S.L) = S.optic.pulse t :=
      S.optic.periodic_pulse.nat_mul n t
    dsimp only [pattern, Tip.w, Tip.tick]
    rw [add_comm _ t, shift]
    price +logs
  kEcho n t := by
    dsimp only [pattern, Tip.w, Tip.tick]
    rw [add_comm _ t, S.K_shift]
    price +logs

theorem no_endpoint (x : X 4) (hx : x ∈ S.D) : ¬ Tendsto S.ray atTop (𝓝 x) := by
  intro h
  have hn : Tendsto (fun n : ℕ => n * S.L) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const S.pos
  have he : Tendsto (fun n : ℕ => exp (-(n * S.L))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hn
  refine domain_ne hx (tendsto_nhds_unique (h.comp (tendsto_atTop_add_const_left _ 0 hn)) ?_)
  simp only [Function.comp_def, S.ray_shift]
  simpa only [zero_smul] using he.smul_const (S.ray 0)

theorem generator : Generator S.D S.g (S.sheet .inner) S.m.ray S.pattern.r where
  sol := by
    rw [S.sheet_metric]
    exact S.optic.sol_P
  on_graph := S.on_graph
  affine t := by
    rw [S.sheet_metric]
    change HasDerivAt _ (-Ray.clock (S.optic.P (S.optic.x t)) 0 (S.optic.ray t).2) _
    rw [S.optic.P_clock]
    exact S.pattern_good.rDeriv t
  pos := S.pattern_good.rpos
  limit := S.pattern_good.rZero
  no_endpoint := S.no_endpoint

theorem scale : S.optic.Scale S.pattern.r where
  pos := S.pattern_good.rpos
  continuous := S.pattern_good.rSmooth.continuous
  shift t := by
    rw [add_comm t]
    simpa only [Tip.tick, Nat.cast_one, one_mul, Tip.w, ← neg_mul] using!
      S.pattern_good.rEcho 1 t

public theorem profile : ∃ d : ℝ → ℝ,
    Generator S.D S.g (S.sheet .inner) S.m.ray d ∧
    Profile (4 / (2 - S.m.v.κ)) S.g S.ray d ∧ S.optic.Scale d := by
  have h := S.pattern_good
  have r := h.recordGood
  refine ⟨_, S.generator,
    ⟨_, r.periodic, r.positive, r.negative, fun t => ?_⟩, S.scale⟩
  change S.pattern.K t = S.pattern.r t ^ (-S.pattern.record.ν) * _
  rw [h.recordLog, rpow_neg (h.rpos t).le, inv_mul_cancel_left₀
    (rpow_pos_of_pos (h.rpos t) _).ne']

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed
