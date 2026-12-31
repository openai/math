module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tiny

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.TuningDepth
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.TipShear
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Wiggle
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Rotate


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Metric
open scoped Topology

namespace VorticityPreparation.LocalizedVorticity.Lens
open Analysis.AsymptoticField Motion

/-- Specification for both compact and open-ended Tiny words. -/
@[expose] public def TinyShow (p : Cell) (r : Rig) (pitch G : ℝ) : Prop :=
  ∀ n ≤ 10 ^ 6, ∀ f a, Tiny p.h pitch r.scope G n f a →
    ∀ A ⊆ closedBall (0 : R3) r.scope, ∀ u v, G⁻¹ ≤ v - u →
      ∃ H, r.Play p .shear A u v H ∧
        (∀ y, ‖H.D v y‖ ≤ p.E ^ (1e-19 : ℝ) ∧
          (a = 0 → ∃ z, H.D v y = fderiv ℝ f z)) ∧
        EqOn (H v) f A ∧
        (a = 0 → ∀ y ∈ perBox p.L, H v =ᶠ[𝓝 y] f)

section Yaw

open Filter
open scoped FastVector

lemma Calm.of_disp {f : R3 → R3} {y s K r A}
    (g : JetBoundAt 3 2 r (fun y => f y - y) y A)
    (hk : 1 ≤ K) (hs : 0 < s) (hr : (K * s)⁻¹ ≤ r) (ha : A + r ≤ K * r) :
    Calm K s f y := by
  have hp : 0 < (K * s)⁻¹ := by pay [hk, hs]
  have b := (jetSeminorm_add (σ := 2) (r := r) g.smooth contDiffAt_id).trans
    ((add_le_add g.hle (jetSeminorm_id.trans_eq (max_eq_right (hp.trans_le hr).le))).trans ha)
  simp only [id_eq, sub_add_cancel] at b
  change jetSeminorm 3 2 r f y ≤ K * r at b
  exact ⟨hk, hs, (jetSeminorm_shrink' hp hr).trans
    (by pay [b, hr, hk, hs, show 0 ≤ jetSeminorm 3 2 r f y from jetSeminorm_nonneg])⟩

open VortexWinding Tuning

/-! ## The shear command -/

structure Loom where
  d : Spool Single
  p : Cell
  r : Rig
  G : ℝ
  S : ℝ
  ρ : ℝ

namespace Loom

variable (x : Loom)

structure Good : Prop extends Calibrated x.p x.r x.G x.S x.ρ .shear x.d where
  cheap : Tip.C ≤ x.G

def M := x.d.w.m ^ x.d.J
def D := (x.d.w.d : ℝ) ^ x.d.J
def X := x.d.w.X x.d.J

abbrev B := x.r.scope * x.r.margin

def wide := closedBall (0 : R3) (4 * x.B)

def entry := x.d.entrance x.r (.refl ..) 0
/-- Scaled transverse tip displacement: seek label-space displacement
`h * a`, so compensate for both room size and winding contraction
(factor `Spool.scale`). -/
def profile (a : ℝ → ℝ) := x.d.scale • (x.p.h • a)
/-- Round trip with tip shear, using the rig throughout. -/
def cmd (a : ℝ → ℝ) := x.d.tip x.r fare (3 / 5) x.entry (Tip.act (x.profile a))

/-- Profile hypothesis with room to add profiles from two commands. -/
abbrev Profile := TinyProfile (x.G ^ 3)

lemma orientation : Proper (.refl ..) :=
  LinearMap.det_id

namespace Good

variable {x} (h : x.Good)
include h

lemma δ_eq : x.d.δ = x.ρ * x.M := h.dil_eq.trans (ite_eq_left rfl)

lemma M_eq : x.M = x.D ^ 2 := by
  rw [M, Single.m, ← h.round (.inl rfl), mul_pow, sq]; rfl

lemma D_high : x.p.V ^ (0.3 : ℝ) ≤ x.D :=
  (h.E_ge _).trans ((h.E_le _).trans h.fit.d_pow.1)

lemma unit : 0 < x.G := by pay [h.purse]

lemma X_info : 0 < x.X ∧ x.X ≤ x.D⁻¹ := by
  refine ⟨h.X_pos _, ?_⟩
  rw [X, Single.X, mul_pow, ← D]
  pay [h.purse, h.D_high, one_le_pow₀ h.b_one (n := x.d.J)]

lemma R_info : 1 ≤ x.d.roof ∧ x.d.roof ≤ x.r.scope * x.r.margin ^ 6 := by
  rw [show x.d.roof = x.d.δ * x.d.w.L ^ x.d.J from rfl]
  exact ⟨one_le_mul_of_one_le_of_one_le (by pay [h.purse, h.extent])
    (one_le_pow₀ h.L_one), by pay [h.extent, h.pow_L_le, h.small, h.purse]⟩

lemma R_pos : 0 < x.d.roof := one_pos.trans_le h.R_info.1

lemma prices :
    100 ≤ x.G ∧ 1 ≤ x.D ∧ 1 ≤ x.M ∧ x.D ^ 2 = x.M ∧
    x.G ^ 1000 ≤ x.d.Q ∧ 1 ≤ x.S ∧
    x.d.Q ^ (1000000 : ℝ) ≤ x.S ∧ x.S ^ 4 ≤ x.D ∧
    0 < x.p.h ∧ x.G⁻¹ ≤ x.p.h * x.M ∧ x.p.h * x.M ≤ x.G ^ 7 := by
  have f := h.purse
  have a := h.D_high
  have b := h.budget
  have m := h.M_eq
  exact ⟨by pay [f], by pay [f, a], by pay [f, a, m], m.symm, by pay [f, b], by pay [f],
    b.2, by pay [f, a], by pay [f], by pay [f, a, m, h.δ_eq, h.extent],
    by pay [f, a, m, h.δ_eq, h.extent]⟩

variable {a : ℝ → ℝ}

lemma cut (ha : x.Profile a) :
    Tip.Cut (1 / x.G ^ 3) (x.G ^ 4 / (x.M * x.D)) (x.profile a) where
  jet k z := by
    refine (((ha.jet k z).const_smul x.p.h).const_smul x.d.scale).weaken ?_
    rw [Spool.scale, ← X, h.δ_eq]
    pay [h.purse, h.X_info, h.prices]
  per z := congrArg (fun s => x.d.scale • (x.p.h • s)) (ha.per z)
  pos := by pay [h.unit]
  room := by pay [h.prices]
  size := by pay [h.prices, h.cheap]

lemma E : Win x.r x.d.Q x.entry := h.win_entry orientation 0

lemma e : x.d.Placed (.refl ..) 0 x.entry := h.placed_entry orientation 0

lemma sail (ha : x.Profile a) :
    x.d.Voyage x.r fare (3 / 5) x.entry (Tip.act (x.profile a)) (x.cmd a) := by
  have c := h.cut ha
  have b : (Tip.act (x.profile a)).Bound (x.G ^ 4) :=
    c.bound (by pay [h.prices, h.cheap])
  exact h.voyage h.good h.E fare_good h.does c.move c.supp b h.R_pos
    (by pay [h.R_info, h.purse]) (by pay [h.R_info, h.purse])

lemma cmd_seal (ha : x.Profile a) : x.r.Seal x.S (x.cmd a) :=
  Rig.Seal.mono h.good (h.sail ha).sealed (by unfold fare; pay [h.prices])

lemma zero : x.cmd 0 1 = id := by
  have v := h.sail (TinyProfile.zero (by pay [h.unit]))
  funext y
  apply v.inj
  rw [v.mirror, profile, smul_zero, smul_zero, Tip.zero]
  rfl

lemma add {b} (ha : x.Profile a) (hb : x.Profile b) (hab : x.Profile (a + b)) :
    x.cmd (a + b) 1 = x.cmd a 1 ∘ x.cmd b 1 := by
  funext y
  apply (h.sail ha).inj
  rw [(h.sail hab).mirror, Function.comp_apply, (h.sail ha).mirror,
    (h.sail hb).mirror, profile, smul_add, smul_add]
  exact congrFun ((h.cut ha).add (h.cut hb)) _

lemma inverse (ha : x.Profile a) : (x.cmd a).symm 1 = x.cmd (-a) 1 := by
  have g := h.add ha ha.neg (by rw [add_neg_cancel]; exact TinyProfile.zero (by pay [h.unit]))
  rw [add_neg_cancel, h.zero] at g
  funext y
  apply ((x.cmd a).bijective 1).1
  rw [apply_symm_apply]
  exact congrFun g y

/-! ## Active shear formula -/

lemma shift (ha : x.Profile a) (y : R3) :
    ‖tinyShear x.p.h x.ρ a y‖ ≤ ‖y‖ + x.B / 2 := by
  refine (norm_le_norm_sub_add _ y).trans ?_
  rw [add_comm _ ‖y‖]
  exact add_le_add le_rfl ((ha.shift h.size.h_pos.le y).trans (by pay [h.purse]))

lemma shear (ha : x.Profile a) :
    EqOn (x.cmd a 1) (tinyShear x.p.h x.ρ a) x.wide := by
  intro y hy
  have ny := mem_closedBall_zero_iff.mp hy
  have hy' : ‖y‖ ≤ x.d.δ / 4 := by pay [h.purse, h.room, ny]
  refine (h.sail ha).shear h.e h.toReady h.fit.J_pos (h.round (.inl rfl)) h.δ_eq
    (x.p.h • a) 0 ?_ hy' ((h.shift ha y).trans (by pay [h.purse, h.room, ny])) ?_
  · intro J z hz _
    rw [(h.cut ha).shift z hz]
    simp only [J, jog, smul_zero, Pi.zero_apply, zero_smul, add_zero, profile]
  · simp [tinyShear]; rfl

/-! ## Yaw outside the aperture -/

lemma spatial (ha : x.Profile a) (y : R3) :
    JetBoundAt 3 2 ((x.G ^ 4)⁻¹)
      (fun z => ((Tip.act (x.profile a)).dilate x.d.roof) 1 z - z) y (x.G ^ 12 / (x.M * x.D)) := by
  let z := x.d.roof⁻¹ • y
  have g := (h.cut ha).disp 3 z
  refine (((g.precomp_smul ?_ ?_).const_smul x.d.roof).weaken ?_).congr ?_
  · pay [h.R_info]
  · pay [h.unit, h.R_info, h.cheap, Tip.le_C]
  · pay [h.R_info, h.prices, h.purse, Tip.le_C, h.cheap]
  · refine Eventually.of_forall fun v => ?_
    simp only [dilate_apply _ h.R_pos.ne', smul_sub, smul_inv_smul₀ h.R_pos.ne']

end Good

def l := x.d.fwd x.entry
def n := x.d.back x.entry

namespace Good

variable {x} (h : x.Good)
include h

lemma tip_rates (y) :
    x.D ≤ x.l x.d.J y ∧ x.l x.d.J y ≤ x.M ∧ x.n x.d.J y ≤ x.M ∧
    x.l x.d.J y * x.n x.d.J y = x.M * x.D := by
  have g := h.rates h.e x.d.J
  refine ⟨h.fwd_low .., g.forward y, g.back y, (g.pair y).trans ?_⟩
  rw [div_eq_mul_inv, x.d.inv_d]
  rfl

lemma tip_warp (y) :
    (x.d.woundMotion x.entry x.d.J).Warp 0 y (x.d.Q ^ 100) (x.l x.d.J y) (x.n x.d.J y) :=
  (h.strong h.e le_rfl (h.wound_snap _ _)).warp y

variable {a : ℝ → ℝ}

/-- A global estimate — even though the explicit shear formula only holds
on the aperture. Pull the minute tip displacement back through the full
winding (use `IncompressibleFlow.VolumePreserving.Motion.Warp.wiggle`). The local frequency we must allow
is the tip forward rate `l J y`. -/
lemma calm_yaw (ha : x.Profile a) (y) :
    Calm ((x.d.Q ^ 100) ^ 42) (x.l x.d.J y) (x.cmd a 1) y := by
  have w := h.tip_warp y
  have r := h.tip_rates y
  have f := h.prices
  have large : 100 ≤ x.d.Q ^ 100 := by pay [h.large]
  have g := w.wiggle large (by pay [f, r]) (by pay [f, r])
    (((h.spatial ha _).shrink (by pay [f])).weaken (by pay [f, r, w.pos_n]))
  simp only [add_sub_cancel] at g
  refine Calm.of_disp (g.congr (Eventually.of_forall fun z => ?_)) (by pay [large]) w.pos_l
    (by pay [large, w.pos_l]) (by pay [large, w.pos_l])
  apply sub_left_inj.mpr
  rw [← (x.d.woundMotion x.entry x.d.J).symm_apply_apply 0 ((x.cmd a) 1 z)]
  exact congrArg _ ((h.sail ha).yaw z)

lemma mild (ha : x.Profile a) (y) :
    Calm x.S x.p.h⁻¹ ((x.cmd a).symm 1) y := by
  rw [h.inverse ha]
  exact (h.calm_yaw ha.neg y).weaken (by pay [h.prices]) (by pay [h.prices])
    (by pay [h.prices, h.tip_rates y])

end Good

/-! ## Prefixes after a yaw -/

/-- Budget for the change of labels. -/
def K := x.S ^ (10 ^ 7 : ℝ)

/-- Budget for the resulting view. -/
def cost := x.S ^ (10 ^ 11 : ℝ)

def core := closedBall (0 : R3) x.B
def q (j) := x.d.depth j (.refl ..)

/-- At the endpoint after some letters, we agree with the intended map
on the core; outside the core both maps just partner their respective
versions of the accumulated shear. -/
structure Horizon (n : ℕ) (f : R3 → R3) (a : ℝ → ℝ) (F : Motion) : Prop where
  count : n ≤ 10 ^ 6
  small : TinyProfile (((n : ℝ) + 1) * x.G ^ 2) a
  calm (y) : Calm (x.S ^ n) x.p.h⁻¹ (F.symm 1) y
  agree : EqOn (F 1) f x.core
  exterior (y) : y ∉ x.core → F 1 y = x.cmd a 1 y ∧ f y = tinyShear x.p.h x.ρ a y

variable {x}

namespace Good

variable (h : x.Good)
include h

lemma prices' : x.S ≤ x.K ∧ x.K ^ 100 ≤ x.cost ∧ x.S ^ (1000 : ℝ) ≤ x.K := by
  unfold K Loom.cost
  exact ⟨by pay [h.prices], by pay [h.prices], by pay [h.prices]⟩

lemma core_le : x.B ≤ x.r.support :=
  le_trans (by unfold B; pay [h.purse]) (h.good.work_min.trans h.good.support_min)

lemma tip_active {y} (hy : y ∈ x.d.aperture) : x.l x.d.J y = x.M := by
  unfold l Spool.fwd M
  rw [h.placed h.e hy, h.active _ _ (h.port_in hy ..)]

lemma change_scale {j} (hj : j ≤ x.d.J) (y) : x.l j y ≤ x.l x.d.J y :=
  h.flux_mono _ hj

/-- Mixed rate estimate for composing a prefix with changes of labels:
we can afford a **full-depth** yaw variation times the current inverse
stretch because `l J / l j` costs only the remaining longitudinal
expansion. -/
lemma bill {j} (hj : j ≤ x.d.J) (y) :
    x.l x.d.J y * x.n j y ≤ x.K / (x.p.h * (x.q j).d) := by
  have ratio : x.l x.d.J y / x.M ≤ x.l j y / (x.q j).m := h.fwd_rel _ _ hj
  have pair : x.l j y * x.n j y = (x.q j).m / (x.q j).d := (h.rates h.e j).pair y
  have l : 1 ≤ x.l j y := h.flux_one ..
  have n : 1 ≤ x.n j y := h.backFlux_one ..
  have ord : (x.q j).Ordered := h.ordered ..
  pay [ratio, pair, l, n, h.change_scale hj y, ord.pos, ord.pos_m, h.prices, h.prices']

lemma inside : x.core ⊆ x.wide := closedBall_subset_closedBall (by pay [h.purse])

lemma hit {a} (ha : x.Profile a) : MapsTo (x.cmd a 1) x.core x.wide := by
  intro y hy
  rw [h.shear ha (h.inside hy)]
  exact mem_closedBall_zero_iff.mpr ((h.shift ha y).trans
    (by pay [h.purse, mem_closedBall_zero_iff.mp hy]))

lemma aperture : x.wide ⊆ x.d.aperture :=
  closedBall_subset_ball (by pay [h.purse, h.room])

variable {n : ℕ}

lemma up {a} (few : n ≤ 10 ^ 6)
    (ha : TinyProfile (((n : ℝ) + 1) * x.G ^ 2) a) : x.Profile a := by
  have b : (n : ℝ) ≤ 10 ^ 6 := by exact_mod_cast few
  exact ha.mono (by have := h.unit; positivity)
    (by pay [b, Nat.cast_nonneg (α := ℝ) n, h.radii])

variable {a : ℝ → ℝ} {f : R3 → R3} {F : Motion} (c : x.Horizon n f a F)
include c

lemma yaw : x.Profile a := h.up c.count c.small

lemma side : x.r.side (F 1) := by
  intro y hy
  rw [(c.exterior y (fun g => hy (closedBall_subset_closedBall h.core_le g))).1]
  exact h.good.supp (h.cmd_seal (h.yaw c)) 1 y hy

omit h in
/-- Inverting on the image of the exterior. -/
lemma outside {y} (hy : (x.cmd a).symm 1 y ∉ x.core) :
    F.symm 1 y = (x.cmd a).symm 1 y := by
  apply (F.bijective 1).1
  rw [apply_symm_apply, (c.exterior _ hy).1, apply_symm_apply]

/-- The two images of the exterior agreeing implies the two images of
the core agree as sets. In particular we don't drift out the wide
aperture even when interspersing compact instructions. -/
lemma maps : MapsTo (F 1) x.core x.wide := by
  intro y hy
  rw [← (x.cmd a).apply_symm_apply 1 (F 1 y)]
  apply h.hit (h.yaw c)
  by_contra hno
  apply hno
  rw [← outside c hno, symm_apply_apply]; exact hy

lemma price : x.S ^ n ≤ x.S ^ (10 ^ 6 : ℝ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by pay [h.prices]) (by exact_mod_cast c.count)

/-- View an intermediate point during a winding, taking the state so far as
an input re-labeling. Control the input variation globally: on the aperture
the full rate is maximal, so we can afford even the uniform bound for the
whole prefix word; elsewhere we may price at a lower rate but we only have
to pay for accumulated yaw. -/
lemma change_calm (y) :
    Calm x.K (x.l x.d.J y) (F.symm 1) y := by
  have g := h.yaw c
  have p := h.prices
  have l : 0 < x.l x.d.J y := (h.tip_warp y).pos_l
  by_cases hy : (x.cmd a).symm 1 y ∈ x.core
  · have full : y ∈ x.d.aperture := by
      rw [← (x.cmd a).apply_symm_apply 1 y]; exact h.aperture (h.hit g hy)
    have high := h.tip_active full
    unfold K
    exact (c.calm y).weaken (by pay [p, h.price c]) l (by pay [p, high, h.price c])
  · have yaw : Calm ((x.d.Q ^ 100) ^ 42) (x.l x.d.J y) ((x.cmd a).symm 1) y := by
      rw [h.inverse g]; exact h.calm_yaw g.neg y
    refine (yaw.weaken (by pay [p, h.prices']) l (by pay [p, h.prices', l])).congr ?_
    filter_upwards [((x.cmd a).symm.smooth_at 1).continuous.continuousAt.eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds hy)] with z hz
    exact outside c hz

lemma change_ok {j} (hj : j ≤ x.d.J) :
    (x.q j).Change x.p .shear x.K (F.freeze 1) (x.l j) (x.n j) (x.l x.d.J) where
  low := h.change_scale hj
  high y := by
    have q : (x.q j).Ordered := h.ordered ..
    pay [h.tip_rates y, h.prices, h.prices', q.pos_m]
  fee _ := h.bill hj
  calm := h.change_calm c
  trivial hk := (hk rfl).elim

/-- Produce this view for the motion obtained from a snapshot after the
current state. -/
lemma view {Z G : Motion} {t u}
    (snap : ∃ j ≤ x.d.J, x.d.Snapshot x.entry j (Z u)) (side : x.r.side (Z u))
    (g : G t = Z u ∘ F 1) :
    ∃ q : Depth, q.View x.p .shear x.cost x.core G t x.r.side :=
  let ⟨_, hj, s⟩ := snap
  ⟨_, (h.strong h.e hj s).recover (h.change_ok c hj) side (h.side c)
    ((h.maps c).mono_right h.aperture) g
    (h.safe hj _ (by pay [h.prices, h.prices']))
    (by pay [h.prices]) (h.m_le_V hj _) h.big (by pay [h.prices, h.prices']) h.prices'.2.1⟩

end Good
end Loom

end Yaw

/-! ## Word induction -/

namespace Loom

variable (x : Loom)

def tick (n : ℕ) := (n : ℝ) / 10 ^ 6

lemma by_one {n : ℕ} (h : n ≤ 10 ^ 6) : tick n ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

def State (n : ℕ) (f : R3 → R3) (a : ℝ → ℝ) : Prop :=
  ∃ F, x.Horizon n f a F ∧
    (x.r.pay.bid (x.S * 10 ^ 6)).Event 0 (tick n) F ∧
    ∀ t, ∃ q : Depth, q.View x.p .shear x.cost x.core F t x.r.side

/-- We can append this word to any current state, if there is room. -/
def Compiled (n : ℕ) (f : R3 → R3) (a : ℝ → ℝ) : Prop :=
  ∀ ⦃j g b⦄, x.State j g b → j + n ≤ 10 ^ 6 → x.State (j + n) (f ∘ g) (a + b)

variable {x} {n m : ℕ} {a b : ℝ → ℝ} {f g : R3 → R3}

theorem Compiled.comp (h : x.Compiled n f a) (k : x.Compiled m g b) :
    x.Compiled (n + m) (f ∘ g) (a + b) := by
  intro j _ _ s room
  rw [show j + (n + m) = (j + m) + n by omega, add_assoc a]
  exact h (k s (by omega)) (by omega)

namespace Good
variable (h : x.Good)
include h

/-- Extend by one letter. `step` specifies the update of exterior effects;
`snap` allows viewing a snapshot at each time relative to the state at
either end of the letter. -/
theorem compile_letter {Z : Motion}
    (ha : TinyProfile (x.G ^ 2) a) (s : x.r.Seal x.S Z)
    (calm : ∀ y, Calm x.S x.p.h⁻¹ (Z.symm 1) y)
    (local_eq : EqOn (Z 1) f x.wide)
    (step : ∀ b, x.Profile b → x.Profile (a + b) → ∀ y ∉ x.core,
      Z 1 (x.cmd b 1 y) = x.cmd (a + b) 1 y ∧
      f (tinyShear x.p.h x.ρ b y) = tinyShear x.p.h x.ρ (a + b) y)
    (snap : ∀ t,
      (∃ j ≤ x.d.J, x.d.Snapshot x.entry j (Z t)) ∨
      (∃ j ≤ x.d.J, x.d.Snapshot x.entry j (Z t ∘ Z.symm 1))) :
    x.Compiled 1 f a := by
  rintro n g b ⟨F, before, paid, views⟩ room
  let H := F.trans (Z.slot (tick n) (tick (n + 1)))
  have gap : tick (n + 1) - tick n = (10 ^ 6)⁻¹ := by simp [tick, add_div]
  have lt := sub_pos.mp ((by positivity : (0 : ℝ) < (10 ^ 6)⁻¹).trans_eq gap.symm)
  have bill := ControlBudget.Event.slot h.good.pay s (by norm_num : (1 : ℝ) ≤ 10 ^ 6) lt
    (by rw [gap, inv_inv])
  have final : H 1 = Z 1 ∘ F 1 := by
    funext y; rw [trans_apply, s.move.after lt (by_one room)]; rfl
  have after : x.Horizon (n + 1) (f ∘ g) (a + b) H := by
    have small : TinyProfile (((↑(n + 1) : ℝ) + 1) * x.G ^ 2) (a + b) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, one_mul]
      have := h.unit
      exact ha.add before.small (by positivity) (by positivity)
    refine ⟨room, small, fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rw [symm_eq_of_eq (G := F.trans Z) (s := 1) final, pow_succ']
      exact (calm y).trans (before.calm _)
    · rw [final, Function.comp_apply, local_eq (h.maps before hy), before.agree hy]; rfl
    · rw [final, Function.comp_apply, Function.comp_apply,
        (before.exterior y hy).1, (before.exterior y hy).2]
      exact step b (h.yaw before) (h.up room small) y hy

  refine ⟨H, after, paid.seq bill, fun t => ?_⟩
  rcases le_total t (tick n) with ht | ht
  · obtain ⟨q, v⟩ := views t
    exact ⟨q, v.view_mono h.size le_rfl .rfl (bill.left F ht)⟩
  let u := (t - tick n) / (tick (n + 1) - tick n)
  have eq : H t = Z u ∘ F 1 := by
    rw [paid.right _ ht, ← paid.stop _ (by_one before.count)]; rfl
  have supp := h.good.supp s
  -- In the second case, the current path is observed relative to the
  -- new horizon: its terminal state turns the return into another snapshot.
  rcases snap u with k | k
  · exact h.view before k (supp u) eq
  · refine h.view after k (((supp.symm.freeze 1).trans supp) u) ?_
    rw [eq, final]
    funext y; simp only [Function.comp_apply, trans_apply, freeze_apply, symm_apply_apply]

lemma compile_shear (ha : TinyProfile (x.G ^ 2) a) :
    x.Compiled 1 (tinyShear x.p.h x.ρ a) a := by
  have p := h.prices
  have g : x.Profile a := ha.mono (by pay [p]) (by pay [p])
  refine h.compile_letter ha (h.cmd_seal g) (h.mild g) (h.shear g) ?_ (fun t => ?_)
  · intro b hb hab y _
    rw [h.add g hb hab, tinyShear_add]
    exact ⟨rfl, rfl⟩
  · exact (le_total t _).imp (h.sail g).outward (h.sail g).returning

/-- Inserting a compact letter. It doesn't affect the exterior rule because
inputs there are transported clear of the support in both realizations.
Verify this by acting inversely on the compact region. -/
lemma compile_compact {F : Motion} (m : F.IsMove)
    (s : F.SupportedIn (closedBall 0 x.r.scope)) (b : F.Bound (x.G ^ 2)) :
    x.Compiled 1 (F 1) 0 := by
  have p := h.purse
  obtain ⟨w, e⟩ := h.does.take m (s.mono (closedBall_subset_closedBall (by pay [p])))
    (b.mono (by pay [p]))
  refine h.compile_letter (.zero (by pay [p])) (w.sealed.mono h.good h.qS)
    (fun y => ?_) (by rw [e]; intro _ _; rfl) ?_
    (fun t => .inl ⟨0, Nat.zero_le _, h.light h.E.bound w.bound t⟩)
  · exact Calm.of_disp (w.bound.symm.jetNorm_slice 3 1 y) (by pay [p]) (by pay [p])
      (by pay [p, h.prices]) (by pay [p, h.prices])
  · intro a ha _ y hy
    have avoid (z) (hz : z ∈ closedBall (0 : R3) x.r.scope) :
        tinyShear x.p.h x.ρ (-a) z ≠ y := by
      intro eq
      apply hy
      rw [← eq]
      exact mem_closedBall_zero_iff.mpr ((h.shift ha.neg z).trans
        (by pay [p, mem_closedBall_zero_iff.mp hz]))
    rw [zero_add, e]
    refine ⟨s 1 _ (fun hz => avoid _ hz ?_),
      s 1 _ (fun hz => avoid _ hz ((tinyShear_inv ..).1 y))⟩
    rw [← h.shear ha.neg (closedBall_subset_closedBall (by pay [p]) hz),
      ← h.inverse ha, symm_apply_apply]

end Good

/-- For conjugation of a map supported on S, only the behavior of the
change of coordinates on S matters. -/
theorem conj_congr {S : Set R3} {f g g' G G' : R3 → R3}
    (inj : Function.Injective f) (supp : ∀ x ∉ S, f x = x)
    (gl : Function.LeftInverse G g) (gr : Function.RightInverse G g)
    (g'l : Function.LeftInverse G' g') (g'r : Function.RightInverse G' g')
    (eq : Set.EqOn g g' S) :
    g ∘ f ∘ G = g' ∘ f ∘ G' := by
  funext x
  simp only [Function.comp_apply]
  by_cases hx : G x ∈ S
  · have hm : f (G x) ∈ S := by
      by_contra hh
      exact hh ((inj (supp _ hh)).symm ▸ hx)
    have e : G x = G' x := (g'l _).symm.trans (congrArg G' ((eq hx).symm.trans (gr x)))
    rw [eq hm, e]
  · have hx' : G' x ∉ S := by
      intro h
      have e : G' x = G x := (gl _).symm.trans (congrArg G ((eq h).trans (g'r x)))
      exact hx (e ▸ h)
    rw [supp _ hx, supp _ hx', gr x, g'r x]

def Spins (x : Loom) : Prop :=
  ∀ (O : Axes), Proper O →
    ∃ F : Motion, F.IsMove ∧ F.SupportedIn (closedBall 0 x.r.scope) ∧ F.Bound (x.G ^ 2) ∧
      EqOn (F 1) O (closedBall 0 (x.r.scope / 2))

namespace Good
variable (h : x.Good)
include h

theorem compile (spin : x.Spins)
    (word : Tiny x.p.h x.ρ x.r.scope (x.G ^ 2) n f a) :
    x.Compiled n f a := by
  induction word with
  | compact m s b => exact h.compile_compact m s b
  | shear ha => exact h.compile_shear ha
  | comp _ _ i j => exact i.comp j
  | step _ i =>
    simpa using i.comp (h.compile_shear (.zero (sq_nonneg _)))
  | @rotate n f wf supp O det i =>
    obtain ⟨F, m, s, b, eq⟩ := spin O det
    have c := conj_congr wf.bijective.1 (fun y hy =>
      supp y (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hy)))
      (F.symm_apply_apply 1) (F.apply_symm_apply 1) O.symm_apply_apply O.apply_symm_apply eq
    rw [show n + 2 = 1 + (n + 1) by omega, ← c]
    simpa only [add_zero] using (h.compile_compact m s b).comp
      (i.comp (h.compile_compact m.symm s.symm b.symm))

lemma pay : (x.r.pay.bid (x.S * 10 ^ 6)).Good :=
  h.good.pay.bid (by pay [h.prices])

lemma start : x.State 0 id 0 := by
  have c : x.Horizon 0 id 0 refl := {
    count := Nat.zero_le _
    small := TinyProfile.zero (by positivity)
    calm := Calm.id (by simp) (by pay [h.prices])
    agree := fun _ _ => rfl
    exterior := by intro _ _; rw [h.zero, tinyShear_zero]; exact ⟨rfl, rfl⟩
  }
  refine ⟨_, c, ControlBudget.Event.refl h.pay (by simp [tick]), fun t => ?_⟩
  exact h.view c ⟨0, Nat.zero_le _, h.light h.E.bound (refl_bound.mono (by pay [h.prices])) t⟩
    (fun _ _ => rfl) rfl

theorem realize (spin : x.Spins) :
    TinyShow x.p x.r x.ρ x.G := by
  intro n few f a tiny
  have p := h.facts
  have state : x.State n f a := by
    simpa using h.compile spin (tiny.mono le_rfl h.unit (by pay [p])) h.start (by omega)
  obtain ⟨F, c, paid, views⟩ := state
  have d (y) : ‖F.D 1 y‖ ≤ x.p.E ^ (1e-19 : ℝ) := by
    rw [← F.B_symm_apply]
    exact (c.calm _).back.norm_le.trans (by pay [p, h.price c, (c.calm (F 1 y)).one_le])
  have final (ha : a = 0) : F 1 = f := by
    subst a
    funext y
    by_cases hy : y ∈ x.core
    · exact c.agree hy
    · rw [(c.exterior y hy).1, (c.exterior y hy).2, h.zero, tinyShear_zero]

  -- Send the word into the slot.
  intro A hA u v dt
  have s : x.r.Seal x.cost F :=
    Rig.Seal.mono h.good (paid.pad h.pay le_rfl (by_one few)) (by unfold Loom.cost; pay [p])
  have se : x.r.scope ≤ x.r.seat := by pay [h.purse]
  have inside : A ⊆ x.core := hA.trans (closedBall_subset_closedBall (by pay [h.purse]))
  obtain ⟨H, play, per, _⟩ := h.delivery s (by unfold Loom.cost; pay [p])
    (hA.trans (closedBall_subset_closedBall se))
    (fun t => (views t).imp fun _ g => g.view_mono h.size le_rfl inside rfl)
    (show (x.S ^ (10 ^ 16 : ℝ))⁻¹ ≤ v - u by pay [p, dt])
  have endpt := s.move.after (sub_pos.mp ((by pay [p] : 0 < x.G⁻¹).trans_le dt) : u < v) le_rfl
  have germ {y} (hy : y ∈ perBox x.p.L) : H v =ᶠ[𝓝 y] F 1 := endpt ▸ per.eventuallyEq v hy
  refine ⟨H, play, fun y => ?_, fun y hy => ?_, fun ha _ hy => final ha ▸ germ hy⟩
  · obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.size.L_pos y
    rw [Motion.D, ← (per.per.fderiv v).perShift y k, (germ hk).fderiv_eq]
    exact ⟨d _, fun ha => by rw [final ha]; exact ⟨_, rfl⟩⟩
  · have lt : x.r.scope < x.p.L / 2 := by
      linarith only [se, h.good.work_min, h.good.support_min, h.good.room, h.size.L_pos]
    exact (germ (ball_subset_perBox _ (closedBall_subset_ball lt (hA hy)))).eq_of_nhds.trans
      (c.agree (inside hy))

end Good
end Loom

namespace RigScale

variable [Scale] {p : RepresentativeSequence Cell}
  {r : RepresentativeSequence Rig} {g s b : ℝ} (h : RigScale p r g s b)
include h

/-- Delivery of Tiny words, at pitches in the geometric scale range. -/
public theorem realize :
    Ev i, ∀ pitch ∈ Icc ((p i).h / scalePower g i) ((p i).h * scalePower g i),
      TinyShow (p i) (r i) pitch (scalePower g i) := by
  apply holds_all.mpr
  intro ρ
  apply holds_imp.mpr
  intro hp
  obtain ⟨d, -, ok⟩ := h.tune hp .shear
  obtain ⟨C, hC, rot⟩ := Motion.rotate
  filter_upwards [ok, holds_le_scalePower h.pos VortexWinding.Tip.C,
    holds_le_scalePower h.pos C] with i good cheap cheap'
  let x : Loom := ⟨d i, p i, r i, scalePower g i, scalePower s i, ρ i⟩
  have hx : x.Good := ⟨good, cheap⟩
  refine hx.realize ?_
  intro O det
  obtain ⟨F, m, s, b, e⟩ := rot (show 1 ≤ x.r.scope by pay [hx.purse]) O det
  have : C ≤ x.G := cheap'
  exact ⟨F, m, s.mono ball_subset_closedBall, b.mono (by pay [this, hC, hx.purse]), e⟩

end RigScale
end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
