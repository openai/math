module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserApertureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Request
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLicense
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

open scoped Names

open_stabilization_methods

/-!
# The two wheels: compact forces and actuator requests

We load compact forces for evolution (high regularity transferred
to acceleration gauges), and periodize compact tests for use with
the glued-laser requests. These periodized forces work both for
forward regularity estimates and for actuator tests.

* `Stage.load`: launch unsupported by controls, from pure force.
* `Backstage.wired`: for any free evolution over one slab with pure
  forcing (and with our polynomial estimates), its own contribution
  to the actuators can serve as an actuator test. We have to first
  scale the evolution down (affording an all-orders price at the
  sensors); chop at the seam (taking advantage of delay timing); and
  periodize with twist. Tiling and periodization of soft pure forces
  provide force tests as well.
* `Transactions.trade`: the target for the glued laser, transactions,
  suffices on these tests.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
section
namespace Theater
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Set Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast ContDiff

variable {e : Cal.Env} {N : Theater e}

open Branching.Ground SmoothBranching.Ground

public lemma ki_small {x : V 3} (hx : x ∈ Ha.ki) : ‖x‖ ≤ 0.133 :=
  (norm_le_rad x).trans hx

/-! ## Tiling compact tests -/

section
variable {E : Type}

def tile (f : V 4 → E) : Ground E :=
  fun t x => f (Fill.tile (tx t x))

lemma tile_ki (f : V 4 → E) (t : ℝ) {x} (hx : x ∈ Ha.ki) :
    tile f t x = f (tx t x) := by
  rw [tile, Fill.tile_eq (by rw [sp_tx]; exact (ki_small hx).trans_lt (by norm_num))]

lemma tile_unc (f : V 4 → E) (x : V 4) :
    (tile f).uncurry x = f (Fill.tile x) :=
  congrArg f (congrArg Fill.tile (tx_sp x))

lemma tile_per (f : V 4 → E) (t : ℝ) : Micro.TPer (tile f t) :=
  fun _ _ => congrArg f (Fill.tiled_iff.mp Fill.tiled_tile t _ _)

lemma tile_tiled (f : V 4 → E) : Fill.Tiled (tile f).uncurry := by
  intro i x
  rw [tile_unc, tile_unc, Fill.tiled_tile i x]

namespace Stage

variable [Cusp.Engine] [Tracks] [MoldAPI]
  [NormedAddCommGroup E] (g : N.Stage) {f : Hy (V 4 → E)}

include g

lemma tile_germ (hs : Fits f N.region) (y : Hy (V 4)) :
    Ev ((tile f).uncurry =ᶠ[𝓝 (Fill.tile y)] f) := by
  filter_upwards [hs.open g.region_open] with i s
  have lt := (Fill.norm_sp_tile y).trans_lt (by norm_num : (1:ℝ)/2 < 2/3)
  filter_upwards [continuous_sp.norm.continuousAt.eventually (gt_mem_nhds lt)]
    with z hz
  rw [tile_unc]
  apply Fill.comp_tile_eq (fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
    (by norm_num : (0.133:ℝ) < 1/3).not_ge (hx.trans <| ki_small <|
      g.mem_chamber.mp <| g.region_sub <| s h)) hz

variable [NormedSpace ℝ E]

lemma tile_jet (hs : Fits f N.region) {k : ℕ} {b : Budget}
    (h : ∀ y : Hy (V 4), JetAt b k 1 f y) (y : Hy (V 4)) :
    JetAt b k 1 (tile f).uncurry y :=
  Fill.tiled_jet y (.of_forall (tile_tiled _)) ((h _).congr (g.tile_germ hs y))

lemma tile_smooth (hs : Fits f N.region) (hc : Ev (ContDiff ℝ ∞ f)) :
    Ev (ContDiff ℝ ∞ (tile f).uncurry) := by
  simp only [contDiff_iff_contDiffAt]
  refine ev_forall.mpr fun y => ?_
  filter_upwards [hc, g.tile_germ hs y] with j hc e
  have h := hc.contDiffAt.congr_of_eventuallyEq e
  obtain ⟨i, eq⟩ := Fill.tile_shift y
  rw [eq] at h
  exact (h.comp (f := fun x => x + Fill.shift i) y
    (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
    (.of_forall fun z => (tile_tiled f i z).symm)

end Stage
end

variable {T : Set ℝ} {k : ℕ} {j : ℝ}

public lemma drum_of_iso [RegAPI] {θ : Turf} {b : Budget}
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {u : Hy (Ground (Ten ℝ))}
    (hp : Ev (u.Per T)) (hk : θ.S * 98 / 100 ≤ k+1) (hj : j-1 ≤ k)
    (r : GBound R (Iso (k+1) T) u 1) :
    GBound R (DrumForce θ j T) u 1 :=
  (WS_valid.evValid.both_iff Iso_valid.evValid).mpr
    ⟨(r.iso_tri hp).tri_ws (by simpa using hj) (Nat.zero_le _), r.iso_of_le hk⟩

namespace Stage

variable [Cusp.Engine] [Tracks] [StateAPI] [RegAPI] [MoldAPI]
  (g : N.Stage) {a z : ℝ} {f : Hy Script}
include g

public lemma load (haz : a < z) (hs : Fits f N.region) (h : Dual.Reg N.ω (k+1) f N.region)
    (hk : e.θ.S ≤ k) (hj : j ≤ k) (l : e.θ.Level e.θ.roof j) :
    ∃ s : Hy (Song e.θ), N.Launches a z f s j := by
  have d : N.Drum (Icc a z) j (tile f) :=
    drum_of_iso (k := k) (.of_forall fun t _ => tile_per _ t) (by omega)
      (by linarith only [hj]) (GBound.iso_of_jet (.of_forall (.Icc haz))
        fun x _ => g.tile_jet hs (h.all hs) x)
  obtain ⟨s, p, e, hz⟩ := g.priced.ivp haz (.of_forall .free) l (.accel d) High.zero
  refine ⟨s, .mk (.accel p e) (e.mono fun e t _ x hx => ?_) hz⟩
  rw [Song.force, e]
  exact tile_ki _ _ hx

public lemma launchpad : N.Launchpad :=
  fun hs h _ _ haz => g.load (k := e.θ.S + 1049) haz hs h (Nat.le_add_right ..)
    (by unfold wage; push_cast; linarith only) g.wage_level

end Stage

/-! ## Spin smooth forces -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Spin

def roll (P : ℝ) (z : ℂ) (u : Ground E) : Cx (Ground E) :=
  Reel.wind P z (Cx.single u)

def Stock (a b : ℝ) (u : Ground E) := ∀ t ∉ Ioo a b, u t = 0

namespace Stock

variable {P a b : ℝ} {z : ℂ} {u : Ground E} (h : Stock a b u)

include h

lemma framed : Reel.Framed a b (Cx.single u) := by
  intro t ht w; rw [Cx.single_apply, Pi.smul_apply, h t ht, smul_zero]

lemma one (hp : 0 < P) (ha : 0 ≤ a) (hb : b ≤ P) {t} (ht : t ∈ Icc 0 P) (w : ℂ) :
    roll P z u w t = w.re • u t := by
  have h' : Stock 0 P u := fun _ ht =>
    h _ fun e => ht (Ioo_subset_Ioo ha hb e)
  rw [roll, Reel.one hp h'.framed ht, Cx.single_apply]; rfl

lemma read (w : ℂ) (x : V 4) (d : Finset ℤ)
    (hd : ∀ i ∉ d, x 0 + i * P ∉ Ioo a b) :
    (roll P z u w).uncurry x = ∑ i ∈ d,
      (w * z ^ (-i)).re • u.uncurry (tx (i * P) 0 + x) := by
  rw [roll, Ground.uncurry, Reel.read (fun i hi => h.framed _ (hd i hi)), Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cx.single_apply, add_comm (tx _ _), Ground.uncurry, sp_add, sp_tx, add_zero]; rfl

lemma germ (w : ℂ) {x : V 4} {r s} (hx : x 0 ∈ Ioo r s) (d : Finset ℤ)
    (hd : ∀ t ∈ Icc r s, ∀ i ∉ d, t + i * P ∉ Ioo a b) :
    (roll P z u w).uncurry =ᶠ[𝓝 x]
      fun y => ∑ i ∈ d, (w * z ^ (-i)).re • u.uncurry (tx (i * P) 0 + y) :=
  ((continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds hx)).mono
    fun y hy => h.read w y d (hd _ (Ioo_subset_Icc_self hy))

lemma gone (hp : 0 < P) (w : ℂ) (x : V 4)
    (hg : ∀ i : ℤ, u.uncurry (tx (i * P) 0 + x) = 0) :
    (roll P z u w).uncurry x = 0 := by
  obtain ⟨_, d⟩ := Reel.slots (a := a) (b := b) hp (x 0) (x 0)
  rw [h.read _ _ _ (d _ ⟨le_rfl, le_rfl⟩)]
  simp [hg]

lemma support (hp : 0 < P) (w : ℂ) {x : V 4}
    (hx : x ∈ tsupport (roll P z u w).uncurry) :
    ∃ i : ℤ, tx (i * P) 0 + x ∈ tsupport u.uncurry := by
  obtain ⟨r, hr⟩ := exists_lt (x 0)
  obtain ⟨s, hs⟩ := exists_gt (x 0)
  obtain ⟨d, hd⟩ := Reel.slots (a := a) (b := b) hp r s
  contrapose! hx
  refine notMem_tsupport_iff_eventuallyEq.mpr ((h.germ w ⟨hr, hs⟩ d hd).trans ?_)
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ d, u.uncurry (tx (i * P) 0 + y) = 0 :=
    (eventually_all_finset d).mpr fun i _ =>
      (continuous_const.add continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp (hx i))
  exact he.mono fun _ he => Finset.sum_eq_zero fun i hi => by rw [he i hi, smul_zero]

lemma profile (hp : 0 < P) (g : Ha.Profile ⊤ u) (w : ℂ) :
    Ha.Profile ⊤ (roll P z u w) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨r, hr⟩ := exists_lt (x 0)
    obtain ⟨s, hs⟩ := exists_gt (x 0)
    obtain ⟨d, hd⟩ := Reel.slots (a := a) (b := b) hp r s
    refine ContDiffAt.congr_of_eventuallyEq ?_ (h.germ w ⟨hr, hs⟩ d hd)
    exact ContDiffAt.sum fun _ _ =>
      (g.cd.comp (contDiff_const.add contDiff_id)).contDiffAt.const_smul _
  · intro t x i
    obtain ⟨d, hd⟩ := Reel.slots (a := a) (b := b) hp t t
    rw [roll, Reel.read (fun j hj => h.framed _ (hd _ ⟨le_rfl, le_rfl⟩ j hj)),
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Cx.single_apply]
    exact congrArg ((w * z ^ (-j)).re • ·) (g.per _ x i)

end Stock

structure Stashed (N : Theater e) (u : Hy (Ground E)) : Prop where
  stock : ∃ a b : ℝ, Ev (Stock a b u)
  profile : Ev (Ha.Profile ⊤ u)
  jet (x : Hy (V 4)) : AllJetAt N.ω.sub 1 u.uncurry x

namespace Stashed

variable [Cusp.Engine] [Tracks] {u : Hy (Ground E)}
  (h : Stashed N u) (g : N.Stage)
include h g

lemma bounds (w : Hy ℂ) (hw : ‖w‖ ≲ 1) {x : Hy (V 4)} {r s : ℝ}
    (hx : Ev (x 0 ∈ Ioo r s)) :
    AllJetAt N.ω.sub 1 (roll N.P N.z u w).uncurry x := by
  obtain ⟨a, b, stock⟩ := h.stock
  obtain ⟨d, hd⟩ := Reel.slots (a := a) (b := b) g.pos r s
  refine AllJetAt.congr ?_ ((stock.and hx).mono fun e => e.1.germ w e.2 d hd)
  refine AllJetAt.sum fun i _ => ?_
  have k : (w * N.z ^ (-i)).re ≲ 1 := by
    ugrow [hw, g.zpow_bound (-i), show Ev (|(w * N.z ^ (-i)).re| ≤ ‖w‖ * ‖N.z ^ (-i)‖)
      from .of_forall (by intro; rw [← norm_mul]; apply Complex.abs_re_le_norm)]
  simpa only [one_mul] using
    ((h.jet _).comp_add_left (tx (i*N.P) 0) (x := x)).const_smul (N.ω.sub.of_bound k)

lemma roll_profile : Ev (∀ w, Ha.Profile ⊤ (roll N.P N.z u w)) :=
  let ⟨_, _, s⟩ := h.stock
  (s.and h.profile).mono fun e => e.1.profile g.pos e.2

lemma spun (freq : N.ω = pulse) : GlobalK.Request.Spun N.P N.z (roll N.P N.z u) where
  profile := h.roll_profile g
  twist :=
    let ⟨_, _, s⟩ := h.stock
    (s.and g.z_ne).mono fun e => Reel.twist g.pos e.2 e.1.framed
  jet w x hw hx := by
    obtain ⟨c, k⟩ := bound_one_iff.mp hx
    obtain ⟨r, hr⟩ := exists_gt c
    rw [← freq]
    apply h.bounds g w hw
    exact k.mono fun k => abs_lt.mp
      (((norm_le_pi_norm x 0).trans ((le_abs_self _).trans k)).trans_lt hr)

end Stashed
end Spin
end

open Spin

/-! ## Target requirements in the theater -/

section
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

public abbrev SignalPair := Cx (Ground (Ten ℝ))
public abbrev ActPair := Cx (Ground Reduced.Param)

public structure Soft (N : Theater e) (q : Hy SignalPair) : Prop where
  spun : GlobalK.Request.Spun N.P N.z q
  away : ∃ δ : ℝ, 0 < δ ∧ Ev (∀ w y,
    ‖sp y - sp (N.src (y 0))‖ < δ → (q w).uncurry y = 0)

lemma Soft.zero : N.Soft 0 where
  spun := .zero
  away := ⟨1, one_pos, .of_forall fun _ _ _ => rfl⟩

public structure Replies (N : Theater e) (s : Hy (Song e.θ)) (m : Hy ActPair) : Prop where
  spun : GlobalK.Request.Spun N.P N.z m
  locus : Ev (∀ w, Ha.footprint (m w) ⊆ N.τ.setup.locus)
  echo : Ev (∀ w, ∀ t ∈ N.interval, m w t = w.re • N.τ.scene.denv N.τ.u s.u t)

end

variable {f : Hy Script}

namespace Stage

variable [Cusp.Engine] [Tracks] (g : N.Stage)
include g

public lemma src_sp_per : Function.Periodic (fun t => sp (N.src t)) N.P :=
  fun t => by
    change sp (tx _ _) = sp (tx _ _)
    rw [sp_tx, sp_tx, g.ok.aligned.periodic t]

end Stage

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Fits.separate
    {E : Type*} [Zero E] {u : Hy (V 4 → E)} {S : Set (V 4)} {a : ℝ}
    (h : Fits u S) {r : V 4 → ℝ} (hc : ∀ x ∈ S, ContinuousAt r x)
    (l : ∀ x ∈ S, a < r x) :
    ∃ b > a, Ev (∀ x ∈ tsupport u, b ≤ r x) := by
  obtain ⟨c, ac, hc'⟩ := h.compact.exists_forall_le'
    (fun _ hx => (hc _ (h.shades_subset hx)).continuousWithinAt)
    (fun _ hx => l _ (h.shades_subset hx))
  obtain ⟨b, ab, bc⟩ := exists_between ac
  refine ⟨b, ab, ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_⟩
  obtain ⟨x, hx, w⟩ := h.shades y hy
  exact (w.map_nhds (hc x (h.shades_subset hx))).ev
    (le_mem_nhds (bc.trans_le (hc' x hx)))

namespace Stage

variable [Cusp.Engine] [Tracks] (g : N.Stage)
include g

lemma away (hs : Fits f N.region) :
    ∃ δ > (0:ℝ), Ev (∀ x : V 4, ‖sp x - sp (N.src (x 0))‖ < δ →
      (tile f).uncurry x = 0) := by
  have hc : Continuous (fun x : V 4 => ‖sp x - sp (N.src (x 0))‖) :=
    (continuous_sp.sub (continuous_sp.comp
      (g.src_diff.continuous.comp (continuous_apply 0)))).norm
  have l x (hx : x ∈ N.region) : 0 < ‖sp x - sp (N.src (x 0))‖ := by
    apply norm_pos_iff.mpr
    intro e
    have ht : N.src (x 0) = x :=
      (tx_sp _).symm.trans ((congrArg (tx (x 0)) (sub_eq_zero.mp e).symm).trans (tx_sp _))
    exact g.src_out (x 0) (by rw [ht]; exact hx)
  obtain ⟨δ, p, d⟩ := hs.separate (fun _ _ => hc.continuousAt) l
  refine ⟨_, lt_min p (by norm_num : (0:ℝ)<0.1), d.mono fun h x hx => ?_⟩
  obtain ⟨hd, hl⟩ := lt_min_iff.mp hx
  have hh := ki_small (g.mem_chamber.mp
    (g.cap_sub (by norm_num) (g.src_cap (x 0))))
  have lt : ‖sp x‖ < 1/2 :=
    calc
      _ ≤ ‖sp x - sp (N.src (x 0))‖ + ‖sp (N.src (x 0))‖ := by
        simpa using norm_add_le (sp x - sp (N.src (x 0))) (sp (N.src (x 0)))
      _ < _ := (add_lt_add_of_lt_of_le hl hh).trans (by norm_num)
  rw [tile_unc, Fill.tile_eq lt]
  exact image_eq_zero_of_notMem_tsupport fun e => hd.not_ge (h x e)

omit [Cusp.Engine] [Tracks] g in
lemma tile_stock {a b} (w : Window f a b) : Ev (Stock a b (tile f)) :=
  w.actual.mono fun h t ht => funext fun x =>
    show f (Fill.tile (tx t x)) = 0 from image_eq_zero_of_notMem_tsupport fun e => ht (h e)

lemma soft_roll [MoldAPI] (freq : N.ω = pulse)
    (hs : Fits f N.region) (hf : Slow N.ω f N.region)
    (hc : Ev (ContDiff ℝ ∞ f)) :
    N.Soft (roll N.P N.z (tile f)) := by
  obtain ⟨a, b, w⟩ := hs.window
  have s := tile_stock w
  have r : Stashed N (tile f) :=
    ⟨⟨a, b, s⟩, (g.tile_smooth hs hc).mono (fun hc => ⟨hc, tile_per _⟩),
      fun x k => g.tile_jet hs (fun y => hf.all hs y k) x⟩
  refine ⟨r.spun g freq, ?_⟩
  obtain ⟨δ, p, d⟩ := g.away hs
  refine ⟨δ, p, (d.and s).mono fun ⟨d, s⟩ v x hx => s.gone g.pos v x fun i => d _ ?_⟩
  rw [add_comm _ x, sp_add, sp_tx, add_zero]
  change ‖_ - sp (N.src (x 0 + i * N.P))‖ < _
  have e := g.src_sp_per.zsmul i (x 0)
  beta_reduce at e
  rwa [← zsmul_eq_mul, e]

lemma roll_cost [StateAPI] [LawAPI] [Take.LawMajor] {ℓ : Hy (Cash e.θ)}
    (hs : Fits f N.region) :
    Ev (N.bid ℓ (roll N.P N.z (tile f)) = N.price ℓ (ink ∘ f)) := by
  obtain ⟨a, b, w⟩ := hs.window
  apply g.bid_eq
  filter_upwards [tile_stock w, Window.framed (w.tinted ink)] with j s h v t _ x hx
  obtain ⟨d, p⟩ := Reel.slots (a := a) (b := b) g.pos t t
  have p := p t ⟨le_rfl, le_rfl⟩
  rw [roll, LinearMap.comp_apply, ReelMap,
    Reel.read (fun i hi => s.framed _ (p i hi)), Reel.read (fun i hi => h _ (p i hi)),
    Finset.sum_apply, Finset.sum_apply, castCrew_ink]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Cx.single_apply, Pi.smul_apply, tile_ki _ _ hx]

end Stage

/-! ## How to get trading -/

section
variable [Tracks]

/-- Scale an effort so it can be echoed into an actuator request. -/
@[expose] public def Wired (N : Theater e) : Prop :=
  ∀ {s : Hy (Song e.θ)}, N.Effort N.interval s →
    ∃ c : Hy ℝ, c ≐[N.poly] 1 ∧ ∃ m : Hy ActPair, N.Replies (c • s) m

/-- Discrepancy in a trade, including soft bid. -/
@[expose] public def deficit (N : Theater e) (ℓ : Hy (Cash e.θ)) (s : Hy (Song e.θ))
    (q : Hy SignalPair) :
    Hy ℂ :=
  coin ℓ (N.τ.kick s.drive) -
    (coin ℓ (N.τ.slice N.P s) - N.z * coin ℓ (N.τ.slice 0 s)) + N.bid ℓ q

@[expose] public def Transactions (N : Theater e) (ℓ : Hy (Cash e.θ)) : Prop :=
  ∀ {s m q}, N.Effort N.interval s → N.Replies s m → N.Soft q →
    Evened N.poly (N.deficit ℓ s q)

variable {s : Hy (Song e.θ)} {ℓ : Hy (Cash e.θ)}

lemma Transactions.soft [StateAPI] (t : N.Transactions ℓ) (b : N.Wired)
    {q : Hy SignalPair} (h : N.Soft q) : Evened N.poly (N.bid ℓ q) := by
  obtain ⟨c, _, m, r⟩ := b .zero
  simp only [smul_zero] at r
  simpa [deficit] using t .zero r h

public lemma Transactions.trade [Cusp.Engine] [Take.LawMajor] [LawAPI] [StateAPI] [MoldAPI]
    (t : N.Transactions ℓ) (b : N.Wired) (g : N.Stage) (freq : N.ω = pulse) :
    N.Trade ℓ where
  seam {s} h := by
    obtain ⟨c, hc, m, r⟩ := b h
    apply Evened.cancel (y := Complex.ofReal c)
    · refine (t (h.smul hc.1) r .zero).congr (.of_forall ?_)
      intro
      simp only [deficit, map_smul, map_zero, add_zero, Complex.real_smul, mul_sub]
      rw [mul_left_comm N.z]
    · simp only [Complex.norm_real, Real.norm_eq_abs]; ugrow [hc.2]
  soft hs hf hc :=
    (t.soft b (g.soft_roll freq hs hf hc)).congr (g.roll_cost hs)

end

/-! ## Behind the stage -/

lemma compact_uniform {α X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {s : Set X} (hs : IsOpen s) (p : Hy (α → Prop)) (u : Hy (α → X))
    (h : ∀ x : Hy α, Ev (p x) → ∃ y ∈ s, Near (𝓝 y) (u x)) :
    ∃ K, IsCompact K ∧ K ⊆ s ∧ Ev (∀ x, p x → u x ∈ K) := by
  have := hs.locallyCompactSpace
  let C := CompactExhaustion.choice s
  let K n := Subtype.val '' C n
  have m : Monotone K := monotone_nat_of_le_succ fun n =>
    image_mono ((C.subset_interior_succ n).trans interior_subset)
  obtain ⟨n, e⟩ := uniformize (fun n x => p x → u x ∈ K n)
    (.of_forall fun _ _ _ le g hx => m le (g hx)) fun x => by
      by_cases hx : Ev (p x)
      · obtain ⟨y, hy, w⟩ := h x hx
        obtain ⟨n, k⟩ := C.exists_mem ⟨y, hy⟩
        exact ⟨_, (w.open (hs.isOpenMap_subtype_val _ isOpen_interior)
          (mem_image_of_mem _ (C.subset_interior_succ n k))).mono fun g _ =>
            image_mono interior_subset g⟩
      · exact ⟨0, ev_imp.mpr fun e => (hx e).elim⟩
  exact ⟨_, (C.isCompact n).image continuous_subtype_val, by rintro _ ⟨x, -, rfl⟩; exact x.2, e⟩

open Branching.Ha SmoothBranching.Ha
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

section
variable [Cusp.Engine] [Tracks]

public structure Backstage (N : Theater e) : Prop extends N.Stage where
  freq : N.ω = pulse
  scene : ∃ s : Scene, ∀ [UIdx], N.τ.scene = s
  stack : ∃ p, Phi.Stack N.poly (Ultra.Box.unit ∅) p N.τ

namespace Backstage

variable (g : N.Backstage)
include g

public lemma license [Life.LicenseStackAPI] : Life.License N.poly N.τ :=
  let ⟨_, r⟩ := g.stack
  r.license (s := ∅) (.of_forall (by intro; exact Finset.empty_subset _)) g.off

public lemma shape : Ev (Shape ⊤ N.τ.scene) :=
  g.basic.mono fun h =>
    ⟨⟨h.studio.setup.smooth, h.studio.paint⟩, h.studio.timed, h.studio.setup.periodic.span_pos⟩

public lemma fixed : ∃ s : Scene, (∀ [UIdx], N.τ.scene = s) ∧ Shape ⊤ s ∧ s.Periodic N.P := by
  obtain ⟨s, h⟩ := g.scene
  obtain ⟨i, b, c, p⟩ := (g.basic.and (g.shape.and g.period)).exists_point
  exact ⟨s, @h, h ▸ c, h ▸ p ▸ b.studio.periodic⟩

lemma sensor {x : Hy (V 4)} (hx : Ev (x ∈ N.τ.scene.sensors)) :
    Ev (x ∈ N.τ.setup.sensors) := by
  filter_upwards [hx, g.basic] with i hx b
  rwa [b.shrink, Setup.shrink_sensors] at hx

lemma touch {x : Hy (V 4)} (hx : Ev (x ∈ N.τ.setup.sensors)) :
    ‖N.τ.u.j1.uncurry x‖ ≲ 1 := by
  obtain ⟨_, r⟩ := g.stack
  obtain ⟨_, a, b⟩ := r.touch
  exact b ∅ x (.of_forall (by intro; exact Finset.empty_subset _))
    ((a.and hx).mono fun h => h.1.vertex (Finset.empty_subset _) h.2)

end Backstage

omit [Cusp.Engine] [Tracks] in
public lemma ki_compact : IsCompact Ha.ki :=
  (isCompact_closedBall 0 0.133).of_isClosed_subset
    (isClosed_le continuous_rad continuous_const)
    fun _ hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact ki_small hx)

public lemma Stage.compact (g : N.Stage) (a z : ℝ) :
    IsCompact {x | x ∈ N.R.chamber ∧ x 0 ∈ Icc a z} := by
  have e : txCLE 3 '' (Icc a z ×ˢ Ha.ki) = {x | x ∈ N.R.chamber ∧ x 0 ∈ Icc a z} := by
    ext x
    change x ∈ (txCLE 3).toEquiv '' _ ↔ _
    rw [Equiv.image_eq_preimage_symm (txCLE 3).toEquiv,
      mem_ofPred_eq, g.mem_chamber]
    exact and_comm
  exact e ▸ ((isCompact_Icc.prod ki_compact).image (txCLE 3).continuous)

namespace Backstage
open SmoothBranching.Ultra.Extensions

variable (g : N.Backstage)
include g

public lemma point : Wiring.PointReady orthodox N.interval N.τ.scene N.τ.u := by
  let S : Set (Reduced.Param × WJ.Jet1 (Ten ℝ)) := {y | Reduced.Good y.2.1}
  have hs : IsOpen S := Reduced.isOpen_good.preimage continuous_snd.fst
  refine (compact_uniform hs (fun x => x ∈ N.τ.scene.region N.interval)
    (fun x => (N.τ.scene.envBase.uncurry x, N.τ.u.j1.uncurry x)) ?_).elim ?_
  swap
  · rintro K ⟨c, k, m⟩
    have l : 1 ≤ e.θ.xt / 10 := by unfold Turf.xt; upar at g.valid.tower
    exact ⟨g.basic.mono (fun b _ _ => (b.smooth.of_le l).at trivial),
      K, c, fun _ hx => Reduced.C_cd contDiffAt_id (k hx), m⟩
  · intro x hx
    have h := g.sensor hx.left
    have l : Ev (x ∈ N.R.chamber) := by
      filter_upwards [h, g.locus_wedge, g.wedge_sub] with i h loc w using w (loc (Or.inl h))
    obtain ⟨y, hy, w⟩ := (g.compact ..).exists_near (l.and hx.right)
    obtain ⟨_, b⟩ := bound_one_iff.mp (g.touch h)
    obtain ⟨v, n⟩ := exists_near_of_norm_le (b.mono fun h => (le_abs_self _).trans h)
    have eq : Reduced.decode v.1 = N.R.g y :=
      tendsto_nhds_unique (g.chamber_limit w hy.1 l)
        (n.fst.map_nhds (Reduced.decode_cd (n := 0) contDiffAt_id).continuousAt)
        |>.symm
    obtain ⟨s, e, sh, _⟩ := g.fixed
    refine ⟨(s.envBase.uncurry y, v), (Reduced.sliced_decode _).mp
      (eq ▸ g.ref_sliced hy.1), Near.prodMk ?_ n⟩
    exact (w.map_nhds (Scene.Smooth.envBase (k := ⊤)
      (by simpa using sh.smooth)).cd.continuous.continuousAt).congr
      (.of_forall (by intro; rw [e]))

lemma mix (k : ℕ) :
    Wiring.Mix .base (Ultra.Box.unit ∅) k N.τ.scene.setup N.τ.scene := by
  obtain ⟨s, h, f, p⟩ := g.fixed
  simp only [h]
  exact Wiring.Mix.fixed (.const _) (f.of_le le_top) p

public lemma span : Span N.interval := .Icc g.pos

public lemma time : Ev (Wiring.Time N.τ.scene.setup.span N.interval) :=
  g.shape.mono fun h => ⟨g.span, .Icc_zero h.span_pos _⟩

public lemma repeat_setup : Ev (N.τ.scene.setup.Periodic N.P) :=
  (g.basic.and g.period).mono fun h => h.2 ▸ h.1.studio.setup.periodic

lemma denv [Wiring.API] {v : Hy (Ground (Ten ℝ))}
    (hv : Wiring.PointTouch .base (N.τ.scene.region N.interval) v 1) (k : ℕ) :
    N.τ.scene.denv N.τ.u v ≲g[.base, Iso k N.interval] 1 :=
  (g.mix k).denv_point g.time g.point hv

end Backstage

end

/-! ## Chopping on the period -/

section
variable {E : Type} [NormedAddCommGroup E] {P : ℝ} {u : Ground E}

def chop (P : ℝ) (u : Ground E) : Ground E :=
  (Icc 0 P).indicator u

def Parts (P : ℝ) (u : Ground E) : Prop :=
  u =ᶠ[𝓝 0] 0 ∧ u =ᶠ[𝓝 P] 0

lemma chop_on {t} (ht : t ∈ Icc 0 P) : chop P u t = u t :=
  indicator_of_mem ht _

lemma chop_off {t} (ht : t ∉ Icc 0 P) : chop P u t = 0 :=
  indicator_of_notMem ht _

lemma chop_detached {x : V 4} (hx : x 0 ∉ Icc 0 P) :
    (chop P u).uncurry =ᶠ[𝓝 x] 0 :=
  ((continuous_apply 0).continuousAt.eventually (show ∀ᶠ t in 𝓝 (x 0), t ∉ Icc 0 P
      from isClosed_Icc.isOpen_compl.mem_nhds hx)).mono
    fun _ hy => congrFun (chop_off hy) _

lemma chop_footprint : footprint (chop P u) ⊆ footprint u := by
  refine inter_subset_inter_left _ <| closure_mono ?_
  intro x hx
  by_cases h : x 0 ∈ Icc 0 P
  · exact fun k => hx ((congrFun (chop_on h) _).trans k)
  · exact (hx (congrFun (chop_off h) _)).elim

namespace Parts

variable (h : Parts P u)
include h

lemma stock : Stock 0 P (chop P u) := by
  intro t ht
  by_cases k : t ∈ Icc 0 P
  · rw [chop_on k]
    rcases k.1.eq_or_lt with rfl|a
    · exact h.1.eq_of_nhds
    rcases k.2.eq_or_lt with rfl|b
    · exact h.2.eq_of_nhds
    · exact (ht ⟨a, b⟩).elim
  · exact chop_off k

lemma germ {x : V 4} (hx : x 0 ∈ Icc 0 P) :
    (chop P u).uncurry =ᶠ[𝓝 x] u.uncurry := by
  suffices k : ∀ᶠ t in 𝓝 (x 0), t ∉ Icc 0 P → u t = 0 by
    filter_upwards [(continuous_apply 0).continuousAt.eventually k] with y hy
    by_cases e : y 0 ∈ Icc 0 P
    · exact congrFun (chop_on e) _
    · exact congrFun ((chop_off e).trans (hy e).symm) _
  rcases hx.1.eq_or_lt with e|a
  · rw [← e]
    exact h.1.mono fun _ g _ => g
  rcases hx.2.eq_or_lt with e|b
  · rw [e]
    exact h.2.mono fun _ g _ => g
  exact Eventually.mono (Icc_mem_nhds a b) fun _ g k => (k g).elim

lemma profile [NormedSpace ℝ E] (p : Profile ⊤ u) : Profile ⊤ (chop P u) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases e : x 0 ∈ Icc 0 P
    · exact p.cd.contDiffAt.congr_of_eventuallyEq (h.germ e)
    · exact contDiffAt_const.congr_of_eventuallyEq (chop_detached e)
  · intro t
    by_cases e : t ∈ Icc 0 P
    · rw [chop_on e]; exact p.per t
    · rw [chop_off e]; exact fun _ _ => rfl

end Parts
end

lemma parts_denv {f : Scene} {P : ℝ} (p : f.setup.Periodic P)
    (h : Shape ⊤ f) (u v : Ground (Ten ℝ)) : Parts P (f.denv u v) := by
  have first_beg (n : ℤ) : (n * f.setup.span : ℝ) ∈ Ha.first f.setup.span n :=
    left_mem_Icc.mpr (by linarith only [p.span_pos])
  exact ⟨h.denvξ_off _ _ _ _ (by simpa using first_beg 0),
    h.denvξ_off _ _ _ _ (by simpa [p.reps] using first_beg (f.setup.reps P))⟩

abbrev actOf (N : Theater e) (s : Hy (Song e.θ)) : Hy (Ground Reduced.Param) :=
  N.τ.scene.denv N.τ.u s.u

variable [Cusp.Engine] [Tracks] {s : Hy (Song e.θ)}

namespace Backstage

variable (g : N.Backstage)
include g

lemma parts (s : Hy (Song e.θ)) : Ev (Parts N.P (N.actOf s)) :=
  (g.repeat_setup.and g.shape).mono fun h => parts_denv h.1 h.2 _ _

lemma stash [Wiring.API] (v : Wiring.PointTouch .base (N.τ.scene.region N.interval) s.u 1) :
    Stashed N (chop N.P (N.actOf s)) := by
  have d : Ev (Profile ⊤ (N.actOf s)) :=
    g.shape.mono fun h => Shape.denvξ (k := ⊤) (by simpa using h) _ _ _ _
  refine ⟨⟨_, _, (g.parts s).mono Parts.stock⟩, ((g.parts s).and d).mono
    (fun h => h.1.profile h.2), fun x k => ?_⟩
  by_cases hx : Ev (x 0 ∈ N.interval)
  · have c : Ev ((N.actOf s).Class k N.interval) :=
      d.mono fun h => by
        intro t ht y
        exact h.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (((g.denv v k).iso_jet_class (.of_forall g.span) c hx).mono_budget
      (Budget.base_le _)).congr (((g.parts s).and hx).mono fun h => h.1.germ h.2)
  · exact .congr .zero ((ev_not.mpr hx).mono chop_detached)

lemma footprint_act (s : Hy (Song e.θ)) :
    Ev (footprint (chop N.P (N.actOf s)) ⊆ N.τ.setup.locus) := by
  filter_upwards [g.basic] with i b x hx
  have h : x ∈ N.τ.scene.senders :=
    Doctrine.denvξ_subset _ _ _ _ _ (chop_footprint hx)
  rw [b.shrink, Setup.shrink_senders] at h
  exact Or.inr h

lemma replies [Wiring.API] (v : Wiring.PointTouch .base (N.τ.scene.region N.interval) s.u 1) :
    N.Replies s (roll N.P N.z (chop N.P (N.actOf s))) where
  spun := (g.stash v).spun g.toStage g.freq
  locus := by
    filter_upwards [g.parts s, g.footprint_act s, g.repeat_setup] with i h f p w x hx
    obtain ⟨j, k⟩ := h.stock.support g.pos w hx.1
    rw [← p.locus j, add_comm]
    refine f ⟨k, ?_⟩
    rw [mem_preimage, sp_add, sp_tx, zero_add]
    exact hx.2
  echo := by
    filter_upwards [g.parts s] with i h w t ht
    rw [h.stock.one g.pos le_rfl le_rfl ht, chop_on ht]

lemma soft_touch [LawAPI] (hs : N.Effort N.interval s)
    (hi : s.u ≲g[.base, Iso 1 N.interval] 1) :
    Wiring.PointTouch .base (N.τ.scene.region N.interval) s.u 1 := by
  have l : 1 ≤ e.θ.xt / 100 := by unfold Turf.xt; upar at g.valid.tower
  have c := (hs.funded.tune g.basic).mono fun h => h.smooth.of_le l
  refine ⟨c.mono (fun h _ hx => h.at hx.2), fun z hz => ?_⟩
  obtain ⟨_, h, r⟩ := hi.iso_j1 c (.of_forall g.span)
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    ((h.and hz.right).mono fun h => Iso_eval h.1 h.2 _)).trans r

public lemma wired [Wiring.API] [StateAPI] [LawAPI] : N.Wired := by
  intro s hs
  have l : 1 ≤ e.θ.S * 97 / 100 := by upar at g.valid.tower
  obtain ⟨r, h, k⟩ := hs.funded.iso.iso_of_le l
  let c : Hy ℝ := (|r| + 1)⁻¹
  have hc : c ≐[N.poly] 1 := by unfold c; ugrow [k]
  refine ⟨c, hc, _, g.replies (g.soft_touch (hs.smul hc.1) ?_)⟩
  refine .of_ball (h.mono fun h => Iso_valid.mono (Iso_valid.smul _ h) ?_)
  rw [abs_of_pos (by unfold c; positivity : 0 < c)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < |r|+1)).mpr
    (by linarith only [le_abs_self r])

end Backstage

end Theater
end

/-!
# Settlement lemma

We record approximate seam relations ("notes") in a theater. A note alleges a
relation initial state - drive - final state, valid through the wedge. An adjustment
on the field equation also figures in the relation.

* Notes are additive.
* A note with no adjustment must settle (pass price accounting): reduce to zero
  initial data and zero drive by actual closed-loop evolution; then use small-error
  propagation through the wedge, and the assumption `Exterior` that exterior states
  have negligible price.
* Every free evolution gives a note **with adjustment** — the actuator discrepancy.
* `Vouchers`: what we need from the glued approximate laser. Given requests
  (`Soft`, `Replies`), the laser should issue notes with the prescribed twist. It pays by
  controls; its adjustment just cancels the adjustment of a free evolution.
* Then transaction accounting works and trading is possible.
-/

namespace Theater
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Set Filter Topology Life
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "Field" => Ground (Ten ℝ)

variable {e : Cal.Env} {N : Theater e}

@[expose] public section

/-! ## Exterior states -/

section
variable [Tracks]

def Hush (N : Theater e) (x : Hy (State e.θ)) (t : ℝ) : Prop :=
  TinyBlank N.poly N.wedge t x

def Exterior (N : Theater e) (ℓ : Hy (Cash e.θ)) : Prop :=
  ∀ {x : Hy (State e.θ)}, N.High x (wage e.θ) → Ev (Life.Blank N.wedge 0 x) →
    Evened N.poly (coin ℓ x)

end

namespace Hush

variable {x y : Hy (State e.θ)} {t : ℝ}

lemma of_blank (h : Ev (Life.Blank N.wedge t x)) : N.Hush x t :=
  TinyBlank.of_zero _ h

lemma zero : N.Hush 0 t :=
  of_blank (.of_forall .zero)

lemma congr (h : N.Hush x t) (e : Ev (x = y)) : N.Hush y t :=
  ⟨Negligible.congr (e.mono fun k => by beta_reduce; rw [k]) h.1, h.2.congr (e.mono fun k => by beta_reduce; rw [k])⟩

lemma add (h : N.Hush x t) (g : N.Hush y t) : N.Hush (x+y) t :=
  ⟨Negligible.norm_add h.1 g.1, h.2.add g.2⟩

lemma sub (h : N.Hush x t) (g : N.Hush y t) : N.Hush (x-y) t :=
  ⟨Negligible.norm_sub h.1 g.1, h.2.sub g.2⟩

lemma at_mark [Cusp.Engine] [Tracks] (g : N.Stage) {n : ℤ} (h : N.Hush x (N.mark n)) :
    N.Hush x 0 := by
  refine ⟨h.1, fun v hv => h.2 v ?_⟩
  filter_upwards [hv, g.wedge_shore] with i hv k
  have e : Life.shore N.wedge (N.mark n) = Life.shore N.wedge 0 := by
    simpa [mark] using Function.Periodic.zsmul k n 0
  change v ∈ shore _ _
  exact e.symm.subset hv

end Hush

variable {s : Hy (Song e.θ)} {x y : Hy (State e.θ)} {T : Set ℝ} {j : ℝ} {fb : Bool}
variable {ℓ : Hy (Cash e.θ)}

section
variable [Cusp.Engine] [Tracks] [StateAPI] [MoldAPI] [LifeAPI]

lemma Exterior.hush (e' : N.Exterior ℓ) (g : N.Stage) (l : N.Ledger ℓ)
    (hx : N.High x (wage e.θ)) (h : N.Hush x 0) : Evened N.poly (coin ℓ x) := by
  obtain ⟨y, hb, hy, tiny⟩ := g.trim_wedge (j := e.θ.mid)
    (by unfold Turf.mid; upar at g.valid.tower)
    (by unfold Turf.mid wage; linarith only) hx h
  simpa only [← map_add, sub_add_cancel] using
    (e' (hx.sub hy) hb).add (l.coin_light tiny)

lemma Exterior.at_mark (e' : N.Exterior ℓ) (g : N.Stage) (l : N.Ledger ℓ)
    (hx : N.High x (wage e.θ)) {n : ℤ} (h : N.Hush x (N.mark n)) :
    Evened N.poly (coin ℓ x) :=
  e'.hush g l hx (h.at_mark g)

lemma Exterior.final (e' : N.Exterior ℓ) (g : N.Stage) (l : N.Ledger ℓ)
    (hx : N.High x (wage e.θ)) (h : N.Hush x N.P) : Evened N.poly (coin ℓ x) :=
  e'.at_mark g l hx (n := 1) (by simpa [mark])

end

/-! ## Baseline -/

def depth (θ : Turf) := θ.xt / 100

lemma Stage.deep [Cusp.Engine] [Tracks] (g : N.Stage) :
    Cusp.buffer e.θ + 1000 ≤ depth e.θ := by
  unfold Cusp.buffer Cusp.N depth Turf.xt
  upar at g.valid.tower

/-- Regularity and estimates needed for patching. -/
structure Baseline (N : Theater e) (T : Set ℝ) (u : Hy Field) : Prop where
  jet (x : Hy (V 4)) (hx : Ev (x 0 ∈ T)) :
    JetAt N.poly (depth e.θ) 1 u.uncurry x

namespace Baseline

variable {u v : Hy Field}

lemma add (h : N.Baseline T u) (k : N.Baseline T v) : N.Baseline T (u + v) :=
  ⟨fun _ hx => (h.jet _ hx).add (k.jet _ hx)⟩

lemma sub (h : N.Baseline T u) (k : N.Baseline T v) : N.Baseline T (u - v) :=
  ⟨fun _ hx => (h.jet _ hx).sub (k.jet _ hx)⟩

lemma cd (h : N.Baseline T u) : Ev (u.Class (depth e.θ) T) :=
  ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    ev_forall.mpr fun x => (h.jet (tx t x) ht).cd

lemma cd_two [Cusp.Engine] [Tracks] (h : N.Baseline T u) (g : N.Stage) :
    Ev (u.Class 2 T) :=
  h.cd.mono fun h => h.of_le (by have := g.deep; omega)

lemma toLocal (h : N.Baseline T u) {U : Hy (Set (V 4))}
    (r : ∀ x : Hy (V 4), Ev (x ∈ closure U) → Ev (x 0 ∈ T) →
      ‖(N.τ.linF fb u).uncurry x‖ ≺[N.poly] 1) :
    Local N.poly N.τ fb U T (depth e.θ) u where
  smooth := h.cd
  bound _ _ ht := (h.jet _ ht).bound
  resid := r

end Baseline

variable [Cusp.Engine]

/-- Regular to baseline and obeying the slot ODE. -/
structure Timely (N : Theater e) (T : Set ℝ) (s : Hy (Song e.θ)) : Prop where
  baseline : N.Baseline T s.u
  slots : Ev (s.tip.QClass 1 T)
  law : Ev (N.τ.tip.DLaw s.tip T)

namespace Timely

lemma add {s' : Hy (Song e.θ)} (h : N.Timely T s) (k : N.Timely T s') :
    N.Timely T (s + s') where
  baseline := h.baseline.add k.baseline
  slots := (h.slots.and k.slots).mono fun e _ ht => (e.1 _ ht).add (e.2 _ ht)
  law := (h.law.and k.law).mono fun e => by rw [map_add]; exact e.1.add e.2

lemma ticks (h : N.Timely T s) (z : Ev (s.drive = 0)) : Ticks N.poly N.τ T s where
  rates := z.mono (congrArg Drive.rates)
  tape := z.mono (congrArg Drive.tape)
  slots := h.slots
  law t ht := Negligible.zero ((h.law.and ht).mono fun e =>
    norm_eq_zero.mpr (sub_eq_zero.mpr (e.1 t e.2).deriv))

end Timely

variable [Tracks]

lemma Stage.timely [LawAPI] (g : N.Stage) (h : N.Funded fb T j s)
    (k : Ground.Span T) : N.Timely T s := by
  have t := h.tune g.basic
  have l : depth e.θ ≤ e.θ.S * 97 / 100 := by unfold depth Turf.xt; upar at g.valid.tower
  exact ⟨⟨fun _ => (h.iso.iso_of_le l).iso_jet_class (.of_forall k) (t.mono (·.smooth))⟩,
      t.mono (fun e => e.slots.of_le (by decide)), t.mono (·.law)⟩

lemma Effort.baseline [LawAPI] (h : N.Effort T s j) (g : N.Stage)
    (k : Ground.Span T) : N.Baseline T s.u :=
  (g.timely h.funded k).baseline

/-! ## Notes -/

def residual {θ : Turf} (τ : Take θ) (v : Field) (d : Drive) (adj : Field) : V 4 → Ten ℝ :=
  (τ.linF true v + adj - d.force).uncurry

/-- Approximate closed-loop relation through the wedge, with field adjustment. -/
structure Writ (N : Theater e) (s : Hy (Song e.θ)) (d : Hy Drive)
    (x y : Hy (State e.θ)) (adj : Hy Field) : Prop where
  drive : Ev (s.drive = d)
  timely : N.Timely N.interval s
  residual (v : Hy (V 4)) (hv : Ev (v ∈ closure N.wedge)) (ht : Ev (v 0 ∈ N.interval)) :
    ‖residual N.τ s.u d adj v‖ ≺[N.poly] 1
  start : N.Hush (N.τ.slice 0 s - x) 0
  final : N.Hush (N.τ.slice N.P s - y) N.P

/-- A writ with regular endpoints and payments. -/
structure Note (N : Theater e) (d : Hy Drive)
    (x y : Hy (State e.θ)) (adj : Hy Field) : Prop where
  cost : N.Affordable N.interval (wage e.θ) d
  initial : N.High x (wage e.θ)
  final : N.High y (wage e.θ)
  writ : ∃ s : Hy (Song e.θ), N.Writ s d x y adj

end -- public

variable [Cusp.Engine] [Tracks] {s s' : Hy (Song e.θ)}
  {x y x' y' : Hy (State e.θ)} {d d' : Hy Drive} {adj adj' : Hy Field}
  {ℓ : Hy (Cash e.θ)}

/-! ### Adding -/

namespace Backstage

open Branching.Ha SmoothBranching.Ha
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable (g : N.Backstage)
include g

lemma feed : Ev (orthodox.FeedCont N.τ.scene N.τ.u (N.τ.scene.region N.interval)) := by
  obtain ⟨_, _, c, m⟩ := g.point.safe
  filter_upwards [g.point.cd, m, g.shape] with i h m sh
  exact Doctrine.ListenOK.feed ⟨h, fun _ hz =>
    (c _ (m _ hz)).of_le (by decide)⟩ (sh.of_le le_top).smooth

omit [Cusp.Engine] [Tracks] g in
public lemma closed {θ : Turf} {τ : Take θ} (k : τ.k = 0) (v : Field) :
    τ.linF true v = orthodox.deval τ.scene τ.u v := by
  change orthodox.deval τ.scene τ.u v + τ.damp.op _ _ = _
  rw [k, He.Damp.op_off, add_zero]

lemma add_eqn {u v : Hy Field} (hu : N.Baseline N.interval u) (hv : N.Baseline N.interval v) :
    Ev (EqOn (N.τ.linF true (u + v))
      (N.τ.linF true u + N.τ.linF true v) N.interval) := by
  filter_upwards [g.off, g.feed, g.time, g.shape, hu.cd_two g.toStage, hv.cd_two g.toStage]
    with i k h t sh hu hv
  rw [closed k, closed k, closed k]
  exact h.deval_add sh t.listens hu hv

end Backstage

omit [Cusp.Engine] in
lemma hush_add {t : ℝ} (h : N.Hush (N.τ.slice t s - x) t) (k : N.Hush (N.τ.slice t s' - x') t) :
    N.Hush (N.τ.slice t (s+s') - (x+x')) t := by
  simpa only [map_add, ← add_sub_add_comm] using h.add k

lemma Writ.add (h : N.Writ s d x y adj) (k : N.Writ s' d' x' y' adj') (g : N.Backstage) :
    N.Writ (s+s') (d+d') (x+x') (y+y') (adj+adj') where
  drive := (h.drive.and k.drive).mono fun e => congrArg₂ (· + ·) e.1 e.2
  timely := h.timely.add k.timely
  residual v hv ht := by
    refine Negligible.congr ?_ (Negligible.norm_add (h.residual v hv ht) (k.residual v hv ht))
    filter_upwards [g.add_eqn h.timely.baseline k.timely.baseline, ht] with i e ht
    congr 1
    simp only [Theater.residual, Ground.uncurry, Song.u, map_add, Pi.add_apply, Pi.sub_apply]
    rw [e ht, Pi.add_apply, Pi.add_apply, add_add_add_comm, add_sub_add_comm]
  start := hush_add h.start k.start
  final := hush_add h.final k.final

lemma Note.add [StateAPI] (h : N.Note d x y adj) (k : N.Note d' x' y' adj') (g : N.Backstage) :
    N.Note (d+d') (x+x') (y+y') (adj+adj') where
  cost := h.cost.add k.cost
  initial := h.initial.add k.initial
  final := h.final.add k.final
  writ := let ⟨_, a⟩ := h.writ; let ⟨_, b⟩ := k.writ; ⟨_, a.add b g⟩

/-! ### Issuing -/

namespace Stage

variable (g : N.Stage)
include g

public lemma left : 0 ∈ N.interval :=
  left_mem_Icc.mpr g.pos.le

public lemma right : N.P ∈ N.interval :=
  right_mem_Icc.mpr g.pos.le

public lemma eqn [LawAPI] {fb : Bool} {T : Set ℝ} {j}
    (h : N.Funded fb T j s) (e : Ev (s.drive = d)) :
    Ev (∀ v ∈ N.R.chamber, v 0 ∈ T →
      (N.τ.linF fb s.u).uncurry v = d.force.uncurry v) := by
  filter_upwards [h.tune g.basic, e] with i h e v hv ht
  rw [← e]; exact h.eqn _ ht (g.mem_chamber.mp hv)

omit [Cusp.Engine] [Tracks] g in
lemma eq_hush (e : Ev (x = y)) (t : ℝ) : N.Hush (x-y) t :=
  Hush.zero.congr (e.mono fun h => (sub_eq_zero.mpr h).symm)

lemma issue [MoldAPI] [LawAPI] {fb : Bool} {j}
    (h : N.Funded fb N.interval j s) (e : Ev (s.drive = d))
    (a : Ev (N.τ.slice 0 s = x)) (b : Ev (N.τ.slice N.P s = y))
    (changeEq : Ev (∀ v ∈ N.R.chamber, v 0 ∈ N.interval →
      (N.τ.linF true s.u).uncurry v + adj.uncurry v = (N.τ.linF fb s.u).uncurry v)) :
    N.Writ s d x y adj := by
  refine ⟨e, g.timely h (.Icc g.pos), ?_, eq_hush a _, eq_hush b _⟩
  intro v hv ht
  apply Negligible.zero
  filter_upwards [g.eqn h e, changeEq, hv, ht, g.wedge_cl_sub]
    with i eq c hv ht sub
  exact norm_eq_zero.mpr (sub_eq_zero.mpr ((c v (sub hv) ht).trans (eq v (sub hv) ht)))

end Stage

/-! ### Settlement -/

section
variable [LicenseStackAPI] [MoldAPI]

/-- Through the wedge, negligible values. -/
public structure Whisper (N : Theater e) (s : Hy (Song e.θ)) : Prop where
  value (x : Hy (V 4)) (hx : Ev (x ∈ N.wedge)) (ht : Ev (x 0 ∈ N.interval)) :
    ‖s.u.uncurry x‖ ≺[N.poly] 1
  slot (t : Hy ℝ) (ht : Ev (t ∈ N.interval)) : ‖s.slots t‖ ≺[N.poly] 1

lemma Writ.whisper (a : N.Writ s 0 x y 0) (g : N.Backstage) (hx : N.Hush x 0) :
    N.Hush y N.P ∧ N.Whisper s := by
  have r : Local N.poly N.τ true N.wedge N.interval (depth e.θ) s.u :=
    a.timely.baseline.toLocal fun v hv ht => by
      simpa only [Theater.residual, map_zero, add_zero, sub_zero] using a.residual v hv ht
  have ic : N.Hush (N.τ.slice 0 s) 0 := by
    simpa only [sub_add_cancel] using a.start.add hx
  obtain ⟨ε, _, w⟩ := g.ward_wedge
  have ward : Ev (Ward N.τ ε N.wedge N.interval) := w.mono fun w => w.mono (subset_univ _)
  obtain ⟨u, h⟩ := g.license.song g.pos (.of_forall .zero)
    (ward.mono (·.toYard)) (fun _ => ward.mono (·.hears)) (ward.mono (·.sees))
    (by have := g.deep; omega) r (a.timely.ticks a.drive) ic
  have k : N.Hush (N.τ.slice N.P s) N.P := (h _ (.of_forall g.right)).2
  refine ⟨?_, fun v hv ht => ?_, fun _ ht => (h _ ht).1.slots⟩
  · simpa only [sub_sub_cancel] using k.sub a.final
  · exact Negligible.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_jnorm ..))
      (u v (hv.mono (fun hv => subset_closure hv)) ht)

variable [LawAPI] [StateAPI]

/-- Compare an approximate relation with an actual evolution. -/
public lemma Writ.compare (a : N.Writ s d x y 0) (g : N.Backstage)
    {j} (h : N.Funded true N.interval j s') (es : Ev (s'.drive = d))
    (hx : N.Hush (x - N.τ.slice 0 s') 0) :
    N.Hush (y - N.τ.slice N.P s') N.P ∧ N.Whisper (s - s') := by
  refine Writ.whisper ?_ g hx
  have k : N.Funded true N.interval j (-s') := by
    simpa only [neg_one_smul] using h.smul (.const (-1))
  have b : N.Writ (-s') (-d) (-N.τ.slice 0 s') (-N.τ.slice N.P s') 0 :=
    g.issue k (es.mono fun e => by rw [map_neg, e]) (.of_forall (map_neg ..))
      (.of_forall (map_neg ..)) (.of_forall fun _ _ _ => add_zero _)
  simpa only [add_neg_cancel, zero_add, sub_eq_add_neg] using a.add b g

namespace Note

/-- Fault has negligible wedge restriction. -/
public lemma leaked (h : N.Note d x y 0) (g : N.Backstage) :
    N.High (y - (N.τ.A x + N.τ.kick d)) (wage e.θ) ∧
    N.Hush (y - (N.τ.A x + N.τ.kick d)) N.P := by
  obtain ⟨_, a⟩ := h.writ
  obtain ⟨s, k, e, f⟩ := g.priced.ivp (fb := true) g.pos (.of_forall .zero)
    g.wage_level h.cost h.initial
  have eq : Ev (N.τ.slice N.P s = N.τ.A x + N.τ.kick d) := by
    filter_upwards [g.step k.flow, e, f] with i step e f
    rw [step, e, f]
  exact ⟨h.final.sub ((k.slice_std g.right).congr eq),
    (a.compare g k e (Stage.eq_hush (f.mono Eq.symm) _)).1.congr
      (eq.mono fun eq => by rw [eq])⟩

variable [LifeAPI] (g : N.Backstage) (l : N.Ledger ℓ) (ext : N.Exterior ℓ)
include g l ext

lemma settle (h : N.Note d x y 0) :
    Evened N.poly (coin ℓ (y - (N.τ.A x + N.τ.kick d))) :=
  let k := h.leaked g
  ext.final g.toStage l k.1 k.2

lemma settle_cx {p : Hy (Cx Drive)} {u v : Hy (Cx (State e.θ))}
    (h : ∀ w : Hy ℂ, ‖w‖ ≲ 1 → N.Note (p w) (u w) (v w) 0) :
    ℓ v ≈ᶜ[N.poly] N.z * ℓ u + ℓ (Cx.map N.τ.kick p) := by
  have a := h 1 (.const _)
  have b := h (-Complex.I) (.const _)
  have high : N.Tall u (wage e.θ) := cx_bound st_valid a.initial b.initial
  have le : e.θ.high ≤ wage e.θ := by unfold Turf.high wage; linarith only
  have k : Evened N.poly (ℓ (v - (Cx.map N.τ.A u + Cx.map N.τ.kick p))) :=
    N.weigh (a.settle g l ext) (b.settle g l ext)
  refine Settled.trans ?_ ((l.shift (high.down le)).add .refl)
  simpa only [Settled, map_sub, map_add] using k

end Note
end

/-! ## Vouchers -/

@[expose] public section

abbrev denomination : Hy ℝ := pulse.a ^ 4

def bill (p : Hy (Cx Drive)) (q : Hy SignalPair) : Hy (Cx Drive) :=
  p + (denomination : ℂ) • Cx.map Drive.accel q

def adjust (N : Theater e) (m : Hy ActPair) (w : Hy ℂ) : Hy Field :=
  denomination • N.τ.extra (m w)

def Voucher (N : Theater e) (q : Hy SignalPair) (m : Hy ActPair)
    (p : Hy (Cx Drive)) (Y : Hy (Cx (State e.θ))) : Prop :=
  ∀ w : Hy ℂ, ‖w‖ ≲ 1 →
    N.Note (bill p q w) (Y w) (Y (w * N.z)) (N.adjust m w)

def Vouchers (N : Theater e) (allowed : Hy (Cx Drive) → Prop) : Prop :=
  ∀ {q m s}, N.Soft q → N.Replies s m → ∃ p Y, allowed p ∧ N.Voucher q m p Y

end

variable {q : Hy SignalPair} {m : Hy ActPair} {p : Hy (Cx Drive)} {Y : Hy (Cx (State e.θ))}
  {w : Hy ℂ}

omit [Cusp.Engine] [Tracks] in
public lemma bill_eval [UIdx] (w : ℂ) : bill p q w =
    p w + denomination • Drive.accel (q w) := by
  rw [bill, Cx.add_apply, Cx.smul_apply, mul_comm]
  rw [← Complex.real_smul, map_smul]; rfl

public lemma Backstage.value (g : N.Backstage) : denomination ≐[N.poly] 1 := by
  unfold denomination poly
  rw [g.freq]
  ugrow [pulse.a_poly]

def portion (w : Hy ℂ) : Hy ℝ := w.re * denomination

lemma Backstage.portion_bound (g : N.Backstage) (hw : ‖w‖ ≲ 1) :
    portion w ≲[N.poly] 1 := by
  have h : Ev (|w.re| ≤ ‖w‖) := .of_forall (Complex.abs_re_le_norm _)
  unfold portion
  ugrow [N.poly.of_bound hw, h, g.value.1]

section
open Branching.Ha SmoothBranching.Ha
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

omit [Cusp.Engine] [Tracks] in
lemma split {θ : Turf} (τ : Take θ) (u : Field) (a r t : ℝ) {x : V 3}
    {m : Ground Reduced.Param} (good : Reduced.Good (τ.u t x))
    (act : m t = r • τ.scene.denv τ.u u t) :
    τ.linF true ((r*a) • u) t x + -(a • τ.extra m t x) =
      τ.linF false ((r*a) • u) t x := by
  let v := (r*a) • u
  let L := (orthodox.duty τ.scene τ.u).recv t x
  have p : orthodox.deval τ.scene τ.u v t x =
      (τ.scene.lc τ.u t x).resid (v.j2 t x) + L (orthodox.denv τ.scene τ.u v t x) :=
    Doctrine.devalξ_split v 0 (Reduced.form_smoothAt good)
  change (orthodox.deval τ.scene τ.u v t x + τ.damp.op τ.k v t x) +
    -(a • L (m t x)) = _
  rw [p, show v = (r*a) • u from rfl, Doctrine.denv_smul,
    act, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    ← map_smul, ← smul_assoc, smul_eq_mul, mul_comm a r,
    add_right_comm, add_neg_cancel_right]; rfl

end

variable [LawAPI] [StateAPI] [MoldAPI]

lemma Effort.write (hs : N.Effort N.interval s) (g : N.Backstage)
    (r : N.Replies s m) (hw : ‖w‖ ≲ 1) :
    N.Note (portion w • s.drive)
      (portion w • N.τ.slice 0 s) (portion w • N.τ.slice N.P s) (-(N.adjust m w)) := by
  have scaled := hs.smul (g.portion_bound hw)
  refine ⟨scaled.funded.cost.congr (.of_forall (map_smul ..)),
    (scaled.funded.slice_std g.left).congr (.of_forall (map_smul ..)),
    (scaled.funded.slice_std g.right).congr (.of_forall (map_smul ..)),
    portion w • s, ?_⟩
  refine g.issue scaled.funded (.of_forall (map_smul ..)) (.of_forall (map_smul ..))
    (.of_forall (map_smul ..)) ?_
  filter_upwards [g.basic, r.echo] with i b echo v hv ht
  exact split _ _ _ _ _ (b.studio.good _ _ (g.mem_chamber.mp hv)) (echo w _ ht)

namespace Voucher

lemma both (k : N.Voucher q m p Y) (hs : N.Effort N.interval s) (g : N.Backstage)
    (r : N.Replies s m) (hw : ‖w‖ ≲ 1) :
    N.Note ((Cx.single (denomination • s.drive) + bill p q) w)
      ((Cx.single (denomination • N.τ.slice 0 s) + Y) w)
      ((Cx.single (denomination • N.τ.slice N.P s) + N.z • Y) w) 0 := by
  simpa only [Cx.add_apply, Cx.single_apply, smul_smul, portion,
    Cx.smul_apply, neg_add_cancel] using
    (hs.write g r hw).add (k w hw) g

omit [Cusp.Engine] [LawAPI] [StateAPI] [MoldAPI] in
lemma amount [UIdx] (d : Drive) :
    ℓ (Cx.map N.τ.kick (Cx.single (denomination • d) + bill p q)) =
      denomination * coin ℓ (N.τ.kick d) + (ℓ (Cx.map N.τ.kick p) +
        denomination * N.bid ℓ q) := by
  rw [map_add, map_add, map_single, ← coin_apply, map_smul, map_smul, Complex.real_smul,
    bill, map_add, map_add, map_smul, map_smul]
  rfl

omit [Cusp.Engine] [Tracks] [LawAPI] [StateAPI] [MoldAPI] in
lemma accounting (u v d p q y a z : ℂ) :
    ((z * (a * u + y) + (a * d + (p + a * q))) - (a * v + z * y)) - p =
      a * (d - (v - z*u) + q) := by ring

variable [LicenseStackAPI] [LifeAPI]

lemma transact (k : N.Voucher q m p Y) (hs : N.Effort N.interval s) (g : N.Backstage)
    (r : N.Replies s m) (l : N.Ledger ℓ) (ext : N.Exterior ℓ)
    (sponsor : Evened N.poly (ℓ (Cx.map N.τ.kick p))) :
    Evened N.poly (N.deficit ℓ s q) := by
  apply Evened.cancel (y := Complex.ofReal denomination)
  · have h := Note.settle_cx g l ext (fun w => k.both hs g r)
    refine (Evened.sub h.symm sponsor).congr (.of_forall ?_)
    intro
    beta_reduce
    rw [deficit, amount (ℓ := ℓ)]
    simp only [map_add, ← coin_apply]
    simp only [map_smul, Complex.real_smul, smul_eq_mul]
    exact accounting ..
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    ugrow [g.value.2]

end Voucher

variable [LicenseStackAPI] [LifeAPI]

public lemma Vouchers.trade [Ha.Wiring.API] [Take.LawMajor] [Ground.RegAPI]
    {allowed} (k : N.Vouchers allowed) (g : N.Backstage)
    (l : N.Ledger ℓ) (w : N.Waives ℓ allowed) (ext : N.Exterior ℓ) :
    N.Trade ℓ :=
  Transactions.trade (fun hs r hq =>
    let ⟨p, _, hp, v⟩ := k hq r
    v.transact hs g r l ext (w p hp))
    g.wired g.toStage g.freq

end Theater

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
