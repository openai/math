module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.PatrolAegis
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

/-!
# Stable sites and linear solution on a deck

Turn the wave conditions (`Aegis`, interface `Paladin`) into
**qualitative**, non-uniform inversion tools for our continuation
problems. Cf. the two levels in Hn: WKB uses linear solution with
fixed reference coefficients; exact nonlinear correction involves
linearization at varying states. For the latter, we separate
regularity/local inversion (here) from quantitative estimates on a
large approximation or a corrected state.

* `Site`: state satisfying linear stability. This gives uniqueness
  for the supported linear problem (`Quiets`) in a high regularity
  class. Shift by periods to use just past uniqueness.
* `Yard`: also charged at a high level, so we can invoke the reactor.
  Importantly the cold conditions are available through the deck's
  full regularity reserve, even if for now the state has much less
  regularity.
* `makeBulwark`: the reference is such a yard. Deduce bounded
  linear inversion, compatible with regularity levels and
  periodicity. (Also expose the *quantitative* top-order tool from
  `Aegis`.)
* `Trial` pairs a request and a prospective solution; also usable
  for a request variation and prospective slope. The matching through
  negative heights implies that our equation error vanishes there too,
  even before solving.
* `Yard.flow`: the edit equation has a linearized solution map;
  construct by trying the diagonal (vary solution like the request)
  then inverting for a supported correction. By uniqueness it is
  compatible with period shifts.
* `persist`: recover higher regularity (given trace and target error).
  `renew` upgrades the yard level correspondingly.
* `nudge`, `control`: can solve or estimate locally for a change in
  equation error; these last wrappers are NSA around one fixed yard,
  for proving openness or secant-test results locally there.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Patrol Pen Branching.Micro SmoothBranching.Micro

variable {d : Deck} {q b j m : ℕ} {u v : State}

namespace Deck.Ext

lemma pen_wide (h : d.Ext j u) : Wide j u :=
  ⟨h.per, h.iso⟩

lemma pen_high (h : d.Ext j u) : High j u.uncurry :=
  h.pen_wide.high

lemma pen_cd (h : d.Ext j u) (le : 3 ≤ j) : Pen.Cd u :=
  h.pen_high.cd le

lemma pen_lower (h : d.Ext j u) (le : m ≤ j) : d.Ext m u :=
  ⟨(h.pen_wide.lower le).2, h.per, h.canon⟩

lemma pen_zero : d.Ext j 0 :=
  ⟨⟨_, Iso_valid.zero⟩, fun _ _ _ _ => rfl, fun _ => Shop.canon_zero⟩

lemma pen_add (h : d.Ext j u) (k : d.Ext j v) : d.Ext j (u + v) :=
  let ⟨p, w⟩ := h.pen_wide.add k.pen_wide
  ⟨w, p, fun t => (h.canon t).add (k.canon t)⟩

lemma pen_sub (h : d.Ext j u) (k : d.Ext j v) : d.Ext j (u - v) :=
  let ⟨p, w⟩ := h.pen_wide.sub k.pen_wide
  ⟨w, p, fun t => (h.canon t).sub (k.canon t)⟩

lemma pen_scale (h : d.Ext j u) (r : ℝ) : d.Ext j (r • u) :=
  let ⟨_, w⟩ := h.iso
  ⟨⟨_, Iso_valid.smul r w⟩, fun _ t => (h.per _ t).map (r • ·), fun t => (h.canon t).smul r⟩

lemma pen_move (h : d.Ext j u) (a : ℝ) : d.Ext j (Ground.advance a u) := by
  obtain ⟨r, k⟩ := h.iso
  refine ⟨⟨r, ?_⟩, fun _ _ => h.per _ trivial, fun _ => h.canon _⟩
  dsimp only [Iso, Gauge.pull]
  rw [advance_uncurry]
  exact Gauge.cube_translate k (fun _ _ => trivial)

end Deck.Ext

namespace Deck.Vanishes

lemma pen_zero : d.Vanishes 0 := fun _ => Shop.safe_zero
lemma pen_add (h : d.Vanishes u) (k : d.Vanishes v) : d.Vanishes (u + v) :=
  fun t => (h t).add (k t)

lemma pen_sub (h : d.Vanishes u) (k : d.Vanishes v) : d.Vanishes (u - v) :=
  fun t => (h t).sub (k t)

lemma pen_scale (h : d.Vanishes u) (r : ℝ) : d.Vanishes (r • u) :=
  fun t => (h t).smul r

lemma pen_move (h : d.Vanishes u) (hd : d.Firm q b) :
    d.Vanishes (Ground.advance d.P u) :=
  fun t x hx => h (t + d.P) x (by rwa [hd.gate_shop_period t])

lemma pen_trans {w : State} (h : d.Vanishes (u - v)) (k : d.Vanishes (v - w)) :
    d.Vanishes (u - w) :=
  by simpa only [sub_add_sub_cancel] using h.pen_add k

lemma pen_symm (h : d.Vanishes (u - v)) : d.Vanishes (v - u) :=
  by simpa using pen_zero.pen_sub h

end Deck.Vanishes

variable {p s : Request}

namespace Deck.Ready

lemma pen_size (h : d.Ready j p) : Size j p := ⟨h.1, h.2.pen_high⟩

lemma pen_zero : d.Ready j 0 :=
  ⟨bank.zero_mem, .pen_zero⟩

lemma pen_add (h : d.Ready j p) (k : d.Ready j s) : d.Ready j (p + s) :=
  ⟨bank.add_mem h.1 k.1, h.2.pen_add k.2⟩

lemma pen_scale (h : d.Ready j p) (r : ℝ) : d.Ready j (r • p) :=
  ⟨bank.smul_mem _ h.1, h.2.pen_scale _⟩

lemma pen_lower (h : d.Ready j p) (le : m ≤ j) : d.Ready m p :=
  ⟨h.1, h.2.pen_lower le⟩

lemma pen_shift (h : d.Ready j p) : d.Ready j (d.shift p) :=
  let ⟨_, h₁, h₂⟩ := h.1
  ⟨⟨_, h₁, fun _ => h₂ _⟩, h.2.pen_move _⟩

end Deck.Ready

namespace Deck.Patch

variable {f g : State}

lemma pen_zero : d.Patch j 0 0 := ⟨.pen_zero, by rw [sub_self]; exact .pen_zero⟩

lemma pen_add (h : d.Patch j f u) (k : d.Patch j g v) : d.Patch j (f + g) (u + v) :=
  ⟨h.ext.pen_add k.ext, by rw [add_sub_add_comm]; exact h.vanishes.pen_add k.vanishes⟩

lemma pen_sub (h : d.Patch j f u) (k : d.Patch j g v) : d.Patch j (f - g) (u - v) :=
  ⟨h.ext.pen_sub k.ext, by rw [sub_sub_sub_comm]; exact h.vanishes.pen_sub k.vanishes⟩

lemma pen_scale (h : d.Patch j f u) (r : ℝ) : d.Patch j (r • f) (r • u) :=
  ⟨h.ext.pen_scale _, by rw [← smul_sub]; exact h.vanishes.pen_scale _⟩

lemma pen_lower (h : d.Patch j f u) (le : m ≤ j) : d.Patch m f u :=
  ⟨h.ext.pen_lower le, h.vanishes⟩

end Deck.Patch

namespace Pen

variable {f g w : State} {X Y Z : Request}

lemma dot_scale' (d : Deck) (X Y) (r : ℝ) :
    dot d X (r • Y) = r • dot d X Y :=
  congrArg Ground.uncurry (Doctrine.devalξ_smul ..)

lemma dot_zero' (d : Deck) (X) :
    dot d X 0 = 0 := by simpa using dot_scale' d X 0 0

lemma sense (h : Cd u) : d.Senses u :=
  fun _ _ => (h.of_le (by decide)).contDiffAt

namespace Book

variable (B : Book d b)
include B

lemma dot_add {X Y Z : Request} (hx : Cd X.2) (hy : Cd Y.2) (hz : Cd Z.2) :
    dot d X (Y + Z) = dot d X Y + dot d X Z := by
  refine congrArg Ground.uncurry (funext fun t => funext fun x =>
    Doctrine.devalξ_add_at hy.contDiffAt hz.contDiffAt ?_)
  exact congrFun (B.cable.de_add (sense hx) (sense hy) (sense hz) _ _) t

lemma dot_sub {X Y Z : Request} (hx : Cd X.2) (hy : Cd Y.2) (hz : Cd Z.2) :
    dot d X (Y - Z) = dot d X Y - dot d X Z :=
  eq_sub_iff_add_eq.mpr ((B.dot_add (Y := Y - Z) hx (hy.sub hz) hz).symm.trans (by rw [sub_add_cancel]))

end Book

def Echo (d : Deck) (X : Request) :=
  d.setup.Valid d.P X.1 ∧ Function.Periodic X.2 d.P

lemma Echo.task (e : Echo d X) (hd : d.Firm q b) :
    Function.Periodic (d.F X.1 X.2) d.P :=
  (hd.gate_scene_period e.1).eval _ e.2

lemma Echo.shift (e : Echo d X) (hd : d.Firm q b) (Y : Request) :
    d.dF X.1 X.2 (d.shift Y).2 (d.shift Y).1 =
      advance d.P (d.dF X.1 X.2 Y.2 Y.1) := by
  funext t
  symm
  simpa only [Int.cast_one, one_mul, e.2 _] using!
    (hd.gate_scene_period e.1).devalξ_shift (clip d.γ) X.2 Y.2 Y.1 1 t

/-- Supported linear equation at a state and dial, with forcing f. -/
abbrev Quiets (d : Deck) (X : Request) (j : ℕ) (f w : State) :=
  d.Ext j w ∧ d.Vanishes w ∧ EqOn (dot d X (0, w)) f.uncurry d.field

namespace Quiets

lemma lower (h : Quiets d X j f w) (le : m ≤ j) : Quiets d X m f w :=
  ⟨h.1.pen_lower le, h.2⟩

lemma zero : Quiets d X j 0 0 :=
  ⟨.pen_zero, .pen_zero, fun _ _ => congrFun (dot_zero' ..) _⟩

lemma add (B : Book d b) (hx : Cd X.2) (h : Quiets d X W f u) (k : Quiets d X W g v) :
    Quiets d X W (f + g) (u + v) := by
  refine ⟨h.1.pen_add k.1, h.2.1.pen_add k.2.1, ?_⟩
  have t := B.dot_add (Y := (0, u)) (Z := (0, v)) hx (h.1.pen_cd (by decide)) (k.1.pen_cd (by decide))
  rw [Prod.mk_add_mk, add_zero] at t
  rw [t]
  exact fun _ hp => congrArg₂ (· + ·) (h.2.2 hp) (k.2.2 hp)

lemma scale (h : Quiets d X W f u) (r : ℝ) : Quiets d X W (r • f) (r • u) := by
  refine ⟨h.1.pen_scale _, h.2.1.pen_scale _, ?_⟩
  have t := dot_scale' d X (0, u) r
  rw [Prod.smul_mk, smul_zero] at t
  rw [t]
  exact fun _ hp => congrArg (r • ·) (h.2.2 hp)

lemma gap (B : Book d b) (hx : Cd X.2) (h : Quiets d X W f u) (k : Quiets d X W f v) :
    Quiets d X W 0 (u - v) := by
  simpa [sub_eq_add_neg] using h.add B hx (k.scale (-1))

end Quiets

lemma field_eq {u v : State} :
    EqOn u.uncurry v.uncurry d.field ↔ ∀ t, EqOn (u t) (v t) d.center := by
  refine ⟨fun e t x hx => ?_, fun h p hp => h (p 0) hp⟩
  rw [← uncurry_tx u, ← uncurry_tx v]
  exact e (show sp _ ∈ d.center by rwa [sp_tx])

lemma outward (hd : d.Firm q b) (h : EqOn u.uncurry v.uncurry d.field)
    (pu : u.Per univ) (pv : v.Per univ) (hu : d.Vanishes u) (hv : d.Vanishes v)
    (t) : EqOn (u t) (v t) d.shop.out := by
  intro x hx
  rcases hd.cover_out hx t with ⟨k, hk⟩|hi
  · rw [← pu t trivial x k, ← pv t trivial x k]
    exact field_eq.mp h t hk
  · exact (hu _ _ hi).trans (hv _ _ hi).symm

lemma Quiets.move (hd : d.Firm q b) (e : Echo d X) (h : Quiets d X j f u) :
    Quiets d X j (advance d.P f) (advance d.P u) := by
  have shift : d.dF X.1 X.2 (advance d.P u) 0 = _ := e.shift hd (0, u)
  refine ⟨h.1.pen_move _, h.2.1.pen_move hd, field_eq.mpr ?_⟩
  rw [shift]
  exact fun _ => field_eq.mp h.2.2 _

/-- Station with a stable state. -/
structure Site (d : Deck) (q b : ℕ) (X : Request) : Prop extends Station d q b where
  cd : Cd X.2
  echo : Echo d X
  stable : d.Stable X.1 X.2

lemma reference_site (S : Station d q b) : Site d q b (origin d) :=
  ⟨S, S.firm.ext.pen_cd (le_trans (by decide) S.qhigh), ⟨S.firm.valid, S.firm.base_per⟩, S.firm.stable⟩

namespace Site

variable [RegAPI] [PanelAPI] [ParaPhysAPI] (S : Site d q b X)
include S

lemma null_past (h : Quiets d X W 0 w) : ∀ t ≤ 0, w t = 0 :=
  let wide := h.1.pen_wide
  let ⟨_, k⟩ := wide.wave (by decide)
  S.stable w ⟨_, Wave_mono k (subset_univ _)⟩ ((wide.reg (by decide)).mono (subset_univ _))
    (fun _ _ => wide.fits (by decide) S.firm (h.1.canon_shop (by decide)) h.2.1 _ trivial)
    (fun _ _ _ hx => field_eq.mp h.2.2 _ hx)

lemma null_all (h : Quiets d X W 0 w) : w = 0 := by
  suffices hp : ∀ n : ℕ, ∀ {z}, Quiets d X W 0 z → ∀ t ≤ (n : ℝ), z t = 0 from
    funext fun t => let ⟨n, g⟩ := exists_nat_gt t; hp n h t g.le
  intro n
  induction n with
  | zero => rw [Nat.cast_zero]; exact fun k => S.null_past k
  | succ n ih =>
    intro z k t le
    rw [Nat.cast_succ] at le
    have p := ih (k.move S.firm S.echo) (t - d.P)
      (sub_le_iff_le_add.mpr (le.trans (add_le_add le_rfl S.firm.period)))
    simpa only [advance, sub_add_cancel] using p

theorem unique (h : Quiets d X W f u) (k : Quiets d X W f v) : u = v :=
  sub_eq_zero.mp (S.null_all (h.gap S.toBook S.cd k))

end Site

/-- Site at which we may also solve. -/
structure Yard (d : Deck) (q b j : ℕ) (X : Request) : Prop extends Site d q b X where
  charge : d.Charged b j X.1 X.2

abbrev cell (d : Deck) (X : Request) := d.cell X.1 X.2
abbrev glow (d : Deck) (j : ℕ) (X : Request) (y : Hy Request) :=
  Reactor.Lit d.γ d.P (cell d X) j (cell d y)

namespace Yard

variable (S : Yard d q b j X)
include S

lemma working : Reactor.Working d.γ d.P (cell d X) j :=
  S.charge.works S.stable

variable [PaladinAPI]

lemma own : glow d j X X :=
  PaladinAPI.lit S.firm S.charge
    (by simp only [sub_self]; exact bank.evValid.zero)
    (by simp only [sub_self]; exact Iso_valid.evValid.zero)
    (.of_forall S.charge.hub.per)

theorem quiet [PanelAPI] [ParaPhysAPI] [Reactor.API] :
    ∃ C > 0, ∀ (f : State) (B : ℝ), f.Per univ → d.Vanishes f → Iso j univ f B →
      ∃ w, Quiets d X (j - 100) f w ∧ Iso (j - 100) univ w (C * B) := by
  apply Eventually.exists (f := atTop)
  refine (eventually_gt_atTop _).and (eventually_iff_near.mpr fun c big =>
    ev_forall.mpr fun f => ev_forall.mpr fun B => ev_imp.mpr fun p => ev_imp.mpr fun v =>
      ev_imp.mpr fun h => ?_)
  have low : f ≲g[Iso j univ] B := ⟨B, h, by ugrow []⟩
  obtain ⟨l, k⟩ := Reactor.API.inverts S.working S.own
    ((p.and v).mono fun t => ⟨t.1, t.2⟩) low
  obtain ⟨C, _, a⟩ := Iso_valid.evValid.bound_iff.mp k
  filter_upwards [l, a, h, big.tendsto.eventually (eventually_ge_atTop C)] with _ sol a h le
  have pos := Iso_valid.nonneg h
  rw [abs_of_nonneg pos] at a
  exact ⟨_, ⟨S.firm.ext_of_fits ⟨_, a⟩ sol.per sol.fits (by have := S.working.level; omega),
    fun t => (sol.fits t trivial).1.2,
    field_eq.mpr (fun t _ hx => sol.solves t (Deck.center_out hx))⟩,
    Iso_valid.mono a (mul_le_mul_of_nonneg_right le pos)⟩

end Yard

lemma reference_yard [PaladinAPI] (S : Station d q b) (lo : W ≤ j) (hi : j ≤ q) :
    Yard d q b j (origin d) := by
  have h : d.Forecast j d.ξ d.u :=
    ⟨⟨by simp only [sub_self]; exact bank.evValid.zero,
      by simp only [sub_self]; exact Iso_valid.evValid.zero⟩,
      .of_forall S.firm.valid, .of_forall (S.firm.ext.pen_lower hi), .of_forall S.firm.base_per⟩
  exact ⟨reference_site S, ev_const.mp (PaladinAPI.ballast S.firm lo (hi.trans S.firm.levels) h).charged⟩

lemma Station.rescue [PanelAPI] [ParaPhysAPI] [RegAPI] (S : Station d q b)
    (h : Quiets d (origin d) W f w) : d.rescue f = w :=
  (reference_site S).unique (chooseLin_spec (R := Quiets d (origin d) W)
    Quiets.zero (fun _ _ _ _ => Quiets.add S.toBook (reference_site S).cd)
    (fun _ _ _ k => k.scale _) _ _ h) h

/-- Reference inverse, uniform bound at each of the relevant levels. -/
theorem reserve [PanelAPI] [ParaPhysAPI] [RegAPI] [Reactor.API] [PaladinAPI] (S : Station d q b)
    (min : 2 * W ≤ j) (room : j + W ≤ q) : d.Reserve j := by
  have low : W ≤ j - W := by omega
  have high : j - W ≤ j - 100 := Nat.sub_le_sub_left (by decide) _
  have yard := reference_yard S (j := j) (by omega) (by omega)
  obtain ⟨C, pos, k⟩ := yard.quiet
  have solves {f} (g : Global j f) (v : d.Vanishes f) :
      Quiets d (origin d) (j - W) f (d.rescue f) := by
    obtain ⟨_, i⟩ := g.2
    obtain ⟨_, h, -⟩ := k _ _ g.1 v i
    rw [S.rescue (h.lower (low.trans high))]
    exact h.lower high
  refine ⟨fun _ => solves, ?_, C, pos, ?_⟩
  · intro f g v p
    have h := ((solves g v).lower low).move S.firm yard.echo
    rw [show advance d.P f = f from funext p] at h
    exact congrFun (S.rescue h).symm
  intro f p v B i
  obtain ⟨_, h, a⟩ := k _ _ p v i
  rw [S.rescue (h.lower (low.trans high))]
  exact Iso_of_le a high

end Pen

theorem makeBulwark [PanelAPI] [RegAPI] [Reactor.API] [PaladinAPI] [CableAPI]
    [Gear.TurnAPI] [Lor.PathCalc] [LabelAPI] [ClipAPI]
    [RobustAPI] [LowStabilityAPI] [LoneBenchAPI] [ParaAPI] [ParaPhysAPI] :
    BulwarkAPI where
  rescue hd := reserve (station hd)
  defend hd := bulwark hd

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.makeBulwark

/-! ## Two ends: the edit equation and flow

Keep both collar input (request) and active field when working with
the edit equation. A `Spread` can also be used for variations,
since the variation equation has the same support properties.
-/

namespace Pen

abbrev Spread := Request × State
abbrev face (x : Spread) : Request := (x.1.1, x.2)
abbrev err (d : Deck) (x : Spread) := d.error x.1 x.2
abbrev lin (d : Deck) (x y : Spread) := d.linearized x.1 x.2 y.1 y.2
abbrev payment (d : Deck) (p : Request) := d.taper • d.F p.1 p.2

lemma err_uncurry (d : Deck) (x) :
    (err d x).uncurry = task d (face x) - d.veil • task d x.1 := rfl

lemma lin_uncurry (d : Deck) (x y) :
    (lin d x y).uncurry = dot d (face x) (face y) - d.veil • dot d x.1 y.1 := rfl

variable {x y z : Spread} {w : State}

lemma taper_per (hd : d.Firm q b) : Function.Periodic d.taper d.P :=
  un_echo (fun _ _ => hd.veil_periodic _)

lemma payment_per (hd : d.Firm q b) (e : Echo d p) :
    Function.Periodic (payment d p) d.P :=
  fun _ => congrArg₂ (· • ·) (taper_per hd _) (e.task hd _)

lemma err_per (hd : d.Firm q b) (e : Echo d x.1) (per : Function.Periodic x.2 d.P) :
    Function.Periodic (err d x) d.P :=
  (Echo.task (X := face x) ⟨e.1, per⟩ hd).sub (payment_per hd e)

lemma veil_high (hd : d.Firm q b) (n) : High n d.veil := by
  rw [funext Deck.veil_eq]
  exact (hd.gate_tall_height (n + 1)).smooth n.lt_succ_self
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma through_veil (hd : d.Firm q b) {f : Sp → G} (h : High (j + 1) f) :
    High j (d.veil • f) :=
  ((veil_high hd _).prod h).smooth j.lt_succ_self (contDiff_fst.smul contDiff_snd)

lemma Station.payment (S : Station d q b) (le : j + 4 ≤ b) (h : Size (j + 4) p) :
    Wide j (payment d p) :=
  High.raw.mp (through_veil S.firm (S.task_high (by omega) h))

lemma uncurry_injective : Function.Injective (Ground.uncurry (E := G)) :=
  Function.LeftInverse.injective curry_uncurry

lemma lin_scale (d : Deck) (x y) (r : ℝ) : lin d x (r • y) = r • lin d x y := by
  apply uncurry_injective
  change dot d (face x) (r • face y) - d.veil • dot d x.1 (r • y.1) =
    r • (dot d (face x) (face y) - d.veil • dot d x.1 y.1)
  rw [dot_scale', dot_scale', smul_sub]
  exact congrArg₂ (· - ·) rfl (funext fun z => smul_comm (d.veil z) r _)

lemma lin_zero (d : Deck) (x) : lin d x 0 = 0 :=
  by simpa using lin_scale d x 0 0

/-- Admissible, including the condition on the negative-height part. -/
structure Trial (d : Deck) (j : ℕ) (x : Spread) : Prop where
  ready : d.Ready j x.1
  patch : d.Patch j x.1.2 x.2

namespace Trial

lemma front (h : Trial d j x) : d.Ready j (face x) := ⟨h.ready.1, h.patch.ext⟩

lemma lower (h : Trial d j x) (le : m ≤ j) : Trial d m x :=
  ⟨h.ready.pen_lower le, h.patch.pen_lower le⟩

lemma diagonal (h : d.Ready j p) : Trial d j (p, p.2) :=
  ⟨h, h.2, by rw [sub_self]; exact .pen_zero⟩

lemma zero : Trial d j 0 := ⟨.pen_zero, .pen_zero⟩

lemma free (h : d.Ext j w) (v : d.Vanishes w) : Trial d j (0, w) :=
  ⟨.pen_zero, h, by simpa⟩

lemma add (h : Trial d j x) (k : Trial d j y) : Trial d j (x + y) :=
  ⟨h.ready.pen_add k.ready, h.patch.pen_add k.patch⟩

lemma sub (h : Trial d j x) (k : Trial d j y) : Trial d j (x - y) :=
  ⟨⟨bank.sub_mem h.ready.1 k.ready.1, h.ready.2.pen_sub k.ready.2⟩, h.patch.pen_sub k.patch⟩

lemma scale (h : Trial d j x) (r : ℝ) : Trial d j (r • x) :=
  ⟨h.ready.pen_scale r, h.patch.pen_scale r⟩

lemma move (h : Trial d j x) (hd : d.Firm q b) : Trial d j (d.shift x.1, advance d.P x.2) :=
  ⟨h.ready.pen_shift, h.patch.ext.pen_move _, h.patch.vanishes.pen_move hd⟩

end Trial

namespace Station

variable (S : Station d q b)
include S

lemma error_wide (le : j + 4 ≤ b) (h : Trial d (j + 4) x) :
    Wide j (err d x) :=
  Wide.sub (u := d.F x.1.1 x.2) (v := Pen.payment d x.1)
    (High.raw.mp (S.task_high (X := face x) (by omega) (h.front.pen_size.lower (by omega))))
    (S.payment le h.ready.pen_size)

lemma lin_wide (le : j + 4 ≤ b) (h : Trial d (j + 4) x) (k : Trial d (j + 4) y) :
    Wide j (lin d x y) :=
  High.raw.mp (((S.dot_high (n := j + 1) (by omega) h.front.pen_size k.front.pen_size).lower
    j.le_succ).sub (through_veil S.firm (S.dot_high (by omega) h.ready.pen_size k.ready.pen_size)))

lemma step (h : Trial d 3 x) (k : Trial d 3 y) (l : Trial d 3 z) :
    lin d x (y + z) = lin d x y + lin d x z := by
  apply uncurry_injective
  change dot d (face x) (face y + face z) - d.veil • dot d x.1 (y.1 + z.1) = _
  rw [S.dot_add (h.front.2.pen_cd le_rfl) (k.front.2.pen_cd le_rfl) (l.front.2.pen_cd le_rfl),
    S.dot_add (h.ready.2.pen_cd le_rfl) (k.ready.2.pen_cd le_rfl) (l.ready.2.pen_cd le_rfl),
    smul_add, add_sub_add_comm]
  rfl

lemma back (h : Trial d 3 x) (k : Trial d 3 y) (l : Trial d 3 z) :
    lin d x (y - z) = lin d x y - lin d x z :=
  eq_sub_iff_add_eq.mpr ((S.step h (k.sub l) l).symm.trans (by rw [sub_add_cancel]))

lemma shadow_jet (v : d.Vanishes (x.2 - x.1.2)) {p} (hp : sp p ∈ cube ∧ d.h p < 0) :
    WJ.j2 (face x).2.uncurry p = WJ.j2 x.1.2.uncurry p :=
  j2_congr ((shaded S.firm v p (.inr hp.2)).mono fun _ h => sub_eq_zero.mp h)

lemma shadow_data (v : d.Vanishes (x.2 - x.1.2)) {p} (hp : sp p ∈ cube ∧ d.h p < 0) :
    full d (face x) p = full d x.1 p :=
  Prod.ext
    (let c := S.cable.env_collar
     let g := hp.1
     have lt := hp.2.trans (show (0 : ℝ) < 2 by norm_num)
     (c _ _ g (.inr lt)).trans (c _ _ g (.inr lt)).symm)
    (S.shadow_jet v hp)

lemma shadow_motion (v : d.Vanishes (y.2 - y.1.2)) {p} (hp : sp p ∈ cube ∧ d.h p < 0) :
    motion d (face x) (face y) p = motion d x.1 y.1 p :=
  Prod.ext
    (let c := S.cable.de_collar
     let g := hp.1
     have lt := hp.2.trans (show (0 : ℝ) < 2 by norm_num)
     (c _ _ _ g (.inr lt)).trans (c _ _ _ g (.inr lt)).symm)
    (S.shadow_jet v hp)

lemma vanishes_of_cube (per : u.Per univ)
    (h : EqOn u.uncurry 0 {p | sp p ∈ cube ∧ d.h p < 0}) :
    d.Vanishes u := by
  intro t x hx
  obtain ⟨k, hk⟩ := exists_grid_cube x
  rw [← per t trivial x k, ← uncurry_tx u]
  exact h ⟨by simpa only [sp_tx], (S.firm.height.per t x k).trans_lt hx⟩

lemma error_inner (v : d.Vanishes (x.2 - x.1.2)) (per : (err d x).Per univ) :
    d.Vanishes (err d x) := by
  refine S.vanishes_of_cube per ?_
  rw [err_uncurry]
  intro p hp
  rw [Pi.sub_apply, Pi.smul_apply', Deck.veil_shadow hp.2.le, one_smul, Pi.zero_apply,
    sub_eq_zero, task_apply, task_apply]
  exact congrArg _ (S.shadow_data v hp)

lemma lin_inner (v : d.Vanishes (x.2 - x.1.2)) (w : d.Vanishes (y.2 - y.1.2))
    (per : (lin d x y).Per univ) :
    d.Vanishes (lin d x y) := by
  refine S.vanishes_of_cube per ?_
  rw [lin_uncurry]
  intro p hp
  rw [Pi.sub_apply, Pi.smul_apply', Deck.veil_shadow hp.2.le, one_smul, Pi.zero_apply,
    sub_eq_zero, dot_apply, dot_apply]
  exact congrArg₂ (fun z a => fderiv ℝ (frame d).resid z a) (S.shadow_data v hp)
    (S.shadow_motion w hp)

end Station

/-! ### Linear slope problem -/

/-- For a fixed data/solution pair, relation for the variation and slope. -/
abbrev Level (d : Deck) (x : Spread) (j : ℕ) (p : Request) (u : State) :=
  d.Ready j p ∧ d.Slope j x.1 x.2 p u

lemma level_iff :
    Level d x j p u ↔ Trial d j (p, u) ∧ EqOn (lin d x (p, u)).uncurry 0 d.field :=
  ⟨fun ⟨a, b⟩ => ⟨⟨a, b.patch⟩, b.equation⟩, fun ⟨a, b⟩ => ⟨a.ready, a.patch, b⟩⟩

lemma lin_free (d : Deck) (x) (u) :
    (lin d x (0, u)).uncurry = dot d (face x) (0, u) := by
  rw [lin_uncurry, dot_zero', smul_zero, sub_zero]
  rfl

namespace Level

lemma lower (h : Level d x j p u) (le : m ≤ j) : Level d x m p u :=
  ⟨h.1.pen_lower le, h.2.patch.pen_lower le, h.2.equation⟩

lemma trial (h : Level d x j p u) : Trial d j (p, u) :=
  (level_iff.mp h).1

lemma eq (h : Level d x j p u) : EqOn (lin d x (p, u)).uncurry 0 d.field :=
  (level_iff.mp h).2

lemma zero : Level d x W 0 0 :=
  level_iff.mpr ⟨Trial.zero, by change EqOn (lin _ _ 0).uncurry _ _; rw [lin_zero]; exact fun _ _ => rfl⟩

lemma scale (h : Level d x W p u) (r : ℝ) : Level d x W (r • p) (r • u) := by
  refine level_iff.mpr ⟨h.trial.scale r, ?_⟩
  rw [← Prod.smul_mk, lin_scale]
  intro z hz
  change r • (lin d x (p, u)).uncurry z = 0
  rw [h.eq hz, Pi.zero_apply, smul_zero]

lemma add (S : Station d q b) (t : Trial d 3 x) (h : Level d x W p u) (k : Level d x W s v) :
    Level d x W (p + s) (u + v) := by
  refine level_iff.mpr ⟨h.trial.add k.trial, ?_⟩
  rw [← Prod.mk_add_mk, S.step t (h.trial.lower (by decide)) (k.trial.lower (by decide))]
  intro z hz
  exact (congrArg₂ (· + ·) (h.eq hz) (k.eq hz)).trans (add_zero _)

lemma sub (S : Station d q b) (t : Trial d 3 x) (h : Level d x W p u) (k : Level d x W s v) :
    Level d x W (p - s) (u - v) :=
  by simpa [sub_eq_add_neg] using h.add S t (k.scale (-1))

lemma null (h : Level d x W 0 u) : Quiets d (face x) W 0 u :=
  ⟨h.trial.patch.ext, by simpa using h.trial.patch.vanishes,
    (lin_free d x u ▸ h.eq : EqOn (dot d _ _) 0 _)⟩

lemma move (hd : d.Firm q b) (e : Echo d x.1) (per : Function.Periodic x.2 d.P)
    (h : Level d x j p u) :
    Level d x j (d.shift p) (advance d.P u) := by
  have ee : Echo d (face x) := ⟨e.1, per⟩
  refine level_iff.mpr ⟨h.trial.move hd, (field_eq (v := 0)).mpr ?_⟩
  intro t z hz
  change d.dF (face x).1 (face x).2 (d.shift (p.1, u)).2 (d.shift (p.1, u)).1 t z -
    d.taper t z • d.dF x.1.1 x.1.2 (d.shift p).2 (d.shift p).1 t z = 0
  rw [ee.shift hd, e.shift hd, ← taper_per hd t]
  exact (field_eq (v := 0)).mp h.eq (t + d.P) hz

end Level

namespace Site

variable [PanelAPI] [ParaPhysAPI] [RegAPI] (S : Site d q b (face x)) (t : Trial d 3 x)
include S t

lemma flow_eq (h : Level d x W p u) : d.flow x.1 x.2 p = u := by
  have k : Level d x W p (d.flow x.1 x.2 p) :=
    chooseLin_spec (R := Level d x W) Level.zero (fun _ _ _ _ => Level.add S.toStation t)
      (fun _ _ _ h => h.scale _) _ _ h
  have g := k.sub S.toStation t h
  rw [sub_self] at g
  exact sub_eq_zero.mp (S.null_all g.null)

lemma flow_move (per : Function.Periodic x.1.2 d.P) (h : Level d x W p u) :
    d.flow x.1 x.2 (d.shift p) = advance d.P u :=
  S.flow_eq t (h.move S.firm ⟨S.echo.1, per⟩ S.echo.2)

end Site

namespace Yard

variable (S : Yard d q b j (face x))
include S

lemma quiet_level (low : W ≤ m) (t : Trial d 3 x) (a : Trial d m (p, u))
    (h : Quiets d (face x) m (-(lin d x (p, u))) w) :
    Level d x m p (u + w) := by
  have g := Trial.free h.1 h.2.1
  have three : 3 ≤ m := le_trans (by decide) low
  rw [level_iff, show (p, u + w) = (p, u) + (0, w) by rw [Prod.mk_add_mk, add_zero],
    S.step t (a.lower three) (g.lower three)]
  refine ⟨a.add g, fun z hz => ?_⟩
  change (lin d x (p, u)).uncurry z + (lin d x (0, w)).uncurry z = 0
  rw [lin_free, h.2.2 hz]
  exact add_neg_cancel _

theorem flow [PaladinAPI] [Reactor.API] [PanelAPI] [ParaPhysAPI] [RegAPI]
    (low : W ≤ m) (hi : m + 100 ≤ j) (room : j + 4 ≤ b)
    (t : Trial d (j + 4) x) (h : d.Ready (j + 4) p) :
    Level d x m p (d.flow x.1 x.2 p) := by
  have a := Trial.diagonal h
  have f := S.lin_wide room t a
  have v := S.lin_inner t.patch.vanishes a.patch.vanishes f.1
  obtain ⟨_, _, k⟩ := S.quiet
  obtain ⟨_, r⟩ := f.2
  have n : d.Vanishes (-lin d x (p, p.2)) :=
    by simpa using Deck.Vanishes.pen_zero.pen_sub v
  obtain ⟨_, sol, -⟩ := k _ _ (fun _ ht => (f.1 _ ht).map (-·)) n (Iso_valid.neg r)
  have three := t.lower (m := 3) (by omega)
  have l := S.quiet_level low three (a.lower (by omega)) (sol.lower (by omega))
  rwa [S.flow_eq three (l.lower low)]

end Yard

/-! ## Persistence -/

lemma Yard.renew (S : Yard d q b j (face x)) (h : Trial d m x)
    (lo : W ≤ m) (hi : m ≤ b) :
    Yard d q b m (face x) := by
  refine ⟨S.toSite, ?_⟩
  have hub := S.charge.hub
  have level : Reactor.Hub d.γ d.P (cell d (face x)) m :=
    ⟨hub.one, hub.period, S.firm.gate_shape hi, h.patch.ext.iso, hub.per, hub.equipped, hub.robust⟩
  have mm : 600000 ≤ m := le_trans (by decide) lo
  exact ⟨level, S.charge.cold, S.charge.near, fun st =>
    ⟨mm, level, fun i a => S.charge.cold i (by have := a.1; omega) (a.2.trans hi),
      Patrol.stable st (by omega)⟩⟩

lemma yard [PaladinAPI] (S : Station d q b) {X : Hy Request} (lo : W ≤ j) (hi : j ≤ b)
    (f : d.Forecast j X.1 X.2) (k : Ev (d.Stable X.1 X.2)) :
    Ev (Yard d q b j X) := by
  have p := PaladinAPI.ballast S.firm lo hi f
  filter_upwards [p.charged, f.ext, f.per, f.valid, k] with _ c h per dial stable
  exact ⟨⟨S, h.pen_cd (le_trans (by decide) lo), ⟨dial, per⟩, stable⟩, c⟩

lemma fits [RegAPI] [PanelAPI] [ParaPhysAPI] (hd : d.Firm q b) (h : d.Ext j u) (v : d.Vanishes u)
    (le : 51 ≤ j) : d.shop.FitsOn univ u :=
  h.pen_wide.fits le hd (h.canon_shop (by omega)) v

theorem Yard.persist [RegAPI] [PanelAPI] [ParaPhysAPI] [Reactor.API]
    (S : Yard d q b j (face x))
    (h : Trial d j x) (lo : W ≤ j) (jm : j ≤ m) (hi : m + 4 ≤ b)
    (trace : d.Ready (m + 4) x.1) {f : State} (hf : Wide m f)
    (safe : d.Vanishes f) (eq : EqOn (err d x).uncurry f.uncurry d.field) :
    Trial d (m - 50) x := by
  have lj : 600000 ≤ j := le_trans (by decide) lo
  have le : m ≤ b := by omega
  have fit := fits S.firm (h.patch.ext.pen_sub h.ready.2) h.patch.vanishes (by omega)
  have echo := (S.error_wide (j := 0) (by omega) (h.lower (by omega))).1
  have target := hf.add (S.payment hi trace.pen_size)
  have r := trace.2.pen_lower (by omega : m ≤ m + 4)
  have iso := Reactor.API.persist lj jm S.charge.hub (S.firm.gate_shape le) S.firm.stencil
    (fun i a => S.charge.cold i (by have := a.1; omega) (a.2.trans le))
    (h.patch.ext.canon_shop (by omega)) fit r.per r.iso target.1 target.2
    (fun t _ hx => sub_eq_iff_eq_add.mp (outward S.firm eq echo hf.1
      (S.error_inner h.patch.vanishes echo) safe t hx))
  exact ⟨trace.pen_lower (by omega), {h.patch.ext with iso}, h.patch.vanishes⟩

/-! ## Local correction -/

lemma error_gap (d : Deck) (p : Request) (u w : State) :
    d.error p u - d.error p w = d.F p.1 u - d.F p.1 w :=
  sub_sub_sub_cancel_right ..

namespace Yard

variable {X : Request}
variable (S : Yard d q b j X) {p : Hy Request} {u v f : Hy State}

include S

/-- Solve for an error increment, near the yard. -/
theorem nudge [PanelAPI] [ParaPhysAPI] [Reactor.API]
    (ready : glow d j X (p.1, u)) (e : Ev (Echo d (p.1, u))) (h : Ev (Trial d j (p, u)))
    (force : Ev (f.Per univ ∧ d.Vanishes f ∧ Function.Periodic f d.P))
    (tiny : f ≺₀g[Iso j univ] 1) :
    ∃ w : Hy State, w ≺₀g[Iso (j - 100) univ] 1 ∧
      Ev (Trial d (j - 100) (p, u + w) ∧ Function.Periodic (u + w) d.P ∧
        EqOn (d.error p (u + w) - d.error p u).uncurry f.uncurry d.field) := by
  have k := Reactor.API.solves S.working ready
    ⟨force.mono (fun f => ⟨f.1, f.2.1⟩), tiny⟩
  refine ⟨_, k.tiny, ?_⟩
  filter_upwards [h, e, force, k.tiny.mem, k.corr, k.period] with i h e r mem corr per
  have a : Trial d (j - 100) (0, _) :=
    Trial.free (S.firm.ext_of_fits mem corr.per corr.fits (by have := S.working.level; omega))
      (fun t => (corr.fits t trivial).1.2)
  rw [error_gap]
  exact ⟨by simpa using (h.lower (Nat.sub_le ..)).add a,
    e.2.add (per ⟨S.firm.gate_shop_period, S.firm.gate_scene_period e.1, e.2⟩ r.2.2),
    field_eq.mpr (fun t _ hx => corr.solves t (Deck.center_out hx))⟩

theorem control [RegAPI] [PanelAPI] [ParaPhysAPI] [Reactor.API] {a : Hy ℝ}
    (ready : glow d j X (p.1, v))
    (hu : Ev (Trial d j (p, u))) (hv : Ev (Trial d j (p, v)))
    (eq : Ev (EqOn (d.error p u - d.error p v).uncurry f.uncurry d.field))
    (tiny : u - v ≺₀g[Iso j univ] 1)
    (per : Ev (f.Per univ)) (safe : Ev (d.Vanishes f))
    (cost : f ≺₀g[Iso j univ] a) :
    u - v ≺₀g[Iso (j - 100) univ] a := by
  have lo := S.working.level
  have hi := S.bhigh
  have lin : Ev (Reactor.Corr d.γ (cell d (p.1, v)) f (u - v)) := by
    filter_upwards [hu, hv, eq, per, safe] with _ h k t fper fsafe
    have g := h.patch.ext.pen_sub k.patch.ext
    refine ⟨fits S.firm g (h.patch.vanishes.pen_trans k.patch.vanishes.pen_symm) (by omega),
      g.per, ?_⟩
    have gu := S.error_wide (j := 0) (le_trans (by decide) hi) (h.lower (by omega))
    have gv := S.error_wide (j := 0) (le_trans (by decide) hi) (k.lower (by omega))
    have o := outward S.firm t (gu.sub gv).1 fper
      ((S.error_inner (x := (p, u)) h.patch.vanishes gu.1).pen_sub
        (S.error_inner (x := (p, v)) k.patch.vanishes gv.1)) fsafe
    rw [error_gap] at o
    change ∀ _, EqOn ((d.F p.1 (v + (u - v)) - d.F p.1 v) _) _ _
    rwa [add_sub_cancel]
  obtain ⟨b, k, h⟩ := cost
  obtain ⟨_, w, s⟩ := Reactor.API.control S.working ready.calm lin tiny per ⟨b, k,
    show b ≲[Budget.base] b by ugrow []⟩
  exact ⟨_, w, by ugrow [s, h]⟩

end Yard

end Pen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
