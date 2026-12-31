module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftDock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin.Fulcrum

/-!
# Checking the through tests

ADS `dann`, axial reduction; F.D9–10. Validator helper for the
calibrated edit. The `wall` version of feedback holds selected pure
G TT modes. Off those modes the derivative condition on the seed
gives the tested equation exactly. On the held modes we still have
the complementary block; for the TT part of the test we take a
reading.

This file packages the argument with through prices. In particular,
during extinguishing we can use a reading on a *difference* involving
a cutoff of a previous profile. There is no need to lose any precision
on a subsequent edit for which the held modes are absent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Assay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine Axis

variable [Zoom] {i : Type} [Finite i] (d : Dock i) (U : Set K4)

/-- All plan windows through U. -/
def Across (P : Clock i → Window → K4 → Prop) : Prop :=
  ∀ ⦃k⦄, d.plan.Has k → ∀ ⦃w⦄, w ∈ d.plan.windows k →
    ∀ ⦃z⦄, z ∈ w.S → w.chart z ∈ U → P k w z

def Pure (seed : MP i) : Prop :=
  Across d U fun k w z => w.Clear z (Clock.mode seed k)

/-- Uniform price in the tested block. We state it on the full density;
these modes will be off frequency zero. -/
def Valid (p : ℝ) (f : MP i) : Prop :=
  Across d U fun k w z => Price p (w.tested (Clock.mode f k) z)

/-- Modes with nontrivial retained response. -/
def Held (t : Ret) (k : Clock i) : Prop := d.buzz t k ≠ 0

def TTOnly (t : Ret) : Prop :=
  Across d U fun k w z => Held d t k → w.secular = true ∧
    ∀ y, w.Y (y - d.buzz t k y) z = w.rest y z

def ticket (w : Window) (z : K4) (f : MF) : Fin 2 → KC :=
  fun j => EE.pair (w.h z j) (w.F f z)

/-- Reading for the held test, allowing a multiple of an already
validated density. -/
def Heard (p : ℝ) (f₀ f : MP i) : Prop :=
  Across d U fun k w z => Held d .wall k →
    ∃ ξ : KC, Price 0 ξ ∧ Price p (ticket w z (Clock.mode f k - ξ • Clock.mode f₀ k))

variable {d U}

section Valid

variable {p q : ℝ} {f g : MP i}

theorem Valid.mono (hf : Valid d U p f) (h : q ≤ p) : Valid d U q f :=
  fun _ hk _ hw _ hz hu => (hf hk hw hz hu).mono h

theorem Valid.add (hf : Valid d U p f) (hg : Valid d U p g) : Valid d U p (f + g) := by
  intro k hk w hw z hz hu
  rw [Clock.mode_add, Pi.add_apply, w.lin_tested.map_add]
  exact (hf hk hw hz hu).add (hg hk hw hz hu)

theorem Valid.sub (hf : Valid d U p f) (hg : Valid d U p g) : Valid d U p (f - g) := by
  intro k hk w hw z hz hu
  rw [Clock.mode_sub, Pi.sub_apply, w.lin_tested.map_sub]
  exact (hf hk hw hz hu).sub (hg hk hw hz hu)

variable [ClockTheory] {k : Clock i}

private theorem fourier_const (c : KM) (hk : CartInt k) (hk0 : k ≠ 0) :
    fourierCoeffZ (fun _ => c) k = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ¬Price p k := not_forall.mp (mt zero_of_price hk0)
  have h : UniformZ (-p) (fun _ : Clock i × K => c) :=
    ⟨.const _, fun _ => .const _⟩
  exact congrFun
    ((Clock.band_of_uniform h (fun _ _ _ _ => rfl)).spectrum k hk (by
      simpa only [Set.mem_ofPred_eq, neg_neg])) 0

theorem mode_osc (hd : d.Safe) (f : MP i) (hk : d.plan.Has k) :
    Clock.mode (Clock.osc f) k = Clock.mode f k := by
  have ne : k ≠ 0 := by rintro rfl; exact hd.dc hk.2
  funext x
  simpa only [fourier_const _ hk.int ne, sub_zero] using!
    fourierCoeffZ_sub (fun t => f (t, x)) (fun _ => Clock.mean f x) k

theorem Valid.osc (hf : Valid d U p f) (hd : d.Safe) : Valid d U p (Clock.osc f) := by
  intro k hk w hw z hz hu
  rw [mode_osc hd _ hk]
  exact hf hk hw hz hu

end Valid

/-- Width and costs through the chamber; no closure of the chamber under
all moves is needed for these tests. -/
structure Open (d : Dock i) (U : Set K4) (c : ℝ) : Prop where
  cost : 0 ≤ c
  entropy (x) : x ∈ U → Clock.Weight (d.plan.here x) c
  checks (k) : d.plan.Has k → ∀ w ∈ d.plan.windows k,
    w.Bounds c ∧ w.Wide (w.S ∩ w.chart ⁻¹' U)

variable {p c : ℝ} {f g : MP i}

theorem open_of_solid {ε} (h : d.Solid U c ε) : Open d U c where
  cost := h.cost
  entropy := h.entropy
  checks k hk w hw := ⟨(h.checks k hk w hw).1, (h.checks k hk w hw).2.2.1⟩

theorem Valid.tested (hf : Valid d U p f) (hd : d.Safe) (h : Open d U c) :
    d.plan.Tested U c f p where
  cost := h.cost
  entropy := h.entropy
  cover x hx k hk _ := by
    obtain ⟨w, hw, z, hz, rfl⟩ := hd.calibrated.cover k hk.1 x hk.2
    have ok := h.checks k hk.1 w hw
    exact ⟨w, hw, ok.1, _, Set.inter_subset_left, fun _ hu => hu.2,
      ok.2, ⟨z, ⟨hz, hx⟩, rfl⟩, fun _ hz _ => hf hk.1 hw hz.1 hz.2⟩

theorem fee_le {w : Window} (hw : w.Good) (hb : w.Bounds c) : w.fee ≤ c := by
  apply le_trans _ hb.speed
  have := hw.speed
  unfold Axis.Window.slack at this
  split at this <;> linarith only [hw.fee, hw.rate, this]

theorem valid_price [ClockTheory] [Booster] (hd : d.Safe) (h : Open d U c)
    (hf : Lifts f) (hp : Raw.Above U (p + 104 * c) f) : Valid d U p f := by
  intro k hk w hw z hz hu
  have good := hd.calibrated.good k hk w hw
  have hb := (h.checks k hk w hw).1
  have pf := Clock.price_mode hf (fun θ => hp (θ, w.chart z) hu) k
  have hF : Price (p + 4 * c) (w.F (Clock.mode f k) z) := by
    apply Booster.price_F good hb (D := {z}) (Set.singleton_subset_iff.mpr hz)
    · rintro _ rfl
      exact pf.mono (by linarith only)
    · simp
  have hfee : Pin.Fulcrum.Paid ⟨w.p z, w.v z⟩ w.fee :=
    ⟨good.fee.le, good.light_p z hz, good.light_v z hz⟩
  exact (hfee.test hF).mono (by linarith only [fee_le good hb])

section Ticket

variable {w : Window} {z : K4}

private theorem price_pair {x y : KM} {p q : ℝ} (hx : Price p x) (hy : Price q y) :
    Price (p + q) (EE.pair x y) :=
  Price.sum fun i _ => Price.sum fun j _ => (hx i j).mul (hy i j)

theorem price_ticket [SW.Theory] (hw : w.Good) (hz : z ∈ w.S) (hs : w.secular = true) {f : MF}
    (hp : Price p (w.tested f z)) : Price (p - w.fee) (ticket w z f) := by
  intro j
  have cut : SW.cut (w.p z) (w.v z) (w.h z j) = _ :=
    SW.Theory.cut_slice _ ((hw.frame hs z hz).tt j).slice
  dsimp only [ticket]
  rw [← cut, SW.Theory.pair_cut]
  exact (price_pair (hw.light_h hs z hz j) hp).mono (by linarith only)

theorem ticket_linear (w : Window) (z : K4) : IsLinearMap KC (ticket w z) where
  map_add f g := by
    funext j
    simp only [ticket, w.lin_F.map_add, Pi.add_apply, (SW.lin_pair _).map_add]
  map_smul ξ f := by
    funext j
    simp only [ticket, w.lin_F.map_smul, Pi.smul_apply, (SW.lin_pair _).map_smul]

end Ticket

/-! ## Feedback test

It suffices to have a cleared seed after adjustment by retained modes.
-/

/-- One calibrated increment. `f` is an increment in the full density. -/
structure Increment (d : Dock i) (U : Set K4) (t : Ret) (f : MP i) : Prop where
  density : d.plan.Basic (Clock.osc f)
  found : ∃ y s r, d.plan.Basic y ∧ d.plan.Sliced y ∧ Pure d U s ∧ d.plan.Basic r ∧
    y - (d.horn.ops.C y - d.horn.ops.T (Clock.osc f)) = s + (d.buzz t).play r

variable {t : Ret}

theorem increment [Axis.Theory] (hd : d.Safe)
    {y seed s} (hy : d.plan.Basic y) (hys : d.plan.Sliced y)
    (hf : d.plan.Basic (Clock.osc f))
    (hfix : y = seed + (d.ops t).C y - (d.ops t).T (Clock.osc f))
    (hs : Pure d U s) (hb : d.plan.Basic (seed - s))
    (hbuzz : d.trim t (seed - s) = 0) : Increment d U t f := by
  have a := hd.calibrated.C_response hy
  have b := hd.calibrated.T_response hf
  refine ⟨hf, y, s, _, hy, hys, hs, hb.sub (a.1.sub b.1), ?_⟩
  have lin := Kernel.play_linear (hd.buzz t).linear
  rw [lin.map_sub _ (_ - _), lin.map_sub (d.horn.ops.C y)]
  unfold Dock.trim at hbuzz
  rw [← sub_eq_zero.mp hbuzz]
  nth_rewrite 1 [hfix]
  dsimp only [Dock.ops, Dock.trim]
  abel

theorem increment_pure [Axis.Theory] (hd : d.Safe)
    {y s} (hy : d.plan.Basic y) (hys : d.plan.Sliced y)
    (hf : d.plan.Basic (Clock.osc f))
    (hfix : y = s + (d.ops t).C y - (d.ops t).T (Clock.osc f))
    (hs : Pure d U s) : Increment d U t f := by
  apply increment hd hy hys hf hfix hs
  · rw [sub_self, ← sub_self y]
    exact hy.sub hy
  · rw [sub_self, (hd.linear_trim t).map_zero]

section
variable [Axis.Theory] [Booster] [GraftTheory] [ClockTheory]

namespace Increment

/-- Off the retained modes we have exact calibration through. -/
theorem tested_free (h : Increment d U t f) (hd : d.Safe)
    {k} (hk : d.plan.Has k) {w} (hw : w ∈ d.plan.windows k) {z} (hz : z ∈ w.S)
    (hu : w.chart z ∈ U) (free : ¬ Held d t k) :
    w.tested (Clock.mode f k) z = 0 := by
  obtain ⟨y, s, r, hy, hys, hs, hr, eq⟩ := h.found
  rw [← mode_osc hd _ hk]
  have cal := hd.calibrated
  have fb := congrArg (fun a => Clock.mode a k) eq
  have zero : d.buzz t k = 0 := not_not.mp free
  rw [Clock.mode_sub, Clock.mode_add, Pi.sub_apply, Pi.add_apply, hd.mode_buzz t hr hk.int,
    zero, Pi.zero_apply, add_zero] at fb
  exact Booster.tested_zero (cal.good k hk w hw)
    (cal.response hy h.density hk hw) (hys k hk w hw)
    (ClockTheory.lifts_mode h.density.lifts k)
    (sub_eq_iff_eq_add.mp fb) hz (hs hk hw hz hu)

theorem valid_full (h : Increment d U .full f) (hd : d.Safe) (p : ℝ) : Valid d U p f := by
  intro k hk w hw z hz hu
  have free : ¬Held d .full k := fun h => h (by rw [hd.full]; rfl)
  rw [h.tested_free hd hk hw hz hu free]
  exact .zero

/-- Typically during late steps the retained modes of changes are absent. -/
theorem valid_absent (h : Increment d U t f) (hd : d.Safe)
    (ha : Across d U fun k w z => Held d t k → Clock.mode f k (w.chart z) = 0)
    (p : ℝ) : Valid d U p f := by
  intro k hk w hw z hz hu
  by_cases hld : Held d t k
  · rw [Window.tested, Window.F, ha hk hw hz hu hld,
      mul_zero, zero_mul, smul_zero, (SW.lin_test _ _).map_zero]
    exact .zero
  rw [h.tested_free hd hk hw hz hu hld]
  exact .zero

/-- Retained modes still see the complementary block. -/
theorem principal (h : Increment d U t f) (hd : d.Safe) (htt : TTOnly d U t)
    {k} (hk : d.plan.Has k) {w} (hw : w ∈ d.plan.windows k) {z} (hz : z ∈ w.S)
    (hu : w.chart z ∈ U) (held : Held d t k) :
    w.principal (Clock.mode f k) z = 0 := by
  obtain ⟨y, s, r, hy, hys, hs, hr, eq⟩ := h.found
  rw [← mode_osc hd _ hk]
  have cal := hd.calibrated
  have good := cal.good k hk w hw
  have clean := hs hk hw hz hu
  have fb := congrArg (fun a => Clock.mode a k) eq
  rw [Clock.mode_sub, Clock.mode_add, Pi.sub_apply, Pi.add_apply,
    hd.mode_buzz t hr hk.int] at fb
  rw [Booster.principal_eq good (cal.response hy h.density hk hw)
      (hys k hk w hw) (sub_eq_iff_eq_add.mp fb) hz clean.taper,
    w.lin_rest.map_add, Pi.add_apply, clean.rest, zero_add]
  have e := congrArg (w.project z)
    ((htt hk hw hz hu held).2 (Clock.mode r k))
  rw [← Window.rest_eq, w.lin_rest.map_sub, Pi.sub_apply, Window.rest_eq (y := Clock.mode r k),
    good.project_project hz] at e
  exact sub_eq_self.mp e

/-- The wall validation step for extinguishing G.
We only need TT readings in the held modes. -/
theorem extinguish [SW.Theory]
    (h : Increment d U .wall (f - g)) (hd : d.Safe) (hw : Open d U c) (htt : TTOnly d U .wall)
    (hg : Valid d U (p + 4 * c) g) (read : Heard d U (p + 4 * c) g f) :
    Valid d U p f := by
  suffices hv : Valid d U p (f - g) by
    rw [← sub_add_cancel f g]
    exact hv.add (hg.mono (by linarith only [hw.cost]))
  intro k hk w hkw z hz hu
  by_cases held : Held d .wall k
  swap
  · rw [h.tested_free hd hk hkw hz hu held]
    exact .zero
  have good := hd.calibrated.good k hk w hkw
  have fee := fee_le good (hw.checks k hk w hkw).1
  have sec := (htt hk hkw hz hu held).1
  have old : Price (p + 3 * w.fee) (ticket w z (Clock.mode g k)) :=
    (price_ticket good hz sec (hg hk hkw hz hu)).mono (by linarith only [fee])
  obtain ⟨ξ, hξ, ht⟩ := read hk hkw hz hu held
  rw [(ticket_linear _ _).map_sub, (ticket_linear _ _).map_smul] at ht
  have new : Price (p + 3 * w.fee) (ticket w z (Clock.mode f k)) := by
    rw [← sub_add_cancel (ticket w z (Clock.mode f k)) (ξ • ticket w z (Clock.mode g k))]
    exact (ht.mono (by linarith only [fee, hw.cost])).add
      ((hξ.smul old).mono (by rw [zero_add]))
  have diff : Price (p + 3 * w.fee) (ticket w z (Clock.mode (f - g) k)) := by
    rw [Clock.mode_sub, Pi.sub_apply, (ticket_linear _ _).map_sub]
    exact new.sub old
  exact (good.price_tested_of_principal hz
    (h.principal hd htt hk hkw hz hu held) (fun _ j => diff j)).mono
      (by rw [add_sub_cancel_right])

end Increment
end

namespace Pure

theorem add (hf : Pure d U f) (hg : Pure d U g) : Pure d U (f + g) := by
  intro k hk w hw z hz hu
  have a := hf hk hw hz hu
  have b := hg hk hw hz hu
  rw [Clock.mode_add, Pi.add_apply]
  refine ⟨a.taper, ?_, fun hs hr => ?_, fun hs r hr => ?_⟩
  · rw [w.lin_rest.map_add, Pi.add_apply, a.rest, b.rest, add_zero]
  · rw [w.lin_label.map_add, Pi.add_apply, a.socket hs hr, b.socket hs hr, add_zero]
  · rw [w.lin_label.map_add]
    have ra := a.along hs r hr
    exact ⟨ra.1, by simpa only [add_zero] using! ra.2.add (b.along hs r hr).2⟩

theorem smul (hf : Pure d U f) (ξ : KC) : Pure d U (ξ • f) := by
  intro k hk w hw z hz hu
  have a := hf hk hw hz hu
  rw [Clock.mode_smul, Pi.smul_apply]
  refine ⟨a.taper, ?_, fun hs hr => ?_, fun hs r hr => ?_⟩
  · rw [w.lin_rest.map_smul, Pi.smul_apply, a.rest, smul_zero]
  · rw [w.lin_label.map_smul, Pi.smul_apply, a.socket hs hr, smul_zero]
  · rw [w.lin_label.map_smul]
    have ra := a.along hs r hr
    let L : SW.Lane KC →ₗ[K] SW.Lane KC := ξ • LinearMap.id
    exact ⟨ra.1, by simpa only [map_zero] using! ra.2.linear L⟩

theorem neg (hf : Pure d U f) : Pure d U (-f) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

theorem sub (hf : Pure d U f) (hg : Pure d U g) : Pure d U (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {J : Type} (h0 : Pure d U 0) (s : Finset J) (f : J → MP i)
    (h : ∀ j ∈ s, Pure d U (f j)) : Pure d U (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => add) h0 h

end Pure

/-! ## Passing recovery

At an edit we only need recovery at the incumbent. We can make a
one-element Raw layer to see this, with only the actual fields.
-/

open Raw

theorem mean_symm (hf : ∀ z, (f z).IsSymm) (x) : (Clock.mean f x).IsSymm := by
  let L : KM →ₗ[K] KM := Matrix.transposeLinearEquiv _ _ _ _ |>.toLinearMap
  have eq : (fun z => L (f z)) = f := funext hf
  change L (Clock.mean f x) = _
  rw [← Clock.mean_map (fun _ => L) f, eq]

theorem mean_above [RawTheory] (hl : Lifts f) (hf : Above U p f) :
    PriceOn U p (Clock.mean f) :=
  fun x hx => Raw.clockMean_price (hl.comp (.pair .id (.const x)) (fun _ _ => trivial))
    (fun θ => hf (θ, x) hx)

/-- Recovery credentials. `e` target, `c` cost, `r` gain. -/
structure Recovery (d : Dock i) (U : Set K4) (e c r : ℝ) (g : MF)
    (y f : MP i) : Prop where
  safe : d.Safe
  widths : Open d U c
  test : Valid d U e f
  regularY : ∃ w, UniformZ w y
  regularF : ∃ w, UniformZ w f
  meanY : Clock.mean y = 0
  bound : ∃ q, Above U q f
  symmF (z) : (f z).IsSymm
  fine : d.plan.FineM (Clock.osc f)
  background : d.plan.Background g
  gain : 300 * c < r
  gamma (θ) : PriceOn U r (Raw.gamma (g + freeze y θ) - Raw.gamma g)
  prior (θ) {p} : PriceOn U p (freeze f θ) →
    PriceOn U (min e (p + r)) (Raw.div (g + freeze y θ) (freeze f θ))

namespace Recovery

private def step (g : MF) (y f : MP i) : Step i :=
  ⟨fun a b c => a = g ∧ b = y ∧ c = Clock.osc f, fun _ _ _ _ => True⟩

private def prev (g : MF) (y f : MP i) (θ : Clock i) : Layer :=
  fun a b _ => a = g + freeze y θ ∧ b = freeze f θ

variable {e r : ℝ} {x : MF} {y : MP i} (h : Recovery d U e c r x y f)
include h

private theorem pass :
    Pass (step x y f) (prev x y f) x (Clock.mean f) 0 y f 0 :=
  ⟨h.regularY, h.regularF, h.meanY, rfl, ⟨rfl, rfl, rfl⟩, trivial, fun _ => ⟨rfl, rfl⟩⟩

private theorem prev_rec (θ) : Layer.Rec (prev x y f θ) U e r :=
  by rintro _ _ _ _ ⟨rfl, rfl⟩; exact h.prior θ

variable [RawTheory] [Axis.Theory] [ClockTheory]

private theorem step_rec : Step.Rec (step x y f) U e r (300 * c) := by
  have bnd : ∃ p, Above U p (Clock.osc f) := by
    obtain ⟨w, hw⟩ := h.regularF
    obtain ⟨p, hp⟩ := h.bound
    exact ⟨p, hp.sub (mean_above hw.lifts hp).inert⟩
  refine ⟨h.gain, ?_, by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact bnd,
    by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact h.gamma⟩
  rintro _ _ _ p ⟨rfl, rfl, rfl⟩ hp divH
  have sym (z) : (Clock.osc f z).IsSymm :=
    (h.symmF z).sub (mean_symm h.symmF z.2)
  exact h.safe.calibrated.recover_tested h.background h.fine sym bnd
    ((h.test.mono hp).osc h.safe |>.tested h.safe h.widths) divH

/-- Divergence estimate for the mean. -/
theorem div_mean (hp : PriceOn U p (Clock.mean f)) :
    PriceOn U (min e (p + r)) (Raw.div x (Clock.mean f)) :=
  RawTheory.rec_more h.step_rec h.prev_rec ⟨_, _, _, h.pass⟩ hp

/-- Full density estimate from mean price. -/
theorem full (hp : PriceOn U p (Clock.mean f)) :
    Above U (min p (e - 300 * c)) f :=
  RawTheory.price_A h.pass h.step_rec h.prev_rec hp

end Recovery

/-! ## Retained seed algebra -/

/-- Seed corresponding to the given field/density. -/
def seed (d : Dock i) (t : Ret) (y f : MP i) : MP i :=
  y - (d.ops t).C y + (d.ops t).T (Clock.osc f)

section
variable {y s : MP i}

theorem seed_eq_iff :
    seed d t y f = s ↔ y = s + (d.ops t).C y - (d.ops t).T (Clock.osc f) := by
  rw [seed, ← add_sub_right_comm, sub_eq_iff_eq_add, ← eq_sub_iff_add_eq]

theorem seed_sub (hd : d.Safe) (x y f g : MP i) :
    seed d t (x - y) (f - g) = seed d t x f - seed d t y g := by
  rw [seed, (hd.linearC t).map_sub, Clock.osc_sub, (hd.linearT t).map_sub, seed, seed]
  abel

theorem seed_trim (hd : d.Safe) (t : Ret) (y f : MP i) :
    seed d t y f = d.trim t (seed d .full y f) + (d.buzz t).play y := by
  rw [seed, seed, hd.ops_full, (hd.linear_trim t).map_add, (hd.linear_trim t).map_sub,
    (show d.trim t y = _ from Dock.trim.eq_def ..), Dock.ops]
  dsimp only
  abel

variable [Axis.Theory] [GraftTheory]

theorem basic_seed (hd : d.Safe) (hy : d.plan.Basic y) (hf : d.plan.Basic (Clock.osc f)) :
    d.plan.Basic (seed d t y f) :=
  (hy.sub (hd.C_response _ hy).1).add (hd.T_response _ hf).1

theorem buzz_seed (hd : d.Safe) (hy : d.plan.Basic y) (hf : d.plan.Basic (Clock.osc f)) :
    (d.buzz t).play (seed d t y f) = (d.buzz t).play y := by
  have lin := Kernel.play_linear (hd.buzz t).linear
  rw [seed, lin.map_add, lin.map_sub, Dock.ops]
  dsimp only
  rw [hd.buzz_trim t (hd.calibrated.C_response hy).1,
      hd.buzz_trim t (hd.calibrated.T_response hf).1, sub_zero, add_zero]

end

section Buzz

variable [GraftTheory] (hd : d.Safe) (hf : d.plan.Basic f)
include hd hf

theorem buzz_buzz (t) :
    (d.buzz t).play ((d.buzz t).play f) = (d.buzz t).play f := by
  have h := hd.buzz_trim t hf
  rw [Dock.trim, (Kernel.play_linear (hd.buzz t).linear).map_sub, sub_eq_zero] at h
  exact h.symm

theorem trim_buzz (t) : d.trim t ((d.buzz t).play f) = 0 :=
  sub_eq_zero.mpr (buzz_buzz hd hf _).symm

theorem mode_buzz_zero {k} (hk : CartInt k) (hk' : ¬ Held d t k) :
    Clock.mode ((d.buzz t).play f) k = 0 := by
  have h : d.buzz t k = 0 := not_not.mp hk'
  rw [hd.mode_buzz t hf hk, h, Pi.zero_apply]

theorem buzz_zero [ClockTheory]
    (h : ∀ k, d.plan.Has k → Held d t k → Clock.mode f k = 0) :
    (d.buzz t).play f = 0 := by
  have a := hd.basic_buzz t hf
  have z : d.plan.Basic 0 := .zero
  apply Clock.ext_mode a.lifts a.periodic z.lifts z.periodic
  intro k hk
  rw [Clock.mode_zero, Pi.zero_apply]
  by_cases hs : k ∈ d.plan.range
  · by_cases hh : Held d t k
    · rw [hd.mode_buzz t hf hk, h k ⟨hk, hs⟩ hh]
      exact ((hd.buzz t).linear k hk).map_zero
    · exact mode_buzz_zero hd hf hk hh
  · exact a.spectrum k hk hs

end Buzz

section Estimates

theorem price_osc [RawTheory] (hl : Lifts f) (hp : Price p f) :
    Price p (Clock.osc f) :=
  hp.sub fun z => mean_above (U := Set.univ) hl (priceOn_of_price hp) z.2 trivial

variable [GraftTheory] [Axis.Theory] {ε : ℝ} (hd : d.Safe) (hs : d.Solid Set.univ c ε)
include hd hs

theorem price_trim (hf : d.plan.Basic f) (hp : Price p f) (t : Ret) :
    Price (p - 300 * c) (d.trim t f) := by
  obtain ⟨Λ, hΛ⟩ := hd.calibrated.nonempty
  have h := hd.contracts hs t Λ hΛ
  apply h.pay
  exact hd.calibrated.trim_wt (hd.stable_all hs) hf (hd.basic_trim _ hf)
    (hd.trimmed _ hf) (h.of_pay (hp.mono (by linarith only)))

theorem price_buzz (hf : d.plan.Basic f) (hp : Price p f) (t : Ret) :
    Price (p - 300 * c) ((d.buzz t).play f) := by
  have h := (hp.mono (show p - 300 * c ≤ p by linarith only [hs.cost])).sub
    (price_trim hd hs hf hp t)
  rwa [Dock.trim, sub_sub_cancel] at h

theorem price_T (hf : d.plan.Basic f) (hp : Price p f) (t : Ret) :
    Price (p - 300 * c) ((d.ops t).T f) := by
  obtain ⟨Λ, hΛ⟩ := hd.calibrated.nonempty
  have h := hd.contracts hs t Λ hΛ
  exact h.pay (h.T hf (hp.mono (by linarith only)))

variable [RawTheory] {g₀ : MF} {w : ℝ} {Λ : KC}
variable (hw : 300 * c ≤ w) (hΛ : Λ ∈ d.plan.Λ) (pl : Price (-w) Λ)
variable (bg : d.plan.Background g₀) (patch : ∀ x, Patch w g₀ x)
include hw hΛ pl bg patch

theorem price_C (hf : d.plan.zone.saneY f) (hwf : UniformZ w f)
    (hp : Price p f) (t : Ret) :
    Price (p - 10001 * w) ((d.ops t).C f) := by
  have h := hd.contracts hs t Λ hΛ
  have a : Price (p - 300 * c + ε) ((d.ops t).C f - (d.ops t).T (lin Λ g₀ f)) :=
    h.pay (h.contract bg hf (h.of_pay (hp.mono (by linarith only))))
  have l : Price (p - 10000 * w) (lin Λ g₀ f) :=
    fun z => Raw.L_price (patch _) pl ((hwf.freeze z.1).hol z.2) (fun x _ => hp (z.1, x))
  have b := price_T hd hs (h.sane bg hf) l t
  rw [← sub_add_cancel ((d.ops t).C f) ((d.ops t).T (lin Λ g₀ f))]
  exact (a.mono (by linarith only [hw, h.cost_nonneg, h.gain_pos])).add
    (b.mono (by linarith only [hw]))

end Estimates

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Assay
