module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Bill
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewReading
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Euler
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Generating a step (Paper V §14.1)

We follow the passive secant equation via Euler balances. The
physical curl has an accurate *secant* step estimate, but reported
vorticity comes with a step estimate for just a *single* history.
To recover what we need:

* Correct the residual secant, subtracting a **long** secant of
  the reports instead of the original one. This costs the length
  floor of the long secant, with polynomial losses, by the
  second-order film comparison. Take the same extension for the
  whole year.
* At one payment point, find an auxiliary velocity for the long
  endpoint: match its effective velocity near the point, if needed
  to price its step. Its secant approximates the true velocity
  secant, again by the second-order comparison.
* The long report secant obeys the passive difference equation
  accurately (step error divided by length). Pay to change the
  secant of time and velocity in that equation back to the true
  one. Now subtract from the physical curl equation.

For active years, the Euler balances here charge stretched
exponential errors per unit time. For late years we need
only a crude polynomial growth rate, but still an inverse-power
correction cost.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes
open StableCascade
open PhysicalCascade
open Prober
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Generator

open Analysis.AsymptoticField Set Metric ReturningProfiles Locking StableCascade.PhysicalCascade.Lens
  StableCascade.PhysicalCascade.Score StableCascade.Calendar Chronicle Euler
open scoped Analysis.VectorCalculus.FastVector

section

variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]
    {i a j : ℕ} {g : GeoBudget} {x : R3}

-- We disable automatic unexpanders on these shorthands (parenthesized RHS).
local notation "M" => (high 951.95 i)
local notation "bufferRadius" => ((big 286 i)⁻¹)

/-! ## Interpolating single-history prices -/

-- Keep the same good-index hypotheses across auxiliary arguments.
variable [Separated p] [Funded i]

section

variable [Stamped i] [Snapshots i] {c : Chronicle}
    (b : c.Book i g) (ha : a ≤ maxAge) (hj : j ≤ K i)
include b ha hj

lemma interp (hx : x ∈ bay i a j 0.04) {B : ℝ}
    (h : ∀ y ∈ closedBall x bufferRadius, ‖c.y a j y‖ ≤ B) :
    JetBoundAt 2 1 1 (c.y a j) x (M * Real.sqrt B) := by
  have hjet : JetBoundOn (2 * 2) 1 bufferRadius (c.y a j) (closedBall x bufferRadius) (pigment i) :=
    fun _ hy => ((b.reading ha hj).bound (bay_buffer hx hy)).mono (by decide) le_rfl (by bank [])
  have hr : 0 < bufferRadius := by bank []
  have w := (hjet.interp_half hr h).scale (a := big 286 i) (by bank [])
  rw [mul_inv_cancel₀ (scalePower_pos ..).ne'] at w
  have hb := (norm_nonneg _).trans (h x (mem_closedBall_self hr.le))
  exact w.weaken (by bank [hb, interpCost_pos 1, interpCost_one_le])

lemma mild (act : a ≤ active) (hx : x ∈ bay i a j 0.11) :
    JetBoundAt 2 1 1 (c.y a j) x (Real.exp (-xFund i)) := by
  refine (interp b ha hj (bay_mono (by norm_num) hx) (B := baseCap .single i)
    (fun y hy => (b.aims ha hj y).mild ha act ?_)).weaken (by bank [])
  change y ∈ bay i a j 0.081
  constructor
  · linarith only [hx.1.trans (near_q (mem_closedBall'.mp hy))]
  · intro h
    have t := time_pockets (i := i) (j := j) h
    have n := Stamped.e.near t t (by rw [sub_self, abs_zero]; bank []) (mem_closedBall_iff_norm.mp hy)
    linarith only [hx.2 h, (abs_le.mp (n.trans Eyelet.pad_le)).2]

lemma deep (act : a ≤ active) (hm : Mature i a j) (hx : 0.665 ≤ Almanac.D i (time i a j) x) :
    JetBoundAt 2 1 1 (c.y a j) x (chilly 0.00295 i) := by
  have hb := bay_of_d hm.after_land (le_trans (by norm_num) hx)
  refine (interp b ha hj (bay_mono (by norm_num) hb) (B := deepCap .single i)
    (fun y hy => (b.aims ha hj y).deepCore ha act hm ?_)).weaken (by bank [])
  have t := time_wakes hm.after_land
  have n := Stamped.d.near t t (by rw [sub_self, abs_zero]; bank []) (mem_closedBall_iff_norm.mp hy)
  change 0.651 ≤ _
  linarith only [hx, (abs_le.mp (n.trans Eyelet.pad_le)).1]

end

/-! ## Mesh costs -/

omit [Calendar] [Almanac] [Markers] [Cinema] in
lemma ample : 16 ≤ M := by bank []

omit [Almanac] [Markers] [Cinema] in
lemma price {s : Spot} (h : Armed i a j s) :
    s.duration ∈ Icc (delta i a j / 2) (2 * delta i a j) :=
  duration_cost h.duration_price (by bank [])

omit [Almanac] [Markers] [Cinema] in
lemma compare {s t : Spot} (h : Armed i a j s) (k : Armed i a j t) :
    ‖s.duration‖ ≤ t.duration * M := by
  pay [ample (i := i), (price h).1, (price h).2, (price k).1, delta_nonneg i a j]

omit [Almanac] [Markers] [Cinema] [Funded i] in
lemma visc_norm (c : Cost i g) : ‖g.ν‖ ≤ M := by rw [c.ν]; bank []

variable [Snapshots i] [Stamped i] [PaidUp i]

/-! ## Two histories with one common film probe -/

abbrev threshold (i a : ℕ) :=
  if a ≤ active then chilly 0.006 i else (high 1001 i)⁻¹

local notation "ε" => (threshold i a)

omit [Calendar] [Almanac] [Markers] [Cinema] [Separated p] [Funded i] [Snapshots i] [Stamped i]
  [PaidUp i] in
lemma ε_pos : 0 < ε := by unfold threshold; split <;> bank []

variable {t : Duet} {P : Sec} {L : ℝ} {f₂ : Film}

local notation "σ" => (t.σ)
local notation "f₀" => (t.c₀.film)
local notation "f₁" => (t.c₁.film)
local notation "films" => (Fork.triple f₀ f₁ f₂)

structure Test (i a : ℕ) (g : GeoBudget) (t : Duet) (P : Sec) (L : ℝ) (f₂ : Film) : Prop where
  pair : t.Pair i g
  age : a ≤ maxAge
  probe : P.Probe t.σ L (threshold i a) (Fork.triple t.c₀.film t.c₁.film f₂)
  screen : P.Screen i (Fork.triple t.c₀.film t.c₁.film f₂)

omit [Snapshots i] [Stamped i] [PaidUp i] in
lemma exists_test (h : t.Pair i g) (b : MovieBond i σ f₁ f₀) (ha : a ≤ maxAge) :
    ∃ P L f₂, Test i a g t P L f₂ := by
  obtain ⟨L, P, f₂, k, s⟩ := b.probe (ε_pos (i := i) (a := a)).le
    (by unfold threshold; split <;> bank [])
  exact ⟨_, _, _, h, ha, k, s⟩

def correctedField (a : ℕ) (t : Duet) (L : ℝ) (f₂ : Film) (j : ℕ) :=
  rise t.σ (curl (t.c₀.u a j)) (curl (t.c₁.u a j)) - rise L (t.c₀.film a j).q (f₂ a j).q

namespace Test

local notation "u₀" => (t.c₀.u a j)
local notation "u₁" => (t.c₁.u a j)
local notation "δu" => (t.du a j)
local notation "δω" => (rise σ (curl u₀) (curl u₁))
local notation "y₀" => (t.c₀.y a j)
local notation "q₀" => (Spot.q (f₀ a j))
local notation "q₁" => (Spot.q (f₁ a j))
local notation "q₂" => (Spot.q (f₂ a j))
local notation "δq" => (rise σ q₀ q₁)
local notation "Δq" => (rise L q₀ q₂)
local notation "z" => (correctedField a t L f₂)

variable (h : Test i a g t P L f₂)
include h

omit [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma roll : Roll i a f₂ := h.screen.roll (.tip .snd) h.age

section

variable (hj : j ≤ K i)
include hj

omit [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma atBase : Reading i g a j f₀ u₀ := h.pair.fst.reading h.age hj
omit [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma atTip : Reading i g a j f₁ u₁ := h.pair.snd.reading h.age hj

omit [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma exposed : Echo.Exposed i a j P (fun b => films b a j) :=
  h.screen.exposed h.age hj

omit [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma Δq_jet : JetBoundOn (m + 1) 1 1 Δq univ (high 949 i) :=
  (h.exposed hj).q.rise_snd h.probe.toShort (scalePower_pos ..).le

omit [Scale] [Calendar] [Almanac] [Markers] [Cinema] [Separated p] [Funded i] [Snapshots i]
  [Stamped i] [PaidUp i] h hj in
lemma dy : t.dy a j = δω - δq := rise_sub ..

omit [Snapshots i] [Stamped i] [PaidUp i] in
lemma residual {Q : Flow} (hq : JetBoundOn (m + 1) 1 1 Q univ (high 949 i)) :
    JetBoundOn 4 1 1 (δω - Q) (arena i a j) M := by
  rw [rise_curl (h.atBase hj).u_safe (h.atTip hj).u_safe]
  refine ((((h.pair.jet h.age hj).order (by decide)).curl zero_lt_one).sub
    ((hq.order (by decide)).subset (subset_univ _))).weaken ?_
  rw [pdCost_unit]; push_cast; bank []

omit [Snapshots i] [Stamped i] [PaidUp i] in
lemma z_jet : JetBoundOn 4 1 1 (z j) (arena i a j) M :=
  h.residual hj (h.Δq_jet hj)

omit [Stamped i] [PaidUp i] in
lemma ready : Imprimatur i a j (t.dy a j) := by
  refine ⟨h.pair.dy_safe h.age hj, ?_⟩
  rw [dy]
  have w := (h.exposed hj).q.rise_fst h.probe.toShort (scalePower_pos ..).le
  exact (h.residual hj w).weaken (by bank [])

omit [Snapshots i] [Stamped i] [PaidUp i] in
lemma correction : ‖z j x - t.dy a j x‖ ≤ corrFee i a := by
  have w : JetBoundAt m 1 1 (δq - Δq) x (ε * high 949 i) :=
    (h.exposed hj).q.rise_probe (h.probe.map (fun f => (f a j).q)) (scalePower_pos ..).le _ trivial
  rw [← Pi.sub_apply, correctedField, dy, sub_sub_sub_cancel_left]
  exact w.norm_le.trans (by unfold threshold corrFee; split <;> bank [])

end

/-! ## Positive step -/

omit [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma length_gap : ‖σ - L‖ ≤ ε := by
  rw [Real.norm_of_nonpos (sub_nonpos.mpr h.probe.pair), neg_sub]
  rcases h.probe.either with e | ⟨e, _⟩
  · exact (sub_le_self L h.probe.pos.le).trans e.le
  · rw [e, sub_self]; exact h.probe.nonneg

omit [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma tip_gap {V : Type*} [AddCommGroup V] [Module ℝ V] (a b c : V) :
    b - c = (σ - L) • rise σ a b + L • (rise σ a b - rise L a c) := by
  rw [sub_smul, smul_sub, rise_scale _ _ _ h.probe.pos.ne',
    rise_scale _ _ _ h.probe.toShort.long_pos.ne']
  abel

section

variable (hp : Positive i j)
include hp

local notation "hj" => (hp.lt.le)
local notation "d₀" => (Knot.duration (Spot.toKnot (f₀ a j)))
local notation "d₁" => (Knot.duration (Spot.toKnot (f₁ a j)))
local notation "d₂" => (Knot.duration (Spot.toKnot (f₂ a j)))
local notation "δd" => (rise σ d₀ d₁)
local notation "Δd" => (rise L d₀ d₂)

omit [Separated p] [Funded i] [Stamped i] [PaidUp i] in
lemma long_armed : Armed i a j (f₂ a j) :=
  Snapshots.armed (h.roll.seen hj)

omit [Separated p] [Funded i] [Stamped i] [PaidUp i] in
lemma pos : 0 < d₁ := (h.atTip hj).rate.duration_pos.mpr hp

omit [Stamped i] [PaidUp i] in
lemma clock :
    ‖δd / d₁‖ ≤ M ∧
    ‖d₁ - d₂‖ ≤ d₁ * ε * M ∧
    ‖δd - Δd‖ ≤ d₁ * ε * M := by
  let B := high 949 i * delta i a j
  have hd := (price (h.atTip hj).rate).1
  have hn : 0 < delta i a j := delta_pos_iff.mpr hp
  have hb : 0 ≤ B := mul_nonneg (scalePower_pos ..).le hn.le
  have bill := (h.exposed hj).duration
  have h1 : ‖δd‖ ≤ B := bill.rise_fst h.probe.toShort hb
  have h2 : ‖δd - Δd‖ ≤ ε * B :=
    bill.rise_probe (h.probe.map (fun f => (f a j).duration)) hb
  refine ⟨?_, ?_, h2.trans ?_⟩
  · bank [hn, hd, h1]
  · rw [h.tip_gap d₀ d₁ d₂]
    bank [hn, hd, h1, h2, h.probe.nonneg, h.probe.unit, h.probe.toShort.long_pos, h.length_gap]
  · bank [hn, hd, h.probe.nonneg]

omit [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma velocity_jets {k : ℕ} (hk : k ≤ 5) (hx : x ∈ arena i a j) :
    JetBoundAt k 1 1 u₀ x M ∧ JetBoundAt k 1 1 u₁ x M ∧ JetBoundAt k 1 1 δu x M :=
  ⟨(((h.atBase hj).u_bound x hx).order (hk.trans (by decide))).weaken (by bank []),
   (((h.atTip hj).u_bound x hx).order (hk.trans (by decide))).weaken (by bank []),
   ((h.pair.jet h.age hj x hx).order (hk.trans (by decide))).weaken (by bank [])⟩

/-! ### The persistent source -/

local notation "forcing" => (drive g.ν (δd / d₁) u₀ δu y₀)

omit [Stamped i] [PaidUp i] in
lemma force_cost {k} (hk : k ≤ 4) {B : ℝ}
    (hx : x ∈ arena i a j) (hy : JetBoundAt (k + 2) 1 1 y₀ x B) :
    JetBoundAt k 1 1 forcing x (M ^ 5 * B) := by
  obtain ⟨j₀, _, ju⟩ := h.velocity_jets hp (Nat.succ_le_succ hk) hx
  exact drive_cost hk ample (visc_norm h.pair.fst.cost) (h.clock hp).1 j₀ ju hy

omit [Stamped i] [PaidUp i] in
lemma force_ready : Imprimatur i a j forcing := by
  refine ⟨drive_safe (h.atBase hj).u_safe (h.pair.du_safe h.age hj)
    (h.pair.fst.y_safe h.age hj), fun x hx => ?_⟩
  exact (h.force_cost hp le_rfl hx (((h.atBase hj).bound hx).order
    (by decide))).weaken (by bank [])

omit [PaidUp i] in
lemma persistent : Source .secant i a j forcing where
  muted := by nofun
  ready := h.force_ready hp
  base act x hx := (h.force_cost hp (Nat.zero_le _) (bay_arena (bay_mono (by norm_num) hx))
    (mild h.pair.fst h.age hj act hx)).norm_le.trans (by bank [])
  deep act hm x hx := by
    have hb := bay_of_d hm.after_land (le_trans (by norm_num) hx)
    exact (h.force_cost hp (Nat.zero_le _) (bay_arena (bay_mono (by norm_num) hb))
      (deep h.pair.fst h.age hj act hm hx)).norm_le.trans (by bank [])

/-! ### Testing the long endpoint

Near a fit point in an active year we must use the endpoint's
effective velocity (tint). We bound the change of velocity secant
there by the corresponding bill on inner velocity: the other
summand (ventilation control) behaves affinely on the secant.
-/

variable [Profile i] [Echo.Equipped i]

omit [Echo.Equipped i] [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma tint_safe : Safe (f₂.tint i a j) := by
  have n := Profile.focus (h.roll.seen hj) hp
  have v := admits_vent i a j (f₂.raw a j)
  exact Safe.add ⟨n.smooth, n.sol⟩ ⟨v.smooth, v.sol⟩

omit [Profile i] [Separated p] [Funded i] [Snapshots i] [Stamped i] [PaidUp i] in
lemma tint_gap (hx : x ∈ cabin i) :
    JetBoundAt 1 1 1 (rise σ ((f₀).tint i a j) ((f₁).tint i a j) -
      rise L ((f₀).tint i a j) (f₂.tint i a j)) x (ε * high 949.1 i) := by
  have ev : rise σ (vent i a j ((f₀).raw a j)) (vent i a j ((f₁).raw a j)) -
      rise L (vent i a j ((f₀).raw a j)) (vent i a j (f₂.raw a j)) = 0 := by
    have e := h.probe.toShort.rise_sub_rise (fun b => vent i a j ((films b).raw a j))
    rw [(h.screen.affine h.age hp.lt).gust hp, smul_zero] at e
    exact e
  unfold Film.tint Spot.fused
  rw [rise_add, rise_add, add_sub_add_comm, ev, add_zero]
  exact ((Echo.Equipped.inner hp (h.exposed hj)).rise_probe
    (h.probe.map (fun f => (f a j).inner i a)) (scalePower_pos ..).le x hx).order (by decide)

variable (hx : x ∈ arena i a j)
include hx

omit [Echo.Equipped i] [PaidUp i] in
lemma actual : PulseTest i a j f₀ u₀ x :=
  (h.atBase hj).exposure hp hx

omit [PaidUp i] in
/-- Test the long endpoint at one point with a surrogate velocity. -/
lemma surrogate :
    ∃ u₂, Safe u₂ ∧ PulseTest i a j f₂ u₂ x ∧
      JetBoundAt 1 1 1 (u₁ - u₂) x (ε * M) ∧
      JetBoundAt 1 1 1 (δu - rise L u₀ u₂) x (ε * M) := by
  have p₀ := h.actual hp hx
  -- It suffices to match velocity secants. Since length also
  -- changes little, the tip velocity itself changes little.
  suffices ∃ u₂, Safe u₂ ∧
      (a ≤ active → x ∈ fit i a j → u₂ =ᶠ[nhds x] f₂.tint i a j) ∧
      JetBoundAt 1 1 1 (δu - rise L u₀ u₂) x (ε * high 949.1 i) by
    obtain ⟨u₂, s, image, gap⟩ := this
    have base : JetBoundAt 1 1 1 δu x (high 951.9 i) :=
      (h.pair.jet h.age hj x hx).order (by decide)
    have jet : JetBoundAt 1 1 1 (u₁ - u₂) x (ε * M) := by
      rw [h.tip_gap u₀ u₁ u₂]
      refine ((base.const_smul (σ - L)).add (gap.const_smul L)).weaken ?_
      bank [h.length_gap, h.probe.unit, h.probe.toShort.long_pos, h.probe.nonneg]
    refine ⟨u₂, s, ⟨hp, h.long_armed hp, p₀.point, ?_, congrFun s.sol x, image⟩, jet,
      gap.weaken (by bank [h.probe.nonneg])⟩
    rw [← sub_sub_cancel u₁ u₂]
    exact ((((h.atTip hj).u_bound x hx).order (by decide)).sub jet).weaken
      (by unfold threshold; split <;> bank [])
  by_cases fitHere : a ≤ active ∧ x ∈ fit i a j
  · obtain ⟨act, fitx⟩ := fitHere
    refine ⟨_, h.tint_safe hp, fun _ _ => Filter.EventuallyEq.rfl,
      (h.tint_gap hp (fit_work fitx).1).congr ?_⟩
    have p₁ := (h.atTip hj).exposure hp hx
    filter_upwards [p₀.image act fitx, p₁.image act fitx] with y e₀ e₁
    simp only [Duet.du, Pi.sub_apply, rise_apply, e₀, e₁]
  · refine ⟨u₀ + L • δu, ((h.atBase hj).u_safe.add ((h.pair.du_safe h.age hj).smul L)),
      fun act fitx => (fitHere ⟨act, fitx⟩).elim, ?_⟩
    rw [rise, add_sub_cancel_left, inv_smul_smul₀ h.probe.toShort.long_pos.ne', sub_self]
    exact JetBoundAt.zero.weaken (mul_nonneg h.probe.nonneg (scalePower_pos ..).le)

/-! ### Differencing the balances -/

local notation "Δq'" => (rise L (Spot.q (f₀ a (j + 1))) (Spot.q (f₂ a (j + 1))))
local notation "δω'" => (rise σ (curl (t.c₀.u a (j + 1))) (curl (t.c₁.u a (j + 1))))

omit hx [Profile i] [Echo.Equipped i] [Separated p] [Funded i] [Stamped i] [PaidUp i] in
lemma long_safe : Safe q₂ :=
  let s := Snapshots.store (h.roll.seen hj)
  ⟨s.smooth, s.sol⟩

omit [Echo.Equipped i] in
lemma long_balance {u₂} (s : Safe u₂) (p₂ : PulseTest i a j f₂ u₂ x) :
    ‖balance g.ν L d₀ d₂ u₀ u₂ q₀ Δq Δq' x‖ ≤ d₁ * (dustFee i a / 4) := by
  have atBase := h.atBase hj
  have atTip := h.atTip hj
  rw [balance_rise atBase.u_safe s atBase.q_safe (h.long_safe hp), rise_apply,
    norm_rise _ _ _ h.probe.toShort.long_pos.le]
  rw [show g.ν = viscosity i from atBase.cost.ν]
  have b₀ := PaidUp.billed atBase.roll (h.actual hp hx)
  have b₂ := PaidUp.billed h.roll p₂
  apply le_trans (b := d₁ * (M ^ 2 * tier i a / ε))
  · pay [b₀, b₂, h.probe.floor, ε_pos (i := i) (a := a), ample (i := i),
      compare atBase.rate atTip.rate, compare p₂.rate atTip.rate, h.pos hp,
      show 0 ≤ tier i a by unfold tier; split <;> bank []]
  · apply mul_le_mul_of_nonneg_left _ (h.pos hp).le
    unfold tier threshold dustFee
    split <;> bank []

lemma report_balance :
    ‖balance g.ν σ d₀ d₁ u₀ u₁ q₀ Δq Δq' x‖ ≤ d₁ * (dustFee i a / 2) := by
  have atBase := h.atBase hj
  have atTip := h.atTip hj
  obtain ⟨u₂, s, p₂, gu, gu'⟩ := h.surrogate hp hx
  obtain ⟨j₀, j₁, ju⟩ := h.velocity_jets hp (k := 1) (by decide) hx
  have gap := balance_gap (Q' := Δq') ample (visc_norm atBase.cost)
    h.probe.nonneg (h.pos hp).le (compare p₂.rate atTip.rate)
    j₀ j₁ ju
    (((atBase.stock.jet x trivial).order (by decide)).weaken (by bank []))
    (((h.Δq_jet hj x trivial).order (by decide)).weaken (by bank []))
    (h.clock hp).2.1 (h.clock hp).2.2 gu gu'
  have err : d₁ * ε * M ^ 8 ≤ d₁ * (dustFee i a / 4) := by
    unfold threshold dustFee; split <;> bank [h.pos hp]
  -- both terms cost a quarter
  rw [← sub_sub_cancel (balance g.ν L d₀ d₂ u₀ u₂ q₀ Δq Δq' x)
    (balance g.ν σ d₀ d₁ u₀ u₁ q₀ Δq Δq' x)]
  exact (norm_sub_le_of_le (h.long_balance hp hx s p₂) (gap.trans err)).trans_eq (by ring)

omit [Profile i] [Echo.Equipped i] [Stamped i] [PaidUp i] in
lemma curl_balance :
    ‖balance g.ν σ d₀ d₁ u₀ u₁ (curl u₀) δω δω' x‖ ≤ d₁ * (dustFee i a / 2) := by
  have s₀ := (h.atBase hj).u_safe
  have s₁ := (h.atTip hj).u_safe
  rw [balance_rise s₀ s₁ s₀.curl s₁.curl]
  exact (h.pair.step h.age hp x hx).trans (by unfold dustFee; split <;> bank [h.pos hp])

lemma residual_balance :
    ‖balance g.ν σ d₀ d₁ u₀ u₁ y₀ (z j) (z (j + 1)) x‖ ≤ d₁ * dustFee i a := by
  have s₀ := (h.atBase hj).u_safe.curl
  have r₀ := (h.atBase hj).q_safe
  change ‖balance g.ν σ d₀ d₁ u₀ u₁ (curl u₀ - q₀) (δω - Δq) (δω' - Δq') x‖ ≤ _
  rw [balance_sub s₀ r₀ (safe_rise s₀ (h.atTip hj).u_safe.curl σ)
    (safe_rise r₀ (h.long_safe hp) L), Pi.sub_apply]
  exact (norm_sub_le_of_le (h.curl_balance hp hx) (h.report_balance hp hx)).trans_eq (by ring)

end

variable [Reserves i] [Profile i] [Echo.Equipped i]

lemma year :
    Corrected .secant i g a f₁ (K i) (t.c₁.u a) (t.dy a) z where
  change hj _ := h.correction hj
  move hj := by
    refine ⟨((h.z_jet hj.le).order (by decide)).weaken (by bank []),
      fun hp => ⟨_, h.persistent hp, fun _ hx => ?_⟩, fun np x _ hx => ?_⟩
    · have b := h.residual_balance hp hx
      rw [balance_drive (h.pos hp).ne'] at b
      exact b
    rw [correctedField, correctedField,
      h.pair.fst.pause h.age hj np, h.pair.snd.pause h.age hj np]
    simp only [Pi.sub_apply, rise_apply, q_paused h.roll hj np hx,
      q_paused (h.pair.fst.roll h.age) hj np hx]

end Test

/-- Regularity and step test through a year, on the secant plan. -/
public lemma generate [Reserves i] [Profile i] [Echo.Equipped i] (p : t.Pair i g)
    (bond : MovieBond i σ f₁ f₀) (ha : a ≤ maxAge) :
    (∀ j ≤ K i, Imprimatur i a j (t.dy a j)) ∧
    (∃ z, Corrected .secant i g a f₁ (K i) (t.c₁.u a) (t.dy a) z) := by
  obtain ⟨_, _, _, h⟩ := exists_test p bond ha
  exact ⟨fun _ => h.ready, _, h.year⟩

end
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Generator
