module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Cash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerGold

/-!
# Coupons for marked leading coefficients

An intermediate description of individual leading responses
(ADS bchirp, breact).

* `Coupon.Good`: the single-mode fixed point and seed equations for
  the waves of the metric. Also width properties including peeled
  softness at live poses.
* `Coupon.View.Valid`: the optical homological equations through a
  phase domain.

The relevant metric coefficients are indexed by *proper subsets*, a
consequence of vacuum elimination in this leading degree. In
particular we pay the full density rather than its principal symbol,
use full Poisson brackets, and include the inverse-metric contribution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Pen DSL

variable [Zoom] {s : Staff}

/-! ## Vacuum equations -/

namespace Slip

variable (l : Slip s)

abbrev pool : Finset s.Lane := Finset.univ.filter (fun j => s.batch j = l.book)

variable [Chief]

abbrev device := l.snap.device l.k
abbrev pilot (cm : K) := l.device.hard l.ct cm

/-- Leaf input on one lane and wing, and in total. -/
def strike (cm : K) (i : l.Leaves) (j : s.Lane) (e : Bool) : MP (Fin 23) :=
  l.device.write l.ct cm 0 l.drum l.ink (l.nib i j e) (l.jobs i)

def seed (cm : K) (S : Finset l.Leaves) : MP (Fin 23) :=
  ∑ i, if S = {i} then ∑ j ∈ l.pool, ∑ e, l.strike cm i j e else 0

end Slip

/-- Recover the hard-clock field at one mode from its coefficient. -/
def modulate (h : Label) (f : MF) : MP (Fin 23) :=
  fun z => KC.wave (h.band ⬝ᵥ z.1) • f z.2

namespace Coupon
variable {l : Slip s} (c : Coupon l)

def YMode (cm : K) (S) := modulate (l.label S) (c.y cm S)
def FMode (cm : K) (S) := modulate (l.label S) (c.F cm S)

/-- Properties common to the metric and density coefficients. -/
structure Sealed (l : Slip s) (a : K → Finset l.Leaves → MF) : Prop where
  uniform (S) : ∃ w : ℝ, UniformZ w (fun z : K × K4 => a z.1 S z.2)
  bounded (S) : ∃ p : ℝ, Price p (fun z : K × K4 => a z.1 S z.2)
  periodic (S) : PeriodicZ (fun cm => a cm S)
  symm (cm S x) : (a cm S x).IsSymm
  shows {cm S x} : a cm S x ≠ 0 → l.Shows cm S x
  peel {S} (e i) : Proper S → s.Takes i (l.label S) → ∀ j k,
    l.snap.HPeel l.k e i (l.label S) l.ct (fun cm x => a cm S x j k)

/-- Coupon validity. There are no regularity conditions on the whole ink
here: its use is only via the specified leaf inputs and the support
criterion on the distinguished polarity. -/
structure Good [Chief] : Prop where
  ready : l.snap.Ready l.k
  tests : arity l.solo ≤ l.snap.mill.tests
  background : ∃ w : ℝ, 0 < w ∧ UniformZ w l.venue ∧ ∀ x, Logic.Background w (l.venue x)
  accepts : l.snap.Accepts l.k l.venue
  empty (cm) : c.y cm ∅ = l.venue
  full (cm) : c.y cm Finset.univ = 0
  y : Sealed l c.y
  F : Sealed l c.F
  saneY (cm) {S} : Proper S → (l.pilot cm).zone.saneY (c.YMode cm S)
  saneF (cm) {S} : Proper S → (l.pilot cm).zone.saneF (c.FMode cm S)
  strict (cm) {S} : Proper S → (l.pilot cm).strict (c.FMode cm S)
  fp (cm) {S} : Proper S → c.YMode cm S =
    l.seed cm S + (l.pilot cm).ops.C (c.YMode cm S) - (l.pilot cm).ops.T (c.FMode cm S)

/-! ## Optical equations -/

namespace View
open Set

/-- Common properties at each label. -/
structure Visible (l : Slip s) (Ω : Avg.Port) (S : Finset l.Leaves) (f : K → OH) : Prop where
  well : ∃ w : ℝ, Avg.Well w (Avg.over Ω) (Function.uncurry f)
  bounded : ∃ p : ℝ, ∀ cm, ∀ z ∈ Ω, Price p (f cm z)
  periodic {z} : z ∈ Ω → PeriodicZ (fun cm => f cm z)
  shows {cm z} : z ∈ Ω → f cm z ≠ 0 → l.Shows cm S z.1

/-- The peeled generator. Vary position and absolute mask time along
a peel arc and sample at a phase point traveling along an arc through
the phase domain; the joint phase point is required to stay in a disc
at the entrance width here. -/
def Peel (l : Slip s) (Ω : Avg.Port) (h : Label) (f : K → OH) (e : Bool) (i : s.Lane) : Prop :=
  ∀ (q : Spot), l.snap.live e i q → IntK (l.ct - l.snap.clkT e q) →
    ∀ (r : K → Coord K × K) (z : K → K4 × K4),
      let q' := fun τ => l.snap.retouch e q (r τ).1 (r τ).2
      Arc r →
      MapsTo r delta (disc (l.k.w 101000) (q.a, q.t)) →
      Arc z → z 0 ∈ Ω →
      MapsTo z delta (disc (l.k.w 10) (z 0)) →
      (∀ τ ∈ delta, (z τ).1 = l.snap.hit e (q' τ)) →
      Arc (fun τ => f (l.snap.clkM e (q' τ)) (z τ) / l.snap.rep e i h (q' τ))

/-- Additional validity for the view of the coupon through `Ω`. -/
structure Valid {c} (v : View c) (Ω : Avg.Port) : Prop where
  wide : Avg.Wide (l.k.w 10) Ω
  ham (S) : Visible l Ω S (fun cm => c.ham cm S)
  g (ℓ S) : Visible l Ω S (fun cm => v.g cm ℓ S)
  gain : Visible l Ω Finset.univ v.gain
  peel (ℓ) {S} (e i) : Proper S → s.Takes i (l.label S) →
    Peel l Ω (l.label S) (fun cm => v.g cm ℓ S) e i

  equation (cm ℓ) {S} : Proper S → ∀ z ∈ Ω,
    OpticK.brC (c.ham cm ∅) (v.g cm ℓ S) z =
      -(l.snap.glass.χH z : KC) * v.rhs cm ℓ S z
  tail (cm ℓ S) : S.card ≤ ℓ → EqOn (v.g cm ℓ S) 0 Ω
  full (cm ℓ) : EqOn (v.g cm ℓ Finset.univ) 0 Ω

end View
end Coupon

/-! ## Leaf inputs and the cancellation on a marked leaf -/

namespace Slip
open Finset
variable (l : Slip s)

theorem mem_pool {j} : j ∈ l.pool ↔ s.batch j = l.book :=
  mem_filter.trans (and_iff_right (mem_univ _))

private theorem twist_zero (g : Glyph) (j : s.Lane) (e h) :
    g.twist (0 : Fog s) j e h = 1 := by
  have ht : g.trial (0 : Fog s) j e = 1 := by
    simp [Glyph.trial, Glyph.mark, show (0 : Fog s).trial = 0 from rfl]
  simp [Glyph.twist, Fog.char, ht, show (0 : Fog s).γ = 0 from rfl]

private theorem extra_zero (g : Glyph) (f) (n : Nib s) (p) :
    g.extra f n p 0 = 1 := by simp [Glyph.extra]

private theorem extra_basis (g : Glyph) (f) (n : Nib s) (p t) :
    g.extra f n p (MI.basis t) = g.spot f n p t := by
  rw [Glyph.extra, prod_eq_single t, MI.basis_self, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  · intro t' _ h
    rw [MI.basis_ne h, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  · exact fun h => (h (mem_univ _)).elim

private theorem sign_unit (t : Bool) : (sign t : KC) * sign t = 1 := by
  cases t <;> simp [sign]

theorem tint_if_species {i} (hi : Leaf.species i = 0) (hs : l.solo = false) :
    l.tints i = true := by
  refine (l.tints_iff i).mpr (.inr ?_)
  apply Leaf.injective (neg := l.neg) (hi.trans Leaf.species_zero.symm)
  simp [Leaf.sign, hs]

/-- Program factor, including flare and Legendre. -/
def factor (g : Glyph) (i : l.Leaves) (j : s.Lane) (e : Bool) : KC :=
  if l.tints i then
    let t := Leaf.sign l.neg i
    (if l.solo then 1 else KC.phase ((sign t : K) * g.leg)) *
    g.flare * l.ink j e t g.take
  else 1

def pulse (i : l.Leaves) (j : s.Lane) (e : Bool) : KC :=
  l.drum j e (Leaf.species i) (Leaf.sign l.neg i)

theorem write_eq (g : Glyph) (i) {j} (hj : s.batch j = l.book) (e) :
    g.write 0 (l.nib i j e) l.drum l.ink (l.jobs i) =
    (l.pulse i j e * l.factor g i j e) • g.base := by
  unfold Glyph.write
  apply congrArg (· • g.base)
  let n := l.nib i j e
  let a := (0 : Fog s).angle j g.psi
  rw [Glyph.dial, twist_zero, mul_one, mul_assoc]
  congr 1
  change (if !n.solo && n.i == 0 then KC.wave ((sign n.neg : K) * a) else 1) *
    g.extra 0 n l.ink (l.jobs i) = _
  have hs : n.solo = l.solo := l.solo_lane hj
  rw [hs]
  unfold jobs factor
  by_cases ht : l.tints i = true
  · rw [ite_eq_left ht, extra_basis, ite_eq_left ht]
    unfold Glyph.spot
    rw [hs]
    change (if !l.solo && n.i == 0 then KC.wave ((sign n.neg : K) * a) else 1) *
      (if l.solo then (g.flare : KC) * l.ink j e n.neg g.take
       else (sign n.neg : KC) * g.mark (0 : Fog s) j e l.ink n.neg) =
      (if l.solo then 1 else KC.phase ((sign n.neg : K) * g.leg)) *
        g.flare * l.ink j e n.neg g.take
    cases l.solo
    · have hp : n.i = 0 := l.species_tints ht
      simp only [hp, Bool.not_false, BEq.rfl, Bool.and_self, ite_true, Bool.false_eq_true,
        ite_false, Glyph.mark]
      let z := KC.wave ((sign n.neg : K) * a)
      let z' := KC.wave ((-(sign n.neg : K)) * a)
      have hz : z * z' = 1 := by
        unfold z z'
        rw [← KC.wave_add, neg_mul, add_neg_cancel, KC.wave_zero]
      suffices ∀ u v w p f k : KC, u*v = 1 → w*w = 1 →
          u * (w * (w * p * v * f * k)) = p * f * k from
        this z z' _ _ _ _ hz (sign_unit _)
      intro u v w p f k hv hw
      calc
        _ = u * v * (w*w) * p * f * k := by ac_rfl
        _ = _ := by rw [hv, hw, one_mul, one_mul]
    · simp
  · have he : ¬(!l.solo && n.i == 0) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq]
      exact fun h => ht (l.tint_if_species h.2 h.1)
    rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right he, extra_zero, one_mul]

variable [Chief]

theorem strike_eq (cm i) {j} (hj : s.batch j = l.book) (e z) :
    l.strike cm i j e z =
      let g := l.device.page l.ct cm z.1 z.2 (l.nib i j e)
      (l.pulse i j e * l.factor g i j e) • g.base :=
  write_eq _ _ _ hj _

theorem seed_singleton (cm) (i : l.Leaves) :
    l.seed cm {i} = ∑ j ∈ l.pool, ∑ e, l.strike cm i j e := by simp [seed]

theorem seed_zero (cm) (S) (h : S.card ≠ 1) : l.seed cm S = 0 := by
  apply sum_eq_zero
  exact fun i _ => ite_eq_right fun e => h (by rw [show S = {i} from e, card_singleton])

end Slip

/-! ## Coverage -/

namespace Coupon
variable {l : Slip s} {c : Coupon l} {Ω : Avg.Port} {z : K4 × K4}

/-- A nonzero mask mean came from a nonzero value. -/
theorem mask_ne {B X : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : K → X → B} {x : X}
    (h : Clock.mean (i := Fin 1) (fun z => f (z.1 0) z.2) x ≠ 0) : ∃ cm, f cm x ≠ 0 := by
  by_contra! e
  exact h ((Clock.mean_congr (g := 0) (y := x) (fun _ => e _)).trans
    (congrFun Clock.mean_zero x))

theorem Good.vac_covered [Chief] (h : c.Good) {x} (hne : c.vac x ≠ 0) : l.covered x := by
  obtain ⟨cm,he⟩ := mask_ne (f := fun cm => c.F cm Finset.univ) hne
  exact (h.F.shows he).covered (Finset.mem_univ _)

namespace View.Valid
variable {v : c.View}

theorem bare_covered (h : v.Valid Ω) (hz : z ∈ Ω) (hne : c.bare z ≠ 0) : l.covered z.1 := by
  obtain ⟨cm,he⟩ := mask_ne (f := fun cm => c.ham cm Finset.univ) hne
  exact ((h.ham _).shows hz he).covered (Finset.mem_univ _)

theorem mean_covered (h : v.Valid Ω) (hz : z ∈ Ω) (hne : v.mean z ≠ 0) : l.covered z.1 := by
  obtain ⟨cm,he⟩ := mask_ne (f := v.gain) hne
  exact (h.gain.shows hz he).covered (Finset.mem_univ _)

end View.Valid
end Coupon

/-! ## Reassigning unused ink -/

namespace Slip

variable (l : Slip s)

/-- Keep ink of the distinguished sign in the batch, and both signs
for a muted batch. -/
def Keeps (ink : Ink K KC) : Prop :=
  ∀ j, s.batch j = l.book → ∀ e t, t = l.neg ∨ l.muted = true →
    l.ink j e t = ink j e t

abbrev reink (ink : Ink K KC) : Slip s :=
  { l with ink }

variable {l} {p : Ink K KC}

theorem Keeps.seed [Chief] (h : l.Keeps p) (cm S) :
    (l.reink p).seed cm S = l.seed cm S := by
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun e _ => ?_
  funext z
  have hb := (l.mem_pool).mp hj
  rw [l.strike_eq _ _ hb, (l.reink p).strike_eq _ _ hb]
  unfold reink
  dsimp only [factor]
  by_cases ht : l.tints i = true
  · have hm : Leaf.sign l.neg i = l.neg ∨ l.muted = true := by
      rcases (l.tints_iff _).mp ht with h | rfl
      · exact Or.inr h
      · exact Or.inl (Leaf.sign_zero _)
    rw [h j hb e _ hm]
    rfl
  · have ht' : ¬(l.reink p).tints i = true := ht
    rw [ite_eq_right ht, ite_eq_right ht']
    rfl

theorem Shows.reink {cm S x} (h : l.Shows cm S x) (hp : l.Keeps p) :
    (l.reink p).Shows cm S x where
  present := h.present
  staged := by
    intro ht
    obtain ⟨j,e,hj,hf,hne⟩ := h.staged ht
    rw [hp j hj e _ (.inl rfl)] at hne
    exact ⟨j,e,hj,hf,hne⟩
  covered ht D hg hc := h.covered ht D hg (by
    intro j hj e q hl he hf hn
    rw [hp j hj e _ (.inl rfl)] at hn
    exact hc j hj e q hl he hf hn)

end Slip

namespace Coupon
variable {l : Slip s} {p : Ink K KC} {c : Coupon l}

def reink (c : Coupon l) (p : Ink K KC) : Coupon (l.reink p) :=
  ⟨c.y⟩

theorem reink_y (c : Coupon l) (p : Ink K KC) : (c.reink p).y = c.y := rfl

theorem reink_series (c : Coupon l) (p : Ink K KC) : (c.reink p).series = c.series := rfl

theorem reink_vol (c : Coupon l) (p : Ink K KC) : (c.reink p).vol = c.vol := rfl

theorem reink_F (c : Coupon l) (p : Ink K KC) : (c.reink p).F = c.F := by
  funext cm S
  rw [F, F, reink_vol, reink_series]

theorem reink_vac (c : Coupon l) (p : Ink K KC) : (c.reink p).vac = c.vac := by
  rw [vac, vac, reink_F]

theorem reink_ham (c : Coupon l) (p : Ink K KC) : (c.reink p).ham = c.ham := by
  funext cm S
  rw [ham, ham, reink_series]

theorem reink_bare (c : Coupon l) (p : Ink K KC) : (c.reink p).bare = c.bare := by
  rw [bare, bare, reink_ham]

theorem reink_FMode (c : Coupon l) (p : Ink K KC) : (c.reink p).FMode = c.FMode := by
  funext cm S
  rw [FMode, FMode, reink_F]
  rfl

theorem Sealed.reink {f} (h : Sealed l f) (hp : l.Keeps p) :
    Sealed (l.reink p) f where
  uniform := h.uniform
  bounded := h.bounded
  periodic := h.periodic
  symm := h.symm
  shows hne := (h.shows hne).reink hp
  peel := h.peel

theorem Good.reink [Chief] (h : c.Good) (hp : l.Keeps p) : (c.reink p).Good where
  ready := h.ready
  tests := h.tests
  background := h.background
  accepts := h.accepts
  empty := h.empty
  full := h.full
  y := h.y.reink hp
  F := by rw [reink_F]; exact h.F.reink hp
  saneY := h.saneY
  saneF cm _ hS := by rw [reink_FMode]; exact h.saneF cm hS
  strict cm _ hS := by rw [reink_FMode]; exact h.strict cm hS
  fp cm _ hS := by rw [reink_FMode, hp.seed]; exact h.fp cm hS

namespace View
variable {Ω : Avg.Port} (v : c.View)

def reink (p : Ink K KC) : (c.reink p).View :=
  ⟨v.g⟩

theorem reink_g (p : Ink K KC) : (v.reink p).g = v.g := rfl

theorem reink_diff (p : Ink K KC) : (v.reink p).diff = v.diff := rfl

theorem reink_crossed (p : Ink K KC) : (v.reink p).crossed = v.crossed := by
  funext cm ℓ S
  rw [crossed, crossed, reink_ham, reink_diff]

theorem reink_rhs (p : Ink K KC) : (v.reink p).rhs = v.rhs := by
  funext cm ℓ S
  rw [rhs, rhs, reink_ham, reink_crossed]

theorem reink_gain (p : Ink K KC) : (v.reink p).gain = v.gain := by
  funext cm
  rw [gain, gain, reink_crossed]

theorem reink_mean (p : Ink K KC) : (v.reink p).mean = v.mean := by
  rw [mean, mean, reink_gain]

theorem Visible.reink {S f} (h : Visible l Ω S f) (hp : l.Keeps p) : Visible (l.reink p) Ω S f where
  well := h.well
  bounded := h.bounded
  periodic := h.periodic
  shows hz he := (h.shows hz he).reink hp

theorem Valid.reink {v : c.View} (h : v.Valid Ω) (hp : l.Keeps p) :
    (v.reink p).Valid Ω where
  wide := h.wide
  ham S := by rw [reink_ham]; exact (h.ham S).reink hp
  g ℓ S := (h.g ℓ S).reink hp
  gain := by rw [reink_gain]; exact h.gain.reink hp
  peel := h.peel
  equation cm ℓ _ hS z hz := by rw [reink_ham, reink_rhs]; exact h.equation cm ℓ hS z hz
  tail := h.tail
  full := h.full

end View
end Coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
