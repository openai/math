module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Wrench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Core

/-!
# Improving simultaneous scores in the G correction

Compare ADS `dann`, especially the references to F.C4. The simultaneous
correction there uses long chords for physical adjustments at depth,
a radial solve near the surface, and optical correction throughout the
gliding region. We run that argument here as a lemma for repeated
transactions in pocket coordinates. In the application:

* the tensor being improved is an effective Einstein density;
* the optic is a cone jet discrepancy;
* each `shield` is an update by marked long-chord waves (and soft metric);
* each `scroll` is an update using a single color; `adopt` only changes
  the metric.

The aim is not convergence but to reach a certain (high) price. All
estimates are absolute, around the **current** actor; we track the actual
residuals. We always improve the physical residual first.

Two-ledger trick: on physical errors, keep both

* the global worst case (through a chamber with a rising lower boundary),
* a stronger price at long depths, so that even when reaching down into
  the short strip the price loss in a shield correction won't matter.

This file gives vocabulary including the allowed transaction accuracies.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Play

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Cal ZoomCalc EE.Spot Room.Radial Filter Set

/-- Progress. We yield a little ground in several ways (arena can
expand, region to improve contracts; aperture of activation widens). -/
abbrev Beat := Set.Icc (0:ℝ) 1

inductive Pass
  | deep | shallow

/-- Prices for playing the corrections. -/
structure Stakes where
  /-- Starting score. -/
  low : ℝ
  /-- Score to attain. -/
  high : ℝ
  /-- Cost unit for physical losses. -/
  b : ℝ
  /-- Extra optical budget. -/
  m : ℝ
  /-- Step gain. -/
  step : ℝ

structure Stakes.Ok (c : Stakes) : Prop where
  low : 1000 * c.b ≤ c.low
  le : c.low ≤ c.high
  pos : 0 < c.step
  step : c.step ≤ c.b
  b : 10000 * c.b ≤ c.m

variable [Zoom]

/--
Geometry. `zone` is the arena for play (we do all the regularity
calculations there). We don't assume chambers and rays as such but
need geometric masks for the three physical corrections, a partition
for the optical correction, and precision/region agreements with
the transactions.
-/
structure Stage (ι κ : Type) where
  zone : Set Pt
  w : Beat → Window
  top : K
  /-- Region to improve, long region within it. -/
  watch : Beat → Set Pt
  long : Beat → Set Pt
  deep : Set Pt
  /-- The active height and aperture; outside, we have very
  high precision by comparison with before activation. -/
  hot : Beat → Set Pt
  /-- Where we actually need high accuracy in divergence. -/
  guard : Pass → Beat → Beat → Set Pt
  /-- Allowed support for demands in the one-color transactions `shield`. -/
  lane : Beat → Beat → ι → Set Pt
  /-- Allowed support for `scroll` demands. -/
  route : Beat → Beat → κ → Set Pt
  /-- Allowed support for a short metric adjustment. -/
  edit : Beat → Beat → Set Pt
  /-- Short strip, varying with progress. -/
  strip : Beat → Beat → Strip

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Scalar geometric multiplier in the window. -/
structure Mask (s : Window) where
  val : Pt → K
  reg : s.Reg (fun _ => val)
  pay : ∀ x ∈ s.zone, Price 0 (val x)

namespace Stage

variable (d : Stage ι κ)

/-- Region for high accuracy in the indicated pass; fixed before
that pass begins. -/
def goal : Pass → Beat → Set Pt
  | .deep, _ => d.deep
  | .shallow, v => d.long v

def prior : Pass → Set Pt
  | .deep => ∅
  | .shallow => d.deep

/-- Geometry for the two physical passes on long chords.

`source` cuts off the error density; it equals 1 where needed, except
the prior region (already fixed) or outside of hot. A partition is
only required over this mask, and quiet regions restrict how far
the demand can extend per sector. The additional `hem` allows us to
taper the demand on the low side.
-/
structure Shield (r : Pass) (u v : Beat) where
  guard_sub : d.guard r u v ⊆ d.watch u
  goal_sub : d.goal r v ⊆ d.guard r u v
  source : Mask (d.w u)
  support : ∀ x ∈ d.zone, source.val x ≠ 0 → x ∈ d.long u
  one : ∀ x ∈ d.guard r u v, x ∈ d.hot u → x ∉ d.prior r →
    ∀ᶠ y in hood x, source.val y = 1
  lamp : ι → Mask (d.w u)
  sum : ∀ x ∈ d.zone, source.val x ≠ 0 → ∀ᶠ y in hood x, ∑ i, (lamp i).val y = 1
  quiet : ι → Set Pt
  mute : Partition.Quiet (d.w u) d.top quiet
  off : ∀ i, ∀ x ∈ d.zone, source.val x ≠ 0 → x ∈ quiet i →
    ∀ᶠ y in hood x, (lamp i).val y = 0
  hem : Mask (d.w u)
  plate : ∀ x ∈ d.guard r u v, ∀ᶠ y in hood x, hem.val y = 1
  lane : ∀ i, ∀ x ∈ d.zone, hem.val x ≠ 0 → x ∉ quiet i → x ∈ d.lane u v i

/-- Short strip geometry.

The inlet is at the upper (deep) end. Cross-box inclusion ensures
one can apply window regularity in the short strip. The strip doesn't
need to reach all the way to the bottom (since we raised the lower
boundary) but must cover the future short portion. The radial primitive
is allowed to exit the strip on that low side; it is tapered.
-/
structure Wash (c : Stakes) (u v : Beat) where
  short : (d.strip u v).Short
  normal : (d.strip u v).n = fun _ => Pi.single 2 1
  region : (d.strip u v).zone ⊆ d.watch u
  cross : ∀ U ∈ (d.strip u v).boxes, ∀ a : Sky, ∃ V ∈ (d.w u).tests,
    MapsTo (fun x => (a,x)) U V
  fee : (d.strip u v).fee ∈ Icc c.step c.b
  cover : d.watch v \ d.long v ⊆ (d.strip u v).zone
  source : Mask (d.w u)
  support : ∀ x ∈ d.zone, source.val x ≠ 0 → x ∈ d.watch u
  one : ∀ x ∈ (d.strip u v).zone, x ∈ d.hot u → x ∉ d.long u →
    ∀ᶠ y in hood x, source.val y = 1
  quiet : Set Pt
  stable : ∀ x ∈ quiet, quiet ∈ hood x
  through : ∀ x ∈ d.zone, x ∈ quiet →
    MapsTo (Window.setX x) (uIcc d.top (x 2)) quiet
  off : ∀ x ∈ d.zone, x ∈ quiet → source.val x = 0
  inlet : (d.strip u v).inlet ⊆ quiet
  long : d.long v ⊆ quiet
  hem : Mask (d.w u)
  plate : ∀ x ∈ (d.strip u v).zone, ∀ᶠ y in hood x, hem.val y = 1
  edit : ∀ x ∈ d.zone, hem.val x ≠ 0 → x ∉ quiet → x ∈ d.edit u v

/-- Partition for the optical demands. -/
structure Scroll (u v : Beat) where
  lamp : κ → Mask (d.w u)
  sum : ∀ x ∈ d.watch v, x ∈ d.hot u → ∑ i, (lamp i).val x = 1
  support : ∀ i, ∀ x ∈ d.zone, (lamp i).val x ≠ 0 → x ∈ d.watch u ∩ d.route u v i

structure Ok (c : Stakes) : Prop where
  zone (u) : (d.w u).zone = d.zone
  watch (u) : d.watch u ⊆ d.zone
  long (u) : d.long u ⊆ d.watch u
  deep (u) : d.deep ⊆ d.long u
  watch_anti : Antitone d.watch
  long_anti : Antitone d.long
  slides (u) : (d.w u).Slides d.top
  width (u) : (d.w u).width ≤ c.b / 4
  shield (r) {u v} : u < v → Nonempty (d.Shield r u v)
  wash {u v} : u < v → Nonempty (d.Wash c u v)
  scroll {u v} : u < v → Nonempty (d.Scroll u v)

end Stage

abbrev Ray (ω : Type) := Pt → ω → K
abbrev Tensor := Sky → MF

def Paid {A : Type} [Prices A] (s : Set Pt) (p : ℝ) (f : Sky → Pt → A) : Prop :=
  ∀ a, ∀ x ∈ s, Price p (f a x)

def Localized {A : Type} [Zero A] (d : Stage ι κ) (s : Set Pt) (f : Sky → Pt → A) : Prop :=
  ∀ a, ∀ x ∈ d.zone, x ∉ s → f a x = 0

/-- Canonical bare density in these coordinates. -/
def bare (Λ : K) (g : Tensor) : Tensor :=
  fun a => density Λ (vol (g a)) (g a)

def impulse (s : Strip) (g F : Tensor) : Tensor :=
  fun a => s.impulse (g a) (F a) 0

/-- Scores of interest and background data. -/
structure Game (ω : Type) (A : Type*) where
  /-- Live actors; further changes allowed. -/
  live : Beat → A → Prop
  /-- Current residuals. -/
  error : A → Tensor
  jet : A → Sky → Ray ω
  /-- Soft metric and cosmological constant. -/
  g : A → Tensor
  Λ : K
  /-- Nominal metric used for shielding. -/
  ref : Tensor

namespace Game

variable {ω : Type} {A : Type*} (o : Game ω A) (c : Stakes) (d : Stage ι κ)

/-- Accuracy gain parameter allowed in a shield. -/
def margin (c : Stakes) : Pass → ℝ
  | .deep => 990*c.b
  | .shallow => 500*c.b

def expo (c : Stakes) (q : ℝ) : ℝ := q - 5*c.m

/-- Demand price in a shield. -/
def wage (c : Stakes) (q : ℝ) : Pass → ℝ
  | .deep => q+70*c.b
  | .shallow => q+50*c.b

def ward (c : Stakes) (q : ℝ) (r : Pass) := wage c q r + margin c r

/-- Divergence. -/
def divergence (g F : Tensor) := fun a => divDen (g a) (F a)

/-- Analytical hypotheses on current errors. -/
structure Ready (u : Beat) (a : A) : Prop where
  /-- Chamber regularity, and accuracy outside hot. -/
  reg : (d.w u).Reg (o.error a)
  light : (d.w u).Reg (o.jet a)
  symm : ∀ t, ∀ x ∈ d.zone, (o.error a t x).IsSymm
  cold : Paid (d.watch u \ d.hot u) (c.high + 2000*c.b) (o.error a)
  cold_light : Paid (d.watch u \ d.hot u) c.high (o.jet a)
  /-- Recovery at higher price. -/
  recovery : ∀ q ∈ Icc c.low c.high, Paid (d.watch u) q (o.error a) →
    Paid (d.watch u) (q + 2000*c.b) (divergence o.ref (o.error a)) ∧
    Paid (d.watch u) (q + 2000*c.b) (divergence (o.g a) (o.error a))
  /-- Baseline metric estimates on the short chamber. -/
  lambda (v) : u < v → Price (-(d.strip u v).fee) o.Λ
  sound (v) : u < v → ∀ t, (d.strip u v).Sound (o.g a t)
  impulse_ok (v) : u < v → ∀ q F, Partition.Data (d.w u) q F →
    Partition.Data (d.w u) (q - c.b) (impulse (d.strip u v) (o.g a) F)

/--
Rules for the three kinds of transactions.

* A single shield asks to emit a tensor on the goal (an actor at right
  endpoint `v` receives the update; demand has the regularity at the
  left endpoint `u`). We require high accuracy there and bounds on both
  changes throughout.
* Adopting a metric change acts to high accuracy like a bare metric change.
* A scroll asks to emit jets through the chamber; physical damage is tiny.

Thus multiple demands can be executed after advancing to `v`. In particular
there is no need for a theory about simultaneous transactions.
-/
structure Rules : Prop where
  mono {u v a} : u ≤ v → o.live u a → o.live v a
  ready {u a} : o.live u a → o.Ready c d u a
  wrench (u) : ∃ l, Partition.Easy (d.w u) d.top l o.ref
  shield : ∀ q ∈ Icc c.low c.high, ∀ {r u v} (i : ι), u < v → ∀ {F : Tensor},
    Partition.Data (d.w u) (wage c q r) F →
    Localized d (d.lane u v i) F →
    Paid (d.guard r u v) (ward c q r) (divergence o.ref F) →
    ∀ a, o.live v a → ∃ b, o.live v b ∧
      Paid (d.goal r v) (ward c q r - 10*c.b) (o.error b - o.error a - F) ∧
      Paid d.zone (wage c q r - 10*c.b) (o.error b - o.error a) ∧
      Paid d.zone (expo c q) (o.jet b - o.jet a)
  adopt : ∀ q ∈ Icc c.low c.high, ∀ {u v}, u < v → ∀ {k : Tensor},
    Partition.Data (d.w u) (q - c.b) k →
    Localized d (d.edit u v) k →
    ∀ a, o.live u a → ∃ b, o.live v b ∧
      Paid d.zone (q + 1000*c.b)
        (o.error b - o.error a - (bare o.Λ (o.g a + k) - bare o.Λ (o.g a))) ∧
      Paid d.zone (expo c q) (o.jet b - o.jet a)
  scroll : ∀ q ∈ Icc c.low c.high, ∀ {u v} (i : κ), u < v → ∀ {F : Sky → Ray ω},
    (d.w u).Reg F →
    Paid d.zone (expo c q) F →
    Localized d (d.route u v i) F →
    ∀ a, o.live v a → ∃ b, o.live v b ∧
      Paid d.zone (q + c.m) (o.error b - o.error a) ∧
      Paid d.zone (expo c q + c.step) (o.jet b - o.jet a - F)

/--
Two ledgers. The global score is q; we keep the chamber residual at q,
and the long region buffer. Jet price can lag but the same throughout.
-/
structure Score (u : Beat) (a : A) (q : ℝ) : Prop where
  live : o.live u a
  watch : Paid (d.watch u) q (o.error a)
  long : Paid (d.long u) (q + 80*c.b) (o.error a)
  jet : Paid (d.watch u) (expo c q) (o.jet a)

end Game

namespace Paid

variable {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
  {f g : Sky → Pt → A} {s t : Set Pt} {p q : ℝ}

omit [AddCommGroup A] [PriceGroup A] in
theorem mono (h : Paid s p f) (ht : t ⊆ s) (hq : q ≤ p) : Paid t q f :=
  fun a _ hx => (h a _ (ht hx)).mono hq

theorem add (h : Paid s p f) (k : Paid s p g) : Paid s p (f + g) :=
  fun a x hx => (h a x hx).add (k a x hx)

theorem renew (h : Paid s p f) (k : Paid s p (g - f)) : Paid s p g := by
  simpa only [sub_add_cancel] using k.add h

theorem zero : Paid s p (0 : Sky → Pt → A) := fun _ _ _ => Price.zero

theorem relay {f₁} (h : Paid s p (g - f)) (k : Paid s p (f₁ - g)) : Paid s p (f₁ - f) := by
  simpa only [sub_add_sub_cancel] using k.add h

theorem relay_sub {f₁ e e'} (h : Paid s p (g - f - e)) (k : Paid s p (f₁ - g - e')) :
    Paid s p (f₁ - f - (e + e')) := by
  rw [show f₁ - f - (e + e') = (f₁ - g - e') + (g - f - e) by abel]
  exact k.add h

theorem settle {e} (h : Paid s p (g - f - e)) (k : Paid s p (f + e)) : Paid s p g := by
  simpa only [sub_sub, sub_add_cancel] using h.add k

end Paid

omit [Zoom] in
/-- Execute requests one after another, with additive guarantees. -/
private theorem batch {A : Type*} {E : Type} [AddCommMonoid E] {live : A → Prop}
    {I : Type} [Fintype I] (f : I → E) (P : A → A → E → Prop)
    (refl : ∀ a, P a a 0) (add : ∀ {a b c e e'}, P a b e → P b c e' → P a c (e + e'))
    (solve : ∀ i a, live a → ∃ b, live b ∧ P a b (f i)) (a) (ha : live a) :
    ∃ b, live b ∧ P a b (∑ i, f i) := by
  classical
  induction Finset.univ (α := I) using Finset.induction_on generalizing a with
  | empty => rw [Finset.sum_empty]; exact ⟨_, ha, refl _⟩
  | @insert i s hn ih =>
    obtain ⟨b, hb, h⟩ := solve i a ha
    obtain ⟨c, hc, k⟩ := ih b hb
    rw [Finset.sum_insert hn]
    exact ⟨c, hc, add h k⟩

namespace Mask

variable {s : Window} {F : Tensor} {p : ℝ}

/-- Ask to remove the error under this mask. -/
def cut (m : Mask s) (F : Tensor) : Tensor :=
  fun a x => (-m.val x) • F a x

private theorem negative (m : Mask s) : s.Reg (fun _ y => -m.val y) := by
  simpa only [zero_sub] using (Window.Reg.const (0:K)).sub m.reg

private theorem data (m : Mask s)
    (hr : s.Reg F) (hs : ∀ a, ∀ x ∈ s.zone, (F a x).IsSymm)
    (hp : ∀ a, ∀ x ∈ s.zone, m.val x ≠ 0 → Price p (F a x)) :
    Partition.Data s p (m.cut F) where
  reg := m.negative.smul hr
  paid a x hx := by
    dsimp only [cut]
    by_cases h : m.val x = 0
    · rw [h, neg_zero, zero_smul]
      exact .zero
    · simpa only [zero_add] using (m.pay x hx).neg.smul (hp a x hx h)
  symm a x hx := (hs a x hx).smul _

private theorem cancel [Cal.ZoomTheory] [ArcTheory] (m : Mask s) (hr : s.Reg F)
    {a : Sky} {x : Pt} (hx : x ∈ s.zone)
    (h : (∀ᶠ y in hood x, m.val y = 1) ∨
      (Price p (F a x) ∧ Price (p+s.width) (F a x)))
    {g : MF} (hdiv : Price p (divDen g (F a) x)) :
    Price p (F a x + m.cut F a x) ∧ Price p (divDen g (m.cut F a) x) := by
  have hn : nice (fun y => -m.val y) x := ⟨_, m.negative.localHol a hx⟩
  have hb := (m.pay x hx).neg
  constructor
  · rcases h with h | ⟨h,_⟩
    · rw [cut, hood_self h, neg_one_smul, add_neg_cancel]
      exact .zero
    · exact h.add ((hb.smul h).mono (by rw [zero_add]))
  unfold cut
  rw [div_smul _ hn (hr.niceM a hx)]
  refine ((hb.smul hdiv).mono (by rw [zero_add])).add (price_pi_iff.mpr fun i => ?_)
  apply Price.sum
  intro j _
  rcases h with h | ⟨_,h⟩
  · rw [D_congr hn (g := fun _ => -1) (h.mono fun _ hy => congrArg _ hy), D_const, zero_mul]
    exact .zero
  · have hd := m.negative.pay_D (fun _ _ hy => (m.pay _ hy).neg) j a x hx
    exact (hd.mul (price_matrix_iff.mp h j i)).mono (by linarith)

def fringe (m : Mask s) (F : Tensor) : Tensor :=
  fun a x => m.val x • F a x

private theorem fringe_data (m : Mask s) (hf : Partition.Data s p F) {q : ℝ} (hq : q ≤ p) :
    Partition.Data s q (m.fringe F) where
  reg := m.reg.smul hf.reg
  paid a x hx := ((m.pay x hx).smul (hf.paid a x hx)).mono (by rwa [zero_add])
  symm a x hx := (hf.symm a x hx).smul _

end Mask

/-! Locality. -/

private theorem dm_eq {f g : MF} {x : Pt} (e : f =ᶠ[hood x] g) :
    dm f x = dm g x := by
  funext i
  exact Matrix.ext fun j k =>
    difZ_congr (f := fun y => f y j k) (g := fun y => g y j k)
      (e.mono fun _ he => congrArg (fun z : Fr => z j k) he) _

private theorem div_eq {f g : MF} {x : Pt} (e : f =ᶠ[hood x] g) (v : MF) :
    divDen v f x = divDen v g x := by
  rw [divDen, divDen, dm_eq e, of_eventually_nhdsZ e]

private theorem ddm_eq [ZoomTheory] {f g : MF} {x : Pt} (e : f =ᶠ[hood x] g) :
    ddm f x = ddm g x := by
  funext i j
  exact congrFun
    (dm_eq (x := x) (f := fun y => dm f y j) (g := fun y => dm g y j)
      ((hood_hood e).mono fun _ hy => congrFun (dm_eq hy) j)) i

private theorem bare_eq [ZoomTheory] {f g : Tensor} {a} {x : Pt} (e : f a =ᶠ[hood x] g a) (Λ : K) :
    bare Λ f a x = bare Λ g a x := by
  unfold bare density vol
  rw [dm_eq e, ddm_eq e, hood_self e]

namespace Game

variable {ω : Type} {A : Type*}
  {o : Game ω A} {c : Stakes} {d : Stage ι κ}
  (hc : c.Ok) (hd : d.Ok c) (rules : o.Rules c d)
  {a : A} {u v : Beat} {q : ℝ} (hq : q ∈ Icc c.low c.high)

include hc hd rules hq

section Physical

variable [ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
  [GenericAPI.BoundTheory]

/-- One shield pass, all colors. -/
private theorem pass (hu : o.live u a) (huv : u < v) (r : Pass)
    (h : Paid (d.watch u) q (o.error a))
    (hl : Paid (d.long u) (wage c q r + c.b) (o.error a))
    (hp : Paid (d.prior r) (ward c q r + c.b) (o.error a)) :
    ∃ b, o.live v b ∧ Paid (d.goal r v) (ward c q r - 10*c.b) (o.error b) ∧
      Paid d.zone (wage c q r - 10*c.b) (o.error b - o.error a) ∧
      Paid d.zone (expo c q) (o.jet b - o.jet a) := by
  obtain ⟨m⟩ := hd.shield r huv
  obtain ⟨l, easy⟩ := rules.wrench u
  have rd := rules.ready hu
  have pos := hc.pos.trans_le hc.step
  have z := hd.zone u
  have width := hd.width u
  have cost : ward c q r + c.b ≤ q + 2000*c.b := by
    cases r <;> simp only [ward, margin, wage] <;> linarith
  let F := m.source.cut (o.error a)
  have hf : Partition.Data (d.w u) (wage c q r + c.b) F :=
    m.source.data rd.reg (fun t x hx => rd.symm t x (z ▸ hx))
      fun t x hx hn => hl t x (m.support _ (z ▸ hx) hn)
  have cancel t x (hx : x ∈ d.guard r u v) :
      Price (ward c q r) (o.error a t x + F t x) ∧
      Price (ward c q r) (divergence o.ref F t x) := by
    refine m.source.cancel rd.reg (z.symm ▸ hd.watch u (m.guard_sub hx)) ?_
      (((rd.recovery q hq h).1 t x (m.guard_sub hx)).mono (by linarith))
    by_cases ha : x ∈ d.hot u ∧ x ∉ d.prior r
    · exact .inl (m.one x hx ha.1 ha.2)
    · have high : Price (ward c q r + c.b) (o.error a t x) := by
        by_cases hh : x ∈ d.hot u
        · exact hp t x (not_not.mp fun hn => ha ⟨hh,hn⟩)
        exact (rd.cold t x ⟨m.guard_sub hx, hh⟩).mono (by linarith [hq.2])
      exact .inr ⟨high.mono (by linarith), high.mono (by linarith)⟩
  have on {t x} (hne : F t x ≠ 0) : m.source.val x ≠ 0 := by
    intro he
    exact hne (by simp [F, Mask.cut, he])
  obtain ⟨S, hs, hsum, hquiet, hdiv⟩ :=
    Partition.split easy m.mute hf
      ⟨fun i => (m.lamp i).reg, fun i _ => (m.lamp i).pay,
        fun _ x hx h => m.sum x (z ▸ hx) (on h),
        fun i _ x hx h => m.off i x (z ▸ hx) (on h)⟩ (ward c q r)
  let T := fun i => m.hem.fringe (S i)
  have data i : Partition.Data (d.w u) (wage c q r) (T i) :=
    m.hem.fringe_data (hs i) (by linarith)
  have loc i : Localized d (d.lane u v i) (T i) := by
    intro t x hx hn
    dsimp only [T, Mask.fringe]
    by_cases he : m.hem.val x = 0
    · rw [he, zero_smul]
    have hy := not_not.mp (fun h => hn (m.lane i x hx he h))
    rw [hquiet i t x (z.symm ▸ hx) hy, smul_zero]
  have eq i t x (hx : x ∈ d.guard r u v) :
      T i t =ᶠ[hood x] S i t := by
    filter_upwards [m.plate x hx] with y hy
    simp [T, Mask.fringe, hy]
  have div i : Paid (d.guard r u v) (ward c q r) (divergence o.ref (T i)) := by
    intro t x hx
    rw [divergence, div_eq (eq i t x hx)]
    have hmem := z.symm ▸ hd.watch u (m.guard_sub hx)
    have hw := ((m.lamp i).pay x hmem).smul (cancel t x hx).2
    rw [zero_add, divergence] at hw
    simpa only [sub_add_cancel] using (hdiv i t x hmem).add hw
  obtain ⟨b, hb, hit, more⟩ := batch T
    (fun a b Y =>
      Paid (d.goal r v) (ward c q r - 10*c.b) (o.error b - o.error a - Y) ∧
      Paid d.zone (wage c q r - 10*c.b) (o.error b - o.error a) ∧
      Paid d.zone (expo c q) (o.jet b - o.jet a))
    (fun _ => by simp only [sub_self]; exact ⟨.zero,.zero,.zero⟩)
    (fun p q => ⟨p.1.relay_sub q.1, p.2.1.relay q.2.1, p.2.2.relay q.2.2⟩)
    (fun i => rules.shield q hq i huv (data i) (loc i) (div i)) a (rules.mono huv.le hu)
  refine ⟨_, hb, hit.settle ?_, more⟩
  intro t x hx
  have h := m.goal_sub hx
  simp only [Pi.add_apply, Finset.sum_apply, hood_self (eq _ t x h),
    hsum t x (z.symm ▸ hd.watch u (m.guard_sub h))]
  exact (cancel t x h).1.mono (by linarith)

end Physical

end Game

/-! Short physical adjustment -/

section Short

private theorem impulse_zero (s : Strip) (g : Tensor) {F : Tensor} {a x} (h : F a x = 0) :
    impulse s g F a x = 0 := by
  unfold impulse Strip.impulse
  rw [h]
  ext i j
  simp [EE.pair, EE.raise, EE.rev, EE.sym]

open Window

private theorem integral_entry (μ : MeasureZ K) (f : K → Fr) (i j) :
    integralZ μ f i j = integralZ μ (fun x => f x i j) :=
  (congrFun (integralZ_apply μ (fun x i j => f x i j) i) j).trans (integralZ_apply ..)

private theorem prim_stop {b : K} {F : Tensor} {a x}
    (h : ∀ u ∈ uIcc b (x 2), F a (setX x u) = 0) :
    prim b F a x = 0 := by
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  rw [boxZ_set_k]
  exact h

private theorem prim_data [IntegrationTheory] [GenericAPI.BoundTheory]
    {w : Window} {b : K} (hs : w.Slides b) (hl : ∀ x ∈ w.zone, Price 0 (x 2 - b))
    {F : Tensor} {p : ℝ} (hf : Partition.Data w p F) :
    Partition.Data w p (prim b F) where
  reg := hf.reg.primitive hs
  paid := by simpa only [add_zero] using hf.reg.pay_prim hs hf.paid hl
  symm a x hx := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.transpose_apply, prim, integral_entry, integral_entry]
    refine integralZ_congr ?_
    rw [boxZ_set_k]
    exact fun _ hu => (hf.symm a _ (hs.through hx hu)).apply i j

private theorem inlet_jets [ZoomTheory] {f : MF} {x : Pt}
    (h : ∀ᶠ y in hood x, f y = 0) : dm f x = 0 ∧ ddm f x = 0 := by
  have e : f =ᶠ[hood x] fun _ => 0 := h
  rw [dm_eq e, ddm_eq e]
  have hz (y : Pt) : dm (fun _ => 0 : MF) y = 0 := by
    ext i j k
    exact D_const (x := y) i (0:K)
  refine ⟨hz x, ?_⟩
  funext i j
  simp only [ddm, hz, Pi.zero_apply]

private theorem prim2 [IntegrationTheory] {w : Window} {b : K} (hs : w.Slides b)
    {s : Strip} (hn : s.n = fun _ => Pi.single 2 1)
    {h : Tensor} (hr : w.Reg h) {a : Sky} {x} (hx : x ∈ w.zone) :
    s.N (s.N (prim b (prim b h) a)) x = h a x := by
  unfold Strip.N
  rw [hn]
  exact (difZ_congr ((w.mem hx).mono fun _ hy => (hr.primitive hs).D_prim hs a hy)
    (Pi.single 2 1)).trans (hr.D_prim hs a hx)

end Short

namespace Stage.Wash

open Window

variable {c : Stakes} {d : Stage ι κ} {u v : Beat} (m : d.Wash c u v)

include m

omit [Fintype ι] [Fintype κ] in
private theorem reg (hsub : (d.strip u v).zone ⊆ (d.w u).zone)
    {p : ℝ} {F : Tensor} (hf : Partition.Data (d.w u) p F) (a) :
    (d.strip u v).Reg (F a) where
  lifts := (hf.reg.slice a).mono hsub
  hol U hu := by
    obtain ⟨_, h, hm⟩ := m.cross U hu a
    exact (hf.reg.hol h).comp ((Hol.const a).pair .id) hm
  pays := ⟨p, fun y hx => hf.paid a y (hsub hx)⟩

variable [Theory] [ZoomTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

/-- Radial wash from a prescribed correction. -/
private theorem wash (hd : d.Ok c)
    (hl : ∀ x ∈ (d.w u).zone, Price 0 (x 2 - d.top))
    {g F : Tensor} {q : ℝ} {Λ : K}
    (hq : 1000 * (d.strip u v).fee ≤ q)
    (hg : ∀ a, (d.strip u v).Sound (g a)) (hΛ : Price (-(d.strip u v).fee) Λ)
    (hf : Partition.Data (d.w u) q F)
    (hi : Partition.Data (d.w u) (q-c.b) (impulse (d.strip u v) g F))
    (div : Paid (d.strip u v).zone q (Game.divergence g F))
    (off : ∀ a, ∀ x ∈ d.zone, x ∈ m.quiet → F a x = 0) :
    ∃ k, Partition.Data (d.w u) (q-c.b) k ∧ Localized d (d.edit u v) k ∧
      Paid (d.strip u v).zone (q + (d.strip u v).fee)
        (bare Λ (g + k) - bare Λ g - F) ∧
      ∀ a, ∀ x ∈ d.long v, bare Λ (g + k) a x = bare Λ g a x := by
  have hz := hd.zone u
  have hw : (d.strip u v).zone ⊆ (d.w u).zone :=
    hz.symm ▸ m.region.trans (hd.watch u)
  have inlet := m.short.inlet
  have slide := hd.slides u
  have through x (hx : x ∈ d.zone) :=
    (hz ▸ slide.through (hz.symm ▸ hx))
  -- Flux through the strip
  have target a : (d.strip u v).Target q (F a) 0 := by
    have sy := fun y hx => hf.symm a y (hw hx)
    have pay := fun y hx => hf.paid a y (hw hx)
    refine ⟨sy, pay, fun _ _ => Price.zero, flux_improves m.short (hg a) sy
      (m.reg hw hf a) pay
      (fun _ hx => (div a _ hx).mono (sub_le_self _ m.short.base)) ?_⟩
    intro x hx
    rw [Strip.flux, off a x (hz ▸ hw (inlet hx)) (m.inlet hx), Matrix.zero_mulVec]
    exact Price.zero
  -- Double primitive
  let J := impulse (d.strip u v) g F
  let K₀ := prim d.top (prim d.top J)
  have kd : Partition.Data (d.w u) (q-c.b) K₀ :=
    prim_data slide hl (prim_data slide hl hi)
  have hstop a x (hx : x ∈ d.zone) (hy : x ∈ m.quiet) : K₀ a x = 0 := by
    refine prim_stop fun t ht => prim_stop fun r hr => ?_
    have hx' := through x hx ht
    have hy' := m.through x hx hy ht
    exact impulse_zero _ _ (off a _ (through _ hx' hr) (m.through _ hx' hy' hr))
  have mem x (hx : x ∈ d.zone) : d.zone ∈ hood x :=
    hz ▸ (d.w u).mem (hz.symm ▸ hx)
  have germ a x (hx : x ∈ d.zone) (hy : x ∈ m.quiet) : ∀ᶠ y in hood x, K₀ a y = 0 := by
    filter_upwards [mem _ hx, m.stable _ hy] using hstop a
  have solve a : (d.strip u v).Success Λ q (g a) (F a) (K₀ a) := by
    have zero := fun x hx => germ a x (hz ▸ hw (inlet hx)) (m.inlet hx)
    refine succeeds m.short hΛ hq (hg a) (target a)
      ⟨fun _ hx => kd.symm a _ (hw hx), m.reg hw kd a, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have eq : (d.strip u v).N ((d.strip u v).N (K₀ a)) x = J a x :=
        prim2 slide m.normal hi.reg (hw hx)
      rw [Pi.sub_apply, eq]
      change Price _ (_ - J a x)
      rw [sub_self]
      exact .zero
    · intro x hx
      rw [hood_self (zero x hx)]
      exact .zero
    · intro x hx
      rw [(inlet_jets (zero x hx)).1]
      exact .zero
    · intro i j x hx
      simp only [(inlet_jets (zero x hx)).2, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
      exact .zero
  -- Hem to meet the localization constraint
  refine ⟨_, m.hem.fringe_data kd le_rfl, ?_, ?_, ?_⟩
  · intro a x hx hn
    unfold Mask.fringe
    by_cases he : m.hem.val x = 0
    · rw [he, zero_smul]
    have hy := not_not.mp (fun h => hn (m.edit x hx he h))
    rw [hstop a x hx hy, smul_zero]
  · intro a x hx
    have e : (g + m.hem.fringe K₀) a =ᶠ[hood x] (g + K₀) a := by
      filter_upwards [m.plate x hx] with y hy
      simp [Mask.fringe, hy]
    simp only [Pi.sub_apply]
    rw [bare_eq e]
    exact (solve a).accuracy _ hx
  · intro a x hx
    refine bare_eq ?_ _
    filter_upwards [germ a x (hd.watch v (hd.long v hx)) (m.long hx)] with y hy
    simp [Mask.fringe, hy]

end Stage.Wash

namespace Game

variable {ω : Type} {A : Type*}
  {o : Game ω A} {c : Stakes} {d : Stage ι κ}
  (hc : c.Ok) (hd : d.Ok c) (rules : o.Rules c d)
  {a : A} {u v : Beat} {q : ℝ} (hq : q ∈ Icc c.low c.high)

include hc hd rules hq

section Physical

variable [Theory] [ZoomTheory] [ArcTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

/-- Raise the worst short score and retain the long buffer. -/
private theorem finish_short (hu : o.live u a) (huv : u < v)
    (h : Paid (d.watch u) q (o.error a))
    (hl : Paid (d.long u) (q + 200*c.b) (o.error a)) :
    ∃ b, o.live v b ∧ Paid (d.watch v) (q+c.step) (o.error b) ∧
      Paid (d.long v) (q+c.step + 80*c.b) (o.error b) ∧
      Paid d.zone (expo c q) (o.jet b - o.jet a) := by
  obtain ⟨m⟩ := hd.wash huv
  have rd := rules.ready hu
  have z := hd.zone u
  have pos := hc.pos
  have step := hc.step
  let F := m.source.cut (o.error a)
  have hf : Partition.Data (d.w u) q F :=
    m.source.data rd.reg (fun t x hx => rd.symm t x (z ▸ hx))
      fun t x hx hn => h t x (m.support _ (z ▸ hx) hn)
  have cancel t x (hx : x ∈ (d.strip u v).zone) :
      Price (q+c.step) (o.error a t x + F t x) ∧
      Price (q+c.step) (divergence (o.g a) F t x) := by
    have hy := m.region hx
    refine m.source.cancel rd.reg (z.symm ▸ hd.watch u hy) ?_
      (((rd.recovery q hq h).2 t x hy).mono (by linarith))
    by_cases ha : x ∈ d.hot u ∧ x ∉ d.long u
    · exact .inl (m.one x hx ha.1 ha.2)
    · have high : Price (q + 200*c.b) (o.error a t x) := by
        by_cases hh : x ∈ d.hot u
        · exact hl t x (not_not.mp fun hn => ha ⟨hh,hn⟩)
        exact (rd.cold t x ⟨hy, hh⟩).mono (by linarith [hq.2])
      exact .inr ⟨high.mono (by linarith), high.mono (by linarith [hd.width u])⟩
  obtain ⟨_, easy⟩ := rules.wrench u
  obtain ⟨k, kd, ke, fix, still⟩ :=
    m.wash hd (fun _ hx => (easy.size _ hx).mono easy.length_pos.le)
      (by linarith [hq.1, hc.low, m.fee.2]) (rd.sound v huv) (rd.lambda v huv)
      hf (rd.impulse_ok v huv q _ hf)
      (fun t x hx => (cancel t x hx).2.mono (by linarith))
      (by
        intro t x hx hy
        simp [F, Mask.cut, m.off x hx hy])
  obtain ⟨b, hb, lip, cost⟩ := rules.adopt q hq huv kd ke a hu
  have high : Paid (d.long v) (q+c.step + 80*c.b) (o.error b) := by
    refine (lip.mono ((hd.long v).trans (hd.watch v)) (by linarith)).settle ?_
    intro t x hx
    simp only [Pi.add_apply, Pi.sub_apply, still t x hx, sub_self, add_zero]
    exact (hl t x (hd.long_anti huv.le hx)).mono (by linarith)
  have short : Paid (d.strip u v).zone (q+c.step) (o.error b) := by
    refine (lip.mono (m.region.trans (hd.watch u)) (by linarith)).settle ?_
    have sum : Paid _ (q+c.step) _ :=
      (fix.mono .rfl (by linarith [m.fee.1])).add
        (g := o.error a + F) (fun t x hx => (cancel t x hx).1)
    convert sum using 1
    abel
  refine ⟨_, hb, ?_, high, cost⟩
  intro t x hx
  by_cases hlx : x ∈ d.long v
  · exact (high t x hlx).mono (by linarith)
  · exact short t x (m.cover ⟨hx,hlx⟩)

variable [TransferTheory] [FilterTheory]

private theorem physical (start : o.Score c d u a q) (huv : u < v) :
    ∃ b, o.live v b ∧ Paid (d.watch v) (q+c.step) (o.error b) ∧
      Paid (d.long v) (q+c.step + 80*c.b) (o.error b) ∧
      Paid (d.watch v) (expo c q) (o.jet b) := by
  obtain ⟨s, hs, hs'⟩ := exists_between huv
  obtain ⟨t, ht, ht'⟩ := exists_between hs'
  have pos := hc.pos.trans_le hc.step
  obtain ⟨b, hb, deep, pb, cb⟩ := pass hc hd rules hq start.live hs .deep start.watch
    (start.long.mono .rfl (by rw [wage]; linarith)) (fun _ _ hx => hx.elim)
  simp only [Stage.goal, ward, margin, wage] at deep
  rw [wage] at pb
  have hw : Paid (d.watch s) q (o.error b) :=
    (start.watch.mono (hd.watch_anti hs.le) le_rfl).renew (pb.mono (hd.watch s) (by linarith))
  have hm : Paid (d.long s) (wage c q .shallow + c.b) (o.error b) := by
    rw [wage]
    exact (start.long.mono (hd.long_anti hs.le) (by linarith)).renew
      (pb.mono ((hd.long s).trans (hd.watch s)) (by linarith))
  obtain ⟨j, hj, hit, pj, cj⟩ := pass hc hd rules hq hb ht .shallow hw hm
    (deep.mono .rfl (by simp only [ward, wage, margin]; linarith))
  simp only [Stage.goal, ward, margin, wage] at hit
  rw [wage] at pj
  obtain ⟨k, hk, wk, lk, ck⟩ := finish_short hc hd rules hq hj ht'
    ((hw.mono (hd.watch_anti ht.le) le_rfl).renew (pj.mono (hd.watch t) (by linarith)))
    (hit.mono .rfl (by linarith))
  exact ⟨k, hk, wk, lk, (start.jet.mono (hd.watch_anti huv.le) le_rfl).renew
    (((cb.relay cj).relay ck).mono (hd.watch v) le_rfl)⟩

end Physical

variable [Theory] [ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [GenericAPI.BoundTheory] [Finite ω]

/-- Physical then optical correction. -/
private theorem beat (start : o.Score c d u a q) (huv : u < v) :
    ∃ b, o.Score c d v b (q + c.step) := by
  obtain ⟨s, hs, hs'⟩ := exists_between huv
  obtain ⟨b, hb, wb, lb, jb⟩ := physical hc hd rules hq start hs
  obtain ⟨m⟩ := hd.scroll hs'
  have r := rules.ready hb
  have z := hd.zone s
  let F := fun i a x => (-(m.lamp i).val x) • o.jet b a x
  have pay i x hx := (m.lamp i).pay x (show x ∈ _ from z.symm ▸ hx)
  have cost i : Paid d.zone (expo c q) (F i) := by
    intro a x hx
    dsimp only [F]
    by_cases he : (m.lamp i).val x = 0
    · rw [he, neg_zero, zero_smul]
      exact .zero
    simpa only [zero_add] using (pay i x hx).neg.smul (jb a x (m.support i x hx he).1)
  have loc i : Localized d (d.route s v i) (F i) := by
    intro a x hx hn
    have he := not_not.mp fun h => hn (m.support i x hx h).2
    simp [F, he]
  obtain ⟨k, hk, eco, hit⟩ := batch F
    (fun a b Y =>
      Paid d.zone (q+c.m) (o.error b - o.error a) ∧
      Paid d.zone (expo c q + c.step) (o.jet b - o.jet a - Y))
    (fun _ => by simp only [sub_self]; exact ⟨.zero,.zero⟩)
    (fun h k => ⟨h.1.relay k.1, h.2.relay_sub k.2⟩)
    (fun i => rules.scroll q hq i hs' ((m.lamp i).negative.smul r.light) (cost i) (loc i))
    b (rules.mono hs'.le hb)
  have pos := hc.pos
  have step := hc.step
  have big := hc.b
  refine ⟨k, hk, (wb.mono (hd.watch_anti hs'.le) le_rfl).renew
    (eco.mono (hd.watch v) (by linarith)),
    (lb.mono (hd.long_anti hs'.le) le_rfl).renew
      (eco.mono ((hd.long v).trans (hd.watch v)) (by linarith)), ?_⟩
  rw [show expo c (q+c.step) = expo c q + c.step by unfold expo; ring]
  refine (hit.mono (hd.watch v) le_rfl).settle ?_
  intro y x hx
  simp only [Pi.add_apply, Finset.sum_apply, F, ← Finset.sum_smul, Finset.sum_neg_distrib]
  by_cases hh : x ∈ d.hot s
  · rw [m.sum x hx hh, neg_one_smul, add_neg_cancel]
    exact .zero
  · have h : Price (expo c q + c.step) (o.jet b y x) :=
      (r.cold_light y x ⟨hd.watch_anti hs'.le hx, hh⟩).mono (by unfold expo; linarith [hq.2])
    exact h.add (((Price.sum (s := Finset.univ) fun i _ =>
      pay i x (hd.watch v hx)).neg.smul h).mono (by rw [zero_add]))

omit hq

private theorem many {a : A} {u v : Beat} (huv : u < v)
    (n : ℕ) {q : ℝ} (lo : c.low ≤ q)
    (enough : c.high ≤ q + n*c.step) (start : o.Score c d u a q) :
    ∃ b, o.Score c d v b c.high := by
  induction n generalizing a u q
  all_goals
    by_cases h : c.high ≤ q
    · exact ⟨a, rules.mono huv.le start.live, start.watch.mono (hd.watch_anti huv.le) h,
        start.long.mono (hd.long_anti huv.le) (by linarith),
        start.jet.mono (hd.watch_anti huv.le) (by unfold expo; linarith)⟩
    push_cast at enough
  · exact (h (by linarith)).elim
  · rename_i n ih
    obtain ⟨t, ht, ht'⟩ := exists_between huv
    obtain ⟨_, sc⟩ := beat hc hd rules ⟨lo, le_of_not_ge h⟩ start ht
    exact ih ht' (by linarith [hc.pos]) (by linarith) sc

/-- Reach the high score by standard finite play. -/
theorem attain (start : o.Score c d u a c.low) (huv : u < v) :
    ∃ b, o.Score c d v b c.high := by
  obtain ⟨n, h⟩ := exists_nat_gt ((c.high - c.low) / c.step)
  rw [div_lt_iff₀ hc.pos] at h
  exact many hc hd rules huv n le_rfl (by linarith) start

end Game

end

/-! ## A criterion for the short strip in pocket coordinates

We will use variable tangential rates. As the radial coordinate grows,
we can afford slower variation. Constructing the path test with a fourth
power handles this.
-/

open Cal ZoomCalc Room.Radial Set
variable [Zoom]

structure Small (s : Strip) (top : K) : Prop where
  fee : 0 < s.fee
  base : 0 ≤ s.base
  len : s.base + 100000*s.fee ≤ s.len
  inlet : s.inlet ⊆ s.zone
  n : s.n = fun _ => Pi.single 2 1
  c : s.c = fun _ => Pi.single 2 1
  boxes : ∀ U ∈ s.boxes, U ⊆ s.zone
  stable : ∀ U ∈ s.boxes, ∀ x ∈ U, disc s.width x ⊆ U
  tangent : ∀ x ∈ s.zone, ∃ U ∈ s.boxes,
    {y ∈ disc (s.rate x) x | y 2 = x 2} ⊆ U
  start : ∀ x ∈ s.zone, Window.setX x top ∈ s.inlet
  slide : ∀ x ∈ s.zone, MapsTo (Window.setX x) (uIcc top (x 2)) s.zone
  positive : ∀ x ∈ s.zone, 0 < x 2
  size : ∀ x ∈ s.zone, Price s.len (x 2)
  bound : ∀ x ∈ s.zone, x 2 ≤ 2*top
  rate : ∀ x ∈ s.zone, ∃ d, Price d (x 2) ∧ s.rate x + 100000*s.fee ≤ 3*d/4 + s.len/4

variable {s : Strip} {top : K}

private theorem speed {d l : ℝ} {v h z : K}
    (hv : v ∈ Icc 0 1) (hh : |h| ≤ z) (hd : Price d (z * v^4)) (hl : Price l z) :
    Price (max l (3*d/4 + l/4)) (4*v^3 * (-h)) := by
  have hz : 0 ≤ z := (abs_nonneg _).trans hh
  have hv₀ : Price 0 v := Price.one.of_le hv.1 hv.2
  have h₀ : Price l h := hl.of_abs_le (hh.trans (le_abs_self _))
  have hd' : Price d (h * v^4) := hd.of_abs_le (by
    rw [abs_mul, abs_mul, abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _))
  rcases max_choice l (3*d/4+l/4) with q | q <;> rw [q]
  · simpa using ((Price.ofNat 4).mul (hv₀.pow 3)).mul h₀.neg
  · by_contra hn
    obtain ⟨r, hr, low⟩ := not_price_iff.mp hn
    have lo := low.pow 4
    rw [show (4*v^3*(-h))^4 = (4:K)^4 * ((h*v^4)^3 * h) by ring] at lo
    have p := (((Price.ofNat 4).pow 4).mul ((hd'.pow 3).mul h₀)).le lo
    norm_num at p
    linarith

open EE.Spot

theorem Small.short [ZoomTheory] (h : Small s top) : s.Short := by
  let e : Fin 4 → Point := fun i => Pi.single i 1
  have pe (i) : Price 0 (e i) := by
    refine price_pi_iff.mpr fun j => ?_
    rw [show e i j = if j = i then 1 else (0:K) by simp [e, Pi.single_apply]]
    split
    · exact .one
    · exact .zero
  have preg : s.Reg (fun _ => e 2) :=
    ⟨fun _ _ => .const _, .const _, 0, fun _ _ => pe 2⟩
  have pm : s.Pays (-s.fee) (fun _ => e 2) :=
    fun _ _ => (pe 2).mono (neg_nonpos.mpr h.fee.le)
  refine {
    fee := h.fee
    base := h.base
    len := h.len
    inlet := h.inlet
    boxes := h.boxes
    stable := h.stable
    n := h.n.symm ▸ preg
    c := h.c.symm ▸ preg
    normed := by simp [h.n, h.c]
    pay_n := h.n.symm ▸ pm
    pay_c := h.c.symm ▸ pm
    pay_dn := fun x _ => by rw [h.n, dv_const]; exact .zero
    pay_Nc := fun x _ => by rw [Strip.N, h.c, (HasDifZ.const _).difZ]; exact .zero
    test := ?_
    path := ?_
  }
  · intro x hx i
    obtain ⟨U, hu, hbox⟩ := h.tangent x hx
    let r := mon (s.rate x)
    let w := s.tangent x (e i)
    have facts : Price 0 w ∧ w 2 = 0 := by
      simp only [w, Strip.tangent, h.n, h.c, single_dotProduct]

      rw [one_mul]
      refine ⟨(pe i).sub ?_, by simp⟩
      simpa using (price_pi_iff.mp (pe i) 2).smul (pe 2)
    have price : ExactPrice (s.rate x) r := .mon _
    refine ⟨U, hu, fun t => x + t • (r • w), r, price.low, by simp,
      (Arc.const x).add (Arc.id.smul (.const _)), ?_, ?_⟩
    · intro t ht
      refine hbox ⟨?_, by simp [facts.2]⟩
      rw [mem_disc, add_sub_cancel_left]
      simpa using (mem_delta.mp ht).smul_price (price.price.smul facts.1)
    · simpa using (HasDifZ.const (x := (0:K)) (v := 1) x).add
        (HasDifZ.id.smul (.const (r • w)))
  · intro x hx
    let k := top - x 2
    let a (t : K) := x + ((1-t)^4 * k) • e 2
    have eq t : a t = Window.setX x (x 2 + (1-t)^4 * k) := Window.lineX ..
    have unit {t : K} (ht : t ∈ Icc (0:K) 1) : 1-t ∈ Icc (0:K) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have fourth {t : K} (ht : t ∈ Icc (0:K) 1) : (1-t)^4 ∈ Icc (0:K) 1 :=
      ⟨pow_nonneg (unit ht).1 _, pow_le_one₀ (unit ht).1 (unit ht).2⟩
    have stay : MapsTo a (Icc 0 1) s.zone := by
      intro t ht
      rw [eq]
      apply h.slide _ hx

      rw [uIcc_comm]
      rcases le_total 0 k with hk | hk
      · exact Icc_subset_uIcc (show x 2 ≤ _ ∧ _ ≤ top from
          ⟨le_add_of_nonneg_right (mul_nonneg (fourth ht).1 hk),
            by linarith [mul_le_of_le_one_left hk (fourth ht).2]⟩)
      · rw [uIcc_comm]
        refine Icc_subset_uIcc ⟨?_, add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos (fourth ht).1 hk)⟩
        linarith [mul_le_mul_of_nonpos_right (fourth ht).2 hk]
    have f (d : ℕ) : LiftsOn (fun t : K => (1-t)^d) (Icc 0 1) :=
      ((LiftsOn.const 1).sub .id).pow d
    refine ⟨a, fun t => 4*(1-t)^3*(-k),
      (LiftsOn.const x).add (((f 4).mul (.const k)).smul (.const _)),
      ((LiftsOn.const 4).mul (f 3)).mul (.const _), ?_, by simp [a], stay, ?_, ?_⟩
    · simpa [eq, k] using h.start x hx
    · intro t _
      rw [h.n]
      have ht := (HasDifZ.const (x := t) (v := 1) (1:K)).sub .id
      simpa using (HasDifZ.const x).add (((ht.pow 4).mul (.const k)).smul (.const (e 2)))
    · intro t ht
      obtain ⟨d, hd, hr⟩ := h.rate _ (stay ht)
      have ptop : Price s.len top := by
        simpa [Window.setX] using h.size _ (h.inlet (h.start x hx))
      have xpos := h.positive _ hx
      have bound := h.bound _ hx
      have small : |k| ≤ top := abs_le.mpr ⟨by linarith, by linarith⟩

      refine (speed (d := d) (unit ht) small ?_ ptop).mono (max_le_max le_rfl hr)
      apply hd.of_le (mul_nonneg ((abs_nonneg _).trans small) (fourth ht).1)
      rw [eq]
      simp only [Window.setX, ↓reduceIte]
      linarith [mul_le_of_le_one_left xpos.le (fourth ht).2]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Play
