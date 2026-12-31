module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pit

/-!
# Lane inversion interface

On an E or D wave, solve for a metric and seal amplitudes. The input
is an Einstein-density defect and two transverse boundary amplitudes.
Coordinates, polarization choices and signs matter here.

`Slate` gives linear maps, one for each label on a road. This is
frequency-by-frequency ("lane") work before synthesis of any full
fields. We need the signed leading response of both seal amplitudes,
and some estimates that don't require our particular choice of inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Ext.D.F

open ZoomCalc T.Glide Spool EE
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

namespace Register.Label
variable {r : Register} (ℓ : r.Label)

/-- Nonzero D or E part (hard label). -/
def Hard : Prop := ℓ.D ≠ 0 ∨ ℓ.E ≠ 0

/-- Singleton D support. -/
def Single : Prop := ∃ l k, k ≠ 0 ∧ ℓ.D = Finsupp.single l k

def PureD : Prop := ∃ l k, k ≠ 0 ∧ ℓ = beam l k

def PureE : Prop := ∃ i k, k ≠ 0 ∧ ℓ = note i k

open Classical in
/-- Frame choice for hard labels. -/
def side : Bool := decide (ℓ.D ≠ 0)

end Register.Label

namespace ED

/-- Amplitudes. -/
abbrev Amp := Fin 2 → KC

/-- Metric, inverse, frame and pocket volume. -/
structure Gauge where
  g : KM
  u : KM
  E : KM
  μ : KC

def gauge (c : Chance) (neg : Bool) (q : Place) : Gauge :=
  ⟨c.met q, (c.gp q)⁻¹.map KC.ofK, (Geo.frame (c.gp q) neg).map KC.ofK, c.volume q⟩

namespace Gauge
variable (G : Gauge)

def slice (X : KM) : Prop := SW.Slice (Pit.back G.E) X

def test (f : KM) : KM := SW.test (Pit.pivot G.g G.E) (Pit.back G.E) f

def read (X : KM) : Amp := Pit.read G.E X

variable (P : SW.Vec KC)

def write (a : Amp) : KM := Pit.write G.g G.E P a

def pols : Fin 2 → KM := Pit.pol G.g G.E P

/-- Gain from transport error to density defect (on a raised TT wave). -/
def gain (τ : KC) : KC := -2 * KC.I * G.μ * τ

def feed (τ : KC) (a : Amp) : KM := Pit.feed (G.gain τ) G.g G.u G.E P a

/-- TT pairing with factor 1 / (−4 i μ τ). -/
def ears (τ : KC) (f : KM) : Amp := Pit.ears (G.gain τ) G.g G.E P f

end Gauge

variable (r : Road) (ℓ : r.r.Label)

/-- Total covector (complexified). -/
def mom (q : Place) : SW.Vec KC := fun i => (r.momentum ℓ q i : KC)

/-- Radial contravariant momentum. -/
def rad (q : Place) : KC := ((gauge r.c false q).u *ᵥ mom r ℓ q) 2

def cut : HalfBelt → K
  | .wire => r.center
  | .gate => r.outlet

def upper : HalfBelt → K
  | .wire => r.center + mon r.c.outletRate
  | .gate => r.center

def switch (s : HalfBelt) (x : K) : K :=
  K.smoothTransition ((cut r s + mon r.c.beamWidth - x) / mon r.c.gapRate)

/-- Seal density wrt x; integral from upper to cut is +1. -/
def rho (s : HalfBelt) (x : K) : K := difZ (switch r s) x 1

abbrev Lane := Place → KM
abbrev EndData := Slice → Amp

/-- The seal, linear in its amplitudes. Used at pure E labels. -/
def echo (s : HalfBelt) (z : EndData) (q : Place) : KM :=
  (gauge r.c false q).feed (mom r ℓ q) (rad r ℓ q)
    (rho r s q.2.1 • z (q.1, q.2.2))

def barLane (b : Lane) : Lane := fun q => (b q).map conj

abbrev Cheap {V : Type} [Prices V] (p : ℝ) (b : Place → V) (S : K → Prop) : Prop :=
  ∀ q, S q.2.1 → Price p (b q)

abbrev Earn {A V : Type} [Prices V] (p : ℝ) (y : A → V) : Prop :=
  ∀ q, Price p (y q)

def Still (b : Lane) : Prop :=
  ∀ u v x y, r.Act x → b (u, x, y) = b (v, x, y)

def Glow (b : Lane) : Prop :=
  ∀ q : Place, r.Act q.2.1 → Hol b (r.hood .glow q)

/-- Shape of seal amplitudes. -/
structure EndE (z : EndData) : Prop where
  trace {i k} : k ≠ 0 → ℓ = .note i k → r.TraceAt i z
  quiet : ¬ ℓ.PureE → z = 0

/-- Input density defect b and polarization data a (pure D or pure E).
No symmetry required of b here. -/
structure Input (n : ℕ) (b : Lane) (a : EndData) : Prop where
  cap : n ≤ r.c.wall
  hard : ℓ.Hard
  allowed : r.pay.Allowed n ℓ
  bed : r.LaneAt n ℓ .regular b
  trace {i k} : k ≠ 0 → ℓ = .note i k → r.TraceAt i a
  launch {l k} : k ≠ 0 → ℓ = .beam l k → r.LaunchAt n l a
  lifts_b : Lifts b
  lifts_a : Lifts a
  rich : ∃ p, Earn p b ∧ Earn p a

/-- Seal asymptotic in a short slab. -/
def leading (s : HalfBelt) (b : Lane) (a : Slice) : Amp :=
  ∫ᶻ x in upper r s..cut r s, let q : Place := (a.1, x, a.2)
    (gauge r.c false q).ears (mom r ℓ q) (rad r ℓ q) (b q)

/-- Sparse forcing with first polarization weak. -/
structure Thin (p : ℝ) (b : Lane) (s : HalfBelt) : Prop where
  price (q : Place) : r.Act q.2.1 → r.InHalf s q.2.1 → Price (p - r.c.ω) (b q)
  weak (q : Place) : r.Act q.2.1 → r.InHalf s q.2.1 →
    Price (p - 0.801 * r.c.ω)
      (EE.pair ((gauge r.c false q).pols (mom r ℓ q) 0) (b q))
  far : s = .wire → ∀ q : Place, r.Act q.2.1 →
    r.center + mon r.c.spreadRate ≤ q.2.1 → Price p (b q)

/-- One label solution (h,z). h lives in the fixed slice, and
we test only in that slice. At a pure E label we prescribe both
polarizations at the center cut, and allow seals in both halves.
Else both seals are zero.

Price assertions here avoid detailed dependencies of geometry fees
(cache those in the proof). Finer zones of pricing are important in
accounting. In particular the quiet zone estimate does *not* require
boundary data control. -/
structure Light (n : ℕ) (b : Lane) (a : EndData) (h : Lane) (z : HalfBelt → EndData)
    (Λp : KC) : Prop where
  lane : r.LaneAt n ℓ .regular h
  ends (s) : EndE r ℓ (z s)
  lifts : Lifts h
  lifts_z (s) : Lifts (z s)
  slice (q) : (gauge r.c ℓ.side q).slice (h q)
  test (q : Place) : r.c.FrontRow q.2.1 →
    (gauge r.c ℓ.side q).test
      (r.c.lin Λp (r.momentum ℓ) h q + b q - ∑ s, echo r ℓ s (z s) q) = 0
  trace : ℓ.PureE → ∀ u y,
    (gauge r.c false (u, r.center, y)).read (h (u, r.center, y)) = a (u, y)
  launch {l k} : k ≠ 0 → ℓ = .beam l k → ∀ u x,
    (gauge r.c true (u, x, r.start l)).read (h (u, x, r.start l)) = a (u, x)
  still : ℓ.D ≠ 0 → Still r b → (∀ u v x, a (u, x) = a (v, x)) → Still r h
  glow : ℓ.D ≠ 0 → Glow r b → Glow r h
  price {p} : Earn p b → Earn p a → Earn p h ∧ ∀ s, Earn p (z s)
  act {p} : Cheap p b r.Act → Earn p a → Cheap p h r.Act ∧ ∀ s, Earn p (z s)
  half {p s} : ¬ ℓ.PureD → Cheap p b (r.InHalf s) → (ℓ.PureE → Earn p a) →
    Cheap p h (r.InHalf s) ∧ Earn p (z s)
  half_act {p s} : ¬ ℓ.PureD → Cheap p b (fun x => r.Act x ∧ r.InHalf s x) →
    (ℓ.PureE → Earn p a) → Cheap p h (fun x => r.Act x ∧ r.InHalf s x) ∧ Earn p (z s)
  quiet {p} : ¬ ℓ.PureD → Cheap p b r.Quiet → Cheap p h r.Quiet
  gap {p} : ¬ ℓ.PureD → Cheap p b (r.c.Gap r.center) → (ℓ.PureE → Earn p a) →
    Cheap p h (r.c.Gap r.center)
  quiet_act {p} : ¬ ℓ.PureD → Cheap p b (fun x => r.Act x ∧ r.Quiet x) →
    Cheap p h (fun x => r.Act x ∧ r.Quiet x)
  outlet {p} : ¬ ℓ.PureD → Cheap p b (r.c.Gap r.outlet) → Cheap p h (r.c.Gap r.outlet)
  principal {p} : ℓ.PureE → Cheap p b (r.c.Gap r.center) → Earn p a →
    ∀ q : Place, r.c.Gap r.center q.2.1 → Price (p + 0.2 * r.c.ω)
      (h q - (gauge r.c false q).write (mom r ℓ q) (a (q.1, q.2.2)))
  short {p s} : ℓ.PureE → a = 0 → Thin r ℓ p b s → ∀ w,
    Price (p + 0.51 * r.c.ω) (z s w - leading r ℓ s b w) ∧
    Price (p + 0.71 * r.c.ω) (z s w 0 - leading r ℓ s b w 0)

structure Slate where
  solve (ℓ : r.r.Label) : (Lane × EndData) →ₗ[KC] (Lane × (HalfBelt → EndData))

variable {r}
namespace Slate
variable (s : Slate r) (ℓ : r.r.Label)

abbrev h (b : Lane) (a : EndData) : Lane := (s.solve ℓ (b, a)).1

abbrev z (b : Lane) (a : EndData) : HalfBelt → EndData := (s.solve ℓ (b, a)).2

structure Ready (Λp : KC) : Prop where
  bar (ℓ b a) : s.solve (-ℓ) (barLane b, star a) =
    (barLane (s.h ℓ b a), star (s.z ℓ b a))
  light {n ℓ b a} : Input r ℓ n b a → Light r ℓ n b a (s.h ℓ b a) (s.z ℓ b a) Λp
  arc {n ℓ} {b : K → Lane} {a : K → EndData} {p} :
    (∀ t ∈ delta, Input r ℓ n (b t) (a t)) →
    (∀ t ∈ delta, Earn p (b t) ∧ Earn p (a t)) →
    (∀ q, Arc fun t => b t q) → (∀ q, Arc fun t => a t q) →
    (∀ q, Arc fun t => s.h ℓ (b t) (a t) q) ∧
    ∀ d q, Arc fun t => s.z ℓ (b t) (a t) d q
  family {T R : Type} [Reps T R] {U : Set T} {n} {ℓ : T → r.r.Label}
    {b : T → Lane} {a : T → EndData} {p} :
    (∀ t ∈ U, Input r (ℓ t) n (b t) (a t)) →
    (∀ t ∈ U, Earn p (b t) ∧ Earn p (a t)) →
    LiftsOn ℓ U →
    LiftsOn (Function.uncurry b) (U ×ˢ Set.univ) →
    LiftsOn (Function.uncurry a) (U ×ˢ Set.univ) →
    LiftsOn (fun x => s.h (ℓ x.1) (b x.1) (a x.1) x.2) (U ×ˢ Set.univ) ∧
      ∀ d, LiftsOn (fun x => s.z (ℓ x.1) (b x.1) (a x.1) d x.2) (U ×ˢ Set.univ)

end Slate

variable (r)
/-- Properties of seals independently of their origin in inversion. -/
structure Rings : Prop where
  rho_lifts (s) : Lifts (rho r s)
  rho_price (s x) : Price (-r.c.gapRate) (rho r s x)
  rho_support (s x) : rho r s x ≠ 0 → r.c.Seal (cut r s) x
  rho_integral (s) : ∫ᶻ x in upper r s..cut r s, rho r s x = 1
  bar (ℓ s z) : echo r (-ℓ) s (star z) = barLane (echo r ℓ s z)
  linear (ℓ s) : IsLinearMap KC (echo r ℓ s)
  support (ℓ s z q) : echo r ℓ s z q ≠ 0 → r.c.Seal (cut r s) q.2.1
  lane {ℓ n z} : n ≤ r.c.wall → r.pay.Allowed n ℓ → EndE r ℓ z →
    ∀ s, r.LaneAt n ℓ .regular (echo r ℓ s z) ∧ ∀ q, (echo r ℓ s z q).IsSymm
  price {ℓ p z} : r.pay.Allowed r.c.wall ℓ → EndE r ℓ z →
    Earn p z → ∀ s, Earn (p - 2 * r.c.ω) (echo r ℓ s z)
  family {T R : Type} [Reps T R] {U : Set T} {ℓ : T → r.r.Label} {z : T → EndData} :
    (∀ t ∈ U, r.pay.Allowed r.c.wall (ℓ t)) →
    (∀ t ∈ U, EndE r (ℓ t) (z t)) →
    LiftsOn ℓ U →
    LiftsOn (Function.uncurry z) (U ×ˢ Set.univ) →
    ∀ s, LiftsOn (fun x => echo r (ℓ x.1) s (z x.1) x.2) (U ×ˢ Set.univ)

/-! ### A priori bounds through the active zone

For the many-leaf (off-shell) case and the single-leaf case (onshell or
weakly offshell). Apply with arbitrary prices p. In particular these
include uniqueness for the D-containing labels, subject to TT data
at launch for pure D.
-/

abbrev Cell (q : Place) : Prop := r.LiveAt r.c.wall ℓ q.1.1 q.2.1 q.2.2
abbrev Here (q : Place) : Prop := r.Act q.2.1 ∧ Cell r ℓ q

structure Driven (Λp : KC) (h b : Lane) : Prop where
  allowed : r.pay.Allowed r.c.wall ℓ
  hol (q : Place) : r.Act q.2.1 → Hol h (r.hood .regular q)
  live (q : Place) : r.Act q.2.1 → h q ≠ 0 → Cell r ℓ q
  rich : ∃ p, Cheap p h r.Act
  slice (q) : Here r ℓ q → (gauge r.c true q).slice (h q)
  test (q) : Here r ℓ q → (gauge r.c true q).test
    (r.c.lin Λp (r.momentum ℓ) h q + b q) = 0

def readD (c : Chance) (h : Lane) (q : Place) : Amp := (gauge c true q).read (h q)

def polarized (l : r.r.Leaf) (h : Lane) (q : Place) : KM :=
  (gauge r.c true q).write (mom r (.beam l 1) q) (readD r.c h q)

/-- D fee corresponding to the brass monomial. -/
abbrev brassFee (c : Chance) : ℝ := c.ω * ADS.c 25

structure SingleCosts (l : r.r.Leaf) (h b : Lane) (p : ℝ) : Prop where
  price (q) : Here r ℓ q → Price (p - 1.55 * brassFee r.c) (b q)
  pairings (q) : Here r ℓ q → ∀ j,
    Price (p - 0.994 * brassFee r.c)
      (EE.pair ((gauge r.c true q).pols (mom r (.beam l 1) q) j) (b q))
  launch : ℓ.PureD → ∀ q, Here r ℓ q → r.c.DeckY (q.2.2 - r.start l) →
    Price p (readD r.c h q)
  lifts : ℓ.PureD → LiftsOn h {q | Here r ℓ q}

structure Sharp (f : Gateway) (Λp : KC) : Prop where
  many {ℓ h b p} : Driven f.road ℓ Λp h b → ℓ.D ≠ 0 → ¬ ℓ.Single →
    (∀ q, Here f.road ℓ q → Price (p - 1.999 * brassFee f.c) (b q)) →
    Cheap p h f.road.Act
  single {ℓ h b p l k} : Driven f.road ℓ Λp h b → k ≠ 0 → ℓ.D = Finsupp.single l k →
    SingleCosts f.road ℓ l h b p →
    Cheap p h f.road.Act ∧
    Cheap (p + 0.4 * brassFee f.c) (h - polarized f.road l h) f.road.Act ∧
    (ℓ.PureD → ∀ q : Place, f.road.Act q.2.1 → (f.arrow l).tube f.c.wall q.2 →
      Price (p + 0.001 * f.c.ω) (readD f.c h q - readD f.c h (q.1, (f.arrow l).path q.2 0)))

theorem Sharp.unique {f : Gateway} {Λp} (a : Sharp f Λp) {m h}
    (d : Driven f.road m Λp h 0) (ne : m.D ≠ 0)
    (launch : m.PureD → ∀ l, m.D l ≠ 0 → ∀ q, Here f.road m q →
      f.c.DeckY (q.2.2 - f.start l) → readD f.c h q = 0)
    (lifts : m.PureD → LiftsOn h {q | Here f.road m q}) (q : Place)
    (hq : f.road.Act q.2.1) : h q = 0 := by
  apply zero_of_price
  intro p
  by_cases hs : m.Single
  · obtain ⟨l, k, hk, hl⟩ := hs
    have c : SingleCosts f.road m l h 0 p := {
      price := fun _ _ => .zero
      pairings := fun _ _ _ => by simp [EE.pair, Price.zero]
      launch := fun hm q hq eq => launch hm l (by simpa [hl]) q hq eq ▸ Price.zero
      lifts := lifts }
    exact (a.single d hk hl c).1 q hq
  · exact a.many d ne hs (fun _ _ => .zero) q hq

end ED

/-! ## Some label helpers -/

namespace Register.Label
omit [Request] [Design] [Forecast]
variable {r : Register} {ℓ : r.Label} {l l' : r.Leaf} {i i' : r.Carrier} {k k' : ℤ}

theorem pureD_iff : ℓ.PureD ↔ ℓ.Single ∧ ℓ.E = 0 ∧ ℓ.G = 0 := by
  constructor
  · rintro ⟨l, k, hk, rfl⟩; exact ⟨⟨_, _, hk, rfl⟩, rfl, rfl⟩
  · rintro ⟨⟨l, k, hk, hd⟩, he, hg⟩
    exact ⟨l, k, hk, ext hd he hg⟩

theorem PureD.single (h : ℓ.PureD) : ℓ.Single := (pureD_iff.mp h).1

theorem Single.d (h : ℓ.Single) : ℓ.D ≠ 0 := by
  obtain ⟨_, _, hk, hd⟩ := h
  simpa [hd]

theorem PureD.d (h : ℓ.PureD) : ℓ.D ≠ 0 := h.single.d

theorem PureE.d (h : ℓ.PureE) : ℓ.D = 0 := by obtain ⟨_, _, _, rfl⟩ := h; rfl

theorem PureE.e (h : ℓ.PureE) : ℓ.E ≠ 0 := by obtain ⟨_, _, _, rfl⟩ := h; simpa

theorem PureD.not_pureE (h : ℓ.PureD) (g : ℓ.PureE) : False := h.d g.d

theorem PureE.not_pureD (g : ℓ.PureE) (h : ℓ.PureD) : False := h.d g.d

theorem beam_inj (ne : k ≠ 0) (e : beam l k = beam l' k') : l = l' ∧ k = k' := by
  simpa [Finsupp.single_eq_single_iff, ne] using congrArg D e

theorem note_inj (ne : k ≠ 0) (e : note i k = note i' k') : i = i' ∧ k = k' := by
  simpa [Finsupp.single_eq_single_iff, ne] using congrArg E e

theorem neg_beam (l : r.Leaf) (k : ℤ) : -beam l k = beam l (-k) := by ext <;> simp

theorem neg_note (i : r.Carrier) (k : ℤ) : -note i k = note i (-k) := by ext <;> simp

theorem PureD.neg (h : ℓ.PureD) : (-ℓ).PureD := by
  obtain ⟨_, _, hk, rfl⟩ := h; exact ⟨_, _, neg_ne_zero.mpr hk, neg_beam ..⟩

theorem PureE.neg (h : ℓ.PureE) : (-ℓ).PureE := by
  obtain ⟨_, _, hk, rfl⟩ := h; exact ⟨_, _, neg_ne_zero.mpr hk, neg_note ..⟩

@[simp] theorem pureD_neg : (-ℓ).PureD ↔ ℓ.PureD := ⟨fun h => neg_neg ℓ ▸ h.neg, PureD.neg⟩
@[simp] theorem pureE_neg : (-ℓ).PureE ↔ ℓ.PureE := ⟨fun h => neg_neg ℓ ▸ h.neg, PureE.neg⟩
@[simp] theorem hard_neg : (-ℓ).Hard ↔ ℓ.Hard := by simp [Hard]
set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem side_neg : (-ℓ).side = ℓ.side := by
  unfold side
  apply decide_eq_decide.mpr
  simp

theorem single_iff : ℓ.Single ↔ ∃ l, ℓ.D l ≠ 0 ∧ ℓ.D = Finsupp.single l (ℓ.D l) := by
  constructor
  · rintro ⟨l, k, hk, hd⟩; exact ⟨l, by simp [hd, hk]⟩
  · rintro ⟨l, hk, hd⟩; exact ⟨_, _, hk, hd⟩

theorem pureE_iff : ℓ.PureE ↔ ∃ i, ℓ.E i ≠ 0 ∧ ℓ = note i (ℓ.E i) := by
  constructor
  · rintro ⟨i, k, hk, rfl⟩; exact ⟨i, by simp [hk]⟩
  · rintro ⟨i, hk, he⟩; exact ⟨_, _, hk, he⟩

end Register.Label
end Ext.D.F
end

namespace ZoomCalc.LiftsOn
open Ext.D.F Ext.D.F.Register Ext.D.F.Register.Label
variable [Zoom] {r : Register} {A R : Type} [Reps A R] {ℓ : A → r.Label} {U : Set A}

private theorem leaf_check (h : LiftsOn ℓ U) : LiftsOn (fun x : A × r.Leaf =>
    (ℓ x.1).D x.2 ≠ 0 ∧ (ℓ x.1).D = Finsupp.single x.2 ((ℓ x.1).D x.2)) (U ×ˢ Set.univ) := by
  have d := (h.comp (id (U := U ×ˢ @Set.univ r.Leaf)).fst (fun _ h => h.1)).labelD
  exact ((d.word_apply id.snd).ne (.const 0)).and (d.eq (id.snd.word_single (d.word_apply id.snd)))

private theorem carrier_check (h : LiftsOn ℓ U) : LiftsOn (fun x : A × r.Carrier =>
    (ℓ x.1).E x.2 ≠ 0 ∧ ℓ x.1 = note x.2 ((ℓ x.1).E x.2)) (U ×ˢ Set.univ) := by
  have d := h.comp (id (U := U ×ˢ @Set.univ r.Carrier)).fst (fun _ h => h.1)
  have k := d.labelE.word_apply id.snd
  exact (k.ne (.const 0)).and (d.eq (id.snd.label_note k))

theorem label_single (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).Single) U := by
  simp only [single_iff]; exact h.leaf_check.ex_tab

theorem label_pureD (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).PureD) U := by
  simp only [pureD_iff]
  exact h.label_single.and ((h.labelE.eq (.const 0)).and (h.labelG.eq (.const 0)))

theorem label_pureE (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).PureE) U := by
  simp only [pureE_iff]; exact h.carrier_check.ex_tab

theorem label_leaf [Nonempty r.Leaf] (h : LiftsOn ℓ U) :
    ∃ l : A → r.Leaf, ∃ k : A → ℤ, LiftsOn l U ∧ LiftsOn k U ∧
      ∀ a ∈ U, (ℓ a).PureD → k a ≠ 0 ∧ ℓ a = beam (l a) (k a) := by
  obtain ⟨l, hl, e⟩ := h.leaf_check.skolem_tab
  refine ⟨l, _, hl, h.labelD.word_apply hl, fun a ha hd => ?_⟩
  obtain ⟨s, he, hg⟩ := pureD_iff.mp hd
  obtain ⟨m, d⟩ := e a ha (single_iff.mp s)
  exact ⟨m, Label.ext d he hg⟩

theorem label_carrier [Nonempty r.Carrier] (h : LiftsOn ℓ U) :
    ∃ i : A → r.Carrier, ∃ k : A → ℤ, LiftsOn i U ∧ LiftsOn k U ∧
      ∀ a ∈ U, (ℓ a).PureE → k a ≠ 0 ∧ ℓ a = note (i a) (k a) := by
  obtain ⟨i, hi, e⟩ := h.carrier_check.skolem_tab
  exact ⟨i, _, hi, h.labelE.word_apply hi, fun a ha hd => e a ha (pureE_iff.mp hd)⟩

end ZoomCalc.LiftsOn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
