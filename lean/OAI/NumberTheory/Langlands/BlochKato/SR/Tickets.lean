module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
public import OAI.NumberTheory.Langlands.BlochKato.SR.Layer
public import OAI.Analysis.Langlands.Age.Score.Atom

/-!
# Ticket interface

Paper 9 SR §41, §42 lattice step, §46 combining.
A ticket abstracts an ordinary relative lattice edit, typically
on just one slot, with a credit earned toward the residual intercept.
A budget constraint on that credit (grading at a joint maximizer)
incorporates discrepancies from the solar prescription;
we can end with *multiple* tickets on disjoint slots, also charging
an interaction cost.

The moves are:
* solar (to get initial tickets);
* splice (take lattice midpoint);
* pulse (take lattice midpoint with a thermal edit).

All our uses of splice will involve points on an isometric solar chart.
There is also a special dc move, which essentially tests splice
on solar tickets with no isometry but a payment for any defects
coming from the Jensen gap of the horizontal degree.

Credits incorporate local tolls; our rules restrict to certification
by placewise domination (no need to integrate over local laws).

Expressions in this file are in deck units, including the credit convention:
we subtract the appropriate constant to account for offsets to
the degrees. This works because the contributions of offsets are linear
in the slot profile, whose rate is halved across a pulse.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck}

/-- Linear intercept coefficient. -/
def Spectrum.fare (R : Spectrum ι) (w : D.X → R.M.Space) (f : Age R.G) (x : D.X) : ℝ :=
  Age.V f * D.d.h x + Age.H f * D.d.v x - ⟪R.M.vec f, w x⟫

/-- Slot with its base tile and pane. -/
structure Slot (L : Layer R D) where
  f : Age R.G
  tile : R.Tile f
  pane : L.Pane f

variable {L : Layer R D}

abbrev Slot.Place (s : Slot L) := {spot // s.pane.sees spot}

def Slot.Place.z {s : Slot L} (i : s.Place) : R.Time := i.1.z

/-- Discrepancies at a place, relative to a point of the deck. -/
structure Stamp (D : Deck) where
  /-- Distance to solar prescription, per unit age. -/
  η : D.X → ℝ
  /-- Discrepancy Γ (never smaller than η²/2). -/
  γ : D.X → ℝ
  nonneg (x) : 0 ≤ η x
  discrepancy (x) : η x ^ 2 / 2 ≤ γ x
  lip (x y) : η y ≤ η x + dist x y
  change (x y z) : γ y - γ z ≤ halfDist y x + η x * dist y z

/-- Ticket's observables and credit.
The actual rate c is external: the profile in use is c • s.f.
-/
structure Ticket (s : Slot L) where
  prize : ℝ
  /-- Tolls to be subtracted from prize (integrated with weight c • s.f). -/
  toll : s.Place → ℝ
  st : s.Place → Stamp D

namespace Ticket

variable {s : Slot L}

/-- Test term, allowing the variant for the vertical test. -/
def test (j : Station D) (vertical : Bool) (t : Ticket s) (i : s.Place) : ℝ :=
  let g := t.st i
  let testQ :=
    if vertical then
      g.η j.q ^ 2 / 2 - halfDist j.q j.z
    else
      g.γ j.q - g.γ j.z - halfDist j.q j.z
  j.a * (g.γ j.p - g.γ j.z - halfDist j.p j.z) + j.b * Age.u i.z * testQ

/-- Charge per unit age if terminating, with total age F.

* test terms from §41 upper (optionally using the §46 vertical Jensen argument)
* quadratic displacement cost (Cauchy–Schwarz against (a+bu)F)
* tolls
* interactions of this ticket with other slots (§46 combine)
* signed quadratic cost from §41 upper
-/
def fee (j k : Station D) (vertical : Bool) (F : Age R.G) (c : ℝ) (t : Ticket s)
    (i : s.Place) : ℝ :=
  let g := t.st i
  test j vertical t i +
    (j.a * Age.H F + j.b * Age.V F) * (j.a + j.b * Age.u i.z) * (g.η j.z ^ 2 / 2) +
    j.a * j.b *
      (t.toll i + 2 * R.M.r (F - c • s.f) i.z * g.γ k.z - R.M.r F i.z * g.γ j.z)

end Ticket

/-- The rules for tickets. -/
structure Exchange (L : Layer R D) (w : D.X → R.M.Space) where
  /-- Any tile can be used (independent of thermal availability). -/
  full {f} : R.Tile f → Nonempty (L.Pane f)
  valid : ∀ {s : Slot L}, ℝ → Ticket s → Prop

  /-- Budget at the station j; additional interactions charged using station k.
  The instances used with a single ticket needn't care about k.
  We only state this for a common rate c and with one majorant pair `B,C`. -/
  budget (j k : Station D) (vertical : Bool)
    {J : Type} [Fintype J] [Nonempty J] (s : J → Slot L) {c : ℝ}
    (t : ∀ j, Ticket (s j)) (F : Age R.G) (B C : ℝ) :
    0 < c → F = ∑ i, c • (s i).f →
    (∀ i j, i ≠ j → ∀ z, (s i).f z = 0 ∨ (s j).f z = 0) →
    (∀ i, valid c (t i)) →
    (∀ i spot, (t i).fee j k vertical F c spot ≤ B + C * Age.u spot.z) →
    j.a * j.b * ((∑ i, (t i).prize) - R.fare w F j.z) ≤
      j.a * j.b * (j.S + (Fintype.card J - 1) * k.S) +
      (if vertical then j.vgap else 0) +
      B * Age.H F + C * Age.V F


  solar (s : Slot L) {c x} : 0 < c → x ∈ D.d.dom →
    ∃ t : Ticket s, valid c t ∧ t.prize = R.fare w (c • s.f) x ∧
      t.toll = 0 ∧ ∀ i, (t.st i).γ x = 0

  /-- Splicing (binary midpoint); controls the discrepancies
  on a pair of points where solar distance is preserved. -/
  splice {s : Slot L} {c} {t u : Ticket s} :
    0 < c → valid c t → valid c u →
    ∃ v : Ticket s, valid c v ∧ v.prize = (t.prize + u.prize)/2 ∧
      ∀ i, ∃ d : ℝ, 0 ≤ d ∧
        v.toll i = (t.toll i + u.toll i)/2 - R.M.r (c • s.f) i.z * d ∧
        ∀ x y, s.pane.Preserves (c • s.f) x y →
          let z := interp x y (1/2)
          (v.st i).η z ≤ ((t.st i).η x + (u.st i).η y)/2 ∧
          (v.st i).γ z + d ≤ ((t.st i).γ x + (u.st i).γ y)/2 +
            ((t.st i).η x + (u.st i).η y) * dist x y

  /-- Pulse (thermal midpoint). `N` is the squared speed times
  desired squared time, `a` the certified J increment (in age units),
  allowing the lower bound extended by Lipschitz continuity. -/
  pulse {s : Slot L} {c} {t : Ticket s} {N reserve test} :
    0 < c → valid (2*c) t → Continuous N →
    s.pane.Hot ((2*c) • s.f) N reserve test →
    let g := (2*c) • s.f
    let sub := ∫ z, g z * R.M.r g z * (N z / 2) ∂TimeGroup.kappa R.G
    ∃ v : Ticket s, valid c v ∧ v.prize = (t.prize + (reserve - sub))/2 ∧
      ∀ i, ∃ d : ℝ, 0 ≤ d ∧
        v.toll i = t.toll i - R.M.r (c • s.f) i.z * d ∧
        ∀ x y₀ a₀, test i.z x y₀ a₀ → ∀ y a,
          a ≤ a₀ - Real.sqrt (N i.z) * dist y₀ y →
          (v.st i).γ y + d ≤ (t.st i).γ y + (t.st i).γ x + N i.z - a ∧
          ∀ z, (v.st i).η y ≤ (t.st i).η z +
            Real.sqrt (2 * (halfDist y z + halfDist x z + N i.z - a))

  /-- Jensen payment: one splice of solar tickets with a credit
  reduced by B times the horizontal Jensen gap, but then charging
  *negative* tolls for Γ at the midpoint. -/
  pay (s : Slot L) {c x y B} :
    0 < c → x ∈ D.d.dom → y ∈ D.d.dom → 0 ≤ B →
    (∀ z, s.f z ≠ 0 → -B ≤ R.M.r (c • s.f) z) →
    let z := interp x y (1/2)
    ∃ t : Ticket s, valid c t ∧
      t.prize = (R.fare w (c • s.f) x + R.fare w (c • s.f) y)/2 -
        B * (D.d.h z - (D.d.h x + D.d.h y)/2) ∧
      ∀ i, t.toll i = -B * (t.st i).γ z


/-- Spectral response certified by a layer. -/
def Layer.Responds (L : Layer R D) (w : D.X → R.M.Space) : Prop :=
  HS.Trace D.d w 0 ∧ Nonempty (Exchange L w)

/-- Property of a class of stages needed for the upper bound. -/
def CompleteLayers (A : Device R → Prop) : Prop :=
  ∀ (D : Deck) (L : Layer R D), L.Uses A → ∃ w, L.Responds w

/-- Availability of pulses and tickets. -/
def Ports.Bright {G : Ground} (p : Ports ι G) (K : ℝ) (w : p.D.X → R.M.Space) : Prop :=
  ∃ L : Layer R p.D, p.Lit L K ∧ L.Responds w

end OAI.NumberTheory.Langlands.BlochKato.SR

namespace OAI.NumberTheory.Langlands.BlochKato.SR

/-- Upper bound from a Book, given a class of devices witnessing
the §41 ticket conditions. -/
def Closing : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (R : Spectrum ι) (b ρ : ℝ),
    0 ≤ b → R.M.AtomLaw R.U b →
    ∀ A : Device R → Prop, CompleteLayers A → Book A ρ → ρ ≤ b

end OAI.NumberTheory.Langlands.BlochKato.SR
