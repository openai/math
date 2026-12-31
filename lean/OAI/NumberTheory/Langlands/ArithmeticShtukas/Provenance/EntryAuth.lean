module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Pinned
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Widen

/-!
Authenticity: horizontal extension arrows in itineraries.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory Lab

variable [Serre.Available.{0}] {L : Ac.{0}} [Tensor L]
variable [DayLaw] [SealLaw] [BookLaw]

section
variable {I : Type} {S : Theme I} {U : UFrame I}
variable {x : Years L S} {p : x.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {A : Roll S U} {i j : S.Pad U}

open scoped Classical

/-- Both inclusions in the roof of a link are pinned. -/
lemma Link.inclusions (v : ValidRoll A x p s F)
    {f} (h : Link (direct L) x A G i j f)
    {m} (w : A {i.card,j.card} m)
    (a : Theme.Records.Augment U G i.data G m 1)
    (b : Theme.Records.Augment U G j.data G m 1) :
    Pins (Extends U x .direct G i.data G m Eq) ((direct L).incl U x G i.data m) ∧
    Pins (Extends U x .direct G j.data G m Eq) ((direct L).incl U x G j.data m) := by
  have c := (h.middle_age v w).grown
  exact ⟨pins_incl (mode := .direct) (h.src.age v h.visible h.inside).grown c a,
    pins_incl (mode := .direct) (h.dst.age v h.visible (h.inside.trans h.sub)).grown c b⟩

end

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {G : GGov g L}
variable {x y : Parlor g} {i j : G.Pad mainU}

/-- The widening arrow in an entry is pinned. -/
lemma Enters.widening (v : RankSafe G) (l : (direct L).BasicLaw)
    {f} (h : Enters G (direct L) x y i j f) :
    ∃ col : Col → g.clock.Color,
      (∀ a ∈ y.shape, Tendsto (y.col a) mainU.f (𝓝 (col a))) ∧
      Pins (Extends mainU (G.years _) .direct x.shape j.data y.shape j.data
        (matched col x.shape y.shape))
        ((direct L).enter mainU (G.years _) x.shape y.shape j.data) := by
  obtain ⟨col,t,gauges⟩ := h.widen v l
  exact ⟨col,t,pins_enter (h.gate v l) gauges⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
