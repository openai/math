module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Cruise.Breakwater

/-!
# Entering from either side of the vertical balance
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {E : Costumer L} {σ : Seal.Mode}
variable {G H : Hull g E}

variable {x : G.Front U} {y : G.Front V} {b : U.Branch V}

/-- Knot grants us a second leg, going into the predecessor hallway. -/
def Loops (k : WestPath H y (.id V)) (σ : Seal.Mode) (p : Spark g) : Prop :=
  ∀ ⦃j : G.gov.Pad V⦄, G.Active p j →
    ∃ m, H.Active p (j.roll (.id V) m) ∧
      ∃ F', (k.reload j.data m).Catch σ p.face F'

/-- First leg, preserving script and patch. -/
def Cruise.Cleared (c : Cruise x b y) (p : Spark g) : Prop :=
  c.Open ∧ ∃ r,
    c.shift.Crossing ⊤ ⊤ x.buttons y.buttons g.dimensions
      (G.patch p) (G.patch p) p.face p.face r ∧
    r p.face = 1

variable {p : Spark g} {i : G.gov.Pad U}
variable [BareLaw] [TicketKit] [CableKit]

theorem Dock.enters {B : Buoy G} {v : Voyage U V}
    (σ : Seal.Mode) (c : Dock x B v)
    (h : c.Cleared p) (hi : G.Active p i) :
    ∃ n, c.Touch σ p i n := by
  obtain ⟨ho, _, h, hr⟩ := h
  have hn := h.board hi
  obtain ⟨ha, hf⟩ := c.castOff σ ho h hr hi hn
  exact ⟨_, hn, ha, hf⟩

theorem Cruise.reaches (c : Cruise x b y) (k : WestPath H y (.id V))
    (h : c.Cleared p) (hk : Loops k σ p)
    (hi : G.Active p i) :
    Nonempty (Reach (b := b) (c.helix.trans k) σ p i) := by
  obtain ⟨ho, _, h, hr⟩ := h
  have hn := h.board hi
  obtain ⟨ha, hf⟩ := c.castOff σ ho h hr hi hn
  obtain ⟨m, hm, _, hm'⟩ := hk ha
  exact ⟨m, _, hm, hf.trans hm'⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
