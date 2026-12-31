module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Integer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Output

/-!
# Canonical shapes for walls

To prevent coherence issues across boxes and across choices of slots
(turns), we index the wall shapes only by their actual three marks.
Even the axes are not specified here.

Levels on positive bands are given by power tests (ultimately a subgroup,
so the additive closure here will not matter) against intrinsic
single-branch cuts at integer orders.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Torsion ED.Code
variable {R : Type} [CommRing R] [Algebra K0 R]

/-- Wall of a turn. -/
def Slot.Turn.wall {V : Type} (g : Turn V) (m : ℕ → V → Mark R) : Wall R :=
  ⟨m g.x g.u, m g.y g.v, m g.z g.w⟩

variable [Division] [TorsionData] [Phases]
variable {U : Type} [AddCommGroup U] [Lattice U]

namespace Wall

variable (w : Wall R) (B : Budget R U)

/-- Integral cut on any additive subgroup. -/
def addCut (M : AddSubgroup R) (b : Bill) : AddSubgroup R where
  carrier := w.cut M b
  zero_mem' := ⟨M.zero_mem, fun _ _ => ⟨0,M.zero_mem, fun _ _ _ => by rw [mul_zero,mul_zero]⟩⟩
  add_mem' hx hy := by
    refine ⟨M.add_mem hx.1 hy.1, fun t ht => ?_⟩
    obtain ⟨v,hv,h⟩ := hx.2 t ht
    obtain ⟨u,hu,g⟩ := hy.2 t ht
    exact ⟨v+u,M.add_mem hv hu, fun a c hc => by rw [mul_add,mul_add,h a c hc,g a c hc]⟩
  neg_mem' hx := by
    refine ⟨M.neg_mem hx.1, fun t ht => ?_⟩
    obtain ⟨v,hv,h⟩ := hx.2 t ht
    exact ⟨-v,M.neg_mem hv,fun a c hc => by rw [mul_neg,mul_neg,h a c hc]⟩

theorem coe_addCut (M : AddSubgroup R) (b : Bill) :
    (w.addCut M b : Set R) = w.cut M b := rfl

/-- Intrinsic integer wall cut shape. -/
def integerShape (η : DeckMod) : Shape B ℕ where
  level I p k := w.addCut (B.wire I p) (Finsupp.single η k)

/-- Canonical wall shape. -/
def shape (η : DeckMod) : Shape B ℝ :=
  (w.integerShape B η).inflate

theorem shape_eq_of_cut {w' : Wall R}
    (h : ∀ A b, w.cut A b = w'.cut A b) :
    w.shape B = w'.shape B := by
  funext η
  have e : w.addCut = w'.addCut :=
    funext fun M => funext fun b => SetLike.coe_injective (h M b)
  simp only [shape, integerShape, e]

end Wall

end OAI.NumberTheory.Langlands.BlochKato.TP
