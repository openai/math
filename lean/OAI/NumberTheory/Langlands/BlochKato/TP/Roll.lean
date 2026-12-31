module

public import OAI.NumberTheory.Langlands.BlochKato.TP.SlotAPI.SlotAPI

/-!
# Wall comparison through a flat slope
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Code ED.Torsion Pad
open scoped NNReal

section
variable {R U : Type} [CommRing R] [Algebra K0 R]
  [AddCommGroup U] [Lattice U] [Module ℝ U]
  [Division] [TorsionData] [Phases]

/-- To show domination of wall shapes, it suffices to know a
comparison of integral cuts (at positive multiples of four) on
positive wires at one slope. On the finer side
can use a bill including other branches. -/
def Wall.Roll (c f : Wall R) (B : Budget R U) (s : U) :=
  ∀ (a b : DeckMod),
    (∀ I : Band, I.Pos → ∀ p, ∀ n : ℕ, 0 < n →
      let M := B.ribbon I s p
      let k := 4*n
      ∃ d, Finsupp.single b k ≤ d ∧ c.cut M (Finsupp.single a k) ⊆ f.cut M d) →
    ∀ I p t, (c.shape B a).level I p t ≤ (f.shape B b).level I p t

end

/-- Roll test applies in the slot geometry. -/
class SlotExtensionAPI [Division] [TorsionData] [Phases] : Prop where
  roll {P D V R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
    [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
    [CommRing R] [IsReduced R] [Algebra K0 R] [AddCommGroup V]
    [AddCommMonoid D] [Module ℝ≥0 D]
    {c : Catalog D P} {μ : Slot.Mix D V} {A : Chart P} {w : Widths}
    {B : Budget R (Cost P)} {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
    {h : V → ℝ} {m : ℕ → V → Mark R} :
    Excellent A w B E → 0 ≤ A.H → A.Twins → (∀ u, 0 ≤ h u) →
    Scroll A B E h m → c.width = A.width → c.Triangular → c.Panels A w B E h m μ →
      ∀ (g gy : Slot.Turn V), 0 < h g.w →
        ∀ s, A.Flat w g.axes s → Wall.Roll (gy.wall m) (g.wall m) B s

end OAI.NumberTheory.Langlands.BlochKato.TP
