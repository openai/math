module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Flash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Gap.Gap

/-!
# Subquadratic estimate for box cuts
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5 P5.Rack

variable {C : Context} {I : Type} {u : I → ℝ} {X : I → Ribbon}
variable {p : I → Nat.Primes} {k l : I → ℝ}

lemma Skinny.subQ_centered
    (hx : Skinny C u X)
    (sh : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    {s : I → Set (ℝ → ℝ)}
    (hs : ∀ i, BoxSector (X i).star.face (X i).star.root (s i)) :
    SubQ u (fun i => ((hx.valid i).bandPrism (sh i) (k i) (l i)).cut (s i)) := by
  exact Gap.centered hx sh hz hs

/-- Boxes of intervals relative to any one vertex. -/
lemma Skinny.subQ_box
    (hx : Skinny C u X)
    (sh : ∀ i, (X i).ShortAt (p i))
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    {c : I → ℝ} {s : I → Set (ℝ → ℝ)}
    (hs : ∀ i, BoxSector (X i).star.face (c i) (s i)) :
    SubQ u (fun i => ((hx.valid i).bandPrism (sh i) (k i) (l i)).cut (s i)) := by
  exact hx.tilt sh hz (fun _ => Finset.Subset.rfl) (fun i => (X i).star.root_mem)
    hs (fun f _ _ h => ((hx.comp f).mono h).subQ_centered (fun _ => sh _)
      ((hz.comp f).mono h))

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
