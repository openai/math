module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SharpMatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Matches.Transfer

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization
open SharedCat

attribute [local instance 2000] Preorder.smallCategory

public theorem sharp (R : Realization) [R.World]
    (D₀ : R.Rect) {i j : ℝ} (hne : i ≠ j)
    (M : Type) [AddCommGroup M] [Finite M]
    {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (W : PairSheet C) {r s : ℝ} (hlen : W.HasLengths r) (hs : 0 < s)
    (chart : ∀ D, ∃ f : Subobject (W.obj D) → Subobject (R.q.up.W M),
      (∀ x y, f x ≤ f y ↔ x ≤ y) ∧
      (∀ y, y ≤ f ⊤ → y ∈ Set.range f) ∧
      (∀ x, esize (f x) = ENNReal.ofReal (s * size x)) ∧
      ∀ E (h : E ≤ D), f (W.cut h) =
        (R.rect ((D₀.update i E.1).update j E.2)).up.group R.q.up M) :
    W.IsSharp r := by
    obtain ⟨_, _, full, _, ⟨L⟩⟩ := R.linked_full
    simpa only [mul_one] using (L.matches_pairs D₀ hne M W hlen hs chart).isSharp full.sharp

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
