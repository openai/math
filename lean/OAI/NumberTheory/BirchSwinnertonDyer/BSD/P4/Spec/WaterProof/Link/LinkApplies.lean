module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link.LinkHyp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds.RapidBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid.Wide


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link

open _root_.CategoryTheory CategoryTheory P3 Vol Dyad Fold Paired Filter
open BSDSpec.Ports Disk Exact

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} (q : B.Privacy)

variable (A : Paired.Pair (Space P) ℤ)

lemma fold_steps {z} {g : (family q A).Fold} (hg : Folded (family q A) z g) :
    Steps (pπ (baseSeq A.R)) (A.map (Vol.Entire.eval z)).blocks (BridgeGrid.back q g).blocks where
  a := ⟨fun j i h => by
    have k := hg.a i ⟨j, h⟩
    erw [entry_val q (A.blocks.a j)] at k
    exact k⟩
  b := ⟨fun j i h => by
    have k := hg.b i ⟨j, h⟩
    erw [entry_val q (A.blocks.b j)] at k
    exact k⟩
  c := ⟨fun j i h => by
    have k := hg.c i ⟨j, h⟩
    erw [entry_val q (A.blocks.c j)] at k
    exact k⟩
  p := ⟨fun j i h => by
    have k := hg.p i ⟨j, h⟩
    rw [pivot, entry_val] at k
    exact k⟩

public lemma applies (hf : RapidBounds A) : Applies (port q A) := by
  refine ⟨rows_eq .., hyp q A hf.hyp, fun G hg z => ?_⟩
  let r := ‖z‖ + 1
  let s := {w : ℂ | ‖w‖ ≤ r}
  refine ⟨s, (continuous_norm.continuousAt).eventually (ge_mem_nhds (lt_add_one _)), ?_⟩
  rw [BridgeGrid.wide_iff]
  have e : (fun w : s => BridgeGrid.back q (G w)) =
      fun w => (foldPair A).map (Vol.Entire.eval w.val) :=
    funext fun w => hf.unique (fold_steps q A (hg w))
  exact (congrArg WidePair e).mpr (hf.wide r)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link
