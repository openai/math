module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSat
import OAI.NumberTheory.Langlands.GenerationGraph

/-! # The cut produced by a stencil is rectangle PP -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands.BoxAc
open scoped Ac

variable {N M : Ac.{0}} [Abel N] [Abel M] [Tensor M] [Measured M] [TensorMeasured M]

theorem stencil_pp (m : AF N M) {X : N} {Y : M}
    {ι : Type*} [Fintype ι] (a : ι → Sb X) (b : ι → Sb Y) (L : Sb Y) :
    (rect m (.id M)).Approximable (X := box N M X L.quot)
      ((aid (m X) ⊗ₐ L.proj).push (maskCut (fun i => m.sub (a i)) b)) := by
  let S := (rect m (.id M)).approxClosed
  let P (X : N) (Y : M) (q : Sb (m X ⊗ₒ Y)) : Prop := S.mem (X := box N M X Y) q
  have push {U V : N} {A B : M} (f : Mor U V) (g : Mor A B) {q} (h : P U A q) :
      P V B ((m.map f ⊗ₐ g).push q) :=
    S.map ((box N M).map f g) h
  have pure {U : N} {A : M} (f : Mor U X) (g : Mor A Y) :
      P X Y ((m.map f).range.tensor g.range) := by
    rw [← Mor.range_tensor, ← Mor.push_top]
    exact push _ _ S.top
  have boxc i : P X Y ((m.sub (a i)).boxPlus (b i)) := by
    have l : P X Y ((m.sub (a i)).tensor ⊤) := by
      simpa only [Mor.range_aid] using! pure (a i).incl (aid Y)
    have r : P X Y ((⊤ : Sb (m X)).tensor (b i)) := by
      simpa only [AF.map_aid, Mor.range_aid, Sb.range_incl] using pure (aid X) (b i).incl
    rw [Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor]
    exact S.sup l r
  have inf (t : Finset ι) : P X Y (t.inf fun i => (m.sub (a i)).boxPlus (b i)) := by
    classical
    induction t using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; exact S.top
    | insert i _ _ ih => rw [Finset.inf_insert]; exact S.inf (boxc i) ih
  erw [← AF.mem_approxClosed]
  change P X L.quot _
  rw [← m.map_aid]
  exact push _ _ (inf _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
