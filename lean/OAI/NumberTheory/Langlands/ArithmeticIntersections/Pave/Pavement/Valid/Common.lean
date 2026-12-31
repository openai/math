module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
public import OAI.NumberTheory.Langlands.Grid.Cogrid

/-!
# Same-site simplices on subblocks
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid
open Set Search.Payload

variable {ι S L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]
  [Theory] {P : Pavement ι S L} {w : ℝ} (R : P.Valid w) {d b c : Block}

include R

lemma cogrid {α : Type} (hd : d.Weak w) (s : ι → S) {b : α → Block} {r : α → ι → ℝ}
    (hb : ∀ i, (b i).Weak w) (le : ∀ i, b i ≤ d) (hr : ∀ i, 0 ≤ r i) :
    Grid.Cogrid (fun i => P.simplex (b i) s (r i)) := by
  obtain ⟨t, ht⟩ := R.other s
  obtain ⟨G, C⟩ := R.results.canvas hd ht
  exact .of_realizes (fun i => C.realizes (hb i) (le i) (hr i))

lemma simplex_split (hd : d.Weak w) (hb : b.Weak w) (hc : c.Weak w)
    (band : d.band = b.band ∪ c.band) (e : b.h = d.h) (f : c.h = d.h)
    (s : ι → S) {r : ι → ℝ} (hr : 0 ≤ r) :
    P.simplex d s r = P.simplex b s r ⊔ P.simplex c s r := by
  obtain ⟨t, ht⟩ := R.other s
  obtain ⟨G, C⟩ := R.results.canvas hd ht
  have B := C.realizes hb ⟨by rw [band]; exact subset_union_left, e.le⟩ hr
  have E := C.realizes hc ⟨by rw [band]; exact subset_union_right, f.le⟩ hr
  rw [(C.realizes hd le_rfl hr).eq_iff (B.sup E)]
  refine Filter.Eventually.of_forall fun x => ?_
  induction x using Search.Payload.induction with
  | bot => simp [drawing]
  | pt p =>
    classical
    simp only [drawing, indicator, box_event, e, f, band, mem_union, or_and_right, cases_point,
      ite_or]
    have h : 0 ≤ face d.h r p.2 := le_max_right ..
    split_ifs <;> simp [h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid
