module

public import OAI.NumberTheory.BSD.C11.H.Final.Folios
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# From threshold cuts to Gram consistency

Assume the score threshold projectors of a tape label are compatible
under permutation and under extension by zero probes (and channels).
Then the whole Gram labels are compatible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open Filter MeasureTheory ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped Quaternion

open scoped TapeFast

namespace Gram

variable {ι : Type} [Fintype ι]

/-- Threshold set in Gram space. -/
def above (z : ι → ℍ) (r : ℝ) : Set (Gram ι) :=
  {q | r < q z}

lemma measurable_above (z : ι → ℍ) (r : ℝ) : MeasurableSet (above z r) :=
  measurableSet_Ioi.preimage
    (show Continuous (fun q : Gram ι => q z) from
      continuous_id.quad_app continuous_const).measurable

open MeasurableSpace TopologicalSpace in
lemma generate_above :
    (inferInstance : MeasurableSpace (Gram ι)) =
      MeasurableSpace.generateFrom {s | ∃ z r, s = above z r} := by
  apply le_antisymm
  · -- Use countably many evaluations as a Borel embedding.
    let f (q : Gram ι) (n : ℕ) := q (denseSeq _ n)
    have hf : Continuous f := continuous_pi fun _ => continuous_id.quad_app continuous_const
    have hi : Function.Injective f := by
      intro q q' h
      have e := (denseRange_denseSeq (ι → ℍ)).equalizer
        (continuous_const (y := q) |>.quad_app continuous_id)
        (continuous_const (y := q') |>.quad_app continuous_id)
        h
      exact QuadraticMap.ext (congrFun e)
    rw [← (hf.measurableEmbedding hi).comap_eq]
    refine (measurable_iff_comap_le.mp ?_)
    let : MeasurableSpace (Gram ι) := MeasurableSpace.generateFrom {s | ∃ z r, s = above z r}
    exact Measurable.of_eval fun n => measurable_of_Ioi fun r =>
      measurableSet_generateFrom ⟨_, r, rfl⟩
  · refine generateFrom_le ?_
    rintro _ ⟨z, r, rfl⟩
    exact measurable_above z r

end Gram

variable {C : Stage} [C.Full]

namespace TapeLeaf

variable {ι : Type} [Fintype ι] {X : C.Obj}
variable {D : QColumn (ι × Fin 2) X} (φ : TapeLeaf D)

/-- Score threshold cell on the page. -/
def reading (z : ι → ℍ) (t : ι → ℤ) (r : ℝ) : Cell X.Cut :=
  φ.page.cell {s | r < tapeScore z t s}

lemma reading_eq_iso (z : ι → ℍ) (t : ι → ℤ) (r : ℝ) :
    φ.reading z t r = (φ.x.cell {s | r < tapeScore z t s}).iso φ.g.gaugeBase :=
  Label.cell_iso ..

variable {φ} {k : C.Scalars Kalg}

lemma Good.page_score (h : φ.Good k) : ∀ᵐ s ∂φ.page.mass, IsScore s.1 := by
  simpa only [page, Label.mass_iso] using h.score

lemma Good.reading (h : φ.Good k) (z : ι → ℍ) (t : ι → ℤ) (r : ℝ)
    (ht : ∀ i, (t i : ℝ) • z i = z i) :
    φ.page.cell {s | r < s.gram z} = φ.reading z t r := by
  unfold TapeLeaf.reading
  apply Label.cell_congr
  filter_upwards [h.page_score] with s hs
  have e : s.gram z = tapeScore z t s := by
    have e := hs.gram_apply z (fun i => ↑(t i))
    rw [show (fun i => (t i : ℝ) • z i) = z by exact funext ht] at e
    simpa [Tape.gram, tapeScore] using e
  change (r < s.gram z) = (r < tapeScore z t s)
  rw [e]

lemma reading_one (φ : TapeLeaf D) (z : ι → ℍ) (r : ℝ) :
    φ.page.cell {s | r < s.gram z} = φ.reading z 1 r := by
  unfold reading
  simp only [Tape.gram, Score.gram_eval, tapeScore, Pi.one_apply, Int.cast_one]
  rfl

end TapeLeaf

namespace Folios

variable [C.Tensor] {X : C.Obj} {S : Script X (Fin 2)} (F : Folios S)

/-- Threshold projectors compatible with the operations of permuting
letters and appending inert letters. Only requested for channel blocks
`1` and `(1,0)`. -/
structure Compatible : Prop where
  perm (ι κ : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (e : ι ≃ κ) (z : ι → ℍ) (r : ℝ) :
    ((F.on ι).reading z 1 r).iso (tensorEquiv e (fun _ => X)) =
      (F.on κ).reading (z ∘ e.symm) 1 r
  left (ι κ : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (z : ι → ℍ) (r : ℝ) :
    ((F.on (ι ⊕ κ)).reading (Sum.elim z 0) (Sum.elim 1 0) r).iso
      (tensorSum (fun _ : ι ⊕ κ => X)) =
      ((F.on ι).reading z 1 r).left (tapeObj X κ)

variable {F} [C.TensorVol] {k : C.Scalars Kalg}

theorem Good.consistent (h : F.Good k) (hc : F.Compatible) :
    F.pages.Consistent where
  perm ι κ _ _ _ _ _ _ e := by
    refine Label.ext_generateFrom Gram.generate_above ?_
    rintro _ ⟨z, r, rfl⟩
    have hmem := Gram.measurable_above z r
    have hm : Measurable (fun s : Tape κ => s.gram.res e) :=
      ((Gram.continuous_res e).comp Tape.continuous_gram).measurable
    rw [Label.cell_iso, Label.cell_map _ Tape.continuous_gram.measurable hmem,
      Label.cell_map _ hm hmem]
    have he := hc.perm ι κ e z r
    rw [← TapeLeaf.reading_one, ← TapeLeaf.reading_one] at he
    exact he
  left ι κ _ _ _ _ _ _ := by
    refine Label.ext_generateFrom Gram.generate_above ?_
    rintro _ ⟨z, r, rfl⟩
    have hmem := Gram.measurable_above z r
    have hm : Measurable (fun s : Tape (ι ⊕ κ) => s.gram.left) :=
      (Gram.continuous_left.comp Tape.continuous_gram).measurable
    rw [Label.cell_map _ hm hmem, TapeLabels.add, Label.cell_iso,
      Label.cell_left, Label.cell_map _ Tape.continuous_gram.measurable hmem]
    have he := hc.left ι κ z r
    rw [← (h.good _).reading _ _ _ (by rintro (i|i) <;> simp), ← TapeLeaf.reading_one] at he
    exact he

end Folios
end OAI.NumberTheory.BSD.C11
