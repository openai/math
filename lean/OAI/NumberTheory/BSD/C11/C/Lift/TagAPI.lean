module

public import OAI.NumberTheory.BSD.C11.C.Lift.PrintTag
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import OAI.NumberTheory.BSD.C11.C.Lift.Charge
import OAI.NumberTheory.BSD.C11.C.Lift.LabelTensor
import OAI.NumberTheory.BSD.C11.C.Lift.ChargeMean

/-!
# Tag interface

Law and moments of the tag, and color reading.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.RawW.Print

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MeasureTheory Filter Topology ProbabilityTheory

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {B : Stage} [B.Tensor] [B.Full]
variable {R : RawW C} {tr : Transport C B} [tr.Exact] (p : R.Print tr)

/-- Laws and moments for the letter tag; consequences on words below. -/
structure IsTag (a : ℝ) : Prop where
  tagLaw : TagLaw a p.tag.mass id
  prob : IsProbabilityMeasure p.tag.mass
  tendsto_mul (f g : Tag →L[ℝ] ℝ) :
    Tendsto (fun n => ∑ i, (R.P n).p i * (f (R.tag n i) * g (R.tag n i))) wFilter
      (𝓝 (∫ t, f t * g t ∂p.tag.mass))
  color_proj (l : R.ℓ) : p.tag.proj {t : Tag | t.T = R.TR l} = p.color l

variable [B.TensorVol]

lemma tagWord_eval (J : Type) [Finite J] (j : J) :
    (p.tagWord J).map (fun a => a j) = (Slot.single _ j).label p.tag :=
  Label.tensor_eval (fun _ => p.tag) j

lemma tagWord_mass (J : Type) [Fintype J] :
    (p.tagWord J).mass = Measure.pi (fun _ : J => p.tag.mass) :=
  Label.mass_tensor (fun _ => p.tag)

namespace IsTag

variable {p} {a : ℝ} (h : p.IsTag a)
include h

lemma color_proj_word (J : Type) [Finite J] (l : J → R.ℓ) :
    (p.tagWord J).proj {t : J → Tag | ∀ j, (t j).T = R.TR (l j)} =
      Hom.tensor (fun j => p.color (l j)) := by
  let s (j) := {t : Tag | t.T = R.TR (l j)}
  have hs j : MeasurableSet (s j) := measurable_snd (measurableSet_singleton _)
  rw [show {t : J → Tag | ∀ j, (t j).T = R.TR (l j)} = Set.univ.pi s by ext; simp [s]]
  refine (Label.proj_tensor_pi (fun _ => p.tag) s hs).trans ?_
  exact congrArg Hom.tensor (funext fun j => h.color_proj (l j))

variable (J : Type) [Fintype J]

lemma prob_word : IsProbabilityMeasure (p.tagWord J).mass := by
  have := h.prob
  rw [tagWord_mass]
  infer_instance

lemma measurePreserving (j : J) :
    MeasurePreserving (fun t => t j) (p.tagWord J).mass p.tag.mass := by
  have := h.prob
  rw [tagWord_mass]
  exact measurePreserving_eval _ _

lemma indep : iIndepFun (fun (j : J) t => t j) (p.tagWord J).mass := by
  have := h.prob
  rw [tagWord_mass]
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

lemma tagLaw_row (j : J) : TagLaw a (p.tagWord J).mass (fun t => t j) :=
  h.tagLaw.pull (h.measurePreserving J j)

lemma tagLaw_sum :
    TagLaw (a * Fintype.card J) (p.tagWord J).mass (fun t => ∑ j, t j) :=
  TagLaw.sum_const (h.tagLaw_row J) (fun _ _ hne => (h.indep J).indepFun hne)

variable [DecidableEq J]

lemma mean_charge :
    ∫ t, Tag.charge J t ∂(p.tagWord J).mass = 0 :=
  TagLaw.mean_g_linear (h.tagLaw_row J) (Tag.blocks J)

lemma integral_charge (b : ℝ) (w : J → Fin 2 → ℝ) :
    ∫ t, (b + ∑ j, (t j).T.quad (w j)) • Tag.charge J t ∂(p.tagWord J).mass =
      a • Tag.blocks J (fun j => Herm.outer (w j)) :=
  TagLaw.integral_sumTg_linear (h.tagLaw_row J) b w (fun _ _ hne =>
    (h.indep J).indepFun hne) (Tag.blocks J)

end IsTag
end OAI.NumberTheory.BSD.C11.RawW.Print
