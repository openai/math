module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansCompatibleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansMetricAPI.SegmentMetricAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionPersistence
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.SoundReverse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ModelProperties
import OAI.NumberTheory.Langlands.BipSeq

/-!
# Realization via completion
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
universe u

open Arith WireSys

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
  {P : Pricing S W} {R : Arith} {Q : R.FormCompletion}

/-- Graph tests recover the realizing forms. -/
private theorem formTests (R : Arith) : Pricing.FormTests R where
  graph L _ _ h := Form.d_graph_eq.mp (h.trans L.d_top)
  bundle := Bundle.d_form

private theorem form_eval (h : Q.Valid) {X : R.G} (L : Form X) (p : Sb X) :
    (Q.form L).d p = L.d p := by
  have eq (A : R.Bundle) (p : A.Cut) : (Q.incl.form A.form).d p = A.form.d p := by
    rw [Q.incl.form_bundle, Bundle.d_form, Bundle.d_form]
    exact h.d_bundle _ _
  rw [← L.form_rep]
  exact eq _ _

private theorem extend {F : TFun C R.G} {e : W.EmbOver F R.wireSys} {he : e.FrameOnto}
    (K : P.Stamped e he) (h : Q.Valid) :
    Nonempty (P.Stamped (R := Q.S) e he) := by
  refine ⟨⟨fun x => Q.incl.form (K.form x), ?_, ?_, ?_, ?_⟩⟩
  · rw [K.unit]
    exact Q.incl.form_unit.trans (Form.reframe_refl _)
  · intro X Y x y
    rw [K.plus]
    have b := Q.incl.form_bip (K.form x) (K.form y)
    have z : Q.incl.g.bipIso X Y = IsoA.refl _ := AF.id_bipIso X Y
    rwa [z, Form.reframe_refl] at b
  · intro X Y x y
    rw [K.tensor]
    exact (Q.incl.form_tensor _ _).trans (Form.reframe_refl _)
  · intro X x p
    exact (form_eval h _ _).trans (K.d x p)

private theorem finish [FormCompletionAPI] [Compatible R] [IsDense R]
    {F : TFun C R.G} {e : W.EmbOver F R.wireSys} {he : e.FrameOnto}
    (K : P.Stamped e he) (g : F.SubquotDense) :
    ∃ R, Full R ∧ Trimmed R ∧ Nonempty (Realization P R) := by
  have h := HaveFormCompletion.valid R
  obtain ⟨K'⟩ := extend K h
  exact ⟨_, h.full, K'.trimmed g, K'.realization (formTests _) g⟩

/-- Assembly. -/
public theorem wrap_of [HasWireRealizations.{0}] [EnvelopeAPI] [SpansMetricAPI]
    [SpansCompatibleAPI] [FormCompletionAPI] : WrapAPI where
  realize {_} _ _ {_ W} _ P h := by
    let := h.independent
    obtain ⟨m⟩ : Nonempty W.Model := inferInstance
    let e : W.EmbOver m.wire (ofCategory m.cat) := Emb.asOver m.cut
    have he : e.FrameOnto := m.surjective
    obtain ⟨_, _, _, ⟨K⟩⟩ := P.sound_stamped e he (h.sound e he)
    exact finish K m.dense

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
