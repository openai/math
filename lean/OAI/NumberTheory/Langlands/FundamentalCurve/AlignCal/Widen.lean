module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.RootsAfter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Adding a passive amplifier under Stage Laws,
regularity and matrix degree equality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {w : Ctx Noise} {E : N}

/-- Adjoin a passive factor. -/
def widen (U : Sb (S.room w E)) (F : N) : Sb (S.room w (E ⊗ₒ F)) :=
  (ampRoom ..).hom.push (U.tensor ⊤)

omit [Abel C] in
private lemma swap (A B D Z : C) (f : Mor (B ⊗ₒ D) Z) :
    ((tInterchange A B (tUnit C) D).hom ≫ₐ aid _ ⊗ₐ f) ≫ₐ (tRUnit A).hom ⊗ₐ aid _ =
    aid _ ⊗ₐ (tLUnit D).hom ≫ₐ (tAssoc ..).hom ≫ₐ aid _ ⊗ₐ f := by
  have e : (tInterchange A B (tUnit C) D).hom ≫ₐ (tRUnit A).hom ⊗ₐ aid _ =
      aid _ ⊗ₐ (tLUnit D).hom ≫ₐ (tAssoc ..).hom := by
    unfold tInterchange
    strings
  rw [← Mor.seq_assoc (aid _ ⊗ₐ (tLUnit D).hom), ← e,
    Mor.seq_assoc, Mor.seq_assoc, tMap_seq_tMap, tMap_seq_tMap]
  simp

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] (h : S.Laws)
variable {U : Sb (S.room w E)}

omit [Abel N] [Measured N] in
lemma widen_rect (F : N) :
    widen U F = (S.reindex (.runit w) _).hom.push (S.rect U (⊤ : Sb (S.room .one F))) := by
  have e : (S.join w .one E F).hom ≫ₐ (S.reindex (.runit w) _).hom =
      aid _ ⊗ₐ (tLUnit _).hom ≫ₐ (ampRoom S w E F).hom := by
    unfold Stage.reindex
    rw [Ctx.Iso.coh_runit]
    exact swap ..
  erw [Stage.rect, ← Mor.seq_push, e, Mor.seq_push, Sb.push_tensor,
    Mor.push_top, (tLUnit _).hom_epic.range]
  simp [widen]

include h

lemma widen_regular (hu : S.Regular w E U) (F) : S.Regular w _ (widen U F) := by
  rw [widen_rect]
  exact h.regular_reindex _ (h.regular_rect hu (h.regular_top ..))

lemma g_widen (hu : S.Regular w E U) (F) :
    S.g w _ (widen U F) = len C (S.amp F) • S.g w E U := by
  have e : rk (⊤ : Sb (S.room .one F)) = len C (S.amp F) := by
    change (len C).sb (⊤ : Sb (tUnit C ⊗ₒ S.amp F)) = _
    simp
  rw [widen_rect, h.g_reindex _ (h.regular_rect hu (h.regular_top ..)),
    h.g_rect hu (h.regular_top ..), e]
  exact Matrix.ext fun _ _ => rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
