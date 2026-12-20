module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Condition
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Label
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Restrict
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Product
import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Neutral
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor

/-! # Conditioning on fine events -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Arr Ob Coh

variable {D : Coh} [D.Core] [D.C.Linear KB]

omit [D.Core] in
private theorem block {X : AG.Space KB} {G F : D.LineAction X}
    (h : F.Ex) (l : F.Linear) (n : D.Neutral (F.obj 0))
    {i p} (r : G.Retract F i p) {U} (e : i.im = U) :
    Block G F U := by
  subst U
  exact ⟨r.ex h, r.linear l, (r.obj 0).neutral n,
    fun L => (r.obj L).reg_im, fun L => (r.obj L).r, fun L => (r.obj L).d⟩

variable {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → Quaternion ℝ}
  {c : CalBase D a I Z} {L : c.FineLabel}
  (hc : c.Good s) (lin : c.Linear) (fine : c.FineAction L)

private def restrict (L : c.FineLabel) : c.Condition where
  unary ρ := (c.F ρ).onEvent L
  pair ρ τ := (c.G ρ τ).onEvent (L.tensor L)
  rect ρ τ J K := (c.G ρ τ).retract
    (c.B.incl (L.cut J) * c.B.incl (L.cut K)) (L.cutProj J * L.cutProj K)

omit [D.C.Linear KB] in
private theorem neutral_pair (hc : c.Good s) (ρ τ) :
    D.Neutral ((c.G ρ τ).obj 0) :=
  (hc.product ρ τ).neutral (hc.neutral_zero ρ) (hc.neutral_zero τ)

section
include hc lin fine

private theorem rect (ρ τ) {J K} (hJ : MeasurableSet J) (hK : MeasurableSet K) :
    Block ((restrict L).rect ρ τ J K) (c.G ρ τ) ((L.tensor L).cut (J ×ˢ K)) ∧
    ∃ γ, ((restrict L).rect ρ τ J K).Product c.left c.right
      ((restrict L).unary ρ J) ((restrict L).unary τ K) γ := by
  have a := L.cut_retract J
  have b := L.cut_retract K
  have hp : (c.B.incl (L.cut J) * c.B.incl (L.cut K)) ⊚ (L.cutProj J * L.cutProj K) =
      (L.tensor L).proj (J ×ˢ K) := by
    rw [← comp_mul_comp (a.right.tgt.trans a.left.src.symm) (b.right.tgt.trans b.left.src.symm),
      L.comp_cutProj, L.comp_cutProj, L.proj_tensor L hJ hK]
  have k := hp.symm ▸ fine.pair ρ τ (J ×ˢ K)
  have r := (c.G ρ τ).retract_spec (a.mul b) k.acts
  refine ⟨block (hc.ex_pair ρ τ) (lin.pair ρ τ) (neutral_pair hc _ _) r ?_,
    _, ((hc.product ρ τ).retract (fine.unary ρ J).onEvent (fine.unary τ K).onEvent r k).1⟩
  rw [← (a.mul b).im, hp]
  rfl

private theorem restrict_good : (restrict L).Good L where
  unary ρ J := block (hc.ex ρ) (lin.unary ρ) (hc.neutral_zero ρ)
    (fine.unary ρ J).onEvent (im_incl (L.cut_le_full J))
  pre ρ J := (fine.unary ρ J).onEvent_obj
  map ρ J l m _ hf := ((fine.unary ρ J).onEvent.map l m hf).left
  full ρ := LineAction.onEvent_full (fine.unary ρ _)
  add ρ := LineAction.onEvent_add (fine.unary ρ)
  pair ρ τ E := block (hc.ex_pair ρ τ) (lin.pair ρ τ) (neutral_pair hc ρ τ)
    (fine.pair ρ τ E).acts.onEvent (im_incl ((L.tensor L).cut_le_full E))
  add_pair ρ τ := LineAction.onEvent_add (fun E => (fine.pair ρ τ E).acts)
  rect ρ τ _ _ hJ hK := (rect hc lin fine ρ τ hJ hK).1
  product ρ τ _ _ hJ hK := (rect hc lin fine ρ τ hJ hK).2

end

public theorem condition : ConditionThm where
  exists_condition hc lin fine := ⟨_, restrict_good hc lin fine⟩

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
