module

public import OAI.NumberTheory.Langlands.LawModel
public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.CategoryTheory.Langlands.BoxAc.ModuleBox
import OAI.NumberTheory.Langlands.ModelProof
import OAI.NumberTheory.Langlands.Law.Step
import OAI.NumberTheory.Langlands.StepExternal
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.CategoryTheory.Langlands.BoxAc.LawBox

/-!
# Keeping a shared law on a trail of coefficients

If `β:B → K` mimics `α:B → I` over I, realizations over I can be
interpreted along β instead, in external models over K. Move via
steps so all rectangle tests transfer. And mimicry lifts to a box.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac

open Law Filter

variable {I K : Ac.{0}}
    [Abel I] [Measured I] [Tensor I] [TensorMeasured I]
    [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {x : TFun I K}

section
variable [Serre.Available.{0}] {C B : Ac.{0}}
    {α : AF B I} {β : AF B K}

private abbrev boost (sc : x.Scales 1) {J : Type} (U : UFrame J) :
    TFun (Step U I) (Step U K) :=
  U.rankedFamilyT (fun _ => x) (fun _ => sc)

private theorem trail_eq (sc : x.Scales 1) (eq : observe (.id _) α = observe x.toAF β)
    {J : Type} (U : UFrame J) {n : ℕ}
    (p : Fmt (Step U I) (Fin n)) (q : Fmt B (Fin n)) :
    (len _).rk (p.pair (tensorBi _) ((q.map α).map (U.rankedDiag I))) =
    (len _).rk ((p.map (boost sc U).toAF).pair (tensorBi _) ((q.map β).map (U.rankedDiag K))) := by

  obtain ⟨r,⟨e⟩⟩ := Raw.exists_iso p
  rw [(len (Step U I)).respectsSplit.sq _ _
        (Fmt.pair_iso (tensorBi _) e (.refl ((q.map α).map (U.rankedDiag I)))),
      (len (Step U K)).respectsSplit.sq _ _
        (Fmt.pair_iso (tensorBi _) (e.map (boost sc U).toAF)
           (.refl ((q.map β).map (U.rankedDiag K))))]
  have h := r.rk_pair (Raw.const U (q.map α))
  have k := (r.image (fun _ => x) (fun _ => sc)).rk_pair (Raw.const U (q.map β))
  rw [Raw.image_top] at k
  exact tendsto_nhds_unique_of_eventuallyEq h k
    (.of_forall fun j => congrFun eq ⟨n,r.val j,q⟩)

/-- Realize externally over K with the same law on B. -/
theorem trail (sc : x.Scales 1) (eq : observe (.id _) α = observe x.toAF β)
    {L : TLaw C I} (h : Realizable L) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (_ : LengthComplete D)
      (_ : Tensor D) (_ : TensorMeasured D)
      (F : AF C D) (j : TFun K D),
      j.Scales 1 ∧ j.External ∧ L.pullCoeff α = observe F (β.seq j.toAF) := by
  obtain ⟨J,U,G,ci,e⟩ := h.step
  refine ⟨Step U K,_,_,inferInstance,_,inferInstance,G.seq (boost sc U).toAF,U.rankedDiagT K,
    U.rankedDiag_scales K,U.rankedDiag_external K,?_⟩
  rw [← e]
  exact funext fun t => trail_eq sc eq U (t.left.map G) t.right

end


variable {B : Ac.{0}}

abbrev track (x : TFun I K) (β : AF B K) :=
  BoxAc.eval ((ActionA.regular K).restrict x) β

omit [Abel I] [Measured I] [TensorMeasured I] [TensorMeasured K] in
private theorem track_obs (x : TFun I K) (β : AF B K) :
    observe x.toAF (track x β) =
      observeBi ((BoxAc.action B I).flip.post (track x β)) := by
  apply observeBi_iso
  let e := BoxAc.evalMove ((ActionA.regular K).restrict x) β
  refine ⟨fun i a => (tBraid ..).trans (e.app a i), ?_⟩
  intro i i' a a' f g
  change (x.map f ⊗ₐ (track x β).map g) ≫ₐ (tBraid ..).hom ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
  rw [← Mor.seq_assoc,tBraid_nat,Mor.seq_assoc, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (e.natural g f)

omit [TensorMeasured I] [TensorMeasured K] in
theorem track_eq {α : AF B I} {β : AF B K}
    (h : observe α (.id _) = observe β x.toAF) :
    observe (.id _) (track (.id I) α) = observe x.toAF (track x β) := by
  change observe (TFun.id I).toAF _ = _
  rw [track_obs,track_obs]
  have rank := (BoxAc.observe_eq_iff (track (.id I) α) (track x β)).mp h
  funext t
  rw [observeBi,observeBi,Test.pair,Test.pair,← Fmt.map_pair,← Fmt.map_pair]
  exact rank _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
