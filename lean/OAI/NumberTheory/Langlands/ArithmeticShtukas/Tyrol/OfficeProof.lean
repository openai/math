module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Office
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BerthProof

/-!
# OfficeLaw from Teller, playbill and path laws
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall PIT Collapse Chord
open _root_.CategoryTheory _root_.Filter DG

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {I : Type}

variable [CanvasLaw] [CastLaw] [BerthLaw] [PlayLaw] [SparkLaw]

namespace Booth.Valid

variable {X : Booth Q} {n} (h : X.Valid n)
include h

omit [CastLaw] [CanvasLaw] [PlayLaw] [SparkLaw] in
lemma ticket :
    X.scene.SoldAt .direct X.home Q.dir.old X.passbook.seed 1 := by
  unfold home till passbook
  erw [Berth.passbook_eq _ _ _ h.on_.feasible]
  refine h.on_.serving.sold h.link.some h.polished ?_ .direct _
  have z : (Route.id _).Safe Q.footing.cone Q.dir.cone :=
    (Route.Enters.of_maps (fun _ e => h.on_.bond.healthy.tube_footing e)).toSafe
  exact z.comp Q.safe_footing

omit [BerthLaw] in
lemma display :
    ∃ F : X.look, X.paid.Passport X.home (.id _) 1 F ∧
      Nonempty (X.seed.post F.h ≅ X.passbook.seed) ∧
      ∀ d a, X.Strong d a → a.BacksMap (X.till.mark d) F := by
  have y := (Heart.master X.desk.B.reader.heart).toGood
  unfold look home till passbook
  erw [Berth.passbook_eq _ _ _ h.on_.fea]
  refine ⟨X.desk.B.studio.look X.desk.mint Q.footing.cone .direct, ?_,
    ⟨Graph.Rep.isoPre (h.on_.studio.look .direct y).gen.some X.login⟩, ?_⟩
  · let F := X.desk.B.studio.look X.desk.mint Q.footing.cone .direct
    change X.paid.Passport (Berth.On.home h.on_.fea Q.cone) (.id _) 1 F
    rw [← h.on_.cone]
    exact h.on_.studio.passport _ y
  · rintro d a ⟨_,k⟩
    exact k.square h.on_.studio y (h.on_.spark d)

lemma office_of [PackLaw] [Test.RFLaw] : ∃ F, X.Office n F := by
  have v : X.passbook.Valid .direct n := by
    refine ⟨inferInstance, ?_, h.ticket.sold⟩
    unfold passbook
    erw [Berth.passbook_eq _ _ _ h.on_.fea]
    exact h.on_.serving.valid h.paid _
  obtain ⟨F,p,c,g⟩ := h.display
  refine ⟨F,h.polished.valid.ready,h.polished.valid.bench _,h.on_.studio.bench _,
    v.valid.bench,v,h.ticket,h.link.some.sold h.polished h.on_.polished _ _ Q.safe_footing,
    p,c,?_,g,h.on_.bond.healthy.tube_footing⟩
  intro d
  obtain ⟨a,k⟩ := h.on_.exists_strong .direct d
  exact ⟨a,_,k⟩

end Booth.Valid

theorem officeLaw [PackLaw] [Test.RFLaw] : OfficeLaw where
  active h := h.office_of

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
