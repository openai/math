module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Answer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.FaceProof


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
variable {L : Ledger k C} {t : Track k} {F : Finset ℕ ⥤ C}

lemma Track.ref_le (t : Track k) (I n) : Desk.reference k ≤ t.stage I n := by
  rw [← t.stage_empty n]
  exact t.stage_le (Finset.empty_subset I) le_rfl

theorem faceQuasi (P : Page L) (v : View L t F) :
    let R := Desk.reference k
    let D := 𝟙 _ - P.rot R 1
    ∃ q : Model D ⟶ (cube ℕ).cochain F, QuasiIso q ∧
      (∀ (i : ℕ) (S) (a : t.At {i} S) (u : R ≤ t.stage {i} (L.deep S)),
        q.f 1 ≫ (cube ℕ).π F 1 {i} ≫ v.proj a = L.send u ≫ P.eval (a.ready le_rfl)) ∧
      (∀ (α : L.Operator) (β : F ⟶ F),
        P.Compatible α → v.Compatible α β →
        ∃ w, Model.map D D (α.seat R) (α.seat R) w ≫ q = q ≫ (cube ℕ).cochainMap β) := by
  exact FaceProof.faceQuasi P v

theorem faceAnswer (P : Page L) (v : View L t F)
    (mono : Mono (𝟙 _ - P.rot (Desk.reference k) 1)) :
    ∃ A : Answer (𝟙 _ - P.rot (Desk.reference k) 1) (Coh ((cube ℕ).cochain F)),
      ∀ (α : L.Operator) (β : F ⟶ F),
        P.Compatible α → v.Compatible α β →
        A.Compatible (α.seat (Desk.reference k)) (onH ((cube ℕ).cochainMap β)) := by
  let R := Desk.reference k
  let D := 𝟙 _ - P.rot R 1
  obtain ⟨q, hq, -, h⟩ := faceQuasi P v
  let A : Answer D (Coh (Model D)) :=
    ⟨Model.vanishing D mono, _, Model.ses D mono⟩
  refine ⟨A.transport (Transport.qi q), fun α β hα hβ => ?_⟩
  obtain ⟨w, hw⟩ := h α β hα hβ
  refine Answer.Compatible.transport ?_ (Transport.qi_comm q hw)
  exact (Model.q_natural (Model.map D D (α.seat R) (α.seat R) w)).symm

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
