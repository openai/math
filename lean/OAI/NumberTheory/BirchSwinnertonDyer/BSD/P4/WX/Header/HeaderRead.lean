module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardTraceBoth

/-!
# The readings on a bead leg

Positive/negative VP columns give exactly the bead columns at any index
because the Ward coordinates transport through the Step from hub and
the gauges were fixed compatibly. Thus the horizontal readings via
rational sections recover the bead columns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header
open _root_.CategoryTheory CategoryTheory SharedCat P2 Bead Log

open scoped ObjLinear
variable {C : Context} {W : WX C} (H : W.Header) (V : Primary) (i : W.α) (p : Nat.Primes) (τ : ℕ)

lemma step_pos (l) :
    (H.step.pullG (H.G p)).map ((H.head.dVP V p τ).row l) = (H.dVP V p τ).row l := by
  rw [dVP_row, dVP_row]
  exact H.step_record (H.G p) (H.D V τ) (H.S τ)
    ((H.head.ward τ).step_rowRear H.step (H.ward τ) (H.matches_key (H.S τ)).ps .solo V p l)

lemma step_neg (l) :
    (H.step.pullG (H.G p)).map ((H.head.nVP V p τ).col l) = (H.nVP V p τ).col l := by
  rw [nVP_col, nVP_col]
  exact H.step_record (H.G p) (H.S τ) (H.N V τ)
    ((H.head.ward τ).step_neg V p l H.step (H.ward τ) (H.matches_key (H.S τ)).ps)

private lemma columns_eq {K E X : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Category* X] [Preadditive X] [Linear K X] {S D : X} {L R : Columns K E S D}
    (e : ∀ l, L.row l = R.row l) : L = R :=
  Columns.ext fun v => L.row_ext fun l => by rw [L.col_row, e, R.col_row]

lemma bead_jetD :
    (H.bead i).jetD V p τ = (H.dVP V p τ).push (H.eval p i) := by
  rw [Bead.jetD_eq]
  exact columns_eq fun l => congrArg (H.eval p i).map (H.step_pos V p τ l)

lemma bead_jetN :
    (H.bead i).jetN V p τ = (H.nVP V p τ).push (H.eval p i) := by
  rw [Bead.jetN_eq]
  exact Columns.ext fun l => congrArg (H.eval p i).map (H.step_neg V p τ l)

abbrev Q (_ : W.Header) := Glass.rat C.R
abbrev QF (_ : W.Header) (p : Nat.Primes) := Glass.ratTowerPlus C.R p
abbrev qrep := H.rep H.Q

abbrev readDVP := (H.ward τ).readVP .solo V H.d (H.qrep (H.S τ)) (H.qrep (H.D V τ)) p

lemma readDVP_eq : H.readDVP V p τ = H.dVP V p τ := by
  unfold readDVP Ward.readVP
  erw [H.onRep H.Q (H.S τ) (H.QF p), H.onRep H.Q (H.D V τ) (H.QF p)]
  rfl

lemma readD :
    (H.ward τ).read .solo V H.d (H.qrep (H.S τ)) (H.qrep (H.D V τ)) i p =
      (H.bead i).jetD V p τ := by
  rw [bead_jetD, ← H.readDVP_eq]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header
