module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Theatre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.BitTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JetPrivacy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ProCompletion.ProCompletionImpl

/-!
# The tested realisation as jet theatre

Unary slots. Allows arbitrary spectators.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat Box P3 Jets

variable (R : Realization)

/-- Pro-completion chosen once for all tests. -/
def testPro : ProCompletion (R.TestCat 2) :=
  Classical.choice (ProCompletion.nonempty _)

variable [R.World] (D : R.Rect) (x : ℝ) (m : ℕ) [NeZero m]

omit [R.World] in
theorem update_inf (p q : Pole) :
    D.update x (p ⊓ q) = D.update x p ⊓ D.update x q := by
  ext1 i; by_cases h : i = x <;> simp [h]

@[expose, instance_reducible]
def theatreWith : Theatre R.testPro where
  W := {
    (R.bitSheet m).reindex (D.update x) (R.update_inf D x)
    with toFunctor := { Box.axis (R.rectW ⋙ R.bitTest m) D x with
      obj p := (R.bitTest m).obj (R.rectW.obj (D.update x p)) } }
  jet p j s := R.bitField m _ (R.jetAt (D.update x p) x j s)
  pull_jet {p q} h j s := by
    let le : D.update x p ≤ D.update x q := update_le_update_iff.mpr h
    have e := R.pull_bitField m le (R.jetAt (D.update x q) x j s)
    rw [← bitField_crop R m (D.update x p), rect_inf_jetAt R le] at e
    exact e
  jet_anti p j _ _ le := R.bitField_mono m _ (R.jetAt_anti _ _ _ le)
  jet_zero p j := by rw [jetAt_zero]; exact R.bitField_rect m _
  binary := binary_axis (R.rectW ⋙ R.bitTest m) D x
  factor := (D.update x R.ref).volume * bits m / R.b
  factor_nonneg := div_nonneg (mul_nonneg (volume_nonneg _) (bits_nonneg m)) R.b_pos.le
  len_obj p := by
    change len ((R.bitTest m).obj (R.rectW.obj (D.update x p))) = _
    rw [len_bitTest_rect, volume_update]
    rw [show ratio R.ref p = p.width⁺ / R.b by rw [← R.width_ref]; rfl]
    ring

@[expose, instance_reducible]
def theatre : Theatre R.testPro :=
  { R.theatreWith .base x m with W :=
      { (R.theatreWith .base x m).W with toFunctor := R.unary x ⋙ R.bitTest m } }

abbrev stage := (R.theatre x m).toStage

theorem stage_W : (R.stage x m).W.toFunctor = R.unary x ⋙ R.bitTest m := rfl

theorem theatre_factor : (R.theatre x m).factor = bits m / R.b := by
  change (single x R.ref : R.Rect).volume * _ / _ = _
  rw [single_ref, volume_base, one_mul]

omit [R.World] in
/-- Field of a job. -/
@[expose]
def jobField (A : Job) : R.B.Privacy :=
  R.rect D ⊓ A.inf (fun z => R.jetAt D x z.1 z.2)

omit [R.World] in
lemma q_le_jobField (A) : R.q ≤ R.jobField D x A :=
  le_inf (R.q_le_rect D) (Finset.le_inf (fun _ _ => R.q_le_jetAt ..))

omit [R.World] in
lemma jobField_le_rect (A) : R.jobField D x A ≤ R.rect D := inf_le_left

omit [R.World] in
lemma jobField_le_jetAt {A : Job} {j : JetIndex} {s} (h : (j,s) ∈ A) :
    R.jobField D x A ≤ R.jetAt D x j s :=
  le_trans inf_le_right (Finset.inf_le h)

theorem theatreWith_jet (p j s) :
    (R.theatreWith D x m).jet p j s =
      R.bitField m _ (R.jetAt (D.update x p) x j s) := rfl

theorem theatreWith_cut (p A) :
    (R.theatreWith D x m).cut p A = R.bitField m _ (R.jobField (D.update x p) x A) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [jobField, Finset.inf_empty, inf_top_eq, bitField_rect]; rfl
  | @insert z A _ ih =>
      have e : R.jobField (D.update x p) x (insert z A) =
          R.jetAt (D.update x p) x z.1 z.2 ⊓ R.jobField (D.update x p) x A :=
        by rw [jobField, Finset.inf_insert, inf_left_comm]; rfl
      rw [e, bitField_inf _ _ _ _ (R.q_le_jobField ..)]
      rw [Stage.cut, Finset.inf_insert]
      exact congrArg₂ _ rfl ih

theorem theatreWith_lower {p q : Pole} (le : p ≤ q) :
    (R.theatreWith D x m).W.cut le =
      R.bitField m (D.update x q) (R.rect (D.update x p)) :=
  R.bitSheet_cut m (update_le_update_iff.mpr le)

theorem stage_jet (p j s) :
    (R.stage x m).jet p j s =
      R.bitField m (single x p) (R.jetAt (single x p) x j s) := rfl

theorem stage_cut (p A) :
    (R.stage x m).cut p A =
      R.bitField m (single x p) (R.jobField (single x p) x A) :=
  R.theatreWith_cut .base x m p A

theorem stage_lower {p q : Pole} (le : p ≤ q) :
    (R.stage x m).W.cut le =
      R.bitField m (single x q) (R.rect (single x p)) :=
  R.theatreWith_lower .base x m le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
