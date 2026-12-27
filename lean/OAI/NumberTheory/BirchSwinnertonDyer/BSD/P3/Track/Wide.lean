module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Weft.Guards
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameRename
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar.Widen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar.Unique

/-!
# Passing from wide-null to wide in refinement

At tower level. The output is a refined scalar frame,
with phase bonus, and with agreement on the ordinary
system that realizes the prescribed kernels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Track

open P2 Refinement SharedCat Log

variable {R : Realization} [R.World] {c p : Nat.Primes} {z : ℝ}
variable (M : Refinement R z c p) (σ : SeatMode p)

abbrev Thick :=
  Scalar (WideLayout _ Seam (ink_nn R p)) (.any (Silk R c)) (richer M)

abbrev retract (X : Thick M) :=
  X.rename (renameOrd (RefinedPole p) R.ref_nn) (renameOrd_admits _ _ _)

/- Repackage the restriction via its raw data; no need to compare
whole scalars including VP data definitionally. -/

abbrev front (X : Thick M) := (retract M X).restrict (wideNull_le_wide _)
abbrev rear (X : Thick M) := back M (X.restrict (wideNull_le_wide _))

section
variable (X : Thick M)

theorem flip : (front M X).sheet = (rear M X).sheet := by
  unfold front retract rear back
  rw [Scalar.sheet_restrict,Scalar.sheet_rename,Scalar.sheet_rename,Scalar.sheet_restrict]
  rfl

def behind (u : (front M X).Eqv (stock M)) : (rear M X).Eqv (stock M) :=
  Scalar.extrude (Scalar.Print.Match.move (flip M X) rfl
    (Scalar.imprint u))

def ahead (u : (rear M X).Eqv (stock M)) : (front M X).Eqv (stock M) :=
  Scalar.extrude (Scalar.Print.Match.move (flip M X).symm rfl (Scalar.imprint u))

end

structure Cloth where
  X : Thick M
  good : X.GoodFrame
  bonus {I : Type} [Finite I] (B : AxBlock (Axis z) I) :
    IsProjectiveFrame 0 0 (phaseBonus p).Rule (X.wide B)
  link : (retract M X).Eqv (stockwide M)
  realizes : (pattern M σ).Realizes (X := X.restrict (wideNull_le_wide _))
    (behind M X (link.restrict (wideNull_le_wide _)))

theorem canMake : Nonempty (Cloth M σ) := by
  obtain ⟨T⟩ := weft M σ
  obtain ⟨_,s⟩ := golds_sound M
  have h : 0 < mass (inkRef R p) := by simpa [inkRef,tintpole] using R.b_pos
  have : LatticeApart (RefinedPole p) := by
    constructor
    intro P Q hp hq
    rw [RefinedPole.apart_iff,Pole.apart_iff hp.1 hq.1,Duration.apart_iff_abs,
      abs_of_nonneg hp.2,abs_of_nonneg hq.2]
    exact ⟨fun a => RefinedPole.ext a.1 a.2,
      fun a => ⟨congrArg RefinedPole.away a,congrArg RefinedPole.here a⟩⟩
  obtain ⟨X,⟨e⟩,g,b⟩ := T.X.widen h s T.nullData
  have : (retract M X).Framed := X.framed_renameOrd R.ref_nn
  let f := (e.rename (route R z p).toRename (route R z p).admits).trans T.link
  obtain ⟨u,hu,-⟩ := Scalar.eqv_wideNull (retract M X) (stockwide M) (ahead M X f)
  refine ⟨X,g,b,u,?_⟩
  change u.restrict _ = _ at hu
  rw [hu]
  exact T.transfer e _ (fun _ => rfl)

def clothAt := (canMake M σ).some

abbrev cloth := clothAt M .absolute

namespace Cloth

variable {M σ} (T : Cloth M σ)

abbrev thin : Weft M σ where
  X := T.X.restrict (wideNull_le_wide _)
  link := behind M T.X (T.link.restrict (wideNull_le_wide _))
  realizes := T.realizes

/-! ### Evaluating the cloth at a finite level -/

variable (n : ℕ)

abbrev level := T.X.baseChange (bob R c n) (rich_pay M n)

variable (M) in
abbrev ground :=
  (R.framem (c.val ^ n)).rename (renameAxes (incl z) R.ref_nn) (M := M.palettePlus n) (M.le_plus n)

abbrev terrace := (T.level n).rename (renameOrd (RefinedPole p) R.ref_nn) (renameOrd_admits _ _ _)

variable (M) in
theorem ground_sheet :
    ((stockwide M).baseChange (bob R c n) (rich_pay M n)).sheet = (ground M n).sheet := by
  unfold stockwide ground Realization.framem
  rw [Scalar.sheet_bc,Scalar.sheet_rename,Scalar.sheet_bc,Scalar.sheet_rename,Scalar.sheet_bc]
  rfl

theorem terrace_sheet :
    ((retract M T.X).baseChange (bob R c n) (rich_pay M n)).sheet = (T.terrace n).sheet := by
  unfold retract terrace level
  rw [Scalar.sheet_bc,Scalar.sheet_rename,Scalar.sheet_rename,Scalar.sheet_bc]
  rfl

/-- From ordinary to refined on ordinary twists, after specializing. -/
def pass : (ground M n).Eqv (T.terrace n) :=
  Scalar.extrude (Scalar.Print.Match.move (ground_sheet M n) (terrace_sheet T n)
    (Scalar.imprint (T.link.symm.baseChange _ _)))

theorem level_good : (T.level n).GoodFrame :=
  letI := T.good
  T.X.goodFrame_baseChange _ _

theorem pass_app {D} (d : (WideLayout (Axis z) Seam R.ref_nn).Good D) :
    (T.pass n).rawApp d = (pick R c n).map (T.link.symm.rawApp d) := by rfl

theorem back_app {D} (d : (WideLayout (Axis z) Seam R.ref_nn).Good D) :
    (T.pass n).symm.rawApp d = (pick R c n).map (T.link.rawApp d) := by
  change inv _ = _
  rw [IsIso.inv_eq_of_hom_inv_id]
  erw [pass_app, ← Functor.map_comp]
  erw [IsIso.inv_hom_id]
  exact (pick R c n).map_id _

theorem pass_red {m n : ℕ} (h : m ≤ n) :
    ScalarCore.Eqv.Sent (R.red (pow_dvd_pow c.val h))
      (T.pass n).toEqv (T.pass m).toEqv := by
  constructor
  intro D d
  rw [pass_app,pass_app]
  exact pick_sent R c _ h

theorem level_bc {m n : ℕ} (h : m ≤ n) (s) :
    (T.level n).baseChange (R.redHom (pow_dvd_pow c.val h)) s = T.level m := by
  unfold level
  rw [Scalar.baseChange_trans]
  exact T.X.baseChange_congr (same_bob R c h)

theorem level_bonus {I : Type} [Finite I] (B : AxBlock (Axis z) I) :
    IsProjectiveFrame 0 0 (phaseBonus p).Rule ((T.level n).wide B) := by
  exact (T.bonus B).map_same (RawOver.baseChange _ (rich_pay M n B.s))

end Cloth
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
