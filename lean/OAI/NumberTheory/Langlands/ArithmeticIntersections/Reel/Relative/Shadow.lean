module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Track
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Aperture
public import OAI.NumberTheory.Langlands.FBLMSCell
import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call

/-!
# Relative inequality localizations

`Shadows`: small ramp x shadows big ramp y. Includes removing
a spectator of rank one (`shade`) and passing to local
support (`focus`). Composable. Relative mean inequality
using x instead of y. In particular rate input can refer
to x itself (positive displacement masses actually coincide).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Relative

open CategoryTheory.Langlands Geometry.Langlands Probability.Langlands

open Set LForm _root_.MeasureTheory

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {N : LForm R} {I : Type}
  {x : I → Cell L} {y : I → Cell M} {z : I → Cell N}

def Shadows (x : I → Cell L) (y : I → Cell M) :=
  Replay (0 : Cell L).val (fun i => (x i).val) (0 : Cell M).val (fun i => (y i).val)

theorem Shadows.trans (h : Shadows x y) (k : Shadows y z) : Shadows x z :=
  Replay.trans h k

theorem focus {i : Mor P Q} {p : Mor Q R} (e : ShortExactA i p)
    (a : ∀ j, 0 ≤ y j) (d : ∀ j, Cell.project e.epic (y j) = 0) :
    Shadows (fun j => Cell.restrict e.monic (y j)) y := by
  unfold Shadows
  rw [← Cell.restrict_zero e.monic]
  refine restricted e (fun j => EBT.Cell.val_le.mpr (a j)) (fun j => ?_)
  rw [← Cell.val_project, ← Cell.val_project, d, Cell.project_zero]

open scoped Ac in
theorem shade [Subsingleton (Eval C)]
    (e : IsoA (P ⊗ₒ R) Q) (k : len (FG C) R = 1)
    (o : CForm.reframe e (Cell.tensor (0 : Cell L) (0 : Cell N)).val = (0 : Cell M).val)
    (w : ∀ i, CForm.reframe e (Cell.tensor (x i) (0 : Cell N)).val = (y i).val) :
    Shadows x y := by
  unfold Shadows
  rw [← o, ← funext w]
  exact (padded k fun i => EBT.Cell.same_val ..).trans (reframed e)

theorem Shadows.mass (h : Shadows x y) (i : I) :
    (displacement 0 (x i)).real (Ioi 0) = (displacement 0 (y i)).real (Ioi 0) := by
  have a := (callSecants_callPayoff (integrable_displacement 0 (x i))).right 0
  have b := (callSecants_callPayoff (integrable_displacement 0 (y i))).right 0
  have e t (ht : 0 ≤ t) :
      callPayoff (displacement 0 (x i)) t = callPayoff (displacement 0 (y i)) t := by
    rw [callPayoff_displacement, callPayoff_displacement, EBT.Cell.gap_eq, EBT.Cell.gap_eq,
      EBT.Cell.val_shift, EBT.Cell.val_shift, Replay.probe h i t ht]
  exact neg_inj.mp ((uniqueDiffWithinAt_Ioi _).eq_deriv _ a
    (b.congr (fun _ ht => e _ (le_of_lt ht)) (e _ le_rfl)))


variable [LMS.CompletionTheory.{0}]
  {A B : Row (FB C)}

private theorem rise {w : I → FB.system C B} (h : Shadows x (fun i => B.asCell (w i)))
    {g : Cell ((base A.obj).tensor L)} (hg : 0 ≤ g) :
    ∃ f : FB.system C (A * B), 0 ≤ f ∧ ∀ i v, v ≤ (0 : FB.system C A) →
      gap (Cell.tensor (A.asCell v) (x i)) g =
        (A * B).dim * gap ((FB.system C).mul v (w i)) f := by
  have z := Row.val_asCell_mul (A := A) (B := B) 0 0
  rw [(FB.system C).mul_zero_zero, Row.asCell_zero, Row.asCell_zero, Row.asCell_zero] at z
  obtain ⟨r, hr, sr, er⟩ := Replay.test h (0 : Cell (base A.obj)).val g.val
    (by rw [← Cell.val_tensor, Cell.tensor_zero]; exact EBT.Cell.val_le.mpr hg)
    (by rw [← Cell.val_tensor]; exact EBT.Cell.same_val ..)
  rw [← z] at hr sr
  obtain ⟨f, eq⟩ := (A * B).asCell.surjective ⟨r, sr⟩
  refine ⟨f, ?_, fun i v hv => ?_⟩
  · rw [← Row.asCell_le, Row.asCell_zero, eq]
    exact EBT.Cell.val_le.mp hr
  rw [← Row.gap_asCell, eq, EBT.Cell.gap_eq, EBT.Cell.gap_eq, Row.val_asCell_mul,
    Cell.val_tensor]
  exact congrArg ENNReal.toReal (er i _
    (EBT.Cell.val_le.mpr (by simpa using A.asCell_le.mpr hv)) (EBT.Cell.same_val ..))


variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

theorem Shadows.relative {s : Stage K (FB.system C)} (ok : s.Good)
    {small : s.Site → Cell L} {w : s.Site → FB.system C B}
    (h : Shadows small (fun q => B.asCell (w q)))
    {rate : ℝ} (mass : ∀ q, (displacement 0 (small q)).real (Ioi 0) ≤ rate)
    (ramp : (∀ q, B.dim * (displacement 0 (w q)).real (Ioi 0) ≤ rate) →
      Track s w s.H rate 0)
    {E : s.Site → FB.system C A} {p c : ℝ} (t : Track s E 0 p c)
    {g : Cell ((base A.obj).tensor L)} (hg : 0 ≤ g) :
    let d := fun q => gap (Cell.tensor (A.asCell (E q)) (small q)) g
    (d none ≤ s.mean (fun v => d (some v)) + 4 * (c * rate) * s.H none) ∧
      ∀ q, s.H q = 0 → d q = 0 := by
  have r : Track s w s.H rate 0 := ramp fun q => by
    have k := mass q
    rw [h.mass q, ← Row.asCell_zero, Row.displacement_asCell] at k
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal B.dim_pos.le] using k
  have m := t.ramp ok r
  obtain ⟨f, hf, e⟩ := rise h hg
  dsimp only
  simp_rw [fun q => e q (E q) (by simpa using t.cap q)]
  exact ⟨m.relative ok hf, fun _ hq => by rw [m.gap_zero hq hf, mul_zero]⟩

end Relative

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
