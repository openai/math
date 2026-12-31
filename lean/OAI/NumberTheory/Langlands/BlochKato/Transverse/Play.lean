module

public import OAI.NumberTheory.Langlands.BlochKato.Gesture
public import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# A finite swing

For a frame with cell scores that are curves, the `bill` is the weighted
sum of squared energies; in a polygon computation also shifted against
a large scalar curve. Here we book the net cost of imposing a first
set of conditions and tightening some *other* conditions it implies,
in a different frame.

The two frames (west, east) refine a common coarse one. Gross costs
measured on:
* west: west target minus the weighted slot contribution;
* via: middle target minus coarse contribution;
* east: final east target minus coarse contribution.

Cost: west + east − via.

Final targets on each ray either use west or east as determined in
advance. When it's west, via = east there (so no tightening);
when east, west = via.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

/-- A finite swing. -/
structure Swing (m : Mesh) (E J : Type) [CompleteLattice E] where
  W : Type
  K : Type
  T : Type
  [westFin : Fintype W]
  [viaFin : Fintype K]
  [eastFin : Fintype T]
  w : W → K
  t : T → K
  west : CellFrame E W
  east : CellFrame E T
  common : west.push w = east.push t
  x : J → W → ℝ
  y : J → K → ℝ
  slots (j i) : x j i ≤ y j (w i)
  right : m.Index → Bool
  start : W → Curve m
  via : K → Curve m
  finish : T → Curve m
  old (s : m.Index) (i) : (start i).eval s.val ≤ (via (w i)).eval s.val
  tighten (s : m.Index) (i) : (finish i).eval s.val ≤ (via (t i)).eval s.val
  hold (s) (h : right s = true) (i) : (start i).eval s.val = (via (w i)).eval s.val
  stay (s) (h : right s = false) (i) : (finish i).eval s.val = (via (t i)).eval s.val

attribute [instance] Swing.westFin Swing.viaFin Swing.eastFin

variable {m : Mesh} {E J I : Type} [CompleteLattice E] [Ranked E] [Fintype I]

open scoped RealInnerProductSpace

def bill (w : I → ℝ) (b : I → Curve m) :=
  ∑ i, w i * ‖b i‖^2

def avg (w : I → ℝ) (b : I → Curve m) :=
  ∑ i, w i • b i

lemma avg_eval (w : I → ℝ) (b : I → Curve m) (s : m.Index) :
    (avg w b).eval s.val = ∑ i, w i * (b i).eval s.val := by
  simp [avg,← Curve.inner_tent_right, sum_inner,real_inner_smul_left]

lemma bill_shift {w : I → ℝ} (hw : ∑ i, w i = 1) (b) (P : Curve m) :
    bill w (fun i => P - b i) / 2 = ‖P‖^2/2 - ⟪P,avg w b⟫ + bill w b/2 := by
  suffices bill w (fun i => P - b i) = ‖P‖^2 - 2 * ⟪P,avg w b⟫ + bill w b by
    rw [this]; ring
  simp only [bill,norm_sub_sq_real,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,hw,one_mul,avg,inner_sum,Finset.mul_sum,
    real_inner_smul_right]
  simp_rw [mul_left_comm _ (2:ℝ)]

def viewRay (b : I → Curve m) (s : m.Index) (i : I) := (b i).eval s.val

def mixSlots {X : Type} [AddCommMonoid X] [Module ℝ X] [Fintype J]
    (d : J → X) (x : J → I → ℝ) (i : I) : X :=
  ∑ j, x j i • d j

namespace Swing

variable (S : Swing m E J)

def base [CutOK E] (j) := S.west.point (S.x j)

def final [CutOK E] (s : m.Index) :=
  if S.right s then S.east.point (viewRay S.finish s)
  else S.west.point (viewRay S.start s)

def leftMass i := rk (S.west.cell i)
def rightMass i := rk (S.east.cell i)

variable [Fintype J]

def cost (a : J → Curve m) :=
  bill S.leftMass (S.start - mixSlots a S.x) +
  bill S.rightMass (S.finish - mixSlots a S.y ∘ S.t) -
  bill S.rightMass (S.via ∘ S.t - mixSlots a S.y ∘ S.t)

lemma continuous_cost : Continuous S.cost := by
  unfold cost bill
  simp only [Pi.sub_apply,Function.comp_apply,mixSlots]
  fun_prop

variable [CutOK E]

omit [Fintype J] in
lemma mean (s : m.Index) :
    (S.final s).mean =
      (avg S.leftMass S.start).eval s.val + (avg S.rightMass S.finish).eval s.val -
      (avg S.rightMass (S.via ∘ S.t)).eval s.val := by
  simp only [avg_eval,Function.comp_apply,leftMass,rightMass]
  cases h : S.right s
  · simp only [final,h,Bool.false_eq_true,↓reduceIte,CellFrame.mean_point,S.stay s h,
      add_sub_cancel_right,viewRay]
  · simp only [final,h,↓reduceIte,CellFrame.mean_point, S.hold s h, viewRay]
    let f (i) := (S.via i).eval s.val
    rw [← S.west.sum_push S.w f,S.common,S.east.sum_push]
    dsimp [f]
    ring

omit [Fintype J] in
/-- Combine the three excess vectors used for fee computation. -/
lemma excess (x : S.W → Curve m) (y : S.K → Curve m) (s : m.Index) :
    (avg S.leftMass (S.start - x) +
     avg S.rightMass (S.finish - y ∘ S.t) -
     avg S.rightMass (S.via ∘ S.t - y ∘ S.t)).eval s.val =
       (S.final s).mean - ∑ i, S.leftMass i * (x i).eval s.val := by
  simp only [S.mean,Curve.eval_sub,Curve.eval_add,avg_eval,Pi.sub_apply,mul_sub,
    Finset.sum_sub_distrib]
  ring

end Swing

/-- All finite swings are paid for. -/
def Pays [Fintype J] [CutOK E] (a : J → Curve m) (y : J → Score2 E)
    (f : (m.Index → Score2 E) → ℝ) :=
  ∀ S : Swing m E J, S.base = y → f S.final ≤ S.cost a

end OAI.NumberTheory.Langlands.BlochKato.Transverse
