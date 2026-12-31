module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortBeatGridBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Params

/-!
# Transport of grid estimates

For persistence of darkness (Hj1), we'll need polynomial bounds for
grids of transport solutions along (short) ray segments, including
bounds on the mixed difference quotient.

`Breeze`: transport geometry along an O(1)-length path.
`Drifts`: the family is distributional and its endpoint data
and transport source have such bounds.

The idea: if the lower vertices are literally zero, simply transport
bounds (with step factors) on a single vertex. So we subtract milder
grids to get into this situation successively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Topology Ultra Distr MeasureTheory
open scoped FastInstances FastInstances.Normed
open Grid
open Generic (step poly)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Breeze (V : Hy (Grid (E → E))) (W : E → E)
    (p : ℝ → E) (s : Set ℝ) (a : ℝ) : Prop where
  start : a ∈ s
  connected : IsPreconnected s
  velocity : ∀ t ∈ s, HasDerivAt p (W (p t)) t
  soft : ∀ t ∈ s, Soft V (p t)
  limit : ∀ t ∈ s, ∀ i j, CNear (V i j) W (p t)

def across (V : Grid (E → E)) (u : Grid (Sq (E → F))) : Grid (Sq (E → F)) :=
  fun i j => fun t => fderiv ℝ (u i j) t (V i j t)

variable [FiniteDimensional ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

structure Drifts (V : Hy (Grid (E → E))) (p : ℝ → E)
    (s : Set ℝ) (a : ℝ) (u : Hy (Grid (Sq (E → F)))) : Prop where
  data : Mild u (p a)
  weak : ∀ t ∈ s, ∀ i j, HWeak (u i j) (p t)
  src : ∀ t ∈ s, Mild (across V u) (p t)

variable {V : Hy (Grid (E → E))} {W : E → E} {p : ℝ → E}
  {s : Set ℝ} {a t : ℝ} {x : E} {u v : Hy (Grid (Sq (E → F)))}

namespace Breeze

section

variable [UIdx]

def level : Option Bool → Option Bool → ℕ
  | none, none => 0
  | some _, none | none, some _ => 1
  | some _, some _ => 2

def coeffAt : Option Bool → Option Bool → Grid F → F
  | none, none => base
  | some b, none => one false b
  | none, some c => one true c
  | some b, some c => two b c

def weight (i j : Option Bool) := step⁻¹ ^ level i j

lemma diff_coeffAt {f g : Grid F} {i j}
    (low : ∀ k l, level k l < level i j → f k l = g k l) :
    weight i j • (f i j - g i j) = coeffAt i j f - coeffAt i j g := by
  cases i <;> cases j <;> simp only [coeffAt, weight, level, pow_zero, one_smul, pow_one, two_eq, one_eq]
  · rfl
  · rw [← smul_sub, show base f = base g from low _ _ (by simp [level]),
      sub_sub_sub_cancel_right]; rfl
  · rw [← smul_sub, show base f = base g from low _ _ (by simp [level]),
      sub_sub_sub_cancel_right]; rfl
  · rename_i b c
    rw [sq, mul_smul, ← smul_sub, show base f = base g from low _ _ (by simp [level]),
      show single false b f = single false b g from low _ _ (by simp [level]),
      show single true c f = single true c g from low _ _ (by simp [level]),
      sub_sub_sub_cancel_right, ← smul_sub, sub_sub_sub_cancel_right]

def trim (d : ℕ) (f : Grid F) : Grid F :=
  pack (if 0 < d then base f else 0)
    (fun i b => if 1 < d then one i b f else 0)
    (fun b c => if 2 < d then two b c f else 0)

set_option backward.isDefEq.respectTransparency.types false in
lemma coeffAt_trim (d : ℕ) (f : Grid F) (i j) :
    coeffAt i j (trim d f) = if level i j < d then coeffAt i j f else 0 := by
  cases i <;> cases j <;> simp [coeffAt, level, trim]

lemma agree (f : Grid F) (i j) {d} (le : level i j < d) : f i j = trim d f i j := by
  have pos : 0 < d := Nat.zero_le _ |>.trans_lt le
  conv_lhs => rw [← pack_self f]
  cases i <;> cases j <;> simp only [level] at le
  · simp only [trim, pack, ite_eq_left pos]
  · simp only [trim, pack, ite_eq_left pos, ite_eq_left le]
  · simp only [trim, pack, ite_eq_left pos, ite_eq_left le]
  · simp only [trim, pack, ite_eq_left pos, ite_eq_left le, ite_eq_left ((by decide : 1 < 2).trans le)]
end

lemma mild_iff : Mild u x ↔
    ∀ i j, DB poly (fun t => coeffAt i j (fun k l => u k l t)) x 1 := by
  constructor
  · intro h i j
    cases i <;> cases j
    · exact h.base
    · exact h.first true _
    · exact h.first false _
    · exact h.both _ _
  · intro h
    refine .by_face (h none none) (fun k b => ?_) (fun b c => h (some b) (some c))
    cases k
    · exact h (some b) none
    · exact h none (some b)

lemma mild_edge {i j} (h : Mild u x) (g : Mild v x)
    (low : ∀ [UIdx] k l, level k l < level i j → ∀ [RIdx], u k l = v k l) :
    DB poly (weight i j • (u i j - v i j)) x 1 :=
  ((mild_iff.mp h i j).sub (mild_iff.mp g i j)).grid_eq fun t =>
    diff_coeffAt (fun k l lt => congrFun (low k l lt) t)

variable [Operations] [FiniteDimensional ℝ F]
variable (b : Breeze V W p s a)
include b

lemma edge (h : Drifts V p s a u) (g : Drifts V p s a v)
    {i j} (low : ∀ [UIdx] k l, level k l < level i j → ∀ [RIdx], u k l = v k l)
    (ht : t ∈ s) :
    DB poly (weight i j • (u i j - v i j)) (p t) 1 := by
  refine db_transport .poly b.connected b.start ht (fun q m => b.limit q m i j)
    (C := fun _ => 0) (fun _ _ => .const (.const _)) b.velocity ?_ ?_
    (mild_edge h.data g.data low)
  · exact fun q m => .of_ev fun y n =>
      (((h.weak q m i j).sub (g.weak q m i j)).ev n).mono fun w =>
        w.clm (weight i j • ContinuousLinearMap.id ℝ F)
  intro q m
  refine (mild_edge (i := i) (j := j) (h.src q m) (g.src q m) ?_).congr fun y n => ?_
  · intro _ k l lt _
    unfold across
    rw [low k l lt]
  · exact (((h.weak q m i j).ev n).and ((g.weak q m i j).ev n)).mono fun z => by
      intro _
      rw [zero_apply, add_zero, fderiv_const_smul_field, Pi.smul_apply,
          fderiv_sub (z.1.reps.cd.differentiableAt (by simp))
            (z.2.reps.cd.differentiableAt (by simp))]
      rfl

omit [Operations] in
lemma drifts (mild : ∀ t ∈ s, Mild v (p t)) : Drifts V p s a v :=
  ⟨mild _ b.start, fun t m i j => ((mild t m).vertex i j).hweak, fun t m =>
    (mild t m).fderiv.bilinear (b.soft t m) (.apply ℝ F)⟩

theorem mild (h : Drifts V p s a u) (ht : t ∈ s) : Mild u (p t) := by
  rw [mild_iff]
  intro i j
  induction d : level i j using Nat.strong_induction_on generalizing i j t with
  | _ deg ih =>
    let v : Hy (Grid (Sq (E → F))) := fun k l => fun x => trim deg (fun r c => u r c x) k l
    have tame (q : ℝ) (m : q ∈ s) : Mild v (p q) := by
      rw [mild_iff]
      intro k l
      simp only [v, coeffAt_trim]
      split
      · exact ih _ ‹_› m k l rfl
      · exact DB.zero
    have low : ∀ [UIdx] k l, level k l < level i j → ∀ [RIdx], u k l = v k l :=
      fun k l le => funext fun x => agree (fun r c => u r c x) _ _ (by rwa [d] at le)
    refine (b.edge h (b.drifts tame) low ht).grid_eq fun x => ?_
    change _ = weight i j • (u i j x - v i j x)
    rw [diff_coeffAt (fun k l lt => congrFun (low k l lt) x)]
    simp [v, coeffAt_trim, d]

end Breeze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat
