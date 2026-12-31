module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Spoke
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Room.Independent.AirSum
public import OAI.NumberTheory.Langlands.BTGaussian
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Gaussianity of the error after specialization

Given two dyadic systems in state space, the first available at
the hub, every displacement between its specialized image and the
second system is Gaussian. The intermediary for dyadic tail control
is cold zero: at the hub the displacement to cold is Gaussian; upon
specialization its calls are dominated by these.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter Topology _root_.MeasureTheory ProbabilityTheory EN Lab

variable {K : LabelKit} {G : Geo K}
variable {R : Room G} {I : Type*} {U : Ultrafilter I}
variable {A : ℕ → Lab K}
variable (e : ∀ n, Gate ((A (n+1)).prod (A (n+1))) (A n))

def Room.Low (R : Room G) {A : ℕ → Lab K}
    (e : ∀ n, Gate ((A (n+1)).prod (A (n+1))) (A n))
    (x : ∀ n, R.air U (A n)) : Prop :=
  ∀ n, R.move (e n) (R.pair (x (n+1)) (x (n+1))) = x n

namespace Room

open MeasureTheory.Langlands

lemma mass_air (B) : BT.mass (R.air U B) = 1 := Mist.mass.trans (R.mass B)

lemma calm (U : Ultrafilter I) : R.Low e (fun n => (0 : R.air U (A n))) := by
  intro n
  have z (B) : R.send U (fun _ => (0 : State G B)) = 0 := by
    change R.print (puff U (0 : I → State G B)) = 0
    rw [puff_zero, (R.ink B).zero]
  dsimp only
  rw [← z, ← R.send_pair, ← R.send_move]
  · simp only [zero_tens_zero, push_zero, z]
  all_goals exact light_const _

variable {e}

lemma Low.chain (h : R.Independent) {x y : ∀ n, R.air U (A n)}
    (hx : R.Low e x) (hy : R.Low e y) :
    SquareChain (fun n => displacement (x n) (y n)) := by
  intro n
  dsimp only
  rw [convOrZero_eq_conv, ← hx n, ← hy n, (R.slide (e n)).disp, h.pair]

lemma Low.tail (h : R.Independent) {p : ∀ n, Cloud U (State G (A n))}
    (hx : R.Low e (fun n => R.print (p n))) :
    DyadicTail (fun n => displacement (R.print (p n)) 0) := by
  apply (hx.chain h (calm e U)).dyadicTail
  · intro n
    exact isCenteredL2_displacement (mass_air _) (R.center _)
  · rw [← (R.ink (A 0)).zero, (R.ink _).bell]
    unfold bell
    infer_instance

end Room

namespace Spoke
variable {e} {H : Hub R U} {J : Type*} {V : Ultrafilter J} (D : Spoke H V)

lemma tail {B} {x y : R.air U B} (hx : H.Has x) (hy : H.Has y) (t : ℝ) :
    tail₂ (D.sp x) (D.sp y) t ≤ tail₂ x y t := by
  have sq {p q : R.air U B} (hp : H.Has p) (hq : H.Has q) :
      sqGap (D.sp p) (shift (D.sp q) t) ≤ sqGap p (shift q t) := by
    rw [← (D.drift B).move hq]
    exact mul_le_mul_of_nonneg_left
      (integral_mono ((BT.integrable_gap ..).mono_set Set.Ioi_subset_Ici_self) ((BT.integrable_gap ..).mono_set Set.Ioi_subset_Ici_self)
        ((D.drift B).tight_shift hp ((H.zone B).shifted hq t)))
      (by norm_num)
  exact Real.sqrt_le_sqrt (add_le_add (sq hx hy) (sq hy hx))

variable {p : ∀ n, Cloud U (State G (A n))} {q : ∀ n, Cloud V (State G (A n))}

lemma variance (h : R.Independent)
    (hp : R.Low e (fun n => R.print (p n)))
    (hq : R.Low e (fun n => R.print (q n)))
    (s : ∀ n, H.Has (R.print (p n))) (n : ℕ) :
    displacement (D.sp (R.print (p n))) (R.print (q n)) =
      bell (dist (D.sp (R.print (p n))) (R.print (q n))) := by
  have hz : R.Low e (fun k => D.sp (R.print (p k))) := by
    intro k
    dsimp only
    rw [← D.pair (s _) (s _), ← D.move _ (H.pair (s _) (s _)), hp k]
  have center (k) : rk (D.sp (R.print (p k))) = rk (R.print (q k)) :=
    (D.centered (s k)).trans (R.center _).symm
  have tail : DyadicTail (fun k => displacement (D.sp (R.print (p k))) 0) := by
    apply (hp.tail h).of_le
    intro t ht
    refine ⟨t,ht,1,fun k => ?_⟩
    rw [one_mul, excTail_displacement _ _ ht.le, excTail_displacement _ _ ht.le]
    simpa only [D.zero] using D.tail (s k) hub_zero t
  rw [displacement_eq_gaussianReal, center, sub_self, zero_pow (by decide), sub_zero]
  · exact (hz.chain h hq).gaussian_of_tail
      (fun k => isCenteredL2_displacement (Room.mass_air _) (center k))
      (tail.trans (hq.tail h).symm) n

end Spoke
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
