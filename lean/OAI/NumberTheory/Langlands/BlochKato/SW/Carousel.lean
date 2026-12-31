module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.SW.Spin
import OAI.NumberTheory.Langlands.BlochKato.SW.Wheel

/-!
# Square wheels

Transport demand and projection fields to square markers.
The detuning polynomial lifts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

section
variable {n : ℕ}

section
variable {R : Type} [Ring R] (X Y : Matrix (Fin n) (Fin n) R)

lemma pin_add : opPin (X+Y) = opPin X + opPin Y := by
  ext i j; simp [opPin_apply]; split <;> simp

lemma pin_sub : opPin (X-Y) = opPin X - opPin Y := by
  ext i j; simp [opPin_apply]; split <;> simp

end

variable (X Y : Cub n)

lemma pin_smul (c : ℝ) : opPin (c • X) = c • opPin X := by
  simpa only [Complex.coe_smul] using opPin_smul X (c : ℂ)

lemma pin_adj : opPin Xᴴ = (opPin X)ᴴ := by
  ext i j
  by_cases e : i.2 = j.2
  · simp [opPin_apply,e]
  · simp [opPin_apply,e,Ne.symm e]

@[fun_prop] lemma continuous_pin :
    Continuous (opPin : Cub n → Box n) := by
  refine continuous_matrix fun i j => ?_
  simp only [opPin_apply]
  split
  · fun_prop
  · exact continuous_const

lemma pin_crowd : opPin (crowd X) = crowd (opPin X) := by
  rw [crowd,opPin_mul,pin_adj,pin_add,opPin_one,crowd]

lemma pin_detune : opPin (detune X) = detune (opPin X) := by
  rw [detune,opPin_mul,pin_adj,pin_sub,opPin_one,detune]

variable {X Y}

lemma Spin.pin (h : Spin X) : Spin (opPin X) where
  left := by rw [← pin_adj,← opPin_mul,h.left,opPin_one]
  right := by rw [← pin_adj,← opPin_mul,h.right,opPin_one]

lemma Blend.pin (h : Blend X Y) : Blend (opPin X) (opPin Y) := by
  induction h with
  | self => exact .self
  | const => rw [pin_smul,opPin_one]; exact .const _
  | add _ _ a b => rw [pin_add]; exact a.add b
  | mul _ _ a b => rw [opPin_mul]; exact a.mul b

lemma TunedTo.pin {t} (h : TunedTo X Y t) : TunedTo (opPin X) (opPin Y) t where
  proj := ⟨by rw [← pin_adj,h.proj.adj], by rw [← opPin_mul,h.proj.idem]⟩
  tuned := by rw [← pin_detune,← opPin_mul,h.tuned,pin_smul]
  blend := by rw [← pin_detune]; exact h.blend.pin

end

/-- Share u with base matrix X for field of mean d I.
If d vanishes fall back to unweighted posting. -/
def share {ι : Type} [DecidableEq ι] (d u : ℝ) (X : Matrix ι ι ℂ) :=
  if d = 0 then u • 1 else (u / d) • X

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

lemma Bright.pin {X : B.C.base.G → Cub n} {d}
    (c : Continuous X) (m : (∫ v, X v ∂haarProb B.C.base.G) = d • 1) :
    Bright (fun v => opPin (X v)) d where
  continuous := continuous_pin.comp c
  mean := by rw [through _ c opPin pin_add (fun _ _ => pin_smul ..),m,pin_smul,opPin_one]

lemma Bright.share {X : B.C.base.G → Box n} {d} (h : Bright X d) (u) :
    Bright (fun v => SW.share d u (X v)) u := by
  unfold SW.share
  by_cases hd : d = 0
  · simp only [ite_eq_left hd]; exact Bright.const u
  simp only [ite_eq_right hd]
  exact ⟨(continuous_const (y:=u/d)).smul h.continuous,
    by rw [integral_smul,h.mean,smul_smul,div_mul_cancel₀ _ hd]⟩

def ticketFee {n : ℕ} (charge d a : ℝ) (X : Box n) :=
  - (block n * (charge - a*d) + a * tr X)

lemma block_eq_card (n : ℕ) : block n = Fintype.card (Sq n) := by simp [block,Sq]

lemma Bright.fee {X : B.C.base.G → Box n} {d} (h : Bright X d) (charge a) :
    Continuous (fun v => ticketFee charge d a (X v)) ∧
    (∫ v, ticketFee charge d a (X v) ∂haarProb B.C.base.G) = -(block n * charge) := by
  unfold ticketFee
  constructor
  · exact (continuous_const.add
      (continuous_const.mul (continuous_tr.comp h.continuous))).neg
  · rw [integral_neg, integral_add (integrable_const _)
      ((integrable_compact (f:=fun y => tr (X y)) (continuous_tr.comp h.continuous)).const_mul _),
      integral_const_mul a,through _ h.continuous tr tr_add tr_smul,h.mean,tr_smul,tr_one,
      ← block_eq_card]
    simp only [integral_const,probReal_univ,one_smul]
    ring

def carousel (B : Movie K n 1) (p : B.C.split) (x) :=
  opPin (wheel B p x)

lemma spin_carousel (h : B.SW) (p x) : Spin (carousel B p x) :=
  (Tinting.spin_wheel h.tint.toArch p x).pin

lemma bright_crowd [NeZero n] (h : B.SW) (p) :
    Bright (fun x => crowd (carousel B p x)) (demand B p) := by
  simpa only [carousel,pin_crowd] using Bright.pin
    (Tinting.continuous_crowd h.tint.toArch p) (Tinting.mean_crowd h.tint.toArch p)

lemma demand_nonneg [NeZero n] (h : B.SW) (p) : 0 ≤ demand B p :=
  (Tinting.demand_range h.tint.toArch p).1

end OAI.NumberTheory.Langlands.BlochKato.SW
