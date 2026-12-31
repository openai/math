module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Knobs

/-!
# Rotations

Tuned projections and changes by unitary conjugation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Spin (F : Matrix ι ι ℂ) : Prop where
  left : Fᴴ * F = 1
  right : F * Fᴴ = 1

/-- Conjugation by a unitary. -/
def wash (U X : Matrix ι ι ℂ) := U*X*Uᴴ

variable {U F X : Matrix ι ι ℂ}

section
omit [DecidableEq ι]

lemma wash_zero (U : Matrix ι ι ℂ) : wash U 0 = 0 := by simp [wash]

lemma wash_add (U X Y : Matrix ι ι ℂ) :
    wash U (X+Y) = wash U X + wash U Y := by
  simp [wash,mul_add,add_mul]

lemma wash_sub (U X Y : Matrix ι ι ℂ) :
    wash U (X-Y) = wash U X - wash U Y := by
  simp [wash,mul_sub,sub_mul]

lemma wash_smul (U : Matrix ι ι ℂ) (s : ℝ) (X) : wash U (s • X) = s • wash U X := by
  simp [wash]

lemma wash_adj (U X : Matrix ι ι ℂ) : wash U (Xᴴ) = (wash U X)ᴴ := by
  simp [wash,mul_assoc]

lemma wash_wash (U V X : Matrix ι ι ℂ) : wash U (wash V X) = wash (U*V) X := by
  simp [wash,mul_assoc]

end

namespace Spin

variable (h : Spin U)
include h

lemma wash_one : wash U 1 = 1 := by simp [wash,h.right]

lemma wash_mul (X Y) : wash U (X*Y) = wash U X * wash U Y := by
  simp only [wash,mul_assoc]
  rw [← mul_assoc Uᴴ U, h.left, one_mul]

lemma tr_wash (X) : tr (wash U X) = tr X := by
  rw [wash,tr_swap,← mul_assoc,h.left,one_mul]

lemma wash_detune (F) : wash U (detune F) = detune (wash U F) := by
  rw [detune,h.wash_mul,wash_adj,wash_sub,h.wash_one,detune]

lemma wash_crowd (F) : wash U (crowd F) = crowd (wash U F) := by
  rw [crowd,h.wash_mul,wash_adj,wash_add,h.wash_one,crowd]

lemma detune_eq : detune U = (1+1) - (U + Uᴴ) := by
  simp only [detune,conjTranspose_sub,conjTranspose_one,mul_sub,sub_mul,h.left,one_mul,mul_one]
  abel

lemma crowd_eq : crowd U = (1+1) + (U + Uᴴ) := by
  simp only [crowd,conjTranspose_add,conjTranspose_one,mul_add,add_mul,h.left,one_mul,mul_one]
  abel

lemma add : detune U + crowd U = (4:ℝ) • 1 := by
  rw [h.detune_eq,h.crowd_eq,show (4:ℝ) = (1+1)+(1+1) by norm_num]
  simp only [add_smul,one_smul]
  abel

lemma tr_range : tr (crowd U) ∈ Set.Icc (0:ℝ) (4 * Fintype.card ι) := by
  constructor
  · rw [crowd,tr_left_adj]; positivity
  have := congrArg tr h.add
  rw [tr_add,tr_smul,tr_one,detune,tr_left_adj] at this
  nlinarith

lemma mul (f : Spin F) : Spin (U*F) := by
  constructor
  · rw [conjTranspose_mul,mul_assoc,← mul_assoc _ U,h.left,one_mul,f.left]
  · rw [conjTranspose_mul,mul_assoc,← mul_assoc _ Fᴴ,f.right,one_mul,h.right]

lemma detune_sq : detune (U*U) = crowd U * detune U := by
  rw [(h.mul h).detune_eq,h.crowd_eq,h.detune_eq,conjTranspose_mul]
  simp only [mul_sub, add_mul, mul_add, one_mul,mul_one,h.left,h.right]
  abel

end Spin

lemma Blend.wash (b : Blend F X) (h : Spin U) :
    Blend (wash U F) (wash U X) := by
  induction b with
  | self => exact .self
  | const => rw [wash_smul, h.wash_one]; exact .const _
  | add _ _ a b => rw [wash_add]; exact a.add b
  | mul _ _ a b => rw [h.wash_mul]; exact a.mul b

lemma TunedTo.wash {t} (b : TunedTo F X t) (h : Spin U) :
    TunedTo (wash U F) (wash U X) t where
  proj := ⟨by rw [← wash_adj, b.proj.adj],by rw [← h.wash_mul, b.proj.idem]⟩
  tuned := by rw [← h.wash_detune,← h.wash_mul,b.tuned,wash_smul]
  blend := by rw [← h.wash_detune]; exact b.blend.wash h

lemma TunedTo.zero (F : Matrix ι ι ℂ) (t) : TunedTo F 0 t :=
  ⟨⟨by simp,by simp⟩,by simp,by simpa using Blend.const (A:=detune F) 0⟩

lemma IsProj.tr_range (p : IsProj X) : SW.tr X ∈ Set.Icc (0:ℝ) (Fintype.card ι) := by
  have := tr_left_adj (1-X)
  rw [conjTranspose_sub,conjTranspose_one,p.adj,sub_mul,one_mul,mul_sub,mul_one,p.idem,
    sub_self,sub_zero,tr_sub,tr_one] at this
  constructor
  · rw [← p.idem, ← show Xᴴ * X = X*X by rw [p.adj], tr_left_adj]
    positivity
  · nlinarith

omit [DecidableEq ι] in
lemma IsProj.tr_ge_one (p : IsProj X) (hx : X ≠ 0) : 1 ≤ SW.tr X := by
  have m : ‖X*X‖ ≤ ‖X‖ * ‖X‖ := norm_mul_le ..
  rw [p.idem] at m
  have hz : 1 ≤ ‖X‖ := by nlinarith [norm_pos_iff.mpr hx]
  have := tr_left_adj X
  rw [p.adj,p.idem] at this
  nlinarith

end OAI.NumberTheory.Langlands.BlochKato.SW
