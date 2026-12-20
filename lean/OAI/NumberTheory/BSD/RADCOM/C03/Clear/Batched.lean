module

public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten

/-!
# Clear meets and products
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut} {ι : Type*}

lemma Clear.meets [W.Metric] {x : ι → W.G.Cut} (h : W.Clear A X)
    (hx : ∀ i, W.Clear A (x i)) :
    W.Clear A (meets X x) :=
  pred_meets (W.isClosed_clear A) h (fun i _ hz => hz.inf (hx i))

variable {s : Finset ι} {a : ι → W.C.Ob} {x : ι → W.G.Cut}

lemma reg_one (W : Coh) [W.Strict] : W.Reg 1 1 := by
  simpa only [W.η.ob_one, Ob.full_one] using W.bundle_one.reg_full

lemma reg_ten [W.Strict] (h : ∀ i ∈ s, W.Reg (a i) (x i)) :
    W.Reg (s.ten a) (s.ten x) :=
  Finset.ten_induction₂ W.Reg (fun _ _ _ _ => Reg.mul) W.reg_one h

variable [W.Metric] [W.TensorCompat]

lemma neutral_ten (h : ∀ i ∈ s, W.Neutral (a i)) : W.Neutral (s.ten a) :=
  Finset.ten_induction W.Neutral (fun _ _ => Neutral.mul) W.neutral_one h

variable [W.Strict]

lemma Clear.mul (h : W.Clear A X) (k : W.Clear B Y) : W.Clear (A * B) (X * Y) :=
  ⟨h.reg.mul k.reg, h.neutral.mul k.neutral,
    by rw [h.reg.deg_mul k.reg, h.eq, k.eq, mul_zero, zero_mul, add_zero]⟩

lemma clear_one (W : Coh) [W.Metric] [W.TensorCompat] [W.Strict] : W.Clear 1 1 := by
  simpa only [W.η.ob_one, Ob.full_one] using W.neutral_one.clear_full

lemma clear_ten (h : ∀ i ∈ s, W.Clear (a i) (x i)) :
    W.Clear (s.ten a) (s.ten x) :=
  Finset.ten_induction₂ W.Clear (fun _ _ _ _ => Clear.mul) W.clear_one h

end OAI.NumberTheory.BSD.RADCOM.Coh
