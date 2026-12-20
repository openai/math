module

public import OAI.NumberTheory.HeckeWeil.Prism.KernelAPI
public import OAI.NumberTheory.HeckeWeil.Prism.Mask.Basic
public import OAI.NumberTheory.HeckeWeil.Prism.MaskAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Filter Topology MeasureTheory

/-- Signed integral, used with profiles matching near zero or regular kernel. -/
def gap (q : ℕ) (f g : PL Site) : ℝ := ∫ p, f p - g p ∂bose q

variable {f g h : PL Site}

@[simp] lemma gap_self (q : ℕ) (f : PL Site) : gap q f f = 0 := by simp [gap]

lemma excess_gap (f g : PL Site) : excess f g = gap 0 (g ⊔ f) g := by
  simp [gap, excess, posPart, ← max_sub_sub_right, max_comm]

lemma excess_eq_gap (le : g ≤ f) : excess f g = gap 0 f g := by
  rw [excess_gap, sup_of_le_right le]

variable [KernelAPI]

lemma integrable_bose_sub (q : ℕ) (e : f =ᶠ[𝓝 0] g) :
    Integrable (fun p => f p - g p) (bose q) :=
  KernelAPI.bose_PL0 q (f := f - g) (e.mono fun _ h => sub_eq_zero.mpr h)

lemma gap_trans (q : ℕ) (e : f =ᶠ[𝓝 0] g) (i : g =ᶠ[𝓝 0] h) :
    gap q f g + gap q g h = gap q f h := by
  rw [gap, gap, gap, ← integral_add (integrable_bose_sub q e) (integrable_bose_sub q i)]
  simp

end OAI.NumberTheory.HeckeWeil.Prism
