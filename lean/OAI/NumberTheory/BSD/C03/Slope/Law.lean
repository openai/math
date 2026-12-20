module
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Slope.Sum
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
public import OAI.NumberTheory.BSD.Prob.Degree.Neutral
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Tail
import OAI.NumberTheory.BSD.C08.Sections.Conv

/-!
# Slope laws of bundles

Mass and mean, slope bounds, semistability, functorial dominance,
direct sums. Consequences of the convolution hypothesis for tensor
products, in particular closure of neutrality.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.AC

namespace Bundle

variable {A : AC} (B C : A.Bundle) {s t : ℝ}

@[simp] theorem mass_law : B.law.mass = B.rank :=
  B.closed_D.mass_law

@[simp] theorem mean_law : B.law.mean = B.mass :=
  B.closed_D.mean_law.trans B.price_top

@[simp] theorem call_law : B.law.call = B.call :=
  B.closed_D.call_law

@[simp] theorem put_law : B.law.put = B.put :=
  B.closed_D.put_law

@[simp] theorem tail_law (s : ℝ) : B.law.tail s = len (B.strict s) :=
  B.closed_D.tail_law s

@[simp] theorem tail'_law (s : ℝ) : B.law.tail' s = len (B.weak s) :=
  B.closed_D.tail'_law s

@[simp] theorem neutral_D : B.D.Neutral ↔ B.Neutral :=
  B.D.neutral_iff_call_put.trans B.semistable_iff_slopes.symm

theorem upper_law : B.law.Upper s ↔ B.SlopesLE s := by
  rw [← Law.call_eq_zero, call_law, SlopesLE]

theorem lower_law : B.law.Lower s ↔ B.SlopesGE s := by
  rw [← Law.put_eq_zero, put_law, SlopesGE]

theorem law_prod : (B ×ᵦ C).law = B.law + C.law :=
  Law.ext_call (by simp [call_prod])

theorem law_pi {ι : Type} [Fintype ι] (B : ι → A.Bundle) :
    (pi B).law = ∑ i, (B i).law :=
  Law.ext_call (by simp [call_pi, Law.call_sum])

variable {B C}

theorem Integral.tail_le {f} (h : B.Integral C f) (hf : Injective f) :
    B.law.tail ≤ C.law.tail := by
  intro s
  rw [tail_law, tail_law]
  exact h.len_strict_le hf s

theorem Integral.rev_tail_le {f} (h : B.Integral C f) (hf : Surjective f) :
    C.law.rev.tail ≤ B.law.rev.tail := by
  intro s
  rw [Law.tail_rev, Law.tail_rev, mass_law, mass_law, tail'_law, tail'_law]
  exact h.corank_weak_le hf _

theorem Semistable.law (h : B.Semistable s) :
    B.law = (Law.dirac s).amp B.rank := by
  refine Law.ext_tail fun t => ?_
  rw [tail_law, h.strict t, Law.tail_amp _ B.rank_nonneg, Law.tail_dirac]
  split
  · rw [mul_one]
    rfl
  · rw [mul_zero, len_bot]

theorem semistable_iff_law :
    B.Semistable s ↔ B.law = (Law.dirac s).amp B.rank := by
  refine ⟨Semistable.law, fun h => ?_⟩
  rw [semistable_iff_slopes, SlopesLE, SlopesGE, ← call_law, ← put_law, h,
    Law.call_amp _ B.rank_nonneg, Law.put_amp _ B.rank_nonneg]
  simp

theorem neutral_iff_law : B.Neutral ↔ B.law = (1 : Law).amp B.rank :=
  semistable_iff_law

variable [A.Tensor] [A.Conv] (B C)

theorem call_tens_le (s t : ℝ) :
    (B ⊗ᵦ C).call (s + t) ≤ B.call s * C.rank + B.rank * C.call t := by
  rw [← call_law, law_tens]
  simpa using B.law.call_mul_add_le C.law s t

theorem put_tens_le (s t : ℝ) :
    (B ⊗ᵦ C).put (s + t) ≤ B.put s * C.rank + B.rank * C.put t := by
  rw [← put_law, law_tens]
  simpa using B.law.put_mul_add_le C.law s t

variable {B C}

theorem SlopesLE.tens (h : B.SlopesLE s) (k : C.SlopesLE t) : (B ⊗ᵦ C).SlopesLE (s + t) := by
  apply le_antisymm _ ((B ⊗ᵦ C).call_nonneg _)
  simpa [h.call_eq, k.call_eq] using B.call_tens_le C s t

theorem SlopesGE.tens (h : B.SlopesGE s) (k : C.SlopesGE t) : (B ⊗ᵦ C).SlopesGE (s + t) := by
  apply le_antisymm _ ((B ⊗ᵦ C).put_nonneg _)
  simpa [h.put_eq, k.put_eq] using B.put_tens_le C s t

theorem Semistable.tens_add (h : B.Semistable s) (k : C.Semistable t) :
    (B ⊗ᵦ C).Semistable (s + t) :=
  (B ⊗ᵦ C).semistable_iff_slopes.mpr
    ⟨h.slopesLE.tens k.slopesLE, h.slopesGE.tens k.slopesGE⟩

theorem Semistable.law_tens_left (h : B.Semistable s) (C : A.Bundle) :
    (B ⊗ᵦ C).law = (C.law.shift s).amp B.rank := by
  rw [law_tens, h.law, Law.shift, Law.amp, Law.amp, smul_mul_assoc, mul_comm]

theorem Semistable.law_tens_right (h : C.Semistable t) (B : A.Bundle) :
    (B ⊗ᵦ C).law = (B.law.shift t).amp C.rank := by
  rw [law_tens, h.law, Law.shift, Law.amp, Law.amp, mul_smul_comm]

end Bundle

instance (priority := 100) {A : AC} [A.Tensor] [A.Conv] : A.Ntensor where
  tens h k := by simpa only [zero_add] using Bundle.Semistable.tens_add h k

end OAI.NumberTheory.BSD.AC
