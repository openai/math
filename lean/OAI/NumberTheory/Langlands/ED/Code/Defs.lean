module

public import OAI.NumberTheory.Langlands.ED.Torsion.Period

/-!
# Theta codes

Scalar codes on the rational plane of torsion evaluations.
The additional `Phases` data normalize the frame convention: translation
by a period `l` multiplies theta by `delta l * phase l x`, where
`phase` is alternating.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion

class Phases where
  phase : P → P → K0
  delta : P → K0

export Phases (phase delta)

variable [Phases]

/-- Multiplier at a period, in degree `d` with twist `u`. -/
def multiplier (d : ℤ) (u l x : P) : K0 := delta l ^ d * phase l (d * x + u)

variable [Division] [TorsionData]

/-- Twist-shifted theta, normalized as a section at infinite level. -/
def thetaBar (u x : P) : K0 := thetaFn (x + u) / phase u x

/-- Deck condition with twist `u`; degree `d` can be any integer. -/
def HasMultiplier (d : ℤ) (u : P) (f : P → K0) : Prop :=
  ∀ x l : P, Period l → f (x + l) = multiplier d u l x * f x

/-- Antitwist a codeword for use at infinite level. -/
def untwist (u : P) : (P → K0) →ₗ[K0] P → K0 where
  toFun f x := f x / phase u x
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' t f := funext fun x => (mul_div_assoc t (f x) _)

omit [Division] [TorsionData] in
@[simp] lemma untwist_apply (u : P) (f : P → K0) (x : P) :
    untwist u f x = f x / phase u x := rfl

/-- Theta code: sections with twist, satisfying deck multipliers. -/
def code (d : ℤ) (u : P) : Submodule K0 (P → K0) where
  carrier := {f | HasMultiplier d u f ∧ untwist u f ∈ unary d}
  zero_mem' := ⟨fun _ _ _ => (mul_zero _).symm, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun x l hl => ?_, map_add (untwist u) f g ▸ add_mem hf' hg'⟩
    rw [Pi.add_apply, Pi.add_apply, hf _ _ hl, hg _ _ hl, mul_add]
  smul_mem' := by
    rintro t f ⟨hf, hf'⟩
    refine ⟨fun x l hl => ?_, map_smul (untwist u) t f ▸ Submodule.smul_mem _ t hf'⟩
    rw [Pi.smul_apply, Pi.smul_apply, hf _ _ hl, mul_smul_comm]

lemma mem_code {d : ℤ} {u : P} {f : P → K0} :
    f ∈ code d u ↔ HasMultiplier d u f ∧ untwist u f ∈ unary d := Iff.rfl

end OAI.NumberTheory.Langlands.ED.Code
