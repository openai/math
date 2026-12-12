module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Conclusion
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GraphFlags

/-!
# Scalar extremes
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

variable [M : World] [Arith M] {k : ★ℝ} [Giant k]

def stackHeight (k : ★ℝ) [Giant k] (B : ℕ) : (★ℝ)ˣ :=
  Units.mk0 (k ^ B) (pow_ne_zero B Giant.huge.ne_zero)

lemma stack_height (B : ℕ) : lg k (stackHeight k B).val = B := by
  change lg k (k ^ B) = _
  rw [lg_pow Giant.huge.ne_zero, lg, abs_of_pos Giant.huge.pos,
    Grid.zoom_self Giant.huge.log.ne_zero,mul_one]

def canopy (k : ★ℝ) [Giant k] (B : ℕ) : Case Unit :=
  ⟨roof B, roof B, dilate (stackHeight k B) 1⟩

def mound (k : ★ℝ) [Giant k] (B : ℕ) : Case Unit :=
  ⟨rootTape B, rootTape B, (canopy k B).D⁻¹⟩

variable {B : ℕ}

lemma canopy_costs : (canopy k B).Costs k B := by
  refine ⟨fits_roof,fits_roof, ?_⟩
  rw [← add_zero (B : ℝ)]
  have h : Both (Subpower k) (1 : GL Unit (★ℝ)) := .one
  exact Both.dilate h (by rw [stack_height,map_natCast,abs_of_nonneg (by positivity)])

lemma mound_costs : (mound k B).Costs k B :=
  ⟨fits_root,fits_root, canopy_costs.gauge.inv⟩

lemma canopy_inverse : MaxEntry (Cost k (-(B : ℝ))) (canopy k B).D⁻¹.val := by
  let u := (stackHeight k B)⁻¹
  have c : Holds (Cost k (-(B : ℝ))) u.val :=
    (lg_cost Giant.huge u.ne_zero _).mpr (by simp [u, lg_inv, stack_height])
  change MaxEntry _ (u.val • (1 : GL Unit (★ℝ))⁻¹.val)
  rw [inv_one]
  exact MaxEntry.smul c (MaxEntry.one (p:=Subpower k))

variable {I : Type} [DecidableEq I] [Fintype I] {X : Case I}

lemma catch_carries (h : X.Costs k B) {f : Matrix Unit I (★ℝ)}
    (hf : MaxEntry (Subpower k) f) : X.Carries k (canopy k B) f :=
  ⟨h.active.maps_roof,h.dormant.maps_roof,
    ((canopy_inverse.mul hf).mul h.gauge.val).relax (.nonpos (by simp))⟩

lemma send_carries (h : X.Costs k B) {f : Matrix I Unit (★ℝ)} {n : ★ℤ}
    (hf : MaxEntry (Subpower k) ((twoRaised n).val • f)) :
    ((mound k B).shift n).Carries k X f := by
  refine ⟨h.active.maps_root,h.dormant.maps_root,?_⟩
  change MaxEntry (Subpower k) (_ * f * ((twoRaised n).val • (canopy k B).D⁻¹.val))
  rw [Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact ((h.gauge.back.mul hf).mul canopy_inverse).relax (.nonpos (by simp))

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
