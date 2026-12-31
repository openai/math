module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs

/-!
# Change of units for depth, minimal API

Scale the depth axis by a fixed factor. When also scaling length by the same
factor the profile formula simply changes variables, as expected.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable (C : Ac)

@[instance_reducible]
def Tau.scale [Tau C] {a : ℝ} (ha : 0 < a) : Tau C where
  tau t := tau (a * t)
  tau_nonpos h := tau_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le h)
  tau_add hs ht X := by rw [mul_add, tau_add (mul_nonneg ha.le hs) (mul_nonneg ha.le ht)]
  tau_nat t := tau_nat (a * t)

variable [Abel C]

@[instance_reducible]
def Depths.scale [Depths C] {a : ℝ} (ha : 0 < a) : Depths C where
  D t := D (a * t)
  K t := K (a * t)
  D_nonpos h := D_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le h)
  D_add hs ht X := by rw [mul_add, D_add (mul_nonneg ha.le hs) (mul_nonneg ha.le ht)]
  push_D_le t := push_D_le (a * t)
  le_push_D t := le_push_D (a * t)
  le_K_iff t := le_K_iff (a * t)

@[instance_reducible]
def TauDepth.scale [TauDepth C] {a : ℝ} (ha : 0 < a) : TauDepth C where
  toTau := Tau.scale C ha
  toDepths := Depths.scale C ha
  tau_range t := tau_range (a * t)
  tau_ker t := tau_ker (a * t)

namespace Length

variable {C} (ℓ : Length C ℝ) {a : ℝ}

def unitScale (ha : 0 < a) : Length C ℝ where
  toFun X := ℓ X / a
  zero := by rw [ℓ.zero, zero_div]
  add h := by rw [ℓ.add h, add_div]
  nonneg X := div_nonneg (ℓ.nonneg X) ha.le

variable [Depths C] (ha : 0 < a)

theorem unitScale_balanced (hb : ℓ.Balanced) :
    @Balanced C _ (Depths.scale C ha) (ℓ.unitScale ha) :=
  @Balanced.mk C _ (Depths.scale C ha) (ℓ.unitScale ha)
    (fun X t => congrArg (· / a) (hb.sb_K X (a * t)))

theorem unitScale_h (X : C) (t : ℝ) :
    @h C _ (Depths.scale C ha) (ℓ.unitScale ha) X t = ℓ.h X (a * t) / a := rfl

theorem unitScale_profile (X : C) (t : ℝ) :
    @profile C _ (Depths.scale C ha) (ℓ.unitScale ha) X t = ℓ.profile X (a * t) := by
  unfold profile
  have e₀ : a * max t 0 = max (a * t) 0 := by rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
  let e : (Set.Ioi (max t 0)) ≃ (Set.Ioi (max (a * t) 0)) :=
    (OrderIso.mulLeft₀ a ha).toEquiv.subtypeEquiv fun x =>
      show max t 0 < x ↔ max (a * t) 0 < a * x by rw [← e₀, mul_lt_mul_iff_right₀ ha]
  conv_rhs => rw [← e.surjective.iSup_comp]
  refine iSup_congr fun s => ?_
  rw [unitScale_h, unitScale_h]
  change _ = (ℓ.h X (a * s) - ℓ.h X (max (a * t) 0)) / (a * s - max (a * t) 0)
  rw [← e₀, ← sub_div, div_div, ← mul_sub]

end Length

@[instance_reducible]
def Measured.unitScale [Measured C] {a : ℝ} (ha : 0 < a) : Measured C where
  len := (Langlands.len C).unitScale ha
  faithful X h := len_faithful C X ((div_eq_zero_iff.mp h).resolve_right ha.ne')

end OAI.NumberTheory.Langlands
