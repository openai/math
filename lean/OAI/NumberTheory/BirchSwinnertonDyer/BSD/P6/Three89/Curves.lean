module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic

/-!
# The three equations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common

variable (d : ℤ)

/-- At d=1: conductor 389; at d=−2: F₀; at d=−4: F₁. -/
def model (R : Type) [CommRing R] : WeierstrassCurve R :=
  if d = -2 then ⟨0,-2,0,-8,-2⟩
  else if d = -4 then ⟨0,-4,0,-32,-16⟩
  else ⟨0,1,1,-2,0⟩

abbrev W : WeierstrassCurve ℚ := model d ℚ

variable {R S : Type} [CommRing R] [CommRing S]

lemma map_model (f : R →+* S) :
    (model d R).map f = model d S := by
  unfold model
  split_ifs <;> ext <;> simp [map_ofNat]

lemma Δ_model : (model d R).Δ =
    if d = -2 then 389 * 2^6 else if d = -4 then 389 * 2^12 else 389 := by
  unfold model
  split_ifs <;> norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance (K : Type) [Field K] [CharZero K] : (model d K).IsElliptic := by
  constructor
  rw [Δ_model]
  split_ifs <;> rw [isUnit_iff_ne_zero] <;> norm_num

abbrev C : EC ℚ := Cubic.ec (W d)

abbrev E := C 1
abbrev F0 := C (-2)
abbrev F1 := C (-4)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
