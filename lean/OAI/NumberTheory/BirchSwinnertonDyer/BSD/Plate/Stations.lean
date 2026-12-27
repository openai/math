module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Detect

/-! # Loops, Galois data for geometric meshes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Function

/-- Fixed abstract embedding for each prime (agrees with `dy` at 2). -/
def padArch (ℓ : Nat.Primes) : ℚ_[ℓ.val] →+* ℂ := (padic_emb ℓ.val).some

theorem padArch_two : padArch ⟨2, Nat.prime_two⟩ = dy := rfl

namespace Mesh

/-- Cyclotomic character with values in the ℓ-adic field. -/
def cycl (ℓ : Nat.Primes) : GalAbs ℚ →* ℚ_[ℓ.val] where
  toFun g := (Common.cyc ℚ ℓ g).val
  map_one' := by simp
  map_mul' := by simp

theorem cycl_apply (ℓ) (g) : cycl ℓ g = (Common.cyc ℚ ℓ g).val := rfl

theorem cycl_ne_zero (ℓ) (g) : cycl ℓ g ≠ 0 :=
  ((Group.isUnit g).map (cycl ℓ)).ne_zero

theorem continuous_cycl (ℓ) : Continuous (cycl ℓ) :=
  (show Continuous (fun x : ℤ_[ℓ.val] => (x:ℚ_[ℓ.val])) from continuous_subtype_val).comp
    (Units.continuous_val.comp (Common.cyc_continuous ℚ ℓ))

variable {R S V W : Type} [CommRing R] [CommRing S]
variable (b : V → R →+* Qbar)

/-- The point at `w` is the image of that at `v` by `g`. -/
def Joins (v w : V) (g : GalAbs ℚ) : Prop := ∀ x, g (b v x) = b w x

/-- The three loops from Deligne operators. -/
inductive Pulse
| F | G | parity

def Pulse.wave : Pulse → ℂˣ
| .F | .G => Units.mk0 (1/6) (by norm_num)
| .parity => 1

/-- The Galois edge Tate action over ℂ. -/
def galWave (ℓ : Nat.Primes) (g : GalAbs ℚ) : ℂˣ :=
  Units.mk0 (padArch ℓ (cycl ℓ g)) ((map_ne_zero _).mpr (cycl_ne_zero ℓ g))

end Mesh
open Mesh

/-- Tautological family over Qbar. -/
abbrev placeAlg (v : GalAbs ℚ) : Qbar →+* Qbar := v.toAlgHom.toRingHom

/-- Eigenvalues for the parity loop (sign by weight). -/
def Hodge.parity (n _ : ℤ) : ℂ := (-1)^n

/-- Loop operators from Deligne splittings. -/
def Hodge.pulse {A : Type} [AddCommGroup A] [Module ℂ A] (H : Hodge A) :
    Pulse → Module.End ℂ A
| .F => H.op Hodge.signal
| .G => H.swap.op Hodge.signal
| .parity => H.op Hodge.parity

namespace Hodge
variable {V W Z : Type}
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module ℂ V] [Module ℂ W] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge W} {L : Hodge Z}

theorem parity_ne_zero (n p) : parity n p ≠ 0 :=
  zpow_ne_zero _ (by norm_num)

theorem parity_add (n p m q) :
    parity (n+m) (p+q) = parity n p * parity m q :=
  zpow_add₀ (by norm_num) _ _

theorem Good.pulse_bijective (h : H.Good) (p) : Bijective (H.pulse p) := by
  cases p
  · exact h.signal_bijective
  · exact h.swap.signal_bijective
  · exact h.op_bijective parity_ne_zero

theorem Filtered.pulse {f} (h : H.Filtered K f) (hH : H.Good) (hK : K.Good)
    (p x) : f (H.pulse p x) = K.pulse p (f x) := by
  symm
  cases p
  · exact h.op hH hK signal x
  · exact h.swap.op hH.swap hK.swap signal x
  · exact h.op hH hK parity x

theorem filtered_iff_pulse {f} (hH : H.Good) (hK : K.Good) :
    H.Filtered K f ↔ ∀ p x, f (H.pulse p x) = K.pulse p (f x) :=
  ⟨fun h => h.pulse hH hK, fun h =>
    (filtered_iff_signal hH hK).mpr ⟨fun x => (h .F x).symm, fun x => (h .G x).symm⟩⟩

theorem Product.pulse {f} (h : H.Product K L f)
    (hH : H.Good) (hK : K.Good) (hL : L.Good)
    (p x y) : f (H.pulse p x) (K.pulse p y) = L.pulse p (f x y) := by
  symm
  cases p
  · exact h.op hH hK hL signal_add x y
  · exact h.swap.op hH.swap hK.swap hL.swap signal_add x y
  · exact h.op hH hK hL parity_add x y

end Hodge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
