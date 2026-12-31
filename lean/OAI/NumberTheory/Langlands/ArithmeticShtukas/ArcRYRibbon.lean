module

public import OAI.NumberTheory.Langlands.Sounds
public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Uniform shallow trait for original-order terrains
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY

open ArithmeticGeometry.Langlands

variable {p : Nat.Primes}

/-- Through `p` in the homogeneous bracket sense. -/
def Pale (z : StringTag p) : Prop :=
  z.α - p.val ∈ Tags.integralDepth p (Tilt p (Cp p)) (Real.log p)

lemma pale_std (q) (hq) :
    Pale (p := p) (Tag.standard p q hq) ↔ Tilt.pFlat p ∣ q := by
  have h : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)
  rw [Pale,Tag.standard_α, sub_right_comm, sub_self, zero_sub, neg_mem_iff,
    Tags.integralDepth, Witt.teichmuller_mem_bracket, div_self h.ne', Deep,pRad,
    Real.rpow_neg_one, unitBall.dvd_iff_norm_le,Tilt.norm_pFlat]

lemma pale_beta (p : Nat.Primes) : Pale (Coil.beta p) := (pale_std ..).mpr dvd_rfl

end ArcRY

namespace Config

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p)

abbrev arcRise : Rise l Unit :=
  Rise.single (g.slot l) (g.shape_neutral l _ _)

lemma arcRise_ordinary : (g.arcRise l).Ordinary := fun _ => g.slot_ordinary _


variable {l}

/-- The shallow diadem accompanying a sunset, with a fixed precision on
all panels (including lows). -/
abbrev ribbon (s : Sunset l) : Diadem (g.arcRise l) where
  floor := s.floor
  stamp := {
    t := s.t
    nonzero := s.nonzero
    small := s.small
    q := fun _ _ => 0
    vanish := by simp
    N := fun _ _ => some 1
  }

variable (s : Sunset l)

lemma ribbon_opens : (g.ribbon s).Opens :=
  Signet.opens_of_ordinary _ (g.arcRise_ordinary l)

def Notch : Prop :=
  s.t ^ (2 : ℕ) = Tilt.pFlat p

lemma ribbon_depth (ht : g.Notch s) :
    (2 : ℕ) * (g.ribbon s).stamp.depth = Real.log p := by
  change _ * (-Real.log ‖s.t‖) = _
  rw [mul_neg, ← Real.log_pow, ← norm_pow, ht]
  rw [Tilt.norm_pFlat,Real.log_inv,neg_neg]

lemma ribbon_fits (ht : g.Notch s) (z : g.setup.clock.Panel → StringTag p)
    (hs : (⟨g.slot l,z⟩ : l.Quake).Standard)
    (hp : ∀ j, ArcRY.Pale (z j)) :
    (g.ribbon s).Fits (fun _ => z) := by
  intro _ j
  obtain ⟨q,hq,he⟩ := hs j
  change z j = _ at he
  obtain ⟨r,hqr⟩ := (ArcRY.pale_std ..).mp (he ▸ hp j)
  have h' : q = s.t * (s.t * r) := by rw [← mul_assoc, ← pow_two, ht]; exact hqr
  refine ⟨s.t*r,?_⟩
  change (z j).α = _
  rw [he,Tag.standard_α]
  simp [h', Wall.Precision.power]

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
