module

public import OAI.NumberTheory.Langlands.Indep

/-!
# Exposing a register

A split of a finite word into the digits to remove and the retained
part (erasure). It uses an additive map and a set-theoretic section.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

structure Expose (Ω C : Type) [AddCommGroup Ω] [AddCommGroup C] where
  tap : Ω →+ C
  plug : C → Ω
  tap_plug (x : C) : tap (plug x) = x
  plug_zero : plug 0 = 0

namespace Expose

attribute [simp] tap_plug plug_zero

variable {Ω C : Type} [AddCommGroup Ω] [AddCommGroup C] (E : Expose Ω C)

/-- The word after subtracting digit lifts. -/
def keep (w : Ω) : E.tap.ker :=
  ⟨w - E.plug (E.tap w), by simp⟩

def equiv : Ω ≃ C × E.tap.ker where
  toFun w := (E.tap w, E.keep w)
  invFun p := p.2 + E.plug p.1
  left_inv w := sub_add_cancel ..
  right_inv p := by
    have he : E.tap ((p.2 : Ω) + E.plug p.1) = p.1 := by
      rw [map_add, tap_plug, show E.tap p.2 = 0 from p.2.property, zero_add]
    exact Prod.ext he (Subtype.ext (by dsimp [keep]; rw [he, add_sub_cancel_right]))

theorem equip : Equip (fun w => (E.tap w, E.keep w)) :=
  Equip.equiv E.equiv

def digits : Reading Ω := E.equip.left.read
def erase : Reading Ω := E.equip.right.read

theorem digits_same (w v : Ω) :
    E.digits.part.same w v ↔ E.tap w = E.tap v := Iff.rfl

theorem erase_same (w v : Ω) :
    E.erase.part.same w v ↔ w - E.plug (E.tap w) = v - E.plug (E.tap v) :=
  Subtype.ext_iff

theorem erase_digits :
    E.erase.part ⊔ E.digits.part = ⊤ :=
  top_unique <| Partn.le_def.mpr fun _ _ h =>
    let hp := Partn.same_sup.mp h
    E.equiv.injective (Prod.ext hp.2 hp.1)

variable [Finite Ω]

theorem indep : E.erase.Indep E.digits :=
  .of_equip E.equip.swap le_rfl le_rfl

theorem joint : E.indep.joint = ⊤ :=
  Reading.ext (E.indep.joint_part.trans E.erase_digits)

theorem energy_neg :
    E.erase.negPoint.energy = Real.log (Nat.card C) := by
  have hm := E.indep.joint_mass
  rw [E.joint, Reading.part_top, Partn.mass, Partn.count_top,
    show E.digits.part.mass = Real.log (Nat.card C) by
      rw [Partn.mass, Partn.count_eq (p := E.digits.part) rfl E.equip.left.surjective]] at hm
  rw [Reading.energy_negPoint, hm]
  exact add_sub_cancel_left ..

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)

/-- Adding a reading of these digits jointly with other information. -/
theorem neg_add {s t : Reading Ω} (ht : t ≤ E.erase)
    (hs : E.digits.part ⊔ t.part = s.part) :
    coneAdd (B E.erase.negPoint) (B s.point) = B t.point := by
  rw [← Reading.ext ((E.indep.symm.mono le_rfl ht).joint_part.trans hs)]
  exact B.negAdd_cancel E.indep E.joint ht

variable {Ω' : Type} [AddCommGroup Ω'] [Finite Ω']

/-- Compatibility across reduction: after reading the reduction
(and adding the negative score), one reads the reduced erasure. -/
theorem neg_add_pre {f : Ω → Ω'} (hf : Equip f) (hf_sub : ∀ x y, f (x - y) = f x - f y)
    (E' : Expose Ω' C)
    (htap : ∀ w, E'.tap (f w) = E.tap w)
    (hplug : ∀ x, f (E.plug x) = E'.plug x) :
    coneAdd (B E.erase.negPoint) (B hf.read.point) = B (hf.pre E'.erase).point := by
  apply E.neg_add
  · apply Reading.le_def.mpr
    rw [Partn.le_def]
    intro w v he
    rw [E.erase_same] at he
    rw [hf.pre_same, E'.erase_same, htap, htap, ← hplug, ← hplug, ← hf_sub, ← hf_sub, he]
  · ext w v
    rw [Partn.same_sup, hf.pre_same, E.digits_same, hf.read_same, ← htap, ← htap]
    exact ⟨fun h => E'.equiv.injective (Prod.ext h.1 h.2), fun h => by rw [h]; simp⟩

end Expose
end OAI.NumberTheory.Langlands
