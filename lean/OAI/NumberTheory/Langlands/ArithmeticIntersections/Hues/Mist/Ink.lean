module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.FogPerfect

/-!
# Integral coefficient rings
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist

open Filter Topology BLine Study

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)

variable (Z : Subalgebra (Tilt p (Cp p)) (Tilt p (Cp p) → Tilt p (Cp p)))

def bottle : Subring Z :=
  ⨅ z : K, (unitBall K).comap ((Pi.evalRingHom (fun _ : K => K) z).comp Z.val.toRingHom)

lemma mem_bottle (x : Z) : x ∈ bottle Z ↔ ∀ z, ‖x.val z‖ ≤ 1 :=
  Subring.mem_iInf

def pour (z : K) : bottle Z →+* unitBall K where
  toFun x := ⟨_, (mem_bottle Z _).mp x.property z⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def pourConst : unitBall K →+* bottle Z where
  toFun x := ⟨algebraMap K _ x, (mem_bottle Z _).mpr (fun _ => x.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

local notation "W" => WittVector p
local notation "A" => AinfC p

/-- Witt ink over Z. -/
abbrev Ink := W (bottle Z)

instance : Algebra A (Ink Z) :=
  RingHom.toAlgebra (WittVector.map (pourConst Z))

def stain (z : K) : Ink Z →ₐ[A] A where
  __ := WittVector.map (pour Z z)
  commutes' _ := rfl

lemma stain_coeff (z : K) (x : Ink Z) (n : ℕ) :
    (stain Z z x).coeff n = pour Z z (x.coeff n) :=
  WittVector.map_coeff ..

variable {Z}
variable {Z' : Subalgebra (Tilt p (Cp p)) (Tilt p (Cp p) → Tilt p (Cp p))}

def rebottle (h : Z ≤ Z') : bottle Z →+* bottle Z' where
  toFun x := ⟨⟨x.val.val, h x.val.property⟩,
    (mem_bottle Z' _).mpr ((mem_bottle Z _).mp x.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def widen (h : Z ≤ Z') : Ink Z →ₐ[A] Ink Z' :=
  ⟨WittVector.map (rebottle h), fun _ => rfl⟩

lemma stain_widen (h : Z ≤ Z') (z : K) (x : Ink Z) :
    stain Z' z (widen h x) = stain Z z x := rfl

variable [IsAlgClosed (Tilt p (Cp p))] (d : Disk (Tilt p (Cp p)))

abbrev Film := Ink (clearing d)

def seeConst : unitBall K →+* unitBall (Fog d) :=
  ((algebraMap K _).comp (unitBall K).subtype).codRestrict _ fun x => by
    change ‖algebraMap _ (Fog d) x.val‖ ≤ 1
    rw [norm_embed]; exact x.property

def seeBottle : bottle (clearing d) →+* unitBall (Fog d) :=
  ((see d).toRingHom.comp (bottle _).subtype).codRestrict _ fun f =>
    le_of_tendsto' (altitude_observe d f.val)
      ((mem_bottle _ _).mp f.property)

lemma seeBottle_surj : Function.Surjective (seeBottle d) := by
  classical
  rintro ⟨y,hy⟩
  by_cases ey : y = 0
  · exact ⟨0, (map_zero _).trans (Subtype.ext ey.symm)⟩
  obtain ⟨f,rfl⟩ := see_surj d y
  let g (z : K) := if ‖f.val z‖ ≤ 1 then f.val z else 0
  have e : f.val =ᶠ[d.fronds] g :=
    (observe_exact d f ey).mono fun z h => (ite_eq_left (h.trans_le hy)).symm
  have hl : ∀ z, ‖g z‖ ≤ 1 := by
    intro z
    unfold g
    split
    · assumption
    · simp
  exact ⟨⟨⟨g, clearing_congr d f.property e⟩, (mem_bottle _ _).mpr hl⟩,
    Subtype.ext (see_congr d e.symm)⟩

/-- Coefficient ring at Gauss. -/
abbrev Haze := W (unitBall (Fog d))

instance : Algebra A (Haze d) :=
  RingHom.toAlgebra (WittVector.map (seeConst d))

def mistify : Film d →ₐ[A] Haze d where
  __ := WittVector.map (seeBottle d)
  commutes' x :=
    WittVector.ext (fun n => Subtype.ext ((see d).commutes (x.coeff n).val))

lemma mistify_coeff (x : Film d) (n : ℕ) :
    (mistify d x).coeff n = seeBottle d (x.coeff n) :=
  WittVector.map_coeff ..

lemma mistify_surj : Function.Surjective (mistify d) :=
  WittVector.map_surjective _ (seeBottle_surj d)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist
