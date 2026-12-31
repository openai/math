module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Addresses in a coil excursion

An excursion lives on a tree. Descending means winding one Single and choosing an angle;
ascending must unwind the same Single (not necessarily at the same speed).
Schedules are flat words. We mark each letter by the address of the traversed edge,
including all ancestor angles. In particular each nominal chart is determined
up to a rigid motion, even for words without endpoint compatibility.

Angles are **absolute**, not relative to a preceding edge:
longitude in the Single with angle θ at depth `a` is `m^a z + θ`.
Thus twisting an ancestor angle does not affect explicit longitude phases
of the deeper Singles; this is useful for the gap argument of Paper I.
-/

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite

section

abbrev Ang := AddCircle (1 : ℝ)

namespace Ang
open Set

/-- Normalized phase, used for the real-valued angle in a winding formula. -/
def real (θ : Ang) : ℝ := (AddCircle.equivIco 1 0 θ : ℝ)

variable (θ : Ang)

theorem real_mem : θ.real ∈ Ico 0 1 := by
  simpa [real] using (AddCircle.equivIco 1 0 θ).property

theorem coe_real : (θ.real : Ang) = θ := AddCircle.coe_equivIco

theorem real_zero : (0 : Ang).real = 0 :=
  (AddCircle.coe_eq_zero_iff_of_mem_Ico (real_mem 0)).mp (coe_real 0)

end Ang
end

namespace Excursion
open Hyperfinite

/-- Address of a traversal. -/
@[ext]
structure Spot where
  /-- Ancestor angles, shallow-first. -/
  anc : List Ang
  /-- Angle of traversed edge -/
  angle : Ang
  /-- Traverse towards deeper? (in positive time) -/
  down : Bool

namespace Spot

instance : Inhabited Spot := ⟨⟨[], 0, false⟩⟩

variable (s : Spot)

abbrev depth := s.anc.length

def src := if s.down then s.anc else s.anc ++ [s.angle]

def dst := if s.down then s.anc ++ [s.angle] else s.anc

/-- Embed into a subtree, by prepending some ancestor choices. -/
@[simps]
def prepend (a : List Ang) (s : Spot) : Spot :=
  { s with anc := a ++ s.anc }

@[simp] lemma depth_prepend (a : List Ang) :
    (s.prepend a).depth = a.length + s.depth := List.length_append

@[simp] lemma src_prepend (a : List Ang) :
    (s.prepend a).src = a ++ s.src := by
  cases h : s.down <;> simp [src, h]

@[simp] lemma dst_prepend (a : List Ang) :
    (s.prepend a).dst = a ++ s.dst := by
  cases h : s.down <;> simp [dst, h]

@[simp] lemma prepend_nil : s.prepend [] = s := rfl

@[simp] lemma prepend_prepend (a b : List Ang) :
    (s.prepend b).prepend a = s.prepend (a ++ b) := by
  apply Spot.ext <;> simp

/-- Level-wise change of angles. -/
@[simps]
def alter (f : ℕ → Ang → Ang) (s : Spot) : Spot :=
  ⟨s.anc.mapIdx f, f s.depth s.angle, s.down⟩

@[simp] lemma depth_alter (f : ℕ → Ang → Ang) :
    (s.alter f).depth = s.depth := List.length_mapIdx

lemma alter_congr {f g : ℕ → Ang → Ang} (h : ∀ i ≤ s.depth, f i = g i) :
    s.alter f = s.alter g := by
  apply Spot.ext
  · apply List.ext_getElem (by simp)
    intro i hi hj
    have : i < s.depth := by simpa using hi
    simp [h i this.le]
  · simp [h _ le_rfl]
  · rfl

@[simp] lemma alter_id : s.alter (fun _ => id) = s := by
  apply Spot.ext
  · exact List.ext_getElem (by simp) (by simp)
  · rfl
  · rfl

@[simp] lemma alter_alter (f g : ℕ → Ang → Ang) :
    (s.alter f).alter g = s.alter (fun i => g i ∘ f i) := by
  apply Spot.ext <;> simp [List.mapIdx_mapIdx]

lemma alter_prepend (a : List Ang) (f : ℕ → Ang → Ang) :
    (s.prepend a).alter f =
      (s.alter fun i => f (a.length + i)).prepend (a.mapIdx f) := by
  apply Spot.ext <;> simp [List.mapIdx_append, Nat.add_comm]

/-- Add angle at each Single depth. -/
def twist (δ : ℕ → Ang) : Spot → Spot :=
  alter (fun i x => δ i + x)

@[simp] lemma twist_anc (δ : ℕ → Ang) :
    (s.twist δ).anc = s.anc.mapIdx (fun i x => δ i + x) := rfl

@[simp] lemma twist_angle (δ : ℕ → Ang) :
    (s.twist δ).angle = δ s.depth + s.angle := rfl

@[simp] lemma twist_down (δ : ℕ → Ang) : (s.twist δ).down = s.down := rfl

@[simp] lemma depth_twist (δ : ℕ → Ang) : (s.twist δ).depth = s.depth :=
  s.depth_alter _

lemma twist_congr {δ₁ δ₂ : ℕ → Ang} (h : ∀ i ≤ s.depth, δ₁ i = δ₂ i) :
    s.twist δ₁ = s.twist δ₂ :=
  s.alter_congr (fun i hi => by simp [h i hi])

@[simp] lemma twist_zero : s.twist 0 = s := by
  simp only [twist, Pi.zero_apply, zero_add]
  exact s.alter_id

@[simp] lemma twist_twist (δ₁ δ₂ : ℕ → Ang) :
    (s.twist δ₁).twist δ₂ = s.twist (δ₂ + δ₁) := by
  unfold twist
  rw [alter_alter]
  congr
  funext i x
  simp [add_assoc]

lemma twist_prepend (a : List Ang) (δ : ℕ → Ang) :
    (s.prepend a).twist δ = (s.twist (fun i => δ (a.length + i))).prepend
      (a.mapIdx fun i x => δ i + x) :=
  s.alter_prepend a _

end Spot
end Excursion
end Hyperfinite

end

end OAI.Analysis.AsymptoticField
