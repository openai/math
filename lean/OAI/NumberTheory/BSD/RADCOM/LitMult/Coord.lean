module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open AG

inductive Coord
| X
| Y
deriving DecidableEq, Inhabited

instance : Fintype Coord := ⟨{.X,.Y}, by rintro (_|_) <;> simp⟩

def RationalLabel : Option KB → Prop
  | none => True
  | some a => ∃ q : ℚ, (q : KB) = a

variable {E : Curve}

namespace Coord

def deg : Coord → ℕ
  | X => 2
  | Y => 3

variable (d : Coord)

@[simp] lemma deg_X : X.deg = 2 := rfl
@[simp] lemma deg_Y : Y.deg = 3 := rfl

lemma two_le : 2 ≤ d.deg := by cases d <;> decide
lemma le_three : d.deg ≤ 3 := by cases d <;> decide
lemma pos : 0 < d.deg := by cases d <;> decide

section Label
variable {F L : Type*} [Field F] [Field L]

/-- Projective coordinate label. -/
def label : E.Point F → Option F
  | .zero => none
  | .some x y _ => match d with
    | X => some x
    | Y => some y

@[simp] lemma label_zero : d.label (0 : E.Point F) = none := rfl
@[simp] lemma label_X_affine [E.Smooth F] (x y : F) (h) :
    X.label (E.affine x y h) = some x := rfl
@[simp] lemma label_Y_affine [E.Smooth F] (x y : F) (h) :
    Y.label (E.affine x y h) = some y := rfl

@[simp] lemma label_eq_none (P : E.Point F) : d.label P = none ↔ P = 0 := by
  cases d <;> cases P <;> exact ⟨by rintro h; cases h <;> rfl, by rintro h; cases h <;> rfl⟩

lemma label_map (f : F →+* L) (P : E.Point F) :
    d.label (E.map f P) = (d.label P).map f := by
  cases d <;> cases P <;> rfl

lemma ext_label {P Q : E.Point F}
    (h : ∀ d : Coord, d.label P = d.label Q) : P = Q := by
  have hx := h X
  have hy := h Y
  cases P <;> cases Q <;> cases hx <;> cases hy <;> rfl

lemma rational_point {P : E.Point KB} (h : ∀ d : Coord, RationalLabel (d.label P)) :
    ∃ Q : E.Point ℚ, E.map (algebraMap ℚ KB) Q = P := by
  revert h
  refine E.cases ?_ ?_ P
  · intro; exact ⟨0,rfl⟩
  · intro x y he h
    obtain ⟨u,rfl⟩ : ∃ u : ℚ, (u : KB) = x := h X
    obtain ⟨v,rfl⟩ : ∃ v : ℚ, (v : KB) = y := h Y
    have hu : E.On u v := by unfold Curve.On at *; exact_mod_cast he
    refine ⟨E.affine u v hu, ext_label ?_⟩
    rintro (_|_) <;> simp [label_map]

end Label

variable (E) (A : Type) [CommRing A]

/-- Numerator section y or x. -/
def num : (E.X A).Fn :=
  match d with
  | X => E.sx A
  | Y => E.sy A

/-- Denominator section (vanishes at the origin). -/
def den : (E.X A).Fn := E.sz A ^ d.deg




variable {A}

/-- Linear form for a coordinate label. -/
def lin : Option A → (E.X A).Fn
  | none => d.den E A
  | some a => d.num E A - a • d.den E A

lemma num_mem (A : Type) [CommRing A] :
    d.num E A ∈ (d.deg • E.theta A).sects := by
  cases d
  · exact E.sx_mem A
  · exact E.sy_mem A

lemma den_mem (A : Type) [CommRing A] :
    d.den E A ∈ (d.deg • E.theta A).sects :=
  Line.pow_mem (E.sz_mem A) _

lemma lin_mem (a : Option A) : d.lin E a ∈ (d.deg • E.theta A).sects := by
  cases a
  · exact d.den_mem E A
  · exact Submodule.sub_mem _ (d.num_mem E A)
      (Submodule.smul_of_tower_mem _ _ (d.den_mem E A))

@[simp] lemma lin_none : d.lin E (none : Option A) = d.den E A := rfl
lemma lin_some (a : A) : d.lin E (some a) = d.num E A - a • d.den E A := rfl

@[simp] lemma lin_zero : d.lin E (some (0 : A)) = d.num E A := by simp [lin_some]


section Extend
variable {B : Type} [CommRing B] (φ : A →+* B)

lemma extend_num : (E.X A).extend φ (d.num E A) = d.num E B := by cases d <;> rfl
lemma extend_den : (E.X A).extend φ (d.den E A) = d.den E B := by
  rw [den, map_pow, den]
  rfl

lemma extend_lin (a : Option A) :
    (E.X A).extend φ (d.lin E a) = d.lin E (a.map φ) := by
  cases a
  · exact d.extend_den E φ
  rw [lin_some, map_sub, Space.extend_smul, extend_num, extend_den]
  rfl

end Extend

lemma bpf {R : LR A} (P : E.X A R) :
    IsUnit (d.den E A P) ∨ IsUnit (d.num E A P) := by
  by_cases hu : IsUnit P.z
  · left
    rw [den, Space.Fn.pow_apply]
    exact hu.pow _
  · right
    obtain ⟨hx,he⟩ := P.near hu
    cases d
    · exact hx
    · change IsUnit P.y
      rw [he]; exact hx


section Eval
variable {E} {F : Type} [Field F]

lemma label_iff [E.Smooth F] (P : E.Point F) (a : Option F) :
    d.label P = a ↔ d.lin E a (R := LR.self F) P.toProj = 0 := by
  refine E.cases ?_ ?_ P
  · cases a <;> cases d <;> simp [lin, den, num]
  · intro x y h
    cases a <;> cases d <;> simp [lin, den, num, sub_eq_zero]

end Eval


lemma exists_lin_ne (a : Option KB) :
    ∃ P : E.Point KB, d.lin E a (R := LR.self KB) P.toProj ≠ 0 := by
  cases a with
  | some a => exact ⟨0, by rw [Ne, ← label_iff]; simp⟩
  | none =>
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (E.b : KB) (by decide : 0 < 2)
    have he : E.On 0 y := by simpa [Curve.On] using hy
    exact ⟨_, fun h => E.affine_ne_zero 0 y he ((d.label_eq_none _).mp ((d.label_iff _ _).mpr h))⟩

end Coord
end OAI.NumberTheory.BSD.RADCOM.LitMult
