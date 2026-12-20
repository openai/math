module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-!
# Meromorphic fibers of a line bundle

Over an integral scheme, identify meromorphic sections with the function
field via the discontinuous frame at the generic point. At each point x,
let `L.fiberValue x m` be the meromorphic value in x's frame. Intrinsically
`m` extends at x iff this value is regular there.

This gives strict, choice-free tensor formulas.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X]

namespace AlgebraicGeometry.Scheme

/-- Ring hom from local ring to function field. -/
abbrev toFrac (x : X) : X.Os x →+* X.functionField :=
  X.generizationOs (genericPoint_specializes x)

lemma toFrac_injective (x : X) : Function.Injective (toFrac x) :=
  X.generizationOs_injective _

def genericValue (X : Scheme.{0}) [IsIntegral X] : X.Raw →+* X.functionField where
  toFun s := s (genericPoint X)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

open Scheme
variable {L K : X.Line} {x : X} {s : X.Raw}

def weight (L : X.Line) (x : X) : X.functionField :=
  (genericGen x).actMod L.toMod (1 : X.Os x)

lemma weight_ne_zero (L : X.Line) (x : X) : L.weight x ≠ 0 :=
  fun h => one_ne_zero (α := X.Os x)
    ((L.vb x).generic_injective (h.trans (map_zero ((genericGen x).actMod L.toMod)).symm))

lemma genericGen_weight (L : X.Line) (x : X) (a : X.Os x) :
    toFrac x a * L.weight x = (genericGen x).actMod L.toMod a := by
  have h := ((genericGen x).actMod L.toMod).map_smulₛₗ a (1 : X.Os x)
  rw [(genericGen x).actRing_𝒪] at h
  exact h.symm.trans (congrArg ((genericGen x).actMod L.toMod) (mul_one a))

lemma RegAt.genericValue_eq (hs : L.RegAt x s) :
    X.genericValue s = toFrac x (s x) * L.weight x :=
  (L.genericGen_weight x (s x) |>.trans ((genericGen x).actMod_regAt hs)).symm

omit [IsIntegral X] in
lemma exists_regAt (L : X.Line) (a : X.Os x) : ∃ s, L.RegAt x s ∧ s x = a :=
  L.toMod.exists_regAt a

lemma RegAt.eq_weight (hs : L.RegAt x s) (h : s x = 1) :
    X.genericValue s = L.weight x := by rw [hs.genericValue_eq, h, map_one, one_mul]

lemma weight_mul (L K : X.Line) (x : X) :
    (L * K).weight x = L.weight x * K.weight x := by
  obtain ⟨s,hs,es⟩ := L.exists_regAt (x := x) 1
  obtain ⟨t,ht,et⟩ := K.exists_regAt (x := x) 1
  rw [← (hs.mul ht).eq_weight (by simp [es, et]), map_mul, hs.eq_weight es, ht.eq_weight et]

lemma weight_one (x : X) : (1 : X.Line).weight x = 1 := by
  apply mul_left_cancel₀ ((1 : X.Line).weight_ne_zero x)
  rw [← weight_mul, one_mul, mul_one]

def fiberValue (L : X.Line) (x : X) (m : X.functionField) : X.functionField :=
  m / L.weight x

lemma fiberValue_mul (L K : X.Line) (x : X) (m n : X.functionField) :
    (L * K).fiberValue x (m * n) = L.fiberValue x m * K.fiberValue x n := by
  rw [fiberValue, weight_mul, mul_div_mul_comm]
  rfl

lemma RegAt.fiberValue (hs : L.RegAt x s) :
    L.fiberValue x (X.genericValue s) = toFrac x (s x) :=
  (div_eq_iff (L.weight_ne_zero x)).mpr hs.genericValue_eq

lemma actMod_eq_iff {a : X.Os x} {m : X.functionField} :
    (genericGen x).actMod L.toMod a = m ↔ toFrac x a = L.fiberValue x m := by
  rw [fiberValue, eq_div_iff (L.weight_ne_zero x), genericGen_weight]
  rfl

lemma exists_section_of_fiber (hn : ∀ x : X, IsNoetherianRing (X.Os x))
    (hi : ∀ x : X, IsIntegrallyClosed (X.Os x)) (m : X.functionField)
    (h : ∀ x, IsDiscreteValuationRing (X.Os x) → L.fiberValue x m ∈ Set.range (toFrac x)) :
    ∃ s : X.Raw, L.Reg s ∧ X.genericValue s = m := by
  obtain ⟨s,hs,e⟩ := L.vb.exists_of_dvr hn hi m (fun x hx => by
    obtain ⟨a,ha⟩ := h x hx
    exact ⟨a,actMod_eq_iff.mpr ha⟩)
  exact ⟨s,fun x => @hs x (by trivial),e⟩

end OAI.NumberTheory.Transcendence.LineBundle
