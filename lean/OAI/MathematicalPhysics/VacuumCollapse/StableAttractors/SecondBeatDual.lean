module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffAux
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring

/-!
# Twisted derivations on dual numbers

Dualization with an exponential carried on the infinitesimal part:
a derivative acts on this second component with an additional
multiplication term from the logarithmic derivative of the exponential.
Iterating gives two-phase jets: formal variations in two independent
square-zero directions. The two exponential contributions add on the mixed
slot (`Jet.twist₁₂`). Besides Beat's interference calculation, these
algebraic tools support other perturbative vacuum calculations.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open TrivSqZeroExt
open scoped DualNumber

variable {ι R S : Type} [CommRing R] [CommRing S]

namespace Diff

private theorem dzero (D : Diff ι R) (i : ι) : D i 0 = 0 := by
  simpa only [zero_mul, mul_zero, add_zero] using D.mul i 0 0

theorem closed_zero (D : Diff ι R) : D.IsClosed 0 :=
  fun i j => (dzero D i).trans (dzero D j).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Derivations with exponential twist on the infinitesimal part. -/
def twist (D : Diff ι R) (k : ι → R) (hk : D.IsClosed k) : Diff ι R[ε] where
  D i x := ⟨D i x.fst, D i x.snd + k i * x.snd⟩
  add i x y := by
    refine ext (D.add ..) ?_
    simp only [snd_add, snd_mk, D.add]
    rw [mul_add]
    exact add_add_add_comm ..
  mul i x y := by
    refine ext (D.mul ..) ?_
    simp only [snd_add, DualNumber.snd_mul, snd_mk, fst_mk, D.add, D.mul]
    ring
  swap i j x := by
    refine ext (D.swap ..) ?_
    simp only [snd_mk, D.add, D.mul]
    rw [hk i j, D.swap i j]
    ring

variable (D : Diff ι R) (k : ι → R) (hk : D.IsClosed k)

@[simp] theorem twist_fst (i) (x) : (D.twist k hk i x).fst = D i x.fst := rfl

@[simp] theorem twist_snd (i) (x) :
    (D.twist k hk i x).snd = D i x.snd + k i * x.snd := rfl

theorem twist_inl (i) (x) : D.twist k hk i (inl x) = inl (D i x) := by
  refine ext rfl ?_
  simp only [twist_snd, snd_inl, dzero, mul_zero, add_zero]

theorem twist_closed_inl {l : ι → R} (hl : D.IsClosed l) :
    (D.twist k hk).IsClosed (fun i => inl (l i)) := by
  intro i j
  rw [twist_inl, twist_inl, hl i j]

set_option backward.isDefEq.respectTransparency.types false in
/-- Plain coefficientwise derivations (zero twist). -/
def onDual : Diff ι R[ε] where
  D i x := ⟨D i x.fst, D i x.snd⟩
  add i x y := ext (D.add ..) (D.add ..)
  mul i x y := by
    refine ext (D.mul ..) ?_
    simp only [snd_add, DualNumber.snd_mul, snd_mk, fst_mk, D.add, D.mul]
    exact add_add_add_comm ..
  swap i j x := ext (D.swap ..) (D.swap ..)

@[simp] theorem onDual_fst (i) (x) : (D.onDual i x).fst = D i x.fst := rfl

@[simp] theorem onDual_snd (i) (x) : (D.onDual i x).snd = D i x.snd := rfl

theorem twist_zero : D.twist 0 D.closed_zero = D.onDual := by
  simp only [twist, Pi.zero_apply, zero_mul, add_zero, onDual]

end Diff

namespace Beat

set_option backward.isDefEq.respectTransparency.types false in
/-- Dual-number ring map, with scaling on the infinitesimal part. -/
def dScale (f : R →+* S) (u : S) : R[ε] →+* S[ε] where
  toFun x := ⟨f x.fst, u * f x.snd⟩
  map_one' := ext f.map_one (show u * f 0 = 0 by rw [f.map_zero, mul_zero])
  map_zero' := ext f.map_zero (show u * f 0 = 0 by rw [f.map_zero, mul_zero])
  map_add' x y :=
    ext (f.map_add ..) (show u * f (x.snd + y.snd) = _ by rw [f.map_add, mul_add]; rfl)
  map_mul' x y := by
    refine ext (f.map_mul ..) ?_
    simp only [snd_mk, DualNumber.snd_mul, fst_mk, map_add, map_mul]
    rw [mul_add, mul_left_comm u, mul_assoc]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem dScale_fst (f : R →+* S) (u) (x) : (dScale f u x).fst = f x.fst := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem dScale_snd (f : R →+* S) (u) (x) : (dScale f u x).snd = u * f x.snd := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Functorial ring map. -/
def dMap (f : R →+* S) : R[ε] →+* S[ε] where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_one' := ext f.map_one f.map_zero
  map_zero' := ext f.map_zero f.map_zero
  map_add' x y := ext (f.map_add ..) (f.map_add ..)
  map_mul' x y := by
    refine ext (f.map_mul ..) ?_
    simp only [snd_mk, DualNumber.snd_mul, fst_mk, map_add, map_mul]

@[simp] theorem dMap_fst (f : R →+* S) (x) : (dMap f x).fst = f x.fst := rfl

@[simp] theorem dMap_snd (f : R →+* S) (x) : (dMap f x).snd = f x.snd := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem dScale_one (f : R →+* S) : dScale f 1 = dMap f :=
  RingHom.ext fun _ => ext rfl (one_mul _)

/-- Two-axis square-free jets. Outer dual on the left axis.

This file provides low-level algebra using the ordered dual presentation.
Higher layers can spell the type as `Jet R`, giving a shorter instance path
while preserving definitional equality to the double dual. For symmetric
slot operations on this type see `Jets`. -/
@[instance_reducible] def Jet (R : Type) := R[ε][ε]

namespace Jet

/-- The slots of `mk c l r b` correspond to 1, ε₁, ε₂, ε₁ε₂. -/
def mk {A : Type} (center left right beat : A) : A[ε][ε] :=
  ⟨⟨center, right⟩, ⟨left, beat⟩⟩

@[simp] theorem mk_fst {A : Type} (a b c d : A) : (mk a b c d).fst = ⟨a, c⟩ := rfl
@[simp] theorem mk_snd {A : Type} (a b c d : A) : (mk a b c d).snd = ⟨b, d⟩ := rfl

/-- Twist by phases with closed logarithmic derivatives k, l. -/
def twist (D : Diff ι R) (k l) (hk : D.IsClosed k) (hl : D.IsClosed l) : Diff ι (R[ε][ε]) :=
  (D.twist l hl).twist _ (D.twist_closed_inl _ hl hk)

section

variable {D : Diff ι R} {k l : ι → R} {hk : D.IsClosed k} {hl : D.IsClosed l}

@[simp] theorem twist₀ (i) (x) :
    (twist D k l hk hl i x).fst.fst = D i x.fst.fst := rfl

@[simp] theorem twist₁ (i) (x) :
    (twist D k l hk hl i x).snd.fst = D i x.snd.fst + k i * x.snd.fst := rfl

@[simp] theorem twist₂ (i) (x) :
    (twist D k l hk hl i x).fst.snd = D i x.fst.snd + l i * x.fst.snd := rfl

@[simp] theorem twist₁₂ (i) (x) :
    (twist D k l hk hl i x).snd.snd = D i x.snd.snd + (k i + l i) * x.snd.snd := by
  simp only [twist, Diff.twist_snd, snd_add, DualNumber.snd_mul, fst_inl, snd_inl]
  ring

end

set_option backward.isDefEq.respectTransparency.types false in
/-- Exchange axes, hence e.g. reverse the order of applying two variations. -/
def swing : R[ε][ε] →+* R[ε][ε] where
  toFun x := mk x.fst.fst x.fst.snd x.snd.fst x.snd.snd
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    refine ext rfl (ext rfl ?_)
    simp only [mk_snd, DualNumber.snd_mul, snd_add, mk_fst, snd_mk, fst_mk]
    exact add_add_add_comm ..

@[simp] theorem swing_fst (x : R[ε][ε]) : (swing x).fst = ⟨x.fst.fst, x.snd.fst⟩ := rfl
@[simp] theorem swing_snd (x : R[ε][ε]) : (swing x).snd = ⟨x.fst.snd, x.snd.snd⟩ := rfl

/-- Lift the coefficient map and rescale the axes independently. -/
def scale (f : R →+* S) (u v : S) : R[ε][ε] →+* S[ε][ε] :=
  dScale (dScale f v) (inl u)

section

variable (f : R →+* S) (u v : S)

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem scale₀ (x) : (scale f u v x).fst.fst = f x.fst.fst := rfl
set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem scale₁ (x) : (scale f u v x).snd.fst = u * f x.snd.fst := rfl
set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem scale₂ (x) : (scale f u v x).fst.snd = v * f x.fst.snd := rfl
set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem scale₁₂ (x) : (scale f u v x).snd.snd = u * v * f x.snd.snd := by
  simp [scale, mul_assoc]

end

theorem twist_zero (D : Diff ι R) :
    twist D 0 0 D.closed_zero D.closed_zero = D.onDual.onDual := by
  change (D.twist 0 D.closed_zero).twist 0 _ = _
  rw [Diff.twist_zero, Diff.twist_zero]

end Jet

instance : CommRing (Jet R) := inferInstanceAs (CommRing R[ε][ε])

instance [Algebra ℚ R] : Algebra ℚ (Jet R) := inferInstanceAs (Algebra ℚ R[ε][ε])

end Beat

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
