module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LitOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear

/-! # Constant scalar action from literal coordinates -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Mold Mold.Mat Budget

lemma Mold.Mat.global_constant (x : KB) : (num (fun _ => x)).Global ⊤ :=
  global_num.mpr ⟨based_const x, (pays_const x).paid⟩

namespace Coh
open Sheet

variable {W : Coh}

lemma Lit.integral_constant [W.Strict] (L : W.Lit ⊤) (x : KB) :
    W.Integral 1 1 (L.map (num (fun _ => x))) := by
  simpa using L.integral_num Bill.over_zero (based_const x) (pays_const x)

/-- Install the compatible linear action. -/
lemma Lit.exists_linear [W.Strict] (L : W.Lit ⊤) :
    ∃ _ : W.Linear KB, ∀ x : KB, L.map (num (fun _ => x)) = (1 : W.G.Ob).sca x := by
  let s : KB →+* W.G.UnitEnd :=
    { toFun x := ⟨_,L.map_num_on (fun _ => x)⟩
      map_one' := Ob.Hom.ext L.map_num_one
      map_zero' := Ob.Hom.ext L.map_num_zero
      map_add' x y := Ob.Hom.ext (L.map_num_add (global_constant x) (global_constant y))
      map_mul' x y := Ob.Hom.ext (L.map_num_mul (global_constant x) (global_constant y)) }
  let := W.G.linearOfUnit s
  let := W.G.compatible_linearOfUnit s
  have e (x : KB) : L.map (num (fun _ => x)) = (1 : W.G.Ob).sca x :=
    (W.G.sca_linearOfUnit_one s x).symm
  have h (x : KB) : W.Integral 1 1 ((1 : W.G.Ob).sca x) := e x ▸ L.integral_constant x
  exact ⟨W.linearOfG h,e⟩

lemma lit_smul (W : Coh) [W.Coords] {X Y : Mold} {A : X.Mat Y}
    (ha : A.Global ⊤) (x : KB) :
    W.lit.map (x • A) = x • W.lit.map A := by
  change W.lit.map ((fun _ : ℕ => x) • A) = _
  rw [W.lit.map_smul (global_constant x) ha, W.lit_scalar, Arr.smul_eq_unit]

lemma lit_scalar_id (W : Coh) [W.Coords] {X : Mold} (hx : X.Good ⊤) (x : KB) :
    W.lit.map (x • X.id) = (W.η.ob (W.lit.obj X)).sca x := by
  rw [W.lit_smul (global_id hx), W.lit.map_id hx]
  simp

end Coh
end OAI.NumberTheory.BSD.RADCOM
