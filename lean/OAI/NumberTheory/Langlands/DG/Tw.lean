module

public import OAI.NumberTheory.Langlands.DG.ShiftCone
public import OAI.NumberTheory.Langlands.DG.DGCat.Twist

/-!
# Dg category of twisted complexes

Explicit model of finite twisted complexes `tw D`, the stable hull
(before retracts) of a dg category D. In the case D is concentrated in
degree zero, this is just complexes (with graded pieces finite formal
sums of objects).

Indices: `tw.Object` extends `tw.Frame` (`idx : Fidx`, `term`, `shift`).
A matrix takes its **source** index first. Entries are raw D-elements,
`MDeg n` says the ij-entry has degree n + shift j − shift i.
Dg Hom definitionally `tw.Mat`; when doing matrix algebra with these,
use `tw.Closed A B f` to express the predicate of being a 0-cycle, and
`tw.z`, `tw.cl` to go back into the dg or homotopy category.

Explicit shifts and cones (`tw.sh`, `tw.cone`, `tw.coneOf`). Cone
is the source shifted by 1 plus the target, in that order.

`tw.ι D : Strict D (tw D)` fully faithful; entry at () (). For
generation see separate file. `Strict.tw` prolongs strict functors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory
universe u v

namespace tw

variable {D : DGCat}

def asTwist (A : Object D) : (seq D).Twist :=
  ⟨A.toFrame, A.δ, deg_iff.mpr A.good.deg, A.good.mc⟩

/-- Hom complex between twisted complexes. -/
@[instance_reducible] def hom (A B : Object D) : Ch where
  toGr := matGr A.toFrame B.toFrame
  d := DGCat.twistD (asTwist A) (asTwist B)
  d_deg := DGCat.twistD_deg (asTwist A) (asTwist B)
  dd := ((seq D).twist.hom (asTwist A) (asTwist B)).dd

end tw

open tw in
/-- Dg category of twisted complexes. -/
@[instance_reducible] def tw (D : DGCat.{u}) : DGCat.{u} where
  Obj := Object D
  hom := hom
  id A := ident A.toFrame
  comp := mulLin
  id_deg A := deg_iff.mpr (MDeg.ident A.toFrame)
  d_id A := (seq D).twist.d_id (asTwist A)
  comp_deg hg hf := deg_iff.mpr ((deg_iff.mp hg).mul (deg_iff.mp hf))
  d_comp {A B C _ _} f hg := (seq D).twist.d_comp (X := asTwist A) (Y := asTwist B)
    (Z := asTwist C) f hg
  id_comp := ident_mul
  comp_id := mul_ident
  assoc := assoc

variable {D : DGCat.{u}} {E : DGCat.{v}}

namespace tw

variable {A B : (tw D).Obj}

theorem deg {f : (tw D).hom A B} {n} : Deg n f ↔ MDeg n f := deg_iff

theorem d_eq_diff {n} {f : (tw D).hom A B} (hf : Deg n f) :
    ((tw D).hom A B).d f = diff A B n f :=
  DGCat.twistD_apply (asTwist A) (asTwist B) hf

theorem mem_cycles_zero {f : (tw D).hom A B} :
    f ∈ ((tw D).hom A B).cycles 0 ↔ Closed A B f := by
  rw [Ch.mem_cycles, Closed, ← deg]
  exact and_congr_right fun h => by
    rw [d_eq_diff h, diff, sign_zero, one_smul, sub_eq_zero]

/-- Build a cycle. -/
@[instance_reducible] def z (A B : (tw D).Obj) (f : Arr A B) (hf : Closed A B f) : (tw D).Z A B :=
  ⟨f, mem_cycles_zero.mpr hf⟩

theorem closed (f : (tw D).Z A B) : Closed A B f.1 := mem_cycles_zero.mp f.2

/-- Class of a closed matrix. -/
def cl (A B : (tw D).Obj) (f : Arr A B) (hf : Closed A B f) : A ⟶ B :=
  (tw D).π (z A B f hf)

@[instance_reducible] def shift (A : (tw D).Obj) (n) : (tw D).Shift A n where
  obj := sh A n
  to_ := ident A.toFrame
  from_ := ident A.toFrame
  to_deg := deg.mpr (sh_deg A n).1
  from_deg := deg.mpr (sh_deg A n).2
  d_to := by
    rw [d_eq_diff (deg.mpr (sh_deg A n).1)]
    exact sh_diff A n
  left_inv := ident_mul (ident A.toFrame)
  right_inv := ident_mul (ident A.toFrame)

@[instance_reducible] def coneOf (f : (tw D).Z A B) : (tw D).Cone f where
  obj := cone A B f.1 (closed f)
  i := z _ _ (coneI A B) ⟨(cone_deg A B).1, (cone_d A B f.1).1⟩
  j := coneJ A B
  p := coneP A B
  q := coneQ A B
  j_deg := deg.mpr (cone_deg A B).2.1
  p_deg := deg.mpr (cone_deg A B).2.2.1
  q_deg := deg.mpr (cone_deg A B).2.2.2
  pi := (cone_cross A B).1
  qj := (cone_cross A B).2.1
  pj := (cone_cross A B).2.2.1
  qi := (cone_cross A B).2.2.2
  total := cone_total A B
  d_j := by
    rw [d_eq_diff (deg.mpr (cone_deg A B).2.1), diff, sign_neg, sign_one, neg_one_smul, sub_neg_eq_add]
    exact (cone_d A B f.1).2

instance : Stable (tw D) where
  zero := ⟨zero D, funext (fun i => Empty.elim i)⟩
  cone f := ⟨coneOf f⟩
  shift A n := ⟨shift A n⟩

def oneMat {X Y : D.Obj} : D.hom X Y →ₗ[ℚ] (tw D).hom (single D X) (single D Y) where
  toFun f _ _ := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem oneMat_deg {X Y : D.Obj} {f : D.hom X Y} {n} :
    Deg n (oneMat f) ↔ Deg n f := by
  rw [deg]
  change (∀ _ _ : Unit, Deg (n + 0 - 0) f) ↔ Deg n f
  simp

theorem oneMat_d {X Y : D.Obj} (f : D.hom X Y) :
    ((tw D).hom _ _).d (oneMat f) = oneMat ((D.hom X Y).d f) := by
  induction f using Gr.induction with
  | pure n f hf =>
    rw [d_eq_diff (oneMat_deg.mpr hf), diff]
    have zl : mul (single D Y).δ (oneMat f) = 0 := by
      change mulLin (Z := (single D Y).toFrame) 0 (oneMat f) = _
      rw [map_zero]; rfl
    have zr : mul (oneMat f) (single D X).δ = 0 := by
      change mulLin (X := (single D X).toFrame) (oneMat f) 0 = _
      rw [map_zero]
    rw [zl, zr, add_zero, smul_zero, sub_zero]
    funext i j
    change sign 0 • (D.hom X Y).d f = _
    rw [sign_zero, one_smul]; rfl
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- Inclusion of generators. -/
@[instance_reducible] def ι (D : DGCat) : Strict D (tw D) where
  obj := single D
  map :=
    { val := oneMat
      deg := fun h => oneMat_deg.mpr h
      d := oneMat_d }
  map_id X := by
    funext i j; cases i; cases j
    exact (ident_diag (single D X).toFrame ()).symm
  map_comp {X Y Z} g f := by
    funext i j
    change D.comp g f = ∑ _ : Unit, D.comp g f
    simp

theorem ι_bijective (X Y : D.Obj) : Function.Bijective ((ι D).map (X := X) (Y := Y)) where
  left := fun _ _ h => congrFun (congrFun h ()) ()
  right f := ⟨f () (), rfl⟩

theorem ι_deg {X Y : D.Obj} {f : D.hom X Y} {n} :
    Deg n ((ι D).map f) ↔ Deg n f := oneMat_deg

variable (F : Strict D E)
def mapChain (A B : (tw D).Obj) : Chain ((tw D).hom A B)
    ((tw E).hom (mapObj F A) (mapObj F B)) where
  val := map F
  deg h := deg.mpr ((deg.mp h).map F)
  d f := by
    induction f using Gr.induction with
    | pure n f hf =>
      rw [d_eq_diff (deg.mpr ((deg.mp hf).map F)), d_eq_diff hf]
      exact (mapDiff _ _ _ _ _).symm
    | add _ _ h₁ h₂ => erw [map_add, map_add, map_add, map_add, h₁, h₂]

end tw

open tw in
/-- A strict dg functor induces a strict dg functor on twisted complexes. -/
@[instance_reducible] def Strict.tw (F : Strict D E) : Strict (tw D) (tw E) where
  obj := mapObj F
  map := mapChain F _ _
  map_id _ := mapIdent _ _
  map_comp _ _ := mapMul _ _ _

end OAI.NumberTheory.Langlands.DG
