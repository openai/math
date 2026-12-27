module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Zigzag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Connect

/-!
Export theories to Reader.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage
namespace RdAux


abbrev Ω := BSDSpec.RegImage.Qbar

section
variable {A B : DG} {n : ℤ}

@[instance_reducible]
def cochains (A : DG) (h : A.GE 0) : Reader.Cochains where
  A := A
  d := A.d
  part := A.part
  sq := A.d_d
  shift := A.part_d
  proj := A.part_part
  span := A.sum_part
  low i hi x := h hi (A.deg_part i x)

/-- Degree-n cocycle. -/
structure Leaf (A : DG) (n : ℤ) where
  val : A
  deg : A.Deg n val
  cycle : A.Cycle val

namespace Leaf

variable (x y : Leaf A n)

def cl : A.H := A.cl x.val x.cycle

theorem cl_deg : A.H.Deg n x.cl := x.deg.cl x.cycle

lemma cl_surj (a : A.H) (d : A.H.Deg n a) : ∃ z : Leaf A n, z.cl = a := by
  obtain ⟨u,c,du,h⟩ := d.exists_cl
  exact ⟨⟨u,du,c⟩,h⟩

def plus : Leaf A n := ⟨_, x.deg.add y.deg, x.cycle.add y.cycle⟩

lemma cl_plus : (x.plus y).cl = x.cl + y.cl := DG.cl_add ..

def map (f : A.Hom B) : Leaf B n := ⟨_, f.deg₀ x.deg, f.cycle x.cycle⟩

lemma cl_map (f : A.Hom B) : (x.map f).cl = f.H x.cl := (f.H_cl ..).symm

lemma val_eq (h : A.GE 0) {x y : Leaf A 0} (e : x.cl = y.cl) : x.val = y.val := by
  obtain ⟨u,d,hu⟩ := ((DG.cl_eq ..).mp e).lift_deg (x.deg.sub y.deg)
  rw [h (by decide) d, map_zero] at hu
  exact sub_eq_zero.mp hu.symm

end Leaf
end

/-- Diagram over algebraic closure. -/
abbrev over (D : Dia (QP ℚ)) := D.bc (algebraMap ℚ Ω)

abbrev Pos (T : Theory (QP Ω)) := ∀ X, (T.obj X).GE 0

variable {T : Theory (QP Ω)}

abbrev venue (X : Reader.Site) := wrap X.property

def wrapHom {X Y : Reader.Site} (f : X.val.Hom Y.val) : venue X ⟶ venue Y :=
  unspaceQPHom (X := venue X) (Y := venue Y) f

@[instance_reducible]
def theory (h : Pos T) : Reader.Theory where
  obj X := cochains _ (h (venue X))
  pull _ _ f := (T.pull (wrapHom f)).toAddMonoidHom
  deg _ _ f _ _ := (T.pull (wrapHom f)).deg₀
  chain _ _ f x := ((T.pull (wrapHom f)).d_apply₀ x).symm
  id X := T.pull_id (venue X)
  comp _ _ _ f g := T.pull_comp (wrapHom f) (wrapHom g)

end RdAux
open RdAux
namespace Layout

variable {D : Dia (QP Ω)} (L : Layout D) {T : Theory (QP Ω)}
variable (h : Pos T) {n : ℤ}

def see : D.eval T →+ (theory h).Total L.test := D.get T

lemma see_bijective : Function.Bijective (L.see h) :=
  ⟨fun _ _ e => Dia.eval_ext (congrFun e), fun x => ⟨_, D.get_pack T x⟩⟩

lemma see_grade (x) :
    (theory h).Deg L.test n (L.see h x) ↔ (D.eval T).Deg n x :=
  (D.eval_deg_iff T).symm

lemma see_d (x) :
    L.see h ((D.eval T).d x) = (theory h).d L.test (L.see h x) := by
  funext i
  exact (D.get_d T x i).trans (congrArg₂ (· + ·) rfl
    (L.run i fun a => T.pull a.2 (D.get T x a.1)))

lemma see_leaf (x : Leaf (D.eval T) n) : (theory h).Cocycle L.test n (L.see h x.val) := by
  refine ⟨(L.see_grade h _).mpr x.deg, ?_⟩
  rw [← see_d, x.cycle.eq, map_zero]

lemma see_leaf_surj {y} (hy : (theory h).Cocycle L.test n y) :
    ∃ x : Leaf (D.eval T) n, L.see h x.val = y := by
  obtain ⟨x,rfl⟩ := (L.see_bijective h).2 y
  refine ⟨⟨x, (L.see_grade h _).mp hy.1, (L.see_bijective h).1 ?_⟩, rfl⟩
  rw [map_zero, see_d]
  exact hy.2

lemma see_boundary {x} (d : (D.eval T).Deg n x) :
    (theory h).Boundary L.test n (L.see h x) ↔ (D.eval T).Boundary x := by
  constructor
  · rintro ⟨y,_,e⟩
    obtain ⟨z,rfl⟩ := (L.see_bijective h).2 y
    exact ⟨z, (L.see_bijective h).1 ((L.see_d h z).trans e)⟩
  · intro hx
    obtain ⟨y,dy,e⟩ := hx.lift_deg d
    exact ⟨_, (L.see_grade h _).mpr dy, by rw [← see_d, e]⟩

lemma see_same (x y : Leaf (D.eval T) n) :
    (theory h).Boundary L.test n (L.see h x.val - L.see h y.val) ↔ x.cl = y.cl := by
  rw [← map_sub, see_boundary _ _ (x.deg.sub y.deg)]
  exact (DG.cl_eq ..).symm

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
