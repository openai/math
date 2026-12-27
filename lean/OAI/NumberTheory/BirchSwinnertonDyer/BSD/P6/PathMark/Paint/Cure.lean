module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Edge
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Normalization for vertical cubical chains

The chain map `cure` is idempotent. Project away cubes constant along some axis
(in particular: normalization is a *subspace*).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
variable {m n : ℕ} {d e : ℤ}

namespace Curing

/-- Mask: reset a subset of coordinates to zero. -/
def mask (u : Fin n → Fin 2) : Wire n ⥤ Wire n :=
  Monotone.functor (f := fun x => ⟨fun i => if u i = 0 then x.c i else 0⟩)
    (fun _ _ _ _ => Nat.le_refl 0)

def wt (u : Fin n → Fin 2) : ℚ :=
  ∏ i, if u i = 0 then 1 else -1

end Curing

open Curing

/-- Product of (1 − reset to zero) over coordinates. -/
def cure : Row C →ₗ[ℚ] Row C :=
  Free.lift fun t => ∑ u, wt u • dab (mask u ⋙ t.p)

theorem cure_dab (p : Wire n ⥤ C) :
    cure (dab p) = ∑ u, wt u • dab (mask u ⋙ p) := Free.lift_dot ..

theorem cure_push (F : C ⥤ D) (x) : cure (push F x) = push F (cure x) := by
  induction x using Row.ind with
  | tile => simp [cure_dab, Functor.assoc]
  | _ => simp_all

theorem At.cure {x : Row C} (hx : At d x) : At d (cure x) := by
  refine hx.ind ?_ (by simp) ?_ ?_
  · rintro n p rfl
    rw [cure_dab]
    exact At.sum fun _ _ => (at_dab _).smul _
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro c x hx; rw [map_smul]; exact hx.smul c

theorem At.aug_cure {x : Row C} (hx : At d x) (hz : aug x = 0) :
    aug (Paint.cure x) = 0 := by
  rw [← aug_push ((Functor.const C).obj Rail.west), ← cure_push,
    hx.push_const, hz, zero_smul, map_zero, map_zero]

private theorem mask_sew (u : Fin m → Fin 2) (v : Fin n → Fin 2)
    (p : Wire m ⥤ C) (q : Wire n ⥤ D) :
    mask (Fin.append u v) ⋙ sew (.std ..) p q =
    sew (.std ..) (mask u ⋙ p) (mask v ⋙ q) := by
  let s := Split.std m n
  have l : mask (Fin.append u v) ⋙ project s.l = project s.l ⋙ mask u := by
    apply gridExt; intro x i
    change (if Fin.append u v (Fin.castAdd n i) = 0 then x.c (s.l i) else 0) =
      (if u i = 0 then x.c (s.l i) else 0)
    rw [Fin.append_left]
  have r : mask (Fin.append u v) ⋙ project s.r = project s.r ⋙ mask v := by
    apply gridExt; intro x i
    change (if Fin.append u v (Fin.natAdd m i) = 0 then x.c (s.r i) else 0) =
      (if v i = 0 then x.c (s.r i) else 0)
    rw [Fin.append_right]
  rw [sew_pre, l, r]
  rfl

private theorem wt_append (u : Fin m → Fin 2) (v : Fin n → Fin 2) :
    wt (Fin.append u v) = wt u * wt v := by
  rw [wt, Fin.prod_univ_add]
  simp [wt]

theorem cure_cross (x : Row C) (y : Row D) :
    cure (cross x y) = cross (cure x) (cure y) := by
  induction x using Row.ind with
  | tile m p =>
    induction y using Row.ind with
    | tile n q =>
      rw [cross_dab (.std ..), cure_dab, ← (Fin.appendEquiv m n).sum_comp,
        Fintype.sum_prod_type]
      have ha (x : Fin m → Fin 2) (y : Fin n → Fin 2) : Fin.appendEquiv m n (x,y) = Fin.append x y := rfl
      simp only [ha, mask_sew, wt_append, cure_dab]
      rw [map_sum cross, LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [map_smul cross, LinearMap.smul_apply, map_sum, Finset.smul_sum]
      simp only [map_smul, cross_dab (.std m n), mul_smul]
    | _ => simp_all
  | _ => simp_all

theorem cure_zero_deg (p : Wire 0 ⥤ C) : cure (dab p) = dab p := by
  have h (u : Fin 0 → Fin 2) : mask u = 𝟭 _ := gridExt fun _ i => Fin.elim0 i
  rw [cure_dab, Fintype.sum_unique, h, Functor.id_comp]
  simp [wt]

private theorem cure_one (p : Wire 1 ⥤ C) :
    cure (dab p) = dab p - dab ((Functor.const (Wire 1)).obj (p.obj 0)) := by
  have h₀ : mask (n := 1) (fun _ => 0) = 𝟭 _ := gridExt fun _ _ => rfl
  have h₁ : mask (n := 1) (fun _ => 1) ⋙ p = (Functor.const _).obj (p.obj 0) := by
    refine Functor.hext (fun _ => rfl) fun _ _ _ => ?_
    apply heq_of_eq
    exact p.map_id 0
  rw [cure_dab, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  have he (x : Fin 2) : (Equiv.funUnique (Fin 1) (Fin 2)).symm x = fun _ => x := by
    funext i; cases Unique.eq_default i; rfl
  rw [he,he,h₀,h₁,Functor.id_comp]
  simp [wt, sub_eq_add_neg]

@[simp] theorem cure_point (X : C) : cure (point X) = point X := cure_zero_deg _

theorem cure_edge_sub {X Y Z : C} (f : X ≅ Y) (g : X ≅ Z) :
    cure (edge f - edge g) = edge f - edge g := by
  simp [edge, cure_one]

/-! Chain map idempotent: check dimensions zero and one,
then generate cubes using products. -/

namespace Curing

structure Model (k : ℕ) : Type 1 where
  val : Wire k

instance : Category.{0} (Model n) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

def shape (k) : Wire k ⥤ Model k where
  obj := Model.mk
  map _ := ()

def rejoin (m n) : Model m × Model n ⥤ Wire (m+n) where
  obj x := ⟨Fin.append x.1.val.c x.2.val.c⟩
  map _ := hop _ _

private theorem decompose (p : Wire (m+n) ⥤ C) :
    dab p = push (rejoin m n ⋙ p) (cross (dab (shape m)) (dab (shape n))) := by
  have h : sew (.std ..) (shape m) (shape n) ⋙ rejoin m n = 𝟭 _ := by
    apply gridExt; intro x i
    change Fin.append (fun j => x.c (Fin.castAdd n j))
      (fun j => x.c (Fin.natAdd m j)) i = x.c i
    cases i using Fin.addCases <;> simp
  rw [cross_dab (.std ..), push_dab, ← Functor.assoc, h, Functor.id_comp]

private def Laws (x : Row C) : Prop :=
  cure (bd x) = bd (cure x) ∧ cure (cure x) = cure x

private theorem Laws.push {x : Row C} (h : Laws x) (F : C ⥤ D) :
    Laws (push F x) := by simp [Laws, cure_push, ← push_bd, h.1,h.2]

private theorem Laws.cross {x : Row C} {y : Row D} (h : Laws x) (g : Laws y) (a : At d x) :
    Laws (cross x y) := by
  simp [Laws, cure_cross, bd_cross a, bd_cross a.cure, h.1,g.1,h.2,g.2]

private theorem laws_one (p : Wire 1 ⥤ C) : Laws (dab p) := by
  constructor
  · have h (L : Wire 0 ⥤ Wire 1) (X : C) :
        L ⋙ (Functor.const _).obj X = (Functor.const _).obj X := rfl
    simp [cure_one, bd_dab, door, cure_zero_deg, h]
  · rw [cure_one]
    simp [cure_one]

private theorem laws_dab (p : Wire n ⥤ C) : Laws (dab p) := by
  induction n generalizing C with
  | zero => simp [Laws, cure_zero_deg]
  | succ n ih =>
    rw [decompose (m := n) (n := 1)]
    exact ((ih _).cross (laws_one _) (at_dab _)).push _

end Curing

theorem cure_bd (x : Row C) : cure (bd x) = bd (cure x) := by
  induction x using Row.ind with
  | tile => exact (laws_dab _).1
  | _ => simp_all

@[simp] theorem cure_cure (x : Row C) : cure (cure x) = cure x := by
  induction x using Row.ind with
  | tile => exact (laws_dab _).2
  | _ => simp_all

/-- Vertical normalization. -/
def Cured (x : Row C) : Prop :=
  aug x = 0 ∧ cure x = x

namespace Cured

variable {x y : Row C}

@[simp] theorem zero : Cured (0 : Row C) := by simp [Cured]

theorem add (h : Cured x) (g : Cured y) : Cured (x+y) := by
  simp [Cured,h.1,h.2,g.1,g.2]

theorem sub (h : Cured x) (g : Cured y) : Cured (x-y) := by
  simp [Cured,h.1,h.2,g.1,g.2]

theorem smul (h : Cured x) (c : ℚ) : Cured (c • x) := by
  simp [Cured,h.1,h.2]

theorem push (h : Cured x) (F : C ⥤ D) : Cured (push F x) := by
  simp [Cured,cure_push,h.1,h.2]

theorem bd (h : Cured x) : Cured (bd x) := by
  simp [Cured,cure_bd,h.2]

theorem cross {z : Row D} (h : Cured x) (g : Cured z) : Cured (cross x z) := by
  simp [Cured,cure_cross,h.1,h.2,g.2]

end Cured

theorem cured_edge_sub {X Y Z : C} (f : X ≅ Y) (g : X ≅ Z) :
    Cured (edge f - edge g) :=
  ⟨by simp, cure_edge_sub ..⟩

theorem At.cured_cure {x : Row C} (hx : At d x) (hz : aug x = 0) :
    Cured (Paint.cure x) :=
  ⟨hx.aug_cure hz, cure_cure _⟩

/-! ### Vertical homology -/

theorem cure_cy {x} (hx : x ∈ Cy C d) : cure x ∈ Cy C d := by
  rw [mem_cy] at *
  exact ⟨hx.1.cure, by rw [← cure_bd,hx.2,map_zero]⟩

def V.cure : V C d →ₗ[ℚ] V C d :=
  (wash ..).map (wash ..) Paint.cure (fun _ => cure_cy) (by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_, At.cure h, (cure_bd x).symm⟩)

theorem cure_mark (x : Cy C d) :
    V.cure (mark x) = mark ⟨_,cure_cy x.property⟩ := rfl

theorem cure_run (F : C ⥤ D) (x : V C d) :
    V.cure (run F x) = run F (V.cure x) := by
  obtain ⟨x,rfl⟩ := rep x
  simp [cure_mark,cure_push]

theorem cure_outer (x : V C d) (y : V D e) :
    V.cure (outer x y) = outer (V.cure x) (V.cure y) := by
  obtain ⟨x,rfl⟩ := rep x; obtain ⟨y,rfl⟩ := rep y
  simp [cure_mark,cure_cross]

@[simp] theorem cure_spot (X : C) : V.cure (spot X) = spot X := by
  simp [spot,cure_mark]

/-- Normalized part of vertical homology. -/
def Light (C : Type 1) [Category.{0} C] (d : ℤ) : Submodule ℚ (V C d) where
  carrier := { x | V.aug x = 0 ∧ V.cure x = x }
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    exact ⟨by simp [hx,hy], by simp [px,py]⟩
  smul_mem' := by
    rintro c x ⟨hx,px⟩
    exact ⟨by simp [hx], by simp [px]⟩

theorem mem_light {x : V C d} :
    x ∈ Light C d ↔ V.aug x = 0 ∧ V.cure x = x := Iff.rfl

theorem light_mark (x : Cy C d) (h : Cured x.val) : mark x ∈ Light C d :=
  ⟨h.1, (cure_mark _).trans (congrArg mark (Subtype.ext h.2))⟩

theorem light_rep (x : Light C d) :
    ∃ (y : Cy C d) (h : Cured y.val), x = ⟨mark y, light_mark y h⟩ := by
  rcases x with ⟨x,h⟩
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨a,b⟩ := mem_light.mp h
  exact ⟨⟨_,cure_cy x.property⟩,(at_cy x).cured_cure a,
    Subtype.ext (b.symm.trans (cure_mark x))⟩

theorem light_run (F : C ⥤ D) {x} (hx : x ∈ Light C d) :
    run F x ∈ Light D d := by
  obtain ⟨a,b⟩ := mem_light.mp hx
  simp [mem_light,a,cure_run,b]

theorem light_spin {X : C} (e : X ≅ X) : spin e ∈ Light C 1 :=
  by unfold spin; exact light_mark _ (cured_edge_sub ..)

end BSD.P6.PathMark.Paint
end
end OAI.NumberTheory.BirchSwinnertonDyer
