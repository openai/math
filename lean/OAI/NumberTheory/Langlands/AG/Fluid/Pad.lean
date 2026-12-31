module

public import OAI.NumberTheory.Langlands.AG.Fluid.Cover
import OAI.NumberTheory.Langlands.AG.Fluid.Cover.Descent

/-!
# Singleton hypercovers

A `Pad` is a 2-truncated semisimplicial shape with one vertex, one edge, one
triangle. If all three levels have fpqc covering properties, this gives a finite
presentation of good cartesian diagrams.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Fluid

variable {k : Type} [CommRing k]

open Cover

section Diag

variable {X F : Fluid k} {A B C : CommAlgCat.{0} k}
  {x : X.obj A} {y : X.obj B} {z : X.obj C}

abbrev Diagram.val (D : Diag X F) (x : X.obj A) : F.obj A := D.obj (x := x) trivial

def Diagram.map (D : Diag X F) (f : X.hom x y) : F.hom (D.val x) (D.val y) :=
  D.arr f trivial trivial

@[simp] lemma Diagram.base_map (D : Diag X F) (f : X.hom x y) : ⌊D.map f⌋ₐ = ⌊f⌋ₐ :=
  D.base ..

lemma Diagram.map_comp (D : Diag X F) (f : X.hom x y) (g : X.hom y z) :
    D.map (f ≫ₐ g) = D.map f ≫ₐ D.map g := D.comp ..

def Diagram.Nat.eval {D N : Diag X F} (α : D.Nat N) (x : X.obj A) :
    F.hom (D.val x) (N.val x) := α.app trivial

@[simp] lemma Diagram.Nat.base_eval {D N : Diag X F} (α : D.Nat N) (x : X.obj A) :
    ⌊α.eval x⌋ₐ = 𝟙 _ := α.base ..

lemma Diagram.Nat.naturality {D N : Diag X F} (α : D.Nat N) (f : X.hom x y) :
    D.map f ≫ₐ α.eval y = α.eval x ≫ₐ N.map f :=
  α.nat ..

end Diag

structure Pad (X : Fluid k) where
  R : CommAlgCat.{0} k
  S : CommAlgCat.{0} k
  T : CommAlgCat.{0} k
  x : X.obj R
  y : X.obj S
  z : X.obj T
  l : X.hom x y
  r : X.hom x y
  e : X.hom y z
  d : X.hom y z
  t : X.hom y z
  left : l ≫ₐ e = l ≫ₐ t
  middle : r ≫ₐ e = l ≫ₐ d
  right : r ≫ₐ d = r ≫ₐ t

namespace Pad

variable {X F : Fluid k}

structure Covers (h : Pad X) : Prop where
  seed {A} (a : X.obj A) :
    FLocal A fun {B} φ => ∀ {b : X.obj B} (f : X.hom a b), ⌊f⌋ₐ = φ →
      Nonempty (X.hom h.x b)
  edge {A} {a : X.obj A} (g v : X.hom h.x a) :
    FLocal A fun {B} φ => ∀ {b : X.obj B} (f : X.hom a b), ⌊f⌋ₐ = φ →
      ∃ u, h.l ≫ₐ u = g ≫ₐ f ∧ h.r ≫ₐ u = v ≫ₐ f
  triangle {A} {a : X.obj A} (g v w : X.hom h.y a) (hl : h.l ≫ₐ g = h.l ≫ₐ w)
    (hm : h.r ≫ₐ g = h.l ≫ₐ v) (hr : h.r ≫ₐ v = h.r ≫ₐ w) :
    FLocal A fun {B} φ => ∀ {b : X.obj B} (f : X.hom a b), ⌊f⌋ₐ = φ →
      ∃ u, h.e ≫ₐ u = g ≫ₐ f ∧ h.d ≫ₐ u = v ≫ₐ f ∧ h.t ≫ₐ u = w ≫ₐ f

def cover (h : Pad X) : Cover X where
  I := Unit
  R _ := h.R
  x _ := h.x
  E _ _ := Unit
  S _ := h.S
  w _ := h.y
  l _ := h.l
  r _ := h.r

open Cover

variable {h : Pad X} [Free X] {P : Pool F}

lemma valid (hc : h.Covers) : h.cover.Valid where
  seed _ a := (hc.seed a).mono (by
    intro B φ k
    obtain ⟨_,f,rfl,-⟩ := move a φ
    exact ⟨_,f,rfl,(),k f rfl⟩)
  cover a b := (hc.edge a b).mono (by
    intro B φ k y f hf
    obtain ⟨u,hl,hr⟩ := k f hf
    exact ⟨(),u,hl,hr⟩)

/-- Extend data from a pad. -/
lemma extend [Moves F] (hc : h.Covers)
    {x : F.obj h.R} {y : F.obj h.S} {z : F.obj h.T}
    (l r : F.hom x y) (e d t : F.hom y z)
    (left : l ≫ₐ e = l ≫ₐ t) (middle : r ≫ₐ e = l ≫ₐ d) (right : r ≫ₐ d = r ≫ₐ t)
    (bl : ⌊l⌋ₐ = ⌊h.l⌋ₐ) (br : ⌊r⌋ₐ = ⌊h.r⌋ₐ)
    (be : ⌊e⌋ₐ = ⌊h.e⌋ₐ) (bd : ⌊d⌋ₐ = ⌊h.d⌋ₐ) (bt : ⌊t⌋ₐ = ⌊h.t⌋ₐ)
    (g : P.ok x) (cl : Cart l) (cr : Cart r) (ce : Cart e) :
    ∃ D : Diag X F, D.Good P ∧ D.Strong ∧
      ∃ (u : F.hom x (D.val h.x)) (v : F.hom y (D.val h.y)),
        ⌊u⌋ₐ = 𝟙 _ ∧ ⌊v⌋ₐ = 𝟙 _ ∧ Cart u ∧
          l ≫ₐ v = u ≫ₐ D.map h.l ∧ r ≫ₐ v = u ≫ₐ D.map h.r := by
  let M : h.cover.Data F := {
    x := fun _ => x
    w := fun _ => y
    l := fun _ => l
    r := fun _ => r
    left := fun _ => bl
    right := fun _ => br
    }
  have m : M.Valid P := by
    refine ⟨fun _ => g, fun _ => cl, fun _ => cr,?_⟩
    intro _ _ _ _ _ _ A a p q s hl hm hr
    refine (hc.triangle p q s hl hm hr).mono ?_
    intro B φ k
    obtain ⟨_,f,rfl,-⟩ := move a φ
    obtain ⟨u,h₁,h₂,h₃⟩ := k f rfl
    obtain ⟨_,v,bv,cv⟩ := move z ⌊u⌋ₐ
    refine ⟨_,e ≫ₐ v,d ≫ₐ v,t ≫ₐ v,?_,?_,?_,ce.comp cv,?_,?_,?_⟩
    · erw [base_comp,be,bv,← base_comp,h₁,base_comp]; rfl
    · erw [base_comp,bd,bv,← base_comp,h₂,base_comp]; rfl
    · erw [base_comp,bt,bv,← base_comp,h₃,base_comp]; rfl
    · change l ≫ₐ e ≫ₐ v = l ≫ₐ t ≫ₐ v
      rw [← assoc, ← assoc,left]
    · change r ≫ₐ e ≫ₐ v = l ≫ₐ d ≫ₐ v
      rw [← assoc, ← assoc,middle]
    · change r ≫ₐ d ≫ₐ v = r ≫ₐ t ≫ₐ v
      rw [← assoc, ← assoc,right]
  obtain ⟨D,g,s,a,c⟩ := descend (valid hc) m
  let e : h.cover.E () () := ()
  exact ⟨D,g,s,_,_,a.base (),a.base_edge e,c (),a.left e,a.right e⟩

lemma hom (hc : h.Covers) {D N : Diag X F} (g : D.Good P) (c : D.Strong) (w : N.AlongFlat)
    (u : F.hom (D.val h.x) (N.val h.x)) (v : F.hom (D.val h.y) (N.val h.y))
    (bu : ⌊u⌋ₐ = 𝟙 _) (bv : ⌊v⌋ₐ = 𝟙 _)
    (l : D.map h.l ≫ₐ v = u ≫ₐ N.map h.l)
    (r : D.map h.r ≫ₐ v = u ≫ₐ N.map h.r) :
    ∃ f : D.Nat N, f.eval h.x = u := by
  let t : (h.cover.data D).Hom (h.cover.data N) := {
    v := fun _ => u
    e := fun _ => v
    base := fun _ => bu
    base_edge := fun _ => bv
    left := fun _ => l
    right := fun _ => r
    }
  obtain ⟨f,h⟩ := liftHom (valid hc) g c w t
  exact ⟨f,h ()⟩

end Pad

namespace Diagram

variable {X Y : Fluid k}
  {A B C D : CommAlgCat.{0} k}

/-- A token freely lifted to X. -/
structure Lift (p : Diag X Y) (x : Y.obj A) where
  R : CommAlgCat.{0} k
  y : X.obj R
  leg : Y.hom x (p.val y)
  bij {D : _} (b : X.obj D) :
    Function.Bijective (fun g : X.hom y b => leg ≫ₐ p.map g)

namespace Lift

variable {p : Diag X Y} {x : Y.obj A} {y : Y.obj B} {z : Y.obj C}
  (a : p.Lift x) (b : p.Lift y) (c : p.Lift z)

def map (f : Y.hom x y) : X.hom a.y b.y :=
  ((a.bij b.y).2 (f ≫ₐ b.leg)).choose

lemma leg_map (f : Y.hom x y) :
    a.leg ≫ₐ p.map (a.map b f) = f ≫ₐ b.leg :=
  ((a.bij b.y).2 (f ≫ₐ b.leg)).choose_spec

def transpose {w : X.obj D} (g : X.hom a.y w) : Y.hom x (p.val w) :=
  a.leg ≫ₐ p.map g

lemma pre {w : X.obj D} (f : Y.hom x y) (g : X.hom b.y w) :
    a.transpose (a.map b f ≫ₐ g) = f ≫ₐ b.transpose g := by
  rw [transpose,transpose,map_comp,← assoc,leg_map,assoc]

lemma post {w : X.obj B} {v : X.obj C} (g : X.hom a.y w) (h : X.hom w v) :
    a.transpose (g ≫ₐ h) = a.transpose g ≫ₐ p.map h := by
  rw [transpose,transpose,map_comp,assoc]

lemma ext_transpose {w : X.obj B} {g h : X.hom a.y w}
    (e : a.transpose g = a.transpose h) : g = h :=
  (a.bij w).1 e

lemma comp (f : Y.hom x y) (g : Y.hom y z) :
    a.map b f ≫ₐ b.map c g = a.map c (f ≫ₐ g) := by
  apply a.ext_transpose
  rw [pre,transpose,transpose,leg_map,leg_map,assoc]

lemma surj (w : X.obj D) :
    Function.Surjective (a.transpose (w := w)) :=
  (a.bij w).2

end Lift
end Diagram

namespace Pad

variable {X Y : Fluid k} (h : Pad Y) {p : Diag X Y}
  (a : p.Lift h.x) (b : p.Lift h.y) (c : p.Lift h.z)

def lift : Pad X where
  R := a.R
  S := b.R
  T := c.R
  x := a.y
  y := b.y
  z := c.y
  l := a.map b h.l
  r := a.map b h.r
  e := b.map c h.e
  d := b.map c h.d
  t := b.map c h.t
  left := by rw [a.comp,a.comp,h.left]
  middle := by rw [a.comp,a.comp,h.middle]
  right := by rw [a.comp,a.comp,h.right]

/-- Left adjoint images of pad hypercovers are pad hypercovers,
by the adjunction on arrows out of each of the three tokens. -/
lemma covers_lift (hc : h.Covers) : (h.lift a b c).Covers where
  seed x := (hc.seed (p.val x)).mono fun _ k _ f e => by
    obtain ⟨u⟩ := k (p.map f) (by simp [e])
    exact ⟨(a.surj _ u).choose⟩
  edge {A z} g v := by
    change X.hom a.y z at g v
    refine (hc.edge (a.transpose g) (a.transpose v)).mono fun _ k _ f e => ?_
    obtain ⟨u,hl,hr⟩ := k (p.map f) (by simp [e])
    obtain ⟨u,rfl⟩ := b.surj _ u
    refine ⟨u,?_,?_⟩
    · change a.map b h.l ≫ₐ u = g ≫ₐ f
      apply a.ext_transpose
      rw [a.pre,a.post,hl]
    · change a.map b h.r ≫ₐ u = v ≫ₐ f
      apply a.ext_transpose
      rw [a.pre,a.post,hr]
  triangle {A z} g v w hl hm hr := by
    change X.hom b.y z at g v w
    change a.map b h.l ≫ₐ g = a.map b h.l ≫ₐ w at hl
    change a.map b h.r ≫ₐ g = a.map b h.l ≫ₐ v at hm
    change a.map b h.r ≫ₐ v = a.map b h.r ≫ₐ w at hr
    refine (hc.triangle (b.transpose g) (b.transpose v) (b.transpose w)
      (by rw [← a.pre b,← a.pre b,hl])
      (by rw [← a.pre b,← a.pre b,hm])
      (by rw [← a.pre b,← a.pre b,hr])).mono fun _ k _ f e => ?_
    obtain ⟨u,i,j,o⟩ := k (p.map f) (by simp [e])
    obtain ⟨u,rfl⟩ := c.surj _ u
    refine ⟨u,?_,?_,?_⟩
    · change b.map c h.e ≫ₐ u = g ≫ₐ f
      apply b.ext_transpose
      rw [b.pre,b.post,i]
    · change b.map c h.d ≫ₐ u = v ≫ₐ f
      apply b.ext_transpose
      rw [b.pre,b.post,j]
    · change b.map c h.t ≫ₐ u = w ≫ₐ f
      apply b.ext_transpose
      rw [b.pre,b.post,o]

end Pad
end Fluid
end OAI.NumberTheory.Langlands.AG
