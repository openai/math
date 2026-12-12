module

public import OAI.CategoryTheory.Bigraded.GradedSpace

/-!
Distinguished triangles induce exact cycles on graded morphism spaces and cohomological modules. The
degree-zero elements of a right module form a filtered indexing category.
-/

namespace OAI.CategoryTheory.Bigraded

@[expose] public section
noncomputable section

universe u

structure TriangleCategory where
  Obj : Type u
  hom : Obj → Obj → GradedSpace.{u}
  ident : ∀ x, hom x x
  comp : {x y z : Obj} → hom y z → hom x y → hom x z
  /-- The three edges of a triangle, cyclically ordered, with degrees. -/
  IsDistinguished : Bidegree → Bidegree → Bidegree →
    {x y z : Obj} → hom x y → hom y z → hom z x → Prop
  comp_graded (x y z : Obj) : GradedSpace.IsGradedBilinear (@comp x y z)
  hasDegree_ident (x : Obj) : (hom x x).HasDegree 0 (ident x)
  ident_comp {x y : Obj} (f : hom x y) : comp (ident y) f = f
  comp_ident {x y : Obj} (f : hom x y) : comp f (ident x) = f
  comp_assoc {x y z t : Obj} (h : hom z t) (g : hom y z) (f : hom x y) :
    comp (comp h g) f = comp h (comp g f)
  triangle_degrees ⦃a b c : Bidegree⦄ ⦃x y z : Obj⦄ ⦃f : hom x y⦄ ⦃g : hom y z⦄ ⦃h : hom z x⦄ :
    IsDistinguished a b c f g h →
    a+b+c = cohomologicalShift ∧ (hom x y).HasDegree a f ∧ (hom y z).HasDegree b g ∧ (hom z x).HasDegree c h
  rotate ⦃a b c : Bidegree⦄ ⦃x y z : Obj⦄ ⦃f : hom x y⦄ ⦃g : hom y z⦄ ⦃h : hom z x⦄ :
    IsDistinguished a b c f g h → IsDistinguished b c a g h f
  exact_postcomp (t : Obj) ⦃a b c : Bidegree⦄ ⦃x y z : Obj⦄
      ⦃f : hom x y⦄ ⦃g : hom y z⦄ ⦃h : hom z x⦄ :
    IsDistinguished a b c f g h →
    GradedSpace.ExactCycle
      ((comp_graded t x y).toIsBilinear.fixLeft f)
      ((comp_graded t y z).toIsBilinear.fixLeft g)
      ((comp_graded t z x).toIsBilinear.fixLeft h)
  exact_precomp (t : Obj) ⦃a b c : Bidegree⦄ ⦃x y z : Obj⦄
      ⦃f : hom x y⦄ ⦃g : hom y z⦄ ⦃h : hom z x⦄ :
    IsDistinguished a b c f g h →
    GradedSpace.ExactCycle
      ((comp_graded x y t).toIsBilinear.fixRight f)
      ((comp_graded z x t).toIsBilinear.fixRight h)
      ((comp_graded y z t).toIsBilinear.fixRight g)
  exists_triangle ⦃a b c : Bidegree⦄ : a+b+c = cohomologicalShift →
    ∀ ⦃x y : Obj⦄ (f : hom x y), (hom x y).HasDegree a f →
    ∃ (z : Obj) (g : hom y z) (h : hom z x), IsDistinguished a b c f g h
  exists_zero : ∃ x, ident x = 0
  exists_biproduct (x y : Obj) :
    ∃ (z : Obj) (r : hom x z) (s : hom y z) (p : hom z x) (q : hom z y),
      IsDistinguished 0 0 cohomologicalShift r q 0 ∧
      (hom z x).HasDegree 0 p ∧ (hom y z).HasDegree 0 s ∧
      comp p r = ident x ∧ comp p s = 0 ∧ comp q r = 0 ∧ comp q s = ident y ∧
      comp r p + comp s q = ident z
  exists_shift (x : Obj) (a : Bidegree) :
    ∃ (y : Obj) (f : hom x y) (g : hom y x),
      (hom x y).HasDegree a f ∧ (hom y x).HasDegree (-a) g ∧
      comp g f = ident x ∧ comp f g = ident y

instance : CoeSort TriangleCategory.{u} (Type u) := ⟨TriangleCategory.Obj⟩

instance (T : TriangleCategory) : Nonempty T := T.exists_zero.elim fun x _ => ⟨x⟩

namespace TriangleCategory

attribute [simp] ident_comp comp_ident

variable (T : TriangleCategory.{u}) {x y z t : T}

theorem hasDegree_comp {a b} {g : T.hom y z} {f : T.hom x y}
    (hg : (T.hom y z).HasDegree a g) (hf : (T.hom x y).HasDegree b f) :
    (T.hom x z).HasDegree (a+b) (T.comp g f) :=
  (T.comp_graded x y z).hasDegree hg hf

theorem hasDegree_zero_comp {g : T.hom y z} {f : T.hom x y}
    (hg : (T.hom y z).HasDegree 0 g) (hf : (T.hom x y).HasDegree 0 f) :
    (T.hom x z).HasDegree 0 (T.comp g f) :=
  by simpa using T.hasDegree_comp hg hf

@[simp] theorem zero_comp (z : T) (f : T.hom x y) :
    T.comp (0 : T.hom y z) f = 0 := (T.comp_graded x y z).zero₁ f

@[simp] theorem comp_zero (x : T) (g : T.hom y z) :
    T.comp g (0 : T.hom x y) = 0 := (T.comp_graded x y z).zero₂ g

theorem comp_add (g : T.hom y z) (f f' : T.hom x y) :
    T.comp g (f + f') = T.comp g f + T.comp g f' :=
  (T.comp_graded x y z).add₂ ..

theorem sub_comp (g g' : T.hom y z) (f : T.hom x y) :
    T.comp (g - g') f = T.comp g f - T.comp g' f :=
  (T.comp_graded x y z).sub₁ ..

theorem comp_sub (g : T.hom y z) (f f' : T.hom x y) :
    T.comp g (f - f') = T.comp g f - T.comp g f' :=
  (T.comp_graded x y z).sub₂ ..

def precomp (t : T) (f : T.hom x y) : (T.hom y t).LinearHom (T.hom x t) :=
  (T.comp_graded x y t).toIsBilinear.fixRight f

def postcomp (t : T) (f : T.hom x y) : (T.hom t x).LinearHom (T.hom t y) :=
  (T.comp_graded t x y).toIsBilinear.fixLeft f

theorem isHomogeneous_precomp (t : T) {f : T.hom x y} {a} (h : (T.hom x y).HasDegree a f) :
    GradedSpace.IsHomogeneous a (T.precomp t f) :=
  (T.comp_graded x y t).isHomogeneous_fixRight h

section
variable {f : T.hom x y} {g : T.hom y z} {h : T.hom z x} {a b c : Bidegree}
  (d : T.IsDistinguished a b c f g h)
include d

theorem rotate_twice : T.IsDistinguished c a b h f g := T.rotate (T.rotate d)

theorem hasDegree_first : (T.hom x y).HasDegree a f := (T.triangle_degrees d).2.1

theorem hasDegree_second : (T.hom y z).HasDegree b g := (T.triangle_degrees d).2.2.1

theorem postcomp_cycle (t : T) :
    GradedSpace.ExactCycle (T.postcomp t f) (T.postcomp t g) (T.postcomp t h) :=
  T.exact_postcomp t d

theorem precomp_cycle (t : T) :
    GradedSpace.ExactCycle (T.precomp t f) (T.precomp t h) (T.precomp t g) :=
  T.exact_precomp t d

theorem triangle_comp_eq_zero : T.comp g f = 0 := by
  have hcomp : T.comp g (T.comp f (T.ident x)) = 0 :=
    (T.postcomp_cycle d x).exact₁₂.comp_eq_zero (T.ident x)
  rwa [comp_ident] at hcomp

theorem factors_through_first {e : T.hom t y} (hz : T.comp g e = 0) :
    ∃ p : T.hom t x, T.comp f p = e :=
  (T.postcomp_cycle d t).exact₁₂.lift hz

theorem factors_through_second {e : T.hom y t} (hz : T.comp e f = 0) :
    ∃ p : T.hom z t, T.comp p g = e :=
  (T.precomp_cycle d t).exact₃₁.lift hz

end

/-- Opposite as a `TriangleCategory` (signless reversal of everything, including the orientation
of triangles). -/
abbrev op : TriangleCategory where
  Obj := T.Obj
  hom x y := T.hom y x
  ident := T.ident
  comp g f := T.comp f g
  IsDistinguished a b c _ _ _ f g h := T.IsDistinguished a c b f h g
  comp_graded x y z := (T.comp_graded z y x).flip
  hasDegree_ident := T.hasDegree_ident
  ident_comp := T.comp_ident
  comp_ident := T.ident_comp
  comp_assoc h g f := (T.comp_assoc f g h).symm
  triangle_degrees := by
    intro a b c _ _ _ f g h d
    have ⟨he, hf, hh, hg⟩ := T.triangle_degrees d
    exact ⟨by rw [add_right_comm]; exact he, hf, hg, hh⟩
  rotate := by
    intro _ _ _ _ _ _ _ _ _ d
    exact T.rotate_twice d
  exact_postcomp := by
    intro t _ _ _ _ _ _ _ _ _ d
    exact T.exact_precomp t d
  exact_precomp := by
    intro t _ _ _ _ _ _ _ _ _ d
    exact T.exact_postcomp t d
  exists_triangle := by
    intro a b c e x y f hf
    obtain ⟨z, g, h, d⟩ := T.exists_triangle
      (show a+c+b = cohomologicalShift from (add_right_comm ..).trans e) f hf
    exact ⟨z, h, g, d⟩
  exists_zero := T.exists_zero
  exists_biproduct := by
    intro x y
    obtain ⟨z, s, r, q, p, d, hq, hr, h₁, h₂, h₃, h₄, h₅⟩ := T.exists_biproduct y x
    exact ⟨z, p, q, r, s, T.rotate d, hr, hq, h₄, h₂, h₃, h₁, (add_comm ..).trans h₅⟩
  exists_shift := by
    intro x a
    obtain ⟨y, f, g, hf, hg, h, h'⟩ := T.exists_shift x (-a)
    rw [neg_neg] at hg
    exact ⟨y, g, f, hg, hf, h, h'⟩

/-- An isomorphism of degree zero. -/
structure DegreeZeroIso (x y : T) where
  hom : T.hom x y
  inv : T.hom y x
  hom_inv : T.comp hom inv = T.ident y
  inv_hom : T.comp inv hom = T.ident x
  hom_degree_zero : (T.hom x y).HasDegree 0 hom
  inv_degree_zero : (T.hom y x).HasDegree 0 inv

attribute [simp] DegreeZeroIso.hom_inv DegreeZeroIso.inv_hom

/-- Exact functor of degree zero. -/
structure ExactFunctor (T U : TriangleCategory.{u}) where
  obj : T → U
  map (x y : T) : (T.hom x y).LinearHom (U.hom (obj x) (obj y))
  map_degree_zero (x y : T) : GradedSpace.IsHomogeneous 0 (map x y)
  map_ident (x : T) : map x x (T.ident x) = U.ident (obj x)
  map_comp {x y z : T} (g : T.hom y z) (f : T.hom x y) :
    map x z (T.comp g f) = U.comp (map y z g) (map x y f)
  map_triangle ⦃a b c : Bidegree⦄ ⦃x y z : T⦄ ⦃f : T.hom x y⦄ ⦃g : T.hom y z⦄ ⦃h : T.hom z x⦄ :
    T.IsDistinguished a b c f g h →
    U.IsDistinguished a b c (map x y f) (map y z g) (map z x h)

namespace ExactFunctor
variable {T} {U V : TriangleCategory.{u}} (F : ExactFunctor T U) (G : ExactFunctor U V)

abbrev op : ExactFunctor T.op U.op where
  obj := F.obj
  map x y := F.map y x
  map_degree_zero x y := F.map_degree_zero y x
  map_ident := F.map_ident
  map_comp g f := F.map_comp f g
  map_triangle _ _ _ _ _ _ _ _ _ d := F.map_triangle d

end ExactFunctor
end TriangleCategory

end

end

end OAI.CategoryTheory.Bigraded

namespace OAI.CategoryTheory.Bigraded.TriangleCategory

@[expose] public section
noncomputable section

universe u u'

variable (T : TriangleCategory.{u}) {x y z : T}

structure IsThick (P : T → Prop) : Prop where
  zero ⦃x : T⦄ : T.ident x = 0 → P x
  retract ⦃x y : T⦄ (a : Bidegree) (r : T.hom x y) (s : T.hom y x) :
    (T.hom x y).HasDegree a r → (T.hom y x).HasDegree (-a) s →
    T.comp s r = T.ident x → P y → P x
  cone ⦃x y z : T⦄ ⦃a b c : Bidegree⦄ ⦃f : T.hom x y⦄ ⦃g : T.hom y z⦄ ⦃h : T.hom z x⦄ :
    T.IsDistinguished a b c f g h →
    P x → P y → P z

namespace IsThick

variable {T} {P Q : T → Prop} (p : T.IsThick P)

include p in
theorem op : T.op.IsThick P where
  zero := p.zero
  retract := by
    intro x y a r s hr hs e
    exact p.retract (-a) s r hs (by rw [neg_neg]; exact hr) e
  cone := by
    intro _ _ _ _ _ _ _ _ _ d hx hy
    exact p.cone d hy hx

end IsThick

def IsCone (a : Bidegree) (f : T.hom x y) (s : T) : Prop :=
  ∃ (g : T.hom y s) (w : T.hom s x),
    T.IsDistinguished a 0 (cohomologicalShift-a) f g w

theorem has_cone {a} {f : T.hom x y} (h : (T.hom x y).HasDegree a f) :
    ∃ s, T.IsCone a f s :=
  T.exists_triangle (by rw [add_zero, add_sub_cancel]) f h

end

end

end OAI.CategoryTheory.Bigraded.TriangleCategory

/-! ## Cohomological modules on `TriangleCategory` -/

namespace OAI.CategoryTheory.Bigraded.TriangleCategory

@[expose] public section
noncomputable section

universe u

/-- A right cohomological module. -/
structure RightModule (T : TriangleCategory.{u}) where
  obj : T → GradedSpace.{u}
  act : {x y : T} → obj y → T.hom x y → obj x
  act_graded (x y : T) : GradedSpace.IsGradedBilinear (@act x y)
  act_ident {x : T} (m : obj x) : act m (T.ident x) = m
  act_act {x y z : T} (m : obj z) (g : T.hom y z) (f : T.hom x y) :
    act (act m g) f = act m (T.comp g f)
  exact ⦃i j k : Bidegree⦄ ⦃x y z : T⦄
      ⦃f : T.hom x y⦄ ⦃g : T.hom y z⦄ ⦃h : T.hom z x⦄ :
    T.IsDistinguished i j k f g h →
    GradedSpace.ExactCycle
      ((act_graded x y).toIsBilinear.fixRight f)
      ((act_graded z x).toIsBilinear.fixRight h)
      ((act_graded y z).toIsBilinear.fixRight g)

/-- Left cohomological module. -/
abbrev LeftModule (T : TriangleCategory.{u}) := RightModule T.op

variable {T U : TriangleCategory.{u}}
namespace RightModule
variable (M : RightModule T)
variable {x y z : T} {i j k : Bidegree}

attribute [simp] act_ident

@[simp] theorem zero_act (f : T.hom x y) : M.act 0 f = 0 := (M.act_graded x y).zero₁ _

@[simp] theorem act_zero (x : T) (m : M.obj y) : M.act m (0 : T.hom x y) = 0 :=
  (M.act_graded x y).zero₂ _

theorem add_act (m m' : M.obj y) (f : T.hom x y) :
    M.act (m + m') f = M.act m f + M.act m' f :=
  (M.act_graded x y).add₁ ..

theorem act_add (m : M.obj y) (f f' : T.hom x y) :
    M.act m (f + f') = M.act m f + M.act m f' :=
  (M.act_graded x y).add₂ ..

theorem smul_act (c : ℂ) (m : M.obj y) (f : T.hom x y) :
    M.act (c • m) f = c • M.act m f :=
  (M.act_graded x y).smul₁ ..

theorem act_smul (m : M.obj y) (c : ℂ) (f : T.hom x y) :
    M.act m (c • f) = c • M.act m f :=
  (M.act_graded x y).smul₂ ..

theorem act_sub (m : M.obj y) (f f' : T.hom x y) :
    M.act m (f - f') = M.act m f - M.act m f' :=
  (M.act_graded x y).sub₂ ..

theorem neg_act (m : M.obj y) (f : T.hom x y) :
    M.act (-m) f = -M.act m f :=
  (M.act_graded x y).neg₁ ..

theorem hasDegree_act {m : M.obj y} {f : T.hom x y}
    (hm : (M.obj y).HasDegree i m) (hf : (T.hom x y).HasDegree j f) :
    (M.obj x).HasDegree (i+j) (M.act m f) :=
  (M.act_graded x y).hasDegree hm hf

/-- Action by an arrow. -/
def pullback (f : T.hom x y) : (M.obj y).LinearHom (M.obj x) :=
  (M.act_graded x y).toIsBilinear.fixRight f

/-- Action on an element (x parameter explicit). -/
def actOn (x : T) (m : M.obj y) : (T.hom x y).LinearHom (M.obj x) :=
  (M.act_graded x y).toIsBilinear.fixLeft m

@[simp] theorem pullback_apply (f : T.hom x y) (m) : M.pullback f m = M.act m f := rfl

theorem isHomogeneous_pullback {f : T.hom x y} (h : (T.hom x y).HasDegree i f) :
    GradedSpace.IsHomogeneous i (M.pullback f) :=
  (M.act_graded x y).isHomogeneous_fixRight h

theorem isHomogeneous_actOn (x : T) {m : M.obj y} (h : (M.obj y).HasDegree i m) :
    GradedSpace.IsHomogeneous i (M.actOn x m) :=
  (M.act_graded x y).isHomogeneous_fixLeft h

theorem cycle {f : T.hom x y} {g : T.hom y z} {h : T.hom z x}
    (d : T.IsDistinguished i j k f g h) :
    GradedSpace.ExactCycle (M.pullback f) (M.pullback h) (M.pullback g) :=
  M.exact d

theorem lift {f : T.hom x y} {g : T.hom y z} {h : T.hom z x}
    (d : T.IsDistinguished i j k f g h)
    {m : M.obj y} (hm : M.act m f = 0) :
    ∃ n : M.obj z, M.act n g = m :=
  (M.cycle d).exact₃₁.lift hm

theorem eq_zero_of_ident_eq_zero {x : T} (h : T.ident x = 0) (m : M.obj x) :
    m = 0 :=
  (M.act_ident m).symm.trans (by rw [h, M.act_zero])

theorem left_act_act (L : LeftModule T) (m : L.obj x) (f : T.hom x y) (g : T.hom y z) :
    L.act (L.act m f) g = L.act m (T.comp g f) := L.act_act ..

/-- This class of modules is closed under restriction. -/
def restrict (F : ExactFunctor U T) : RightModule U where
  obj x := M.obj (F.obj x)
  act m f := M.act m (F.map _ _ f)
  act_graded x y := (M.act_graded _ _).precomp_right (F.map_degree_zero x y)
  act_ident m := by rw [F.map_ident, M.act_ident]
  act_act m g f := by rw [F.map_comp, M.act_act]
  exact _ _ _ _ _ _ _ _ _ d := M.exact (F.map_triangle d)

end RightModule

/-- Representable right module. -/
def representableRight (T : TriangleCategory.{u}) (r : T) : RightModule T where
  obj x := T.hom x r
  act m f := T.comp m f
  act_graded x y := T.comp_graded x y r
  act_ident m := T.comp_ident m
  act_act m g f := T.comp_assoc m g f
  exact _ _ _ _ _ _ _ _ _ d := T.exact_precomp r d

namespace RightModule

@[ext] structure ModuleHom (M N : RightModule T) where
  app (x : T) : (M.obj x).LinearHom (N.obj x)
  naturality {x y : T} (m : M.obj y) (u : T.hom x y) :
    app x (M.act m u) = N.act (app y m) u

namespace ModuleHom

variable {M N P : RightModule T}
variable (e e' : M.ModuleHom N)

variable {e e'} {d : N.ModuleHom P} {i j : Bidegree}

theorem diagram (e : M.ModuleHom N)
    {x y z : T} (f : T.hom x y) (g : T.hom y z) (w : T.hom z x) :
    GradedSpace.CycleDiagram (M.pullback f) (M.pullback w) (M.pullback g)
      (N.pullback f) (N.pullback w) (N.pullback g)
      (e.app y) (e.app x) (e.app z) :=
  ⟨fun m => e.naturality m f, fun m => e.naturality m w, fun m => e.naturality m g⟩

/-- Propagation from generators. Uses commutation with all the arrows, not necessarily any
homogeneity. -/
theorem isThick_bijective (e : M.ModuleHom N) :
    T.IsThick fun x => Function.Bijective (e.app x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    constructor
    · intro m m' _
      exact (M.eq_zero_of_ident_eq_zero hx m).trans (M.eq_zero_of_ident_eq_zero hx m').symm
    · intro n
      exact ⟨0, (map_zero _).trans (N.eq_zero_of_ident_eq_zero hx n).symm⟩
  · intro x y _ r s _ _ hsr hy
    constructor
    · intro m m' hm
      have h : M.act m s = M.act m' s :=
        hy.1 (by rw [e.naturality, hm, e.naturality])
      have h' := congrArg (M.pullback r) h
      simpa only [M.pullback_apply, M.act_act, hsr, M.act_ident] using h'
    · intro n
      obtain ⟨m, hm⟩ := hy.2 (N.act n s)
      exact ⟨M.act m r, by rw [e.naturality, hm, N.act_act, hsr, N.act_ident]⟩
  · intro _ _ _ _ _ _ f g w h hx hy
    exact (e.diagram f g w).bijective (M.cycle h) (N.cycle h) hy hx

end ModuleHom

end RightModule

end

end

end OAI.CategoryTheory.Bigraded.TriangleCategory

/-! ## Frames -/

namespace OAI.CategoryTheory.Bigraded.TriangleCategory.RightModule

@[expose] public section
noncomputable section

universe u

variable {T : TriangleCategory.{u}}

structure DegreeZeroElement (M : RightModule T) where
  obj : T
  val : M.obj obj
  degree_zero : (M.obj obj).HasDegree 0 val

instance (M : RightModule T) : Nonempty M.DegreeZeroElement := by
  let x : T := Classical.ofNonempty
  exact ⟨x, 0, by simp⟩

namespace DegreeZeroElement

variable {M : RightModule T}

/-- Advance to another frame. -/
structure Transition (p q : M.DegreeZeroElement) where
  hom : T.hom p.obj q.obj
  degree_zero : (T.hom p.obj q.obj).HasDegree 0 hom
  act_eq : M.act q.val hom = p.val

def id (p : M.DegreeZeroElement) : Transition p p where
  hom := T.ident _
  degree_zero := T.hasDegree_ident _
  act_eq := M.act_ident _

@[simp] theorem id_hom (p : M.DegreeZeroElement) : (id p).hom = T.ident p.obj := rfl

variable {p q r : M.DegreeZeroElement}

def Transition.trans (j : Transition p q) (k : Transition q r) : Transition p r where
  hom := T.comp k.hom j.hom
  degree_zero := T.hasDegree_zero_comp k.degree_zero j.degree_zero
  act_eq := by rw [← M.act_act, k.act_eq, j.act_eq]

@[simp] theorem Transition.trans_hom (j : Transition p q) (k : Transition q r) :
    (j.trans k).hom = T.comp k.hom j.hom := rfl

theorem Transition.act_comp (j : Transition p q) {x : T} (f : T.hom x p.obj) :
    M.act q.val (T.comp j.hom f) = M.act p.val f := by rw [← M.act_act, j.act_eq]

theorem exists_common_target (p q : M.DegreeZeroElement) :
    ∃ r : M.DegreeZeroElement, Nonempty (Transition p r × Transition q r) := by
  obtain ⟨z, r, s, a, b, d, ha, hs, har, has, hbr, hbs, _⟩ := T.exists_biproduct p.obj q.obj
  let t : M.DegreeZeroElement :=
    ⟨z, M.act p.val a + M.act q.val b, by
      simpa only [add_zero] using (M.hasDegree_act p.degree_zero ha).add
        (M.hasDegree_act q.degree_zero (T.hasDegree_second d))⟩
  refine ⟨t, ⟨r, T.hasDegree_first d, ?_⟩, ⟨s, hs, ?_⟩⟩
  · change M.act (M.act p.val a + M.act q.val b) r = p.val
    rw [M.add_act, M.act_act, M.act_act, har, hbr, M.act_ident, M.act_zero, add_zero]
  · change M.act (M.act p.val a + M.act q.val b) s = q.val
    rw [M.add_act, M.act_act, M.act_act, has, hbs, M.act_ident, M.act_zero, zero_add]

theorem efface_homogeneous {x : T} {i} {u : T.hom x p.obj}
    (hu : (T.hom x p.obj).HasDegree i u) (h : M.act p.val u = 0) :
    ∃ (q : M.DegreeZeroElement) (j : Transition p q), T.comp j.hom u = 0 := by
  obtain ⟨z, g, w, d⟩ := T.has_cone hu
  obtain ⟨b, hb, hb'⟩ :=
    (M.isHomogeneous_pullback (T.hasDegree_second d)).exists_preimage_of_degree_zero p.degree_zero (M.lift d h)
  let q : M.DegreeZeroElement := ⟨z, b, hb⟩
  let j : Transition p q := ⟨g, T.hasDegree_second d, hb'⟩
  exact ⟨q, j, T.triangle_comp_eq_zero d⟩

private def Effaceable {x : T} (p : M.DegreeZeroElement) (u : T.hom x p.obj) : Prop :=
  ∀ (q : M.DegreeZeroElement) (i : Transition p q),
    ∃ (r : M.DegreeZeroElement) (j : Transition q r), T.comp (i.trans j).hom u = 0

private theorem effaceable_of_act_eq_zero {x : T} {u : T.hom x p.obj}
    (h : M.act p.val u = 0) : Effaceable p u := by
  refine (M.isHomogeneous_actOn x p.degree_zero).ker_induction (Effaceable p) ?_ ?_ u h
  · intro d v hd hv q i
    obtain ⟨r, j, e⟩ :=
      efface_homogeneous (T.hasDegree_comp i.degree_zero hd) ((i.act_comp v).trans hv)
    exact ⟨r, j, (T.comp_assoc ..).trans e⟩
  · intro a b _ _ ha hb q i
    obtain ⟨r, j, ea⟩ := ha q i
    obtain ⟨s, k, eb⟩ := hb r (i.trans j)
    refine ⟨s, j.trans k, ?_⟩
    simp only [Transition.trans_hom] at ea eb ⊢
    rw [T.comp_add, T.comp_assoc k.hom j.hom, eb, T.comp_assoc, ea, T.comp_zero, add_zero]

theorem efface {x : T} {u : T.hom x p.obj} (h : M.act p.val u = 0) :
    ∃ (q : M.DegreeZeroElement) (i : Transition p q), T.comp i.hom u = 0 := by
  obtain ⟨q, i, e⟩ := effaceable_of_act_eq_zero h p (id p)
  rw [Transition.trans_hom, id_hom, comp_ident] at e
  exact ⟨q, i, e⟩

theorem exists_equalizer {x : T} {u v : T.hom x p.obj}
    (h : M.act p.val u = M.act p.val v) :
    ∃ (q : M.DegreeZeroElement) (i : Transition p q), T.comp i.hom u = T.comp i.hom v := by
  obtain ⟨q, i, e⟩ := efface (p := p) (u := u-v)
    (by rw [M.act_sub, h, sub_self])
  rw [T.comp_sub, sub_eq_zero] at e
  exact ⟨q, i, e⟩

theorem equalize_transitions (i j : Transition p q) :
    ∃ (r : M.DegreeZeroElement) (k : Transition q r), (i.trans k).hom = (j.trans k).hom :=
  exists_equalizer (i.act_eq.trans j.act_eq.symm)

theorem exists_comm_square (i : Transition p q) (j : Transition p r) :
    ∃ (s : M.DegreeZeroElement) (k : Transition q s) (l : Transition r s), T.comp k.hom i.hom =
      T.comp l.hom j.hom := by
  obtain ⟨t, k, l⟩ := exists_common_target q r
  obtain ⟨s, n, h⟩ := equalize_transitions (i.trans k) (j.trans l)
  exact ⟨s, k.trans n, l.trans n, (T.comp_assoc ..).trans (h.trans (T.comp_assoc ..).symm)⟩

theorem exists_joint_refinement {s : M.DegreeZeroElement} (i : Transition p r) (j : Transition q r)
    (i' : Transition p s) (j' : Transition q s) :
    ∃ (t : M.DegreeZeroElement) (k : Transition r t) (l : Transition s t),
      T.comp k.hom i.hom = T.comp l.hom i'.hom ∧ T.comp k.hom j.hom = T.comp l.hom j'.hom := by
  obtain ⟨t, k, l, hi⟩ := exists_comm_square i i'
  obtain ⟨t', n, hj⟩ := equalize_transitions (j.trans k) (j'.trans l)
  exact ⟨t', k.trans n, l.trans n,
    by rw [Transition.trans_hom, Transition.trans_hom, T.comp_assoc, T.comp_assoc n.hom l.hom, hi],
    (T.comp_assoc ..).trans (hj.trans (T.comp_assoc ..).symm)⟩

theorem exists_common_factor (p q : M.DegreeZeroElement) {x : T} {f : T.hom x p.obj}
    {g : T.hom x q.obj}
    (h : M.act p.val f = M.act q.val g) :
    ∃ (s : M.DegreeZeroElement) (i : Transition p s) (j : Transition q s), T.comp i.hom f =
      T.comp j.hom g := by
  obtain ⟨t, i, j⟩ := exists_common_target p q
  obtain ⟨s, k, e⟩ := exists_equalizer ((i.act_comp f).trans (h.trans (j.act_comp g).symm))
  exact ⟨s, i.trans k, j.trans k, (T.comp_assoc ..).trans (e.trans (T.comp_assoc ..).symm)⟩

theorem exists_factorization {x : T} (m : M.obj x) :
    ∃ (p : M.DegreeZeroElement) (u : T.hom x p.obj), M.act p.val u = m := by
  refine GradedSpace.homogeneous_induction _ ?_ ?_ m
  · intro i y hy
    obtain ⟨z, f, g, _, hg, e, _⟩ := T.exists_shift x i
    let p : M.DegreeZeroElement := ⟨z, M.act y g, by simpa using M.hasDegree_act hy hg⟩
    exact ⟨p, f, (M.act_act y g f).trans (by rw [e, M.act_ident])⟩
  · intro n n' hn hn'
    obtain ⟨p, u, rfl⟩ := hn
    obtain ⟨q, v, rfl⟩ := hn'
    obtain ⟨s, i, j⟩ := exists_common_target p q
    exact ⟨s, T.comp i.hom u + T.comp j.hom v, by rw [M.act_add, i.act_comp, j.act_comp]⟩

theorem exists_common_factorization {x y : T} (m : M.obj x) (n : M.obj y) :
    ∃ (p : M.DegreeZeroElement) (u : T.hom x p.obj) (v : T.hom y p.obj),
      M.act p.val u = m ∧ M.act p.val v = n := by
  obtain ⟨p, u, rfl⟩ := exists_factorization m
  obtain ⟨q, v, rfl⟩ := exists_factorization n
  obtain ⟨s, i, j⟩ := exists_common_target p q
  exact ⟨s, _, _, i.act_comp u, j.act_comp v⟩

end DegreeZeroElement

end

end

end OAI.CategoryTheory.Bigraded.TriangleCategory.RightModule
