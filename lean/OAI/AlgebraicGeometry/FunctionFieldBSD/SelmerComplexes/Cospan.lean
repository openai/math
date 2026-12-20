module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Cochain diagrams

`Bank` packages a global and two local complexes, with restriction
maps. `Bank.C` is the totalization ("compact complex").
`Cospan` adds deep terms mapping into the local complexes, and
`Cospan.tot` is its totalization ("Selmer complex").

Index places by `Bool`, false = 0, true = infinity.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

universe u v w

structure Bank where
  U : Cx.{u}
  L : Bool → Cx.{v}
  res (v : Bool) : U ⟶ₖ L v

namespace Bank

structure Hom (A : Bank) (B : Bank) where
  U : A.U ⟶ₖ B.U
  L (v : Bool) : A.L v ⟶ₖ B.L v
  res (v : Bool) : (B.res v).comp U = (L v).comp (A.res v)

abbrev allL (A : Bank) := pi A.L
def diff (A : Bank) : A.U ⟶ₖ A.allL := pi.lift A.res

/-- Fiber of restriction. -/
abbrev C (A : Bank) := Cx.fiber A.diff

variable {A : Bank} {B : Bank}
def Hom.allL (f : Hom A B) : A.allL ⟶ₖ B.allL := pi.map f.L

lemma Hom.square (f : Hom A B) : B.diff.comp f.U = f.allL.comp A.diff := by
  ext i x v
  exact congrArg (fun g => g.f i x) (f.res v)

def Hom.C (f : Hom A B) : A.C ⟶ₖ B.C := fiber.map _ _ f.square

end Bank

structure Cospan extends Bank.{u,v} where
  D : Bool → Cx.{w}
  inc (v : Bool) : D v ⟶ₖ L v

namespace Cospan

structure Hom (A : Cospan) (B : Cospan) extends Bank.Hom A.toBank B.toBank where
  D (v : Bool) : A.D v ⟶ₖ B.D v
  inc (v : Bool) : (B.inc v).comp (D v) = (L v).comp (A.inc v)

abbrev allD (A : Cospan) := pi A.D

/-- Source of Selmer diff. -/
abbrev src (A : Cospan) := A.U.prod A.allD

@[implicit_reducible]
def expanded (A : Cospan) : Bank where
  U := A.src
  L := A.L
  res v := (A.res v).comp (prod.π₁ ..) -
    ((A.inc v).comp (pi.π A.D v)).comp (prod.π₂ ..)

/-- Fiber of restriction minus inclusion. -/
abbrev tot (A : Cospan) := A.expanded.C

variable {A : Cospan} {B : Cospan}
def Hom.allD (f : Hom A B) : A.allD ⟶ₖ B.allD := pi.map f.D

def Hom.src (f : Hom A B) : A.src ⟶ₖ B.src := prod.map f.U f.allD

def Hom.expanded (f : Hom A B) : Bank.Hom A.expanded B.expanded where
  U := f.src
  L := f.L
  res v := by
    ext i x
    simp only [Cospan.expanded, Cx.Hom.comp_f, AddMonoidHom.comp_apply,
      Cx.Hom.sub_f, AddMonoidHom.sub_apply, map_sub]
    exact congrArg₂ (· - ·)
      (congrArg (fun g => g.f i (prod.fst x)) (f.res v))
      (congrArg (fun g => g.f i (pi.eval v (prod.snd x))) (f.inc v))

def Hom.tot (f : Hom A B) : A.tot ⟶ₖ B.tot := f.expanded.C

def insert (A : Cospan) : Bank.Hom A.toBank A.expanded where
  U := prod.inl ..
  L _ := .id _
  res v := by ext; simp [Cospan.expanded]

def toTot (A : Cospan) : A.C ⟶ₖ A.tot := A.insert.C

end Cospan

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

namespace OAI.NumberTheory.Transcendence.Cx

lemma pi.shortExact_map {ι : Type*} {A : ι → Cx} {B : ι → Cx} {D : ι → Cx}
    {f : ∀ i, A i ⟶ₖ B i} {g : ∀ i, B i ⟶ₖ D i} (h : ∀ i, ShortExact (f i) (g i)) :
    ShortExact (pi.map f) (pi.map g) where
  inj j _ _ e := pi.ext fun i => (h i).inj _ (congrArg (pi.eval i) e)
  exact j x := by
    constructor
    · intro e
      choose y hy using fun i => ((h i).exact j (eval i x)).mp (congrArg (pi.eval i) e)
      exact ⟨pi.mk y, pi.ext hy⟩
    · rintro ⟨_,rfl⟩
      exact pi.ext fun i => (h i).zero _
  surj j x := by
    choose y hy using fun i => (h i).surj j (pi.eval i x)
    exact ⟨pi.mk y, pi.ext hy⟩

lemma ShortExact.prod_map {A : Cx} {B : Cx} {D : Cx} {A' : Cx} {B' : Cx} {D' : Cx}
    {f : A ⟶ₖ B} {g : B ⟶ₖ D} {f' : A' ⟶ₖ B'} {g' : B' ⟶ₖ D'}
    (h : ShortExact f g) (h' : ShortExact f' g') :
    ShortExact (prod.map f f') (prod.map g g') where
  inj i _ _ e :=
    prod.ext (h.inj _ (congrArg prod.fst e)) (h'.inj _ (congrArg prod.snd e))
  exact i x := by
    constructor
    · intro e
      obtain ⟨y,hyr⟩ := (h.exact i (prod.fst x)).mp (congrArg prod.fst e)
      obtain ⟨z,hzr⟩ := (h'.exact i (prod.snd x)).mp (congrArg prod.snd e)
      exact ⟨prod.mk y z, prod.ext hyr hzr⟩
    · rintro ⟨_,rfl⟩
      exact prod.ext (h.zero _) (h'.zero _)
  surj i x := by
    obtain ⟨y,hyr⟩ := h.surj i (prod.fst x)
    obtain ⟨z,hzr⟩ := h'.surj i (prod.snd x)
    exact ⟨prod.mk y z, prod.ext hyr hzr⟩

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

namespace Bank

structure ShortExact {A : Bank} {B : Bank} {D : Bank} (f : A.Hom B) (g : B.Hom D) : Prop where
  U : Cx.ShortExact f.U g.U
  L (v : Bool) : Cx.ShortExact (f.L v) (g.L v)

lemma ShortExact.C {A : Bank} {B : Bank} {D : Bank} {f : A.Hom B} {g : B.Hom D}
    (h : ShortExact f g) : Cx.ShortExact f.C g.C :=
  Cx.ShortExact.fiber_maps _ _ _ f.square.symm g.square.symm h.U (pi.shortExact_map h.L)

end Bank

namespace Cospan

structure ShortExact {A : Cospan} {B : Cospan} {C : Cospan} (f : A.Hom B) (g : B.Hom C) : Prop
    extends Bank.ShortExact f.toHom g.toHom where
  D (v : Bool) : Cx.ShortExact (f.D v) (g.D v)

lemma ShortExact.tot {A : Cospan} {B : Cospan} {C : Cospan} {f : A.Hom B} {g : B.Hom C}
    (h : ShortExact f g) : Cx.ShortExact f.tot g.tot :=
  Bank.ShortExact.C (f := f.expanded) (g := g.expanded)
    ⟨h.U.prod_map (pi.shortExact_map h.D), h.L⟩

end Cospan
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
