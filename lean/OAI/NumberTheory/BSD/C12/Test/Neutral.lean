module
public import OAI.NumberTheory.BSD.C12.BLex.Defs
public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
public import OAI.NumberTheory.BSD.C06.Lex.Push

/-!
# Neutral modules as bundles

Outputs in neutral objects interpreted as bundles. Strict on both underlying
modules (integral and generic), which are the literal pushes, and strict on
the bundle outputs themselves.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD
open AG

variable {A : AC} {S : LexChart}

namespace BLex
variable (M : LexMod S A.N)

/-- A neutral family seen as an arithmetic family. -/
@[implicit_reducible]
def ofNeutral (M : LexMod S A.N) : BLex S A where
  over := M.push A.nC
  gen := M.push A.nG
  link := {
    app := fun U => (A.nb (M.obj U)).link.iso
    naturality := fun U V f =>
      (AddFun.Link.relHom_iff _ _).mp (A.nbMap (M.map U V f)).comm
  }
  free U := (A.nb (M.obj U)).free

@[acproj] theorem ofNeutral_over : (ofNeutral M).over = M.push A.nC := rfl
@[acproj] theorem ofNeutral_gen : (ofNeutral M).gen = M.push A.nG := rfl

theorem ofNeutral_obj (U : S.Obj) : (ofNeutral M).obj U = A.nb (M.obj U) := rfl

theorem ofNeutral_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (ofNeutral M).map U V f = A.nbMap (M.map U V f) := rfl

theorem ofNeutral_neutral (U : S.Obj) : ((ofNeutral M).obj U).Neutral :=
  A.nb_neutral _

end BLex

open BLex

namespace LexMod
variable {M N : LexMod S A.N}

def Hom.ofNeutral (t : M.Hom N) : (ofNeutral M).Hom (ofNeutral N) where
  over := t.push A.nC
  gen := t.push A.nG
  comm U := (A.nbMap (t.app U)).comm

@[simp] theorem Hom.ofNeutral_over (t : M.Hom N) :
    t.ofNeutral.over = t.push A.nC := rfl
@[simp] theorem Hom.ofNeutral_gen (t : M.Hom N) :
    t.ofNeutral.gen = t.push A.nG := rfl
theorem Hom.ofNeutral_app (t : M.Hom N) (U : S.Obj) :
    t.ofNeutral.app U = A.nbMap (t.app U) := rfl

def Iso.ofNeutral (e : M.Iso N) : (ofNeutral M).Iso (ofNeutral N) where
  over := e.push A.nC
  gen := e.push A.nG
  comm U := (A.nbIso (e.app U)).comm

@[simp] theorem Iso.ofNeutral_over (e : M.Iso N) :
    e.ofNeutral.over = e.push A.nC := rfl
@[simp] theorem Iso.ofNeutral_gen (e : M.Iso N) :
    e.ofNeutral.gen = e.push A.nG := rfl
theorem Iso.ofNeutral_app (e : M.Iso N) (U : S.Obj) :
    e.ofNeutral.app U = A.nbIso (e.app U) := rfl

theorem Acyclic.ofNeutral {V} (h : M.Acyclic V) : (ofNeutral M).Acyclic V :=
  h.push A.nC

theorem Exact.ofNeutral (h : M.Exact) : (ofNeutral M).Exact :=
  h.push A.nC

end LexMod
end OAI.NumberTheory.BSD
