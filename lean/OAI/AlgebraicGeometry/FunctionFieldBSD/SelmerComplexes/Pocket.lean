module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Cospan
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Coefficients and the compact complex

`Pocket S T`: diagram of abelian sheaves on sites S (global) and
T (two local). It produces a compact-support complex `.C`, literally
the fiber of the restriction morphism on Godement complexes.

The base-change geometric maps are bundled into `Pocket.res`, not
specified as external parameters. Short exact sequences implicitly
require common base-change maps (by the naturality squares).
`Pocket.Hom` for ordinary morphisms; `Pocket.Arrow` for changing the
sites.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

universe u v

structure Pocket (S : Site.{u}) (T : Bool → Site.{u}) where
  U : AbSh.{u,v} S
  L (v : Bool) : AbSh.{u,v} (T v)
  res (v : Bool) : U.Arrow (L v)

namespace Pocket

variable {S : Site} {T : Bool → Site}
variable {S' : Site} {T' : Bool → Site}

structure Arrow (A : Pocket S T) (B : Pocket S' T') where
  U : A.U.Arrow B.U
  L (v : Bool) : (A.L v).Arrow (B.L v)
  res (v : Bool) : (B.res v).comp U = (L v).comp (A.res v)

structure Hom (A : Pocket S T) (B : Pocket S T) where
  U : A.U.Hom B.U
  L (v : Bool) : (A.L v).Hom (B.L v)
  res (v : Bool) : (B.res v).comp U.arrow = (L v).arrow.comp (A.res v)

def Hom.arrow {A : Pocket S T} {B : Pocket S T} (f : A.Hom B) : A.Arrow B where
  U := f.U.arrow
  L v := (f.L v).arrow
  res := f.res

@[implicit_reducible]
def bank (A : Pocket S T) : Bank where
  U := (A.U.single 0).Rsections
  L v := ((A.L v).single 0).Rsections
  res v := ((A.res v).single 0).rg

abbrev C (A : Pocket S T) := A.bank.C

variable {A : Pocket S T} {B : Pocket S T} {D : Pocket S T} {A' : Pocket S' T'}

def Arrow.bank (f : A.Arrow A') : A.bank.Hom A'.bank where
  U := (f.U.single 0).rg
  L v := ((f.L v).single 0).rg
  res v := by
    dsimp only [Pocket.bank]
    rw [← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, ← AbSh.Arrow.single_comp,
      ← AbSh.Arrow.single_comp, f.res]

def Hom.bank (f : A.Hom B) : A.bank.Hom B.bank := f.arrow.bank

def Arrow.C (f : A.Arrow A') : A.C ⟶ₖ A'.C := f.bank.C

def Hom.C (f : A.Hom B) : A.C ⟶ₖ B.C := f.bank.C

structure ShortExact (f : A.Hom B) (g : B.Hom D) : Prop where
  U : AbSh.ShortExact f.U g.U
  L (v : Bool) : AbSh.ShortExact (f.L v) (g.L v)

lemma Hom.bank_U (f : A.Hom B) : f.bank.U = (f.U.single 0).rg := by
  dsimp only [Hom.bank, Arrow.bank, Hom.arrow]
  rw [← AbSh.Hom.single_arrow, CxSh.Hom.rg_arrow]

lemma Hom.bank_L (f : A.Hom B) (v : Bool) : f.bank.L v = ((f.L v).single 0).rg := by
  dsimp only [Hom.bank, Arrow.bank, Hom.arrow]
  rw [← AbSh.Hom.single_arrow, CxSh.Hom.rg_arrow]

lemma ShortExact.bank {f : A.Hom B} {g : B.Hom D} (h : ShortExact f g) :
    Bank.ShortExact f.bank g.bank :=
  ⟨by rw [Hom.bank_U, Hom.bank_U]; exact (h.U.single 0).rg,
    fun v => by rw [Hom.bank_L, Hom.bank_L]; exact ((h.L v).single 0).rg⟩

lemma ShortExact.C {f : A.Hom B} {g : B.Hom D} (h : ShortExact f g) :
    Cx.ShortExact f.C g.C :=
  h.bank.C

end Pocket
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
