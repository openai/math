module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Kernel


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh

variable {S : Site} {T : Site} {R : Site}

abbrev torsion (A : AbSh S) (n : ℕ) := (n • Hom.id A).kernel

abbrev torsionι (A : AbSh S) (n : ℕ) := (n • Hom.id A).kernelι

namespace Arrow
variable {A : AbSh S} {B : AbSh T} {C : AbSh R}

lemma square_mul (u : A.Arrow B) (n : ℕ) :
    u.comp (n • Hom.id A).arrow = (n • Hom.id B).arrow.comp u :=
  ext ((Geom.id_comp _).trans (Geom.comp_id _).symm)
    fun p => heq_of_eq (AddMonoidHom.ext (map_nsmul (u.app p) n))

@[implicit_reducible]
def torsion (u : A.Arrow B) (n : ℕ) :
    (A.torsion n).Arrow (B.torsion n) :=
  u.betweenKer _ _ _ (u.square_mul n)

lemma torsion_square (u : A.Arrow B) (n : ℕ) :
    u.comp (A.torsionι n).arrow = (B.torsionι n).arrow.comp (u.torsion n) :=
  u.betweenKer_square _ _ _ (u.square_mul n)

lemma comp_torsion (u : A.Arrow B) (v : B.Arrow C) (n : ℕ) :
    (v.comp u).torsion n = (v.torsion n).comp (u.torsion n) := rfl

end Arrow


namespace Hom

variable {A : AbSh S} {B : AbSh S}

def torsion (u : A.Hom B) (n : ℕ) : (A.torsion n).Hom (B.torsion n) :=
  u.restrict (n • Hom.id A).kernel_open (n • Hom.id B).kernel_open fun p x hx =>
    (map_nsmul (u.app p) n x).symm.trans ((congrArg (u.app p) hx).trans (map_zero _))

lemma torsion_arrow (u : A.Hom B) (n : ℕ) :
    (u.torsion n).arrow = u.arrow.torsion n := rfl

end Hom

lemma torsion_killed (A : AbSh S) (n : ℕ) :
    n • Hom.id (A.torsion n) = 0 :=
  Hom.app_injective (funext fun _ => AddMonoidHom.ext fun a => Subtype.ext a.property)

end OAI.NumberTheory.Transcendence.AbSh

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket

open OAI.NumberTheory.Transcendence

variable {S : Site} {T : Bool → Site} {S' : Site} {T' : Bool → Site}
variable {A : Pocket S T} {B : Pocket S T} {B' : Pocket S' T'}

@[implicit_reducible]
def torsion (A : Pocket S T) (n : ℕ) : Pocket S T where
  U := A.U.torsion n
  L v := (A.L v).torsion n
  res v := (A.res v).torsion n

def torsionι (A : Pocket S T) (n : ℕ) : (A.torsion n).Hom A where
  U := A.U.torsionι n
  L v := (A.L v).torsionι n
  res v := (A.res v).torsion_square n


def Arrow.torsion (f : A.Arrow B') (n : ℕ) :
    (A.torsion n).Arrow (B'.torsion n) where
  U := f.U.torsion n
  L v := (f.L v).torsion n
  res v := congrArg (·.torsion n) (f.res v)

def Hom.torsion (f : A.Hom B) (n : ℕ) :
    (A.torsion n).Hom (B.torsion n) where
  U := f.U.torsion n
  L v := (f.L v).torsion n
  res v := congrArg (·.torsion n) (f.res v)

lemma Hom.torsion_arrow (f : A.Hom B) (n : ℕ) :
    (f.torsion n).arrow = f.arrow.torsion n := rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket
