module

public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.AR.Defs
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Homs and 2-cells of arithmetic systems

Data and conditions separated. Homs of scale one do not decrease degrees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ}

/-- Data of a morphism of arithmetic systems. -/
structure Hom (R S : AR n) where
  row : AF R.C S.C
  gen : AF R.G S.G
  loc : ∀ v, AF (R.L v) (S.L v)
  gi : AI (R.gen.seq gen) (row.seq S.gen)
  wi : ∀ v, AI ((R.win v).seq (Win.map (loc v))) (row.seq (S.win v))

namespace Hom

variable {R S T : AR n}

/-- Transport a generic cut. -/
def genSub (F : Hom R S) {X} (U : Sb (R.gen X)) : Sb (S.gen (F.row X)) :=
  (F.gi.app X).hom.push (F.gen.sub U)

/-- Transport a window cut. -/
def winSub (F : Hom R S) (v : I) {X a b} (U : Sb (R.win v X a b)) :
    Sb (S.win v (F.row X) a b) :=
  (((F.wi v).app X).hom.seg a b).push ((F.loc v).sub U)

/-- Length, specialization and degree conditions. -/
structure Scales (F : Hom R S) (r : ℝ) : Prop where
  gen : F.gen.Scales r
  loc v : (F.loc v).Scales r
  sp v {X} (U : Sb (R.gen X)) a b :
    F.winSub v (R.sp v U a b) = S.sp v (F.genSub U) a b
  mul_d_le {X} (U : Sb (R.gen X)) : r * R.d X U ≤ S.d (F.row X) (F.genSub U)

@[instance_reducible]
def id (R : AR n) : Hom R R where
  row := .id _
  gen := .id _
  loc _ := .id _
  gi := .refl R.gen
  wi v := .refl (R.win v)

@[instance_reducible]
def seq (F : Hom R S) (G : Hom S T) : Hom R T where
  row := F.row.seq G.row
  gen := F.gen.seq G.gen
  loc v := (F.loc v).seq (G.loc v)
  gi := (F.gi.post G.gen).trans (G.gi.pre F.row)
  wi v := ((F.wi v).post (Win.map (G.loc v))).trans ((G.wi v).pre F.row)

/-- Triple of compatible transformations. -/
structure Cell (F G : Hom R S) where
  row : AT F.row G.row
  gen : AT F.gen G.gen
  loc : ∀ v, AT (F.loc v) (G.loc v)
  gen_sq X :
    gen.app (R.gen X) ≫ₐ (G.gi.app X).hom =
      (F.gi.app X).hom ≫ₐ S.gen.map (row.app X)
  loc_sq v X a b :
    (loc v).app (R.win v X a b) ≫ₐ ((G.wi v).app X).hom.seg a b =
      ((F.wi v).app X).hom.seg a b ≫ₐ ((S.win v).map (row.app X)).seg a b

structure Cell.IsIso {F G : Hom R S} (p : Cell F G) : Prop where
  row X : (p.row.app X).IsIso
  gen X : (p.gen.app X).IsIso
  loc v X : ((p.loc v).app X).IsIso

end Hom

end OAI.NumberTheory.Langlands.AR
