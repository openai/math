module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs

/-!
# Audience for the Laurent expansion diagram
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent Score Impact Replay

open _root_.HomologicalComplex HomologicalComplex
open Raw Common
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R] {J : Type 1} [LargeCategory J]
  (A : Atlas K S)
variable {C : P4.Context} (D : Sheet C) (I : Finset ℝ)

def visitor : (a : Arms K S) → (M : FRep (groupAt a)) →
    ((A.portsF D I).take a).obj M ≅ hear (winds A) (Hub.diagram D A I) a (Hub.coeff M)
  | .star, _ => .refl _
  | .place _, _ => .refl _

variable {a b : Arms K S}

abbrev byCoeff {G : Type} [Group G] [TopologicalSpace G] {M N : FRep G}
    (f : M ⟶ N) : (Hub.coeff M).Map (Hub.coeff N) :=
  Hub.unarrow f

lemma visitor_nat {M N : FRep (groupAt a)} (f : M ⟶ N) :
    ((A.portsF D I).take a).map f ≫ (visitor A D I a N).hom =
      (visitor A D I a M).hom ≫ hearMap (winds A) (Hub.diagram D A I) (byCoeff f) := by
  cases a <;>
    exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma visitor_shift (f : a ⟶ b) (M : FRep (groupAt a)) :
    (A.portsF D I).shift f M ≫ (visitor A D I b (M.res (placeMap A.ref f))).hom =
      (visitor A D I a M).hom ≫ slide (winds A) (Hub.diagram D A I) f (Hub.coeff M) := by
  cases f with
  | id =>
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | loc v =>
    exact (Category.comp_id _).trans ((homologyMap_comp (A.locAtC .f D I M v.val)
      (A.toAnyC .f D I M v.val).hom 0).symm.trans (Category.id_comp _).symm)

lemma visitor_step (f : a ⟶ b) {M : FRep (groupAt a)} {N : FRep (groupAt b)}
    (g : M.res (placeMap A.ref f) ⟶ N) :
    ((A.portsF D I).shift f M ≫ ((A.portsF D I).take b).map g) ≫
        (visitor A D I b N).hom =
      (visitor A D I a M).hom ≫ slide (winds A) (Hub.diagram D A I) f (Hub.coeff M) ≫
        hearMap (winds A) (Hub.diagram D A I) (byCoeff g) := by
  rw [Category.assoc, visitor_nat, ← Category.assoc, visitor_shift]
  exact Category.assoc ..


open Replay.Ports

variable {z : J ⥤ Arms K S}

def audience (h : ((A.portsF D I).draft R z).Lawful) :
    Audience (Hub.diagram D A I) (ensemble R A z) where
  H := ((A.portsF D I).draft R z).print h
  e M j := visitor A D I (z.obj j) (label M j)
  natural u j := visitor_nat A D I (labelCoeff u j)
  step M {_ _} f := visitor_step A D I (z.map f) (labelMap M f)

instance (h : ((A.portsF D I).draft R z).Lawful) :
    (audience A D I h).H.Additive :=
  inferInstanceAs (((A.portsF D I).draft R z).print h).Additive

variable {A D I}

def conductor (h : A.FComparison D I) (r : 2 ≤ I.card) :
    Conductor (A.portsF D I) (D.PWC .f) where
  m N := A.meroAlphaC .f D I N 0
  l w N := A.anyAlphaC .f D I w.val N 0
  mero N a := (h.mero N a).iso 0 (by unfold shortRange; omega)
  laur w N _ := (h.any w.val N).iso 0 (by unfold shortRange; omega)
  m_nat f := A.meroAlpha_naturalityC .f D I f 0
  l_nat w {_ _} f := A.anyAlpha_naturalityC .f D I w.val f 0
  shift w N := (A.meroAlpha_locAtC_assoc .f D I N w.val 0
    (homologyMap (A.toAnyC .f D I N w.val).hom 0)).trans
      (congrArg (_ ≫ ·) (A.laurentAlpha_toAnyC .f D I N w.val 0))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
