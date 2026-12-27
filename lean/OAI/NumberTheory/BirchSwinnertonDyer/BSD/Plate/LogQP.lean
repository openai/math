module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamily

/-!
# The logarithmic de Rham sheaf as a functor

We use an auxiliary category `LogQP` unifying our two main categories:
* `QP` embeds via the empty boundary.
* `SNC` embeds via forgetting properness and the specified interior.

Thus a single sheaf family, natural in log pairs. Taking derived sections
will give all our theories. Moreover restriction between log and open
versions will be formulated simply via a natural transformation.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic
open SheafFamily

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Smooth quasi-projective with strict normal crossings boundary. -/
structure LogQP (R : Type) [CommRing R] where
  X : QP R
  D : Boundary X

namespace LogQP

/-- A morphism preserves the interiors. -/
structure Hom (K L : LogQP R) where
  hom : K.X ⟶ L.X
  mapsTo : K.D.MapsTo L.D hom

instance : Category (LogQP R) where
  Hom := Hom
  id K := ⟨𝟙 K.X,.id _⟩
  comp f g := ⟨_,f.mapsTo.comp g.mapsTo⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma ext {K L : LogQP R} {f g : K ⟶ L} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

section
variable (R)

/-- Forget the boundary. -/
@[instance_reducible]
def outside : LogQP R ⥤ QP R where
  obj K := K.X
  map u := u.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Empty boundary. -/
@[instance_reducible]
def bare : QP R ⥤ LogQP R where
  obj X := ⟨X,.none X⟩
  map u := ⟨u,Boundary.mapsTo_none _ u⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget properness and specified complement. -/
@[instance_reducible]
def compact : SNC R ⥤ LogQP R where
  obj K := ⟨_,K.D⟩
  map u := ⟨_,u.mapsTo⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inclusion of interior. -/
@[instance_reducible]
def incl : thenF (SNC.inside R) (bare R) ⟶ compact R where
  app K := ⟨_,K.good.mapsTo⟩
  naturality _ _ u := ext u.comm.symm

end

/-- Base change. -/
@[instance_reducible]
def baseChange (a : R →+* S) : LogQP R ⥤ LogQP S where
  obj K := ⟨_,K.D.bc a⟩
  map u := ⟨_,u.mapsTo.bc a⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end LogQP

namespace View

variable (v : View R)

/-- Topological space from our viewpoint. -/
@[instance_reducible]
def top : QP R ⥤ TopCat.{0} where
  obj X := .of (v.site X)
  map u := TopCat.ofHom (v.map u)
  map_id X := by rw [map_id]; rfl
  map_comp _ _ := by rw [map_comp]; rfl

end View

lemma Sheaf.Map.apply_eq
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Sheaf X} {B : Sheaf Y} {p : CMap Y X} {k : ℤ} {f g : A.Map p B k}
    (h : f = g) (y a) : f y a = g y a := congrArg (fun t => t y a) h

namespace LogQP

variable (v : View R)

abbrev site := thenF (outside R) v.top

/-- Logarithmic de Rham family. -/
@[instance_reducible]
def forms : SheafFamily (site v) where
  obj K := K.D.forms v
  pull {K L} u := K.D.formsPull L.D v u.hom u.mapsTo
  pull_id K :=
    (Sheaf.Map.rebase_eq_iff ..).mp (K.D.formsPull_id v)
  pull_comp {K _ _} f g :=
    (Sheaf.Map.rebase_eq_iff ..).mp (K.D.formsPull_comp v f.hom g.hom f.mapsTo g.mapsTo)

instance instModule (K x) : Module v.K (((forms v).obj K).stalk x) :=
  K.D.instModuleForms v x

instance instLinear : (forms v).Linear v.K where
  obj K := K.D.instLinearForms v
  pull {K L} u := K.D.formsPull_linear L.D v u.hom u.mapsTo

instance (K : LogQP R) (x) : Module R (((forms .alg).obj K).stalk x) :=
  instModule .alg K x
instance : (forms (R := R) .alg).Linear R := instLinear .alg

instance (r : R →+* ℂ) (K x) : Module ℂ (((forms (.hol r)).obj K).stalk x) :=
  instModule (.hol r) K x
instance (r : R →+* ℂ) : (forms (.hol r)).Linear ℂ := instLinear (.hol r)

@[instance_reducible]
def cup : (forms v).Pair (forms v) (forms v) where
  app K := K.D.mul v
  natural {K L} u := (K.D.actsPull L.D v u.hom u.mapsTo).mul

lemma cup_bilinear : (cup v).Bilinear v.K :=
  fun K => K.D.mul_bilinear v

variable {K L : LogQP R}

/-- Unit section. -/
@[instance_reducible]
def one (K : LogQP R) : ((forms v).obj K).Γ :=
  K.D.one v

lemma one_natural (u : K ⟶ L) :
    ((forms v).pull u).Γ (one v L) = one v K :=
  (K.D.actsPull L.D v u.hom u.mapsTo).one

/-! ## Base change -/

section

variable (a : R →+* S)

@[instance_reducible]
def bcSite : Base (thenF (baseChange a) (site .alg)) (site .alg) where
  app K := K.X.bcAll a
  natural _ _ := rfl

@[instance_reducible]
def formsBC :
    (forms .alg).Map (bcSite a) ((forms .alg).pre (baseChange a)) where
  app K := K.D.formsBC a
  natural {K _} u x s :=
    Sheaf.Map.apply_eq (K.D.formsBC_naturality a u.hom u.mapsTo) x (s _)

lemma formsBC_semilinear : (formsBC a).Semilinear a :=
  fun K => K.D.formsBC_semilinear a

lemma cup_formsBC :
    (cup .alg).CommSq ((cup .alg).pre (baseChange a)) (formsBC a) (formsBC a) (formsBC a) :=
  fun K => (K.D.actsBC a).mul

lemma formsBC_one (K : LogQP R) :
    ((formsBC a).app K).Γ (one .alg K) = one .alg ((baseChange a).obj K) :=
  (K.D.actsBC a).one

end

/-! ## Passage to holomorphic -/

section

variable (r : R →+* ℂ)

@[instance_reducible]
def holSite : Base (site (.hol r)) (site .alg) where
  app K := K.X.fiberAll r
  natural _ _ := rfl

@[instance_reducible]
def formsHol :
    (forms .alg).Map (holSite r) (forms (.hol r)) where
  app K := K.D.formsHol r
  natural {K _} u x s :=
    Sheaf.Map.apply_eq (K.D.formsHol_naturality r u.hom u.mapsTo) x (s _)

lemma formsHol_semilinear : (formsHol r).Semilinear r :=
  fun K => K.D.formsHol_semilinear r

lemma cup_formsHol :
    (cup .alg).CommSq (cup (.hol r)) (formsHol r) (formsHol r) (formsHol r) :=
  fun K => (K.D.actsHol r).mul

lemma formsHol_one (K : LogQP R) :
    ((formsHol r).app K).Γ (one .alg K) = one (.hol r) K :=
  (K.D.actsHol r).one

end

end LogQP

namespace View

open LogQP

variable (v : View R)

/-- On smooth quasi-projective varieties: ordinary forms. -/
abbrev ordinary : SheafFamily v.top := (forms v).pre (bare R)

/-- On projective pairs: logarithmic forms. -/
abbrev compact : SheafFamily (thenF (SNC.outside R) v.top) := (forms v).pre (LogQP.compact R)

abbrev compactCup : v.compact.Pair v.compact v.compact := (cup v).pre (LogQP.compact R)

abbrev ordinaryCup : v.ordinary.Pair v.ordinary v.ordinary := (cup v).pre (bare R)

abbrev inside := v.ordinary.pre (SNC.inside R)

abbrev inclBase : Base (thenF (SNC.inside R) v.top) (thenF (SNC.outside R) v.top) :=
  .whisker (LogQP.site v) (incl R)

/-- Restrict to the interior. -/
@[instance_reducible]
def restrict : v.compact.Map v.inclBase v.inside :=
  (forms v).nat (incl R)

lemma restrict_app (K : SNC R) :
    v.restrict.app K =
      (Boundary.none K.U).formsPull _ v K.j K.good.mapsTo := rfl

lemma restrict_linear : v.restrict.Linear v.K :=
  (forms v).nat_linear v.K (incl R)

lemma cup_restrict :
    v.compactCup.CommSq (v.ordinaryCup.pre (SNC.inside R)) v.restrict v.restrict v.restrict :=
  (cup v).commSq_nat (incl R)

end View

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
