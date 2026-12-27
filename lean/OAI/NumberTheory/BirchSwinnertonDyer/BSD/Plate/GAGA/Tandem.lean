module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.ClosedKer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Division
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Residue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Slice

/-!
# Comparing forms and kernel actions

Work on the level of pairs of sheaves
(algebraic and holomorphic, with the comparison).
Construct the identities between actions on the nose as morphisms
of such comparisons.
This will pass to defect spaces and make a `Frame`.
-/

@[expose] public section
noncomputable section

/-!
## Square calculus for sheaf comparisons

Fix the two spaces and a map ("analytification"). Consider comparisons
of coefficients across this map, and morphisms between comparisons
(strict squares).

An important situation will be a short exact sequence of coefficients
on both sides compatible with comparison, the quotient being given
on a closed subspace. We provide lifting operations on maps to the middle.

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace GAGA

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
variable (R : Type) [CommRing R]

structure Mirror (f : CMap Y X) where
  L : Sheaf X
  H : Sheaf Y
  cmp : L.Map f H
  [modL : ∀ x, Module R (L.stalk x)]
  [modH : ∀ y, Module R (H.stalk y)]
  [linL : L.Linear R]
  [linH : H.Linear R]
  linear : cmp.Linear R

namespace Mirror

attribute [instance] modL modH linL linH

variable {R} {f : CMap Y X} {g : CMap Y' X'}
  {A B C : Mirror R f} {D : Mirror R g}

@[ext]
structure Hom (A B : Mirror R f) where
  l : A.L.Hom B.L
  r : A.H.Hom B.H
  linL : l.Linear R
  linR : r.Linear R
  comm : B.cmp.comp l = r.comp A.cmp

def id (A : Mirror R f) : A.Hom A where
  l := A.L.id
  r := A.H.id
  linL := A.L.id_linear _
  linR := A.H.id_linear _
  comm := by ext; rfl

namespace Hom

lemma square (u : A.Hom B) (y x) :
    B.cmp y (u.l (f y) x) = u.r y (A.cmp y x) :=
  congr(($u.comm) y x)

def comp (v : B.Hom C) (u : A.Hom B) : A.Hom C where
  l := v.l.comp u.l
  r := v.r.comp u.r
  linL := v.linL.comp u.linL
  linR := v.linR.comp u.linR
  comm := by
    ext y x
    exact (v.square y _).trans (congrArg (v.r y) (u.square y _))

instance : Add (A.Hom B) := ⟨fun u v =>
  ⟨u.l + v.l, u.r + v.r, u.linL.add v.linL, u.linR.add v.linR, by
    ext y x
    exact (map_add (B.cmp y) _ _).trans (congrArg₂ _ (u.square y _) (v.square y _))⟩⟩

instance : SMul R (A.Hom B) := ⟨fun s u =>
  ⟨s • u.l, s • u.r, u.linL.smul _, u.linR.smul _, by
    ext y x
    exact (B.linear y s _).trans (congrArg _ (u.square y _))⟩⟩

end Hom

/-- Map onto a closed-support comparison. -/
structure ClosedQuot (B : Mirror R f) (D : Mirror R g)
    (a : CMap X' X) (b : CMap Y' Y) (k : ℤ) where
  w : a.comp g = f.comp b
  closedL : Topology.IsClosedEmbedding a
  closedR : Topology.IsClosedEmbedding b
  l : B.L.Map a D.L k
  r : B.H.Map b D.H k
  linL : l.Linear R
  linR : r.Linear R
  surjL : l.Surjective
  surjR : r.Surjective
  comm : (D.cmp.composeLeft l).rebase w = r.composeRight B.cmp

variable {a : CMap X' X} {b : CMap Y' Y} {k : ℤ}

lemma ClosedQuot.square (p : B.ClosedQuot D a b k) (y x) :
    p.r y (B.cmp (b y) x) = D.cmp y (p.l (g y)
      (B.L.move (CMap.congr_point p.w.symm y) x)) :=
  calc
    _ = _ := congr(($p.comm.symm) y x)
    _ = _ := Sheaf.Map.rebase_apply _ p.w y x

structure SES (i : A.Hom B) (p : B.ClosedQuot D a b k) : Prop where
  l : Sheaf.ClosedSES i.l p.l
  r : Sheaf.ClosedSES i.r p.r

namespace SES

variable {i : A.Hom B} {p : B.ClosedQuot D a b k}
variable (e : SES i p) (u : C.Hom B)
  (hl : ∀ x t, p.l x (u.l (a x) t) = 0) (hr : ∀ y t, p.r y (u.r (b y) t) = 0)

def lift : C.Hom A where
  l := e.l.lift u.l hl
  r := e.r.lift u.r hr
  linL := e.l.semilinear_lift _ _ i.linL u.linL
  linR := e.r.semilinear_lift _ _ i.linR u.linR
  comm := by
    ext y t
    change A.cmp y (e.l.lift u.l hl (f y) t) =
      e.r.lift u.r hr y (C.cmp y t)
    apply e.r.inj y
    rw [← i.square, e.l.lift_apply, e.r.lift_apply, u.square]

lemma comp_lift : i.comp (e.lift u hl hr) = u := by
  ext
  · exact e.l.lift_apply _ hl _ _
  · exact e.r.lift_apply _ hr _ _

end SES

namespace ClosedQuot
variable (p : B.ClosedQuot D a b k)

abbrev kerL := p.l.closedKer p.closedL
abbrev kerR := p.r.closedKer p.closedR

lemma maps : B.cmp.Maps p.kerL p.kerR := by
  intro y t ht
  by_cases hy : y ∈ Set.range b
  · obtain ⟨z,rfl⟩ := hy
    apply (p.r.mem_closedKer_at ..).mpr
    rw [p.square, (p.l.mem_closedKer _).mp ht, map_zero]
  · exact p.r.mem_closedKer_miss _ hy

instance : p.kerL.Linear R := p.linL.linear_closedKer _
instance : p.kerR.Linear R := p.linR.linear_closedKer _

@[instance_reducible]
def ker : Mirror R f where
  L := p.kerL.sheaf
  H := p.kerR.sheaf
  cmp := B.cmp.subMap _ _ p.maps
  linear := B.linear.subMap _ _ _

def incl : p.ker.Hom B where
  l := p.kerL.ι
  r := p.kerR.ι
  linL := p.kerL.ι_linear R
  linR := p.kerR.ι_linear R
  comm := by ext; rfl

lemma ses : SES p.incl p :=
  ⟨p.l.closedKer_closedSES _ p.surjL, p.r.closedKer_closedSES _ p.surjR⟩

end ClosedQuot
end Mirror
end GAGA
end BSD.Plate

/-!
## Comparing forms and kernel actions
-/

namespace BSD.Plate

namespace GAGA

open BSD.Common CategoryTheory Boundary
open scoped BSD.Common.Analytic

variable {X : QP ℂ}

/-- View on the analytic fiber. -/
abbrev analytic : View ℂ := .hol (.id ℂ)

abbrev fiber (X : QP ℂ) : CMap (analytic.site X) ((View.alg (R := ℂ)).site X) :=
  X.fiberAll (.id ℂ)

/-- Comparison of log forms as graded. -/
@[instance_reducible]
def pair (B : Boundary X) : Mirror ℂ (fiber X) where
  L := graded B .alg
  H := graded B analytic
  cmp := (B.formsHol (.id ℂ)).asGraded
  linear := (B.formsHol_semilinear (.id ℂ)).asGraded

variable {B C D : Boundary X} {c : Cut X.space}
  {h : Attach c B}

lemma Shows.pair {y z α} (a : Shows B .alg (fiber X y) z α) :
    Shows B analytic y ((pair B).cmp y z) α :=
  let g := B.actsHol (.id ℂ)
  ⟨g.valid a.valid, (g.germ a.valid).symm.trans (congrArg _ a.germ)⟩

def widen (e : C.MapsTo B (𝟙 X)) : (pair B).Hom (pair C) where
  l := incl .alg e
  r := incl analytic e
  linL := (C.formsIncl_linear B .alg e).asGraded
  linR := (C.formsIncl_linear B analytic e).asGraded
  comm := by
    ext y z
    obtain ⟨_,a⟩ := shows B .alg (fiber X y) z
    exact (a.incl e).pair.eq (a.pair.incl e)

lemma widen_id : widen (.id B) = (pair B).id := by
  ext y z
  · obtain ⟨_,a⟩ := shows B .alg y z
    exact (a.incl (.id _)).eq a
  · obtain ⟨_,a⟩ := shows B analytic y z
    exact (a.incl (.id _)).eq a

lemma widen_comp (e : C.MapsTo B (𝟙 X)) (f : D.MapsTo C (𝟙 X)) :
    widen (f.comp e) = (widen f).comp (widen e) := by
  ext y z
  · obtain ⟨_,a⟩ := shows B .alg y z
    exact (a.incl (f.comp e)).eq ((a.incl e).incl f)
  · obtain ⟨_,a⟩ := shows B analytic y z
    exact (a.incl (f.comp e)).eq ((a.incl e).incl f)

/-- Input from kernel generation at an attachment. -/
structure Tandem (h : Attach c B) : Prop where
  l : Single .alg h
  r : Single analytic h

namespace Tandem

variable (q : Tandem h)

@[instance_reducible]
def rest : (pair B).ClosedQuot (pair h.trace)
    (attachMap .alg h) (attachMap analytic h) 0 where
  w := rfl
  closedL := closed .alg h
  closedR := closed analytic h
  l := restrict .alg h
  r := restrict analytic h
  linL := linear_restrict .alg h
  linR := linear_restrict analytic h
  surjL := q.l.surj
  surjR := q.r.surj
  comm := by
    ext y z
    exact congr($(h.trace.formsHol_naturality (.id ℂ) h.ι h.mapsTrace) y z)

abbrev K := q.rest.ker
abbrev k := q.rest.incl

def divi (s : c.L.Section) : q.K.Hom (pair h.big) where
  l := q.l.divide s
  r := q.r.divide s
  linL := q.l.linear_divide s
  linR := q.r.linear_divide s
  comm := by
    ext y z
    obtain ⟨_,a⟩ := shows _ _ _ (inc .alg h (fiber X y) z)
    exact (q.l.shows_divide s a).pair.eq
      (q.r.shows_divide s (z := q.K.cmp y z) a.pair)

lemma divi_add (s t : c.L.Section) : q.divi (s+t) = q.divi s + q.divi t :=
  Mirror.Hom.ext (q.l.divide_add ..) (q.r.divide_add ..)

lemma divi_smul (s : c.L.Section) (r : ℂ) : q.divi (r • s) = r • q.divi s :=
  Mirror.Hom.ext (q.l.divide_smul s r r (fun _ => rfl)) (q.r.divide_smul s r r (fun _ => rfl))

lemma unit : q.divi c.s = (widen h.maps).comp q.k :=
  Mirror.Hom.ext q.l.divide_unit q.r.divide_unit

private lemma lift {A : Mirror ℂ (fiber X)} (u : A.Hom (pair B))
    (hl : ∀ y z, q.rest.l y (u.l _ z) = 0) (hr : ∀ y z, q.rest.r y (u.r _ z) = 0) :
    ∃ f : A.Hom q.K, q.k.comp f = u :=
  ⟨_, q.rest.ses.comp_lift u hl hr⟩

lemma bigger {i : Attach c C} (p : Tandem i)
    (e : C.MapsTo B (𝟙 X)) (s : c.L.Section) :
    ∃ f : q.K.Hom p.K, p.k.comp f = (widen e).comp q.k ∧
      (p.divi s).comp f = (widen (i.maps_big h e)).comp (q.divi s) := by
  obtain ⟨f,w⟩ := p.lift ((widen e).comp q.k)
    (natural_zero .alg h i e) (natural_zero analytic h i e)
  refine ⟨f,w,?_⟩
  ext x z
  · exact natural .alg h i e q.l p.l s x z _ congr(($w).l x z)
  · exact natural analytic h i e q.r p.r s x z _ congr(($w).r x z)

lemma tandem {d : Cut X.space} {i : Attach d h.big} (p : Tandem i)
    {s} {t u : c.L.Section} (e : d.Switch s t u) :
    ∃ f : q.K.Hom p.K, p.k.comp f = q.divi t ∧
      (p.divi s).comp f = (widen i.maps).comp (q.divi u) := by
  obtain ⟨f,w⟩ := p.lift (q.divi t)
    (switch_zero .alg h i q.l e) (switch_zero analytic h i q.r e)
  refine ⟨f,w,?_⟩
  ext x z
  · exact switch .alg h i q.l e p.l x z _ congr(($w).l x z)
  · exact switch analytic h i q.r e p.r x z _ congr(($w).r x z)

end Tandem

/-! ## Apply deletion and kernel results -/

lemma tandem (h : Attach c B) : Tandem h := by
  have single (v : View ℂ) : Single v h := {
    surj := h.sheds.pull_surjective v
    generated := fun _ p hp _ ha e => h.sheds.ker_pull p hp.mem ha e
  }
  exact ⟨single _, single _⟩

lemma residue (h : Attach c B) :
    ∃ p : (pair h.big).ClosedQuot (pair h.trace)
      (attachMap .alg h) (attachMap analytic h) (-1),
      Mirror.SES (widen h.maps) p := by
  refine ⟨{
    w := rfl
    closedL := closed .alg h
    closedR := closed analytic h
    l := (h.sheds.residue .alg).asGraded
    r := (h.sheds.residue analytic).asGraded
    linL := (h.sheds.residue_linear .alg).asGraded
    linR := (h.sheds.residue_linear analytic).asGraded
    surjL := (h.sheds.closedSES .alg).asGraded.surj
    surjR := (h.sheds.closedSES analytic).asGraded.surj
    comm := ?_
  }, (h.sheds.closedSES .alg).asGraded, (h.sheds.closedSES analytic).asGraded⟩
  ext y z
  exact h.sheds.residue_hol _ y z

end GAGA
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
