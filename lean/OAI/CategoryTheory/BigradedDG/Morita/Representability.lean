import OAI.CategoryTheory.BigradedDG.Morita.CofiberBounds
import OAI.CategoryTheory.BigradedDG.Morita.Fractions

/-!
Perfect hulls and Yoneda extension. Representation of a row by a class is equivalent to a derived
equivalence with a Yoneda module.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

abbrev IndexedCategory.bundled {I : Type} (A : IndexedCategory I) : BundledCategory := ⟨I, A⟩

namespace BundledCategory

variable (S : BundledCategory)

def Isomorphic (x y : S) : Prop := Nonempty (S.Iso x y)

structure Retract (x y : S) where
  inl : S.cohomology x y
  out : S.cohomology y x
  deg_inl : Homogeneous 0 inl
  deg_out : Homogeneous 0 out
  id : out ⋄ inl = S.one _

/-- Finite sum. -/
structure Biproduct {I : Type} [Fintype I] (x : I → S) (y : S) where
  pieces : ∀ i, S.Retract (x i) y
  disj : ∀ i j, i ≠ j → (pieces i).out ⋄ (pieces j).inl = 0
  total : ∑ i, (pieces i).inl ⋄ (pieces i).out = S.one _

abbrev yoneda (x : S) : Morita.RightModule S.underlying := (S.underlying.unit x).bimodule

def realizesCone (x y : S) (m : BimoduleMap (S.yoneda x) (S.yoneda y)) (z : S) : Prop :=
  Nonempty (DerivedEquivalence m.cone (S.yoneda z))

def FormsTriangle (x y z : S) : Prop := ∃ m, S.realizesCone x y m z

/-- Detecting perfect closure. -/
structure IsComplete : Prop where
  shift : Nonempty S.Shift
  zero : ∃ x, S.one x = 0
  cone : ∀ x y m, ∃ z, S.realizesCone x y m z
  split : ∀ y (e : S.cohomology y y), Homogeneous 0 e → e ⋄ e = e → ∃ x, ∃ r : S.Retract x y, r.inl ⋄ r.out = e

end BundledCategory
attribute [local irreducible] Bimodule.comp
set_option genInjectivity false

/-- Universal extension problem, compares as bimodules. -/
structure BundledCategory.Extension {S T U : BundledCategory} (i : S ⥤ₕ T) (F : S ⥤ₕ U) where
  lift : T ⥤ₕ U
  comparison : DerivedEquivalence F.underlying.bimodule (i.underlying.bimodule ⊚ lift.underlying.bimodule)

variable {I : Type}

structure PerfectHull (A : IndexedCategory I) where
  category : BundledCategory
  includeObj : I → category
  inclusion : QuasiFunctor A category.underlying includeObj
  fullyFaithful : inclusion.FullyFaithful
  perfect : category.IsComplete
  generates : category.Generates includeObj

abbrev PerfectHull.inclusionFunctor {A : IndexedCategory I} (p : PerfectHull A) :
    A.bundled ⥤ₕ p.category :=
  ⟨_, p.inclusion⟩

abbrev PerfectHull.shift {A : IndexedCategory I} (p : PerfectHull A) :
    Degree → p.category → p.category :=
  p.perfect.shift.some.obj

structure PerfectHulls where
  hull {I : Type} (A : IndexedCategory I) : PerfectHull A
  extend {S T U : BundledCategory} (i : S ⥤ₕ T) (F : S ⥤ₕ U)
    (ff : i.underlying.FullyFaithful) (gen : T.Generates i.obj) (done : U.IsComplete) : BundledCategory.Extension i F

namespace PerfectHulls
variable {J : Type} {A : IndexedCategory I} {B : IndexedCategory J} (h : PerfectHulls)

def extendMap {f : I → J} (F : QuasiFunctor A B f) :=
  h.extend (h.hull A).inclusionFunctor ⟨_, F.compose (h.hull B).inclusion⟩
    (h.hull A).fullyFaithful (h.hull A).generates (h.hull B).perfect

end PerfectHulls

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace BundledCategory
variable (S : BundledCategory)

/-- Finite closure by extensions (including sums) and retracts. Allow cells at specified shifts
only. -/
inductive GeneratedInDegrees {I : Type*} (f : I → S) (ok : I → Degree → Prop) : S → Prop where
  | cell (i d) (rate : ok i d) (x) (c : S.ShiftedIso (f i) x d) : GeneratedInDegrees f ok x
  | zero (x) : S.one x = 0 → GeneratedInDegrees f ok x
  | retract {x y} (r : S.Retract x y) : GeneratedInDegrees f ok y → GeneratedInDegrees f ok x
  | ext {x y z} : S.FormsTriangle x y z → GeneratedInDegrees f ok x → GeneratedInDegrees f ok z → GeneratedInDegrees f ok y

variable {I : Type} (f : I → S)

structure PositiveGenerators : Prop where
  isComplete : S.IsComplete
  generates : S.Generates f
  diagonal (i j d) (x : S.cohomology (f i) (f j)) :
    Homogeneous d x → x ≠ 0 → d.1 ≤ 0 ∧ (0 < totalDegree d ∨ (d = 0 ∧ i = j))
  nonzero (i) : S.one (f i) ≠ 0
  scalar (i) (x : S.cohomology (f i) (f i)) : Homogeneous 0 x → ∃ a : ℂ, x = a • S.one _

def NonnegativeHoms (x y : S) : Prop :=
  VanishesBelow (S.homComplex x y) 0 ∧ VanishesBelow (S.homComplex y x) 0

def diagonalZero (cost : I → Degree → Prop) : Prop :=
  ∀ i d, cost i d → totalDegree d = 0

structure ShiftSupport where
  occurs : S → I → Degree → Prop
  builds (x ok) : S.GeneratedInDegrees f ok x ↔ ∀ i d, occurs x i d → ok i d
  fin (x) : Set.Finite { p : I × Degree | occurs x p.1 p.2 }
  below (x n) : (∃ i d, occurs x i d ∧ totalDegree d < n) →
    ∃ i d, occurs x i d ∧ totalDegree d < n ∧ ∃ a : S.cohomology (f i) x, Homogeneous d a ∧ a ≠ 0
  above (x n) : (∃ i d, occurs x i d ∧ n < totalDegree d) →
    ∃ i d, occurs x i d ∧ n < totalDegree d ∧ ∃ a : S.cohomology x (f i), Homogeneous (-d) a ∧ a ≠ 0
  nonnegativeHoms (x y) : diagonalZero (occurs x) → diagonalZero (occurs y) → S.NonnegativeHoms x y
  split {x y z} : S.FormsTriangle x y z → (∀ i d e, occurs x i d → ¬ occurs z i e) →
    ∀ i d, occurs y i d ↔ occurs x i d ∨ occurs z i d

variable {S f}

structure HasShiftSupport where
  shiftSupport {S : BundledCategory} {I : Type} (f : I → S) : S.PositiveGenerators f → S.ShiftSupport f

theorem NonnegativeHoms.ret {x y z : S} (q : S.NonnegativeHoms x y) (r : S.Retract z x) :
    S.NonnegativeHoms z y := by
  constructor
  · intro d nd a ha
    have h : a ⋄ r.out = 0 := q.1 (by simpa only [add_zero] using nd) (ha.mul r.deg_out)
    have h' := congrArg (· ⋄ r.inl) h
    simpa [cohomComp_assoc, r.id, BundledCategory.one] using h'
  · intro d nd a ha
    have h : r.inl ⋄ a = 0 := q.2 (by simpa only [zero_add] using nd) (r.deg_inl.mul ha)
    have h' := congrArg (r.out ⋄ ·) h
    simpa [← cohomComp_assoc, r.id, BundledCategory.one] using h'

theorem ShiftSupport.edge (p : S.ShiftSupport f) {x} (h : ∀ i d, p.occurs x i d → totalDegree d =
      0 ∨ S.NonnegativeHoms (f i) x) :
    diagonalZero (p.occurs x) := by
  intro i d u
  rcases lt_trichotomy (totalDegree d) 0 with l|e|l
  · obtain ⟨j, k, v, z, a, ha, ne⟩ := p.below x 0 ⟨i, d, u, l⟩
    exact False.elim (ne (((h _ _ v).resolve_left z.ne).1 z ha))
  · exact e
  · obtain ⟨j, k, v, z, a, ha, ne⟩ := p.above x 0 ⟨i, d, u, l⟩
    exact False.elim (ne (((h _ _ v).resolve_left z.ne').2 (by
      change -k.1 + -k.2 < 0
      change 0 < k.1 + k.2 at z
      omega) ha))

def GeneratedOnDiagonal (S : BundledCategory) {I : Type} (f : I → S) (x : S) :=
  S.GeneratedInDegrees f (fun _ d => totalDegree d = 0) x

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Right representing points -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
variable {i : I} {j : J}

def toScalar (a : scalarAlgebra.homComplex () ()) : ℂ := a

lemma RightModule.lscalar (P : Morita.RightModule A) (a : scalarAlgebra.homComplex () ())
    (x : P.c () i) :
    (P.pairLeft ..).e a x = toScalar a • x := by
  have e : toScalar a • scalarAlgebra.id () = a := mul_one (toScalar a)
  exact (congrArg (fun b => (P.pairLeft ..).e b x) e.symm).trans (by
    rw [map_smul, LinearMap.smul_apply]
    exact congrArg ((toScalar a) • ·) (P.unital.b ..))

def BimoduleMap.ofRight {P Q : Morita.RightModule A} (g : (P.underlying.right ()).Morphism
      (Q.underlying.right ())) :
    BimoduleMap P Q where
  underlying := {
    f := fun j _ => g.hom j
    right_natural := fun i j _ => g.naturality i j
    left_natural := fun i _ _ a x => by
      change g.hom i ((P.pairLeft ..).e a x) = (Q.pairLeft ..).e a (g.hom i x)
      erw [P.lscalar, Q.lscalar]
      exact map_smul (g.hom i).map (toScalar a) x
  }

namespace BimoduleMap

variable {P : Morita.RightModule A}

/-- A map out of the representable. -/
def fromYoneda {p : P.c () i} (dp : p ∈ (P.c () i).G 0) (cp : (P.c () i).d p = 0) :
    BimoduleMap (A.bundled.yoneda i) P :=
  .ofRight {
    hom k := let b := P.pairRight () i k
             {
               map := b.e p
               preservesDegree := @fun d _ hx => zero_add d ▸ b.deg dp hx
               comm := fun x => by
                 change b.e p _ = (P.c () k).d (b.e p x)
                 erw [b.diff dp, cp, sign_zero, one_smul]
                 simp only [map_zero]
                 erw [LinearMap.zero_apply, zero_add]
                 rfl
             }
    naturality := fun _ _ _ _ => P.underlying.assocRight ..
  }

variable (m : BimoduleMap (A.bundled.yoneda i) P)

def value : P.c () i := m.app () i (A.id i)

lemma value_deg : m.value ∈ (P.c () i).G 0 := (m.app () i).preservesDegree (A.id_degree i)

lemma value_closed : (P.c () i).d m.value = 0 := map_closed _ (A.id_closed i)

def evalClass : P.cohomology () i := (P.c ..).cl m.value m.value_closed

lemma gr_evalClass : Homogeneous 0 m.evalClass := (P.c ..).cl_G _ m.value_deg

lemma value_app {k} (x : A.homComplex k i) :
    (P.pairRight ..).e m.value x = m.app () k x :=
  (m.underlying.right_natural k i () (A.id i) x).symm.trans (congrArg (m.app () k)
      (A.id_comp k i x))

lemma evalClass_app {k} (x : A.cohomHom k i) :
    m.evalClass ◁ x = m.mapCohomology (i := ()) (j := k) x := by
  obtain ⟨x, c, rfl⟩ := (A.homComplex ..).surj x
  exact Cochain.cl_congr _ (m.value_app x)

lemma value_fromYoneda {p : P.c () i} (dp : p ∈ (P.c () i).G 0) (cp : (P.c () i).d p = 0) :
    (fromYoneda dp cp).value = p := P.unital.a ..

lemma evalClass_fromYoneda {p : P.c () i} (dp : p ∈ (P.c () i).G 0) (cp : (P.c () i).d p = 0) :
    (fromYoneda dp cp).evalClass = (P.c ..).cl p cp :=
  Cochain.cl_congr _ (value_fromYoneda dp cp)

end BimoduleMap

structure Bimodule.RepresentsRow {P : Morita.Bimodule A B} (t : P.cohomology i j) : Prop where
  gr : Homogeneous 0 t
  bij : ∀ k, Bijective (fun x : B.cohomHom k j => t ◁ x)

lemma QuasiFunctor.mark_rep {f} (F : QuasiFunctor A B f) (i) : Bimodule.RepresentsRow (F.mark i) :=
  ⟨F.degree_mark i, F.universal i⟩

lemma Bimodule.RepresentsRow.map {P Q : Morita.Bimodule A B} {t : P.cohomology i j}
    (r : Bimodule.RepresentsRow t) (e : DerivedEquivalence P Q) :
    Bimodule.RepresentsRow (e.cohomMap t) := by
  refine ⟨e.cohomMap.map_degree r.gr, fun k => ?_⟩
  rw [← funext (e.rightAction t)]
  exact (e.bijective i k).comp (r.bij k)

lemma BimoduleMap.representsRow_iff_quasiIso {P : Morita.RightModule A}
    (m : BimoduleMap (A.bundled.yoneda i) P) :
    Bimodule.RepresentsRow m.evalClass ↔ m.QuasiIso := by
  constructor
  · intro r u k
    cases u
    rw [quasi_iff_total]
    change Bijective (m.mapCohomology (i := ()) (j := k))
    rw [← funext (@BimoduleMap.evalClass_app _ _ _ _ m k)]
    exact r.bij k
  · intro q
    refine ⟨m.gr_evalClass, fun k => ?_⟩
    rw [funext (@BimoduleMap.evalClass_app _ _ _ _ m k)]
    exact m.bij q () k

lemma representable_iff_derivedEquivalence (P : Morita.RightModule A) (i) :
    (∃ t : P.cohomology () i, Bimodule.RepresentsRow t) ↔ Nonempty
      (DerivedEquivalence (A.bundled.yoneda i) P) := by
  constructor
  · rintro ⟨t, r⟩
    refine ⟨(BimoduleMap.fromYoneda r.gr.representative.degree
          r.gr.representative.closed).toDerivedIso ((BimoduleMap.representsRow_iff_quasiIso _).mp
          ?_)⟩
    rwa [BimoduleMap.evalClass_fromYoneda, r.gr.representative.class_eq]
  · rintro ⟨e⟩
    exact ⟨_, ((A.unit i).mark_rep ()).map e⟩

end

end OAI.CategoryTheory.BigradedDG.Morita
