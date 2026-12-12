import OAI.CategoryTheory.BigradedDG.Morita.Representability
import OAI.CategoryTheory.HorizontalBar.FreeBasis

/-!
Polynomial evaluations in degree zero define denominators for localizing the category and its
endomorphism algebras.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {L : Type}

/-- Ordinary trace polynomials. -/
abbrev PolynomialRing (L : Type) := MvPolynomial L ℂ

def NonvanishingPolynomials {K : Type} (π : L → K) : Set (PolynomialRing L) :=
  {p | MvPolynomial.rename π p ≠ 0}

set_option genInjectivity false

structure PolynomialLocalization {I : Type} (A : IndexedCategory I)
    (D : Set (PolynomialRing L)) where
  eval (i) : PolynomialRing L →ₐ[ℂ] CohomologyEnd A i
  degree (p i) : Homogeneous 0 (eval i p).val
  target : IndexedCategory I
  map : QuasiFunctor A target id
  isLocalization : IsLocalization ((fun p i => eval i p) '' D) map

variable {I : Type} {A : IndexedCategory I} {D : Set (PolynomialRing L)}

namespace PolynomialLocalization
variable (T : PolynomialLocalization A D)

abbrev endAlgebra (i : I) : DGAlgebra := T.target.endAlgebra i

def localizedEval (i) : PolynomialRing L →ₐ[ℂ] CohomologyEnd T.target i :=
  (T.map.onEnd i).comp (T.eval i)

abbrev endMap (i) : AlgebraMorphism (A.endAlgebra i) (T.endAlgebra i) := T.map.endAt i

theorem isUnit (i) {p} (hp : p ∈ D) : IsUnit (T.localizedEval i p) :=
  T.isLocalization.inverts _ ⟨p, hp, rfl⟩ i

theorem endMap_isLocalization (i) :
    IsLocalization (constantFamilies (A := A.endAlgebra i) (T.eval i '' D)) (T.endMap i) := by
  let S := (fun p j => T.eval j p) '' D
  have lift (f : EndFamily (A.endAlgebra i)) (h : f ∈ constantFamilies (A := A.endAlgebra i)
        (T.eval i '' D)) :
      ∃ s ∈ S, f = fun _ => s i := by
    obtain ⟨p, hp, e⟩ := h
    exact ⟨_, ⟨p, hp, rfl⟩, funext fun _ => e.symm⟩
  have push (s) (h : s ∈ S) :
      (fun _ => s i) ∈ constantFamilies (A := A.endAlgebra i) (T.eval i '' D) := by
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨p, hp, rfl⟩
  refine ⟨⟨push _ T.isLocalization.ore.one_mem, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro _ _ hf hg
    obtain ⟨s, hs, rfl⟩ := lift _ hf
    obtain ⟨t, ht, rfl⟩ := lift _ hg
    exact push _ (T.isLocalization.ore.mul_mem hs ht)
  · intro _ _ hf hg
    obtain ⟨s, hs, rfl⟩ := lift _ hf
    obtain ⟨t, ht, rfl⟩ := lift _ hg
    exact funext fun _ => congrFun (T.isLocalization.ore.comm hs ht) i
  · intro _ hf
    obtain ⟨s, hs, rfl⟩ := lift _ hf
    obtain ⟨n, hn⟩ := T.isLocalization.ore.degree hs
    exact ⟨n, fun _ => hn i⟩
  · intro _ hf
    obtain ⟨s, hs, rfl⟩ := lift _ hf
    exact fun _ _ => T.isLocalization.ore.locallyNilpotent hs i i
  · intro _ hf _
    obtain ⟨s, hs, rfl⟩ := lift _ hf
    exact T.isLocalization.inverts s hs i
  · intro _ _
    have m := T.isLocalization.post i i
    constructor
    · intro _ hf
      obtain ⟨s, hs, rfl⟩ := lift _ hf
      exact m.action_bijective s hs
    · intro x hx
      obtain ⟨s, hs, h⟩ := m.kernel_torsion x hx
      exact ⟨_, push _ hs, h⟩
    · intro y
      obtain ⟨s, hs, x, h⟩ := m.clearsDenominators y
      exact ⟨_, push _ hs, x, h⟩

abbrev perfectHull (H : PerfectHulls) := H.hull T.target

abbrev perfectCategory (H : PerfectHulls) := (T.perfectHull H).category

def toPerfect (H : PerfectHulls) : A.bundled ⥤ₕ T.perfectCategory H :=
  ⟨_, T.map.compose (T.perfectHull H).inclusion⟩

abbrev onPerfect (H : PerfectHulls) : (H.hull A).category ⥤ₕ T.perfectCategory H :=
  (H.extendMap T.map).lift

end PolynomialLocalization

namespace PolynomialLocalization
variable {L' : Type} {J : Type} {B : IndexedCategory J}
variable {D' : Set (PolynomialRing L')} {f : I × J → I}
attribute [local irreducible] QuasiFunctor.compose QuasiFunctor.tensor
set_option genInjectivity false

/-- Descended right action (and extension on perfect categories). -/
structure BinaryLift (H : PerfectHulls) (t : PolynomialLocalization A D)
    (u : PolynomialLocalization B D')
    (F : QuasiFunctor (A ⊠ B) A f) where
  liftedMap : QuasiFunctor (t.target ⊠ u.target) t.target f
  commutes : ((t.map.tensor u.map).compose liftedMap).MarkedIso (F.compose t.map)
  act : (t.perfectCategory H).tensorProduct (u.perfectCategory H) ⥤ₕ t.perfectCategory H
  extendsAct : Nonempty (DerivedEquivalence (((t.perfectHull H).inclusion.tensor (u.perfectHull H).inclusion).compose act.underlying).bimodule
    (liftedMap.compose (t.perfectHull H).inclusion).bimodule)

variable {g : J → J}

structure UnaryLift (H : PerfectHulls) (u : PolynomialLocalization B D')
    (G : QuasiFunctor B B g) where
  liftedMap : QuasiFunctor u.target u.target g
  commutes : (u.map.compose liftedMap).MarkedIso (G.compose u.map)
  act : u.perfectCategory H ⥤ₕ u.perfectCategory H
  extendsAct : Nonempty (DerivedEquivalence ((u.perfectHull H).inclusion.compose act.underlying).bimodule
    (liftedMap.compose (u.perfectHull H).inclusion).bimodule)

end PolynomialLocalization

/-- Vacuum polynomial map before and after localization. -/
def PolynomialLocalization.endEval (T : PolynomialLocalization A D) (i : I) :
    PolynomialRing L →ₐ[ℂ] CohomologyEnd (A.endAlgebra i) () := T.eval i

def PolynomialLocalization.localizedEndEval (T : PolynomialLocalization A D) (i : I) :
    PolynomialRing L →ₐ[ℂ] CohomologyEnd (T.endAlgebra i) () :=
  ((T.endMap i).onEnd ()).comp (T.endEval i)

theorem PolynomialLocalization.eval_localizedEndEval (T : PolynomialLocalization A D) (i) {p}
    (hp : p ∈ D) :
    IsUnit (T.localizedEndEval i p) := T.isUnit i hp

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C : DGAlgebra}

/-- Tested residual (cofiber from regular). -/
structure CofiberModel (P : PointedBimodule B C () ()) where
  cofiber : Morita.LeftModule B
  bound_iff (M : Morita.RightModule B) (n) :
    (M ⊚ cofiber).VanishesBelow n ↔ ConeBound n (P.pairRight M)

abbrev HasCofiberModels := ∀ {B C : DGAlgebra} (P : PointedBimodule B C () ()), CofiberModel P

namespace CofiberModel

variable {P : PointedBimodule B C () ()} (d : CofiberModel P)
variable {F : AlgebraMorphism A B} {n : ℤ}

lemma cofiberBound (h : d.cofiber.ShiftsBound n) : P.CofiberBound n :=
  fun _ _ low => (d.bound_iff ..).mp (h low)

lemma bound_of_relative (b : HasModuleCounits) (s : LeftStrict F)
    (h : (F.bimodule ⊚ d.cofiber).ShiftsBound n) :
    P.CofiberBound n :=
  d.cofiberBound (s.reflect_relativeBound b h)

end CofiberModel

lemma PointedBimodule.cofiberBound_of_strict (b : HasModuleCounits) (d : HasCofiberModels)
    {P : PointedBimodule B C () ()} {n : ℤ}
    {F : AlgebraMorphism A B} (s : LeftStrict F)
    (h : ∀ (M : Morita.RightModule A) (m), M.VanishesBelow m → ConeBound (m+n)
        (P.pairRight (M ⊚ F.bimodule))) :
    P.CofiberBound n :=
  (d P).bound_of_relative b s fun M m low =>
    (((d P).bound_iff _ _).mpr (h M m low)).equiv (barAssociator _ _ _).symm

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-- Even δ-discrete and commutative. -/
structure CommutativeAntidiagonal (A : Morita.DGAlgebra) : Prop where
  comm (x y : AlgebraCohomology A) : x * y = y * x
  supported : ∀ ⦃g⦄, ∀ ⦃x : A.cohomHom () ()⦄, Homogeneous g x → x ≠ 0 →
    ∃ n : ℤ, g = (-2*n, 2*n)

lemma CommutativeAntidiagonal.vanishesBelow {A} (h : CommutativeAntidiagonal A) :
    VanishesBelow (A.homComplex () ()) 0 := by
  intro g ng x gx
  by_contra nz
  obtain ⟨n, rfl⟩ := h.supported gx nz
  change -2*n+2*n < 0 at ng
  omega

variable {A B : Morita.DGAlgebra} {I : Type}

abbrev generatedFamilies (S : Set (AlgebraCohomology A)) :=
  constantFamilies (Submonoid.closure S : Set (AlgebraCohomology A))

abbrev LocalizationAt (S : Set (AlgebraCohomology A)) := Localization (generatedFamilies S)

def jetDegree (n : ℕ) : Degree := (-2*n, 2*n)

/-- Jet parameters at one leg. -/
structure JetEvaluation (A : Morita.DGAlgebra) where
  eval : PolynomialRing ℕ →ₐ[ℂ] AlgebraCohomology A
  degree (n) : Homogeneous (jetDegree n) (eval (MvPolynomial.X n)).val

namespace JetEvaluation
variable (b : JetEvaluation A)

abbrev coefficient (n : ℕ) := b.eval (MvPolynomial.X n)

abbrev constantTerm := b.coefficient 0

abbrev linearTerm := b.coefficient 1

lemma map_degree (F : AlgebraMorphism A B) (x : AlgebraCohomology A) {g} (h : Homogeneous g x.val) :
    Homogeneous g (F.ring x).val := by
  have := F.mapCohomology.map_degree h
  exact this

def map (F : AlgebraMorphism A B) : JetEvaluation B :=
  ⟨F.ring.comp b.eval, fun n => by
    rw [AlgHom.comp_apply]
    exact map_degree F _ (b.degree n)⟩

def constantDenominators : Set (AlgebraCohomology A) :=
  (b.eval.comp (MvPolynomial.rename (fun _ : Unit => 0))) '' {p | p ≠ 0}

end JetEvaluation

abbrev tensorPowerMap (I : Type) [Fintype I] (F : AlgebraMorphism A B) :
    AlgebraMorphism (tensorPower A I) (tensorPower B I) :=
  tensorMapFamily (g := fun _ => A) (k := fun _ => B) fun _ => F

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-- Maps in from even discrete. -/
def AntidiagonalMorphismClassification : Prop :=
  ∀ {A B : Morita.DGAlgebra}, CommutativeAntidiagonal A → VanishesBelow (B.homComplex () ()) 0 →
    (∀ F G : AlgebraMorphism A B, F.ring = G.ring → Nonempty (F.MarkedIso G)) ∧
    (∀ f : AlgebraCohomology A →ₐ[ℂ] AlgebraCohomology B,
      (∀ g x, Homogeneous g (CohomologyEnd.val x) → Homogeneous g (f x).val) →
      ∃ F : AlgebraMorphism A B, F.ring = f)

/-- Base change at same denominators. -/
def LocalizationBaseChange : Prop :=
  ∀ {A B C D : Morita.DGAlgebra}
    (F : AlgebraMorphism A B) (S : Set (AlgebraCohomology A))
    (T : AlgebraMorphism A C) (U : AlgebraMorphism B D)
    (G : AlgebraMorphism C D),
    IsLocalization (generatedFamilies S) T →
    IsLocalization (generatedFamilies (F.ring '' S)) U →
    Nonempty ((F.compose U).MarkedIso (T.compose G)) →
    BaseChangeSquare F T U G

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C : Morita.DGAlgebra}

/-- Regular right module. -/
abbrev unitBimodule (A : Morita.DGAlgebra) := (A.unit ()).bimodule

lemma unitBimodule_lower {n} (h : VanishesBelow (A.homComplex () ()) n) :
    (unitBimodule A).VanishesBelow n :=
  fun _ _ => h

lemma Bimodule.ShiftsBound.vanishesBelow {s n} {M : Morita.Bimodule A B} (h : M.ShiftsBound n)
    (d : Morita.VanishesBelow (A.homComplex () ()) s) : M.VanishesBelow (s+n) :=
  fun _ _ => (h (unitBimodule_lower d) () ()).of_inj
    (f := (A.unit ()).pull M) ((A.unit ()).pull_bij ..).injective

variable {n : ℤ}

def PointedBimodule.actOnPoint (P : PointedBimodule A B () ()) :
    CohomologyMap (A.homComplex () ()) (P.bimodule.c () ()) :=
  .atRight (P.bimodule.pairLeft ..) P.point_degree

lemma PointedBimodule.CofiberBound.action_bound {P : PointedBimodule A B () ()}
    (h : P.CofiberBound n)
    (d : VanishesBelow (A.homComplex () ()) 0) : ConeBound n P.actOnPoint := by
  have g := h (unitBimodule_lower d)
  rw [zero_add] at g
  let F := A.unit ()
  apply g.post (ConeBound.of_bij ((F.pull P.bimodule).inv_bijective (F.pull_bij P.bimodule () ())))
  intro x
  have e : P.pairRight (unitBimodule A) x = (F.pull P.bimodule (i := ())) (P.actOnPoint x) := by
    have m : F.mark () ◁ x = x := id_cohomComp _
    conv => lhs; rw [← m]
    rw [PointedBimodule.pairRight_eq]
    exact barPairing_balance _ x _
  rw [e, CohomologyMap.inv_apply]
  rfl

lemma LeftStrict.action_bound {F : AlgebraMorphism A B} (h : LeftStrict F)
    (d : VanishesBelow (A.homComplex () ()) 0) : ConeBound 1 (F.mapCohomology (i := ())
        (i' := ())) := by
  let u : CohomologyMap (B.homComplex () ()) (F.bimodule.c () ()) :=
    .atLeft (F.bimodule.pairRight ..) (F.degree_mark ())
  apply (PointedBimodule.CofiberBound.action_bound h d).post (ConeBound.of_bij
      (u.inv_bijective (F.universal ..)))
  intro x
  have e : (F.pointedAt ()).actOnPoint x = u (F.mapCohomology x) := (F.lift_mark x).symm
  erw [e, CohomologyMap.inv_apply]

lemma LeftStrict.vanishesBelow {F : AlgebraMorphism A B} (h : LeftStrict F)
    (d : VanishesBelow (A.homComplex () ()) 0) : VanishesBelow (B.homComplex () ()) 0 :=
  ((h.action_bound d).mono (by decide)).vanishesBelow d

lemma comp_algebraMap (F : AlgebraMorphism A B) (G : AlgebraMorphism B C) (x) :
    (F.compose G).ring x = G.ring (F.ring x) := F.compose_h _ _

lemma algebraMap_eq_of_equivalent {F G : AlgebraMorphism A B} (p : F.MarkedIso G) (x) :
    F.ring x = G.ring x := p.map _

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

private lemma crossProduct_pair {X Y Z W X' Y' : Cochain}
    (p : Pairing X Z X') (q : Pairing Y W Y') (x y z w)
    (gr : Homogeneous 0 y ∨ Homogeneous 0 z) :
    (Tensor.pair p q).H.e (crossProduct x y) (crossProduct z w) =
      crossProduct (p.H.e x z) (q.H.e y w) := by
  obtain ⟨a, _, rfl⟩ := X.surj x
  obtain ⟨d, _, rfl⟩ := W.surj w
  rcases gr with gy|gz
  · obtain ⟨c, hc, rfl⟩ := Z.surj z
    rw [← gy.representative.class_eq]
    simp only [crossProduct, Pairing.H_cl]
    apply Cochain.cl_congr
    clear hc; induction c using Z.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [Tensor.pair_eq _ _ gy.representative.degree h, zero_koszulSign, one_smul]
  · obtain ⟨b, hc, rfl⟩ := Y.surj y
    rw [← gz.representative.class_eq]
    simp only [crossProduct, Pairing.H_cl]
    apply Cochain.cl_congr
    clear hc; induction b using Y.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [Tensor.pair_eq _ _ h gz.representative.degree, koszulSign_zero, one_smul]

variable {A B C D : Morita.DGAlgebra} (F : AlgebraMorphism A C) (G : AlgebraMorphism B D)

def tensorClass (x : AlgebraCohomology A) (y : AlgebraCohomology B) : AlgebraCohomology (A ▪ B) :=
  crossProduct x.val y.val

lemma tensorClass_map (x y) :
    (AlgebraMorphism.prod F G).ring (tensorClass x y) = tensorClass (F.ring x) (G.ring y) := by
  apply ((F.tensor G).universal ((), ()) ((), ())).injective
  change (F.tensor G).mark ((), ()) ◁ (F.tensor G).mapCohomology _ = _
  erw [QuasiFunctor.lift_mark]
  exact (crossProduct_pair (F.bimodule.pairLeft () () ()) (G.bimodule.pairLeft () () ())
    x.val y.val _ _ (.inr (F.degree_mark ()))).trans
    ((congrArg₂ (fun z w => crossProduct z w) (F.lift_mark x.val).symm (G.lift_mark y.val).symm).trans
      (crossProduct_pair (F.bimodule.pairRight ..) (G.bimodule.pairRight ..) _ _ _ _ (.inl (G.degree_mark ()))).symm)

variable (A B) in
lemma includeLeft_apply (x) : (includeLeft A B).ring x = tensorClass x 1 := by
  refine Eq.trans (toQuasiFunctor_cohomology (A.leftFactor B ()) () () x.val) ?_
  obtain ⟨x, hx, e⟩ := (A.homComplex () ()).surj x.val
  exact (congrArg _ e.symm).trans (congrArg (fun y => crossProduct y (B.one ())) e)

variable (A B) in
lemma includeRight_apply (x) : (includeRight A B).ring x = tensorClass 1 x := by
  refine Eq.trans (toQuasiFunctor_cohomology (A.rightFactor B ()) () () x.val) ?_
  obtain ⟨x, hx, e⟩ := (B.homComplex () ()).surj x.val
  exact (congrArg _ e.symm).trans (congrArg (fun y => crossProduct (A.one ()) y) e)

lemma includeLeft_tensor (x) :
    (AlgebraMorphism.prod F G).ring ((includeLeft _ _).ring x) = (includeLeft _ _).ring
      (F.ring x) := by
  rw [includeLeft_apply, tensorClass_map, map_one, includeLeft_apply]

lemma includeRight_tensor (x) :
    (AlgebraMorphism.prod F G).ring ((includeRight _ _).ring x) = (includeRight _ _).ring
      (G.ring x) := by
  rw [includeRight_apply, tensorClass_map, map_one, includeRight_apply]

attribute [local irreducible] includeLeft includeRight AlgebraMorphism.prod

variable {I : Type} [Fintype I]

lemma tensorMap_includeFactor {g k : I → Morita.DGAlgebra} (f : ∀ i, AlgebraMorphism (g i) (k i))
    (i x) :
    (tensorMapFamily f).ring ((includeFactor g i).ring x) = (includeFactor k i).ring
      ((f i).ring x) := by
  suffices ∀ l (h : i ∈ l), (tensorMapList f l).ring ((includeFactorList g i l h).ring x)
    = (includeFactorList k i l h).ring ((f i).ring x) from this ..
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro h
    simp only [tensorMapList, includeFactorList]
    split
    · subst j; exact includeLeft_tensor ..
    · rename_i ne
      have hh := (List.mem_cons.mp h).resolve_left ne
      change (AlgebraMorphism.prod (f j) (tensorMapList f l)).ring
        (((includeFactorList g i l hh).compose (includeRight _ _)).ring x) =
        ((includeFactorList k i l hh).compose (includeRight _ _)).ring ((f i).ring x)
      rw [comp_algebraMap, comp_algebraMap, includeRight_tensor, ih]

lemma tensorPowerMap_include (i : I) (x) :
    (tensorPowerMap I F).ring ((includePowerFactor _ i).ring x) = (includePowerFactor _ i).ring
      (F.ring x) :=
  tensorMap_includeFactor (g := fun _ => A) (k := fun _ => C) (fun _ => F) i x

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {E : Morita.DGAlgebra} {I : Type} [Fintype I]

structure TensorPowerLocalization (t : AlgebraCohomology E) (D : Set (PolynomialRing I)) where
  eval : PolynomialRing I →ₐ[ℂ] AlgebraCohomology (tensorPower E I)
  eval_X (i) : eval (MvPolynomial.X i) = (includePowerFactor E i).ring t
  localization : LocalizationAt (eval '' D)

namespace TensorPowerLocalization
variable {t : AlgebraCohomology E} {D : Set (PolynomialRing I)} (m : TensorPowerLocalization t D)

abbrev target := m.localization.target

abbrev map := m.localization.map

structure ModuleLift (Q : PointedLeftModule (tensorPower E I) ()) where
  lifted : PointedLeftModule m.target ()
  restrict_eq : Nonempty (PointedEquivalence (m.map.pointedBimodule.comp lifted) Q)

end TensorPowerLocalization

set_option genInjectivity false

structure LocalizedCofiberBound (t : AlgebraCohomology E) (D : Set (PolynomialRing I))
    (Q : PointedLeftModule (tensorPower E I) ()) where
  localization : TensorPowerLocalization t D
  lift : localization.ModuleLift Q
  bound : lift.lifted.CofiberBound 0

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {J E : Morita.DGAlgebra} {I : Type} [Fintype I]

set_option genInjectivity false
attribute [local irreducible] QuasiFunctor.compose tensorFamily tensorMapFamily

structure JetLocalization (x : JetEvaluation J) (D : Set (PolynomialRing I)) where
  eval : PolynomialRing I →ₐ[ℂ] AlgebraCohomology (tensorPower J I)
  at_var (i : I) : eval (MvPolynomial.X i) = (includePowerFactor J i).ring x.constantTerm
  localization : LocalizationAt (eval '' D)
  commutativeAntidiagonal : CommutativeAntidiagonal localization.target

variable {x : JetEvaluation J} {D : Set (PolynomialRing I)}

namespace JetLocalization
variable (u : JetLocalization x D)

abbrev target := u.localization.target

abbrev map := u.localization.map

def constantProduct : AlgebraCohomology u.target :=
  u.map.ring (u.eval (∏ i : I, MvPolynomial.X i))

structure ModuleLift (F : AlgebraMorphism J E) (Q : PointedLeftModule (tensorPower E I) ()) where
  lifted : PointedLeftModule u.target ()
  restrict_eq : Nonempty (PointedEquivalence ((tensorPowerMap I F).pointedBimodule.comp Q) (u.map.pointedBimodule.comp lifted))

end JetLocalization

structure JetLocalizations where
  localize {J : Morita.DGAlgebra} {I : Type} [Fintype I] (x : JetEvaluation J) (h : CommutativeAntidiagonal J) (D : Set (PolynomialRing I)) :
    JetLocalization x D

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

def TensorCofiberBound :=
  ∀ {A B C D : Morita.DGAlgebra} (P : PointedBimodule A C () ()) (Q : PointedBimodule B D () ())
    (n : ℤ), 0 ≤ n → P.CofiberBound n → Q.CofiberBound n → (P.tensor Q).CofiberBound n

lemma cofiberBound_identity (A : Morita.DGAlgebra) (n) :
    A.identity.pointedBimodule.CofiberBound n :=
  (A.identity.markedColumn_cofiberBound () _).mp (cofiberBound_pointedCorepresentable ..)

variable {A B C D : Morita.DGAlgebra} {F : AlgebraMorphism A B} {G : AlgebraMorphism C D} {n : ℤ}

lemma TensorCofiberBound.quasiFunctors (p : TensorCofiberBound)
    (a : F.pointedBimodule.CofiberBound n) (b : G.pointedBimodule.CofiberBound n)
    (l : 0 ≤ n := by decide) :
    (AlgebraMorphism.prod F G).pointedBimodule.CofiberBound n :=
  p F.pointedBimodule G.pointedBimodule n l a b

lemma LeftStrict.tensor (p : TensorCofiberBound) (a : LeftStrict F) (b : LeftStrict G) :
    LeftStrict (AlgebraMorphism.prod F G) :=
  p.quasiFunctors a b

variable {I : Type} [Fintype I]

lemma TensorCofiberBound.tensorFamily (p : TensorCofiberBound) {g k : I → Morita.DGAlgebra}
    {f : ∀ i, AlgebraMorphism (g i) (k i)}
    (h : ∀ i, LeftStrict (f i)) :
    LeftStrict (tensorMapFamily f) := by
  suffices ∀ l, LeftStrict (tensorMapList f l) from this _
  intro l
  induction l with
  | nil => exact cofiberBound_identity _ _
  | cons i l ih =>
    exact (h i).tensor p ih

lemma LeftStrict.tensorPower (p : TensorCofiberBound) (h : LeftStrict F) :
    LeftStrict (tensorPowerMap I F) :=
  p.tensorFamily fun _ => h

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C : Morita.DGAlgebra} {F : AlgebraMorphism A B} {G : AlgebraMorphism A C}
  {M : Morita.RightModule A}

set_option genInjectivity false

structure AlgebraFactorization (F : AlgebraMorphism A B) (G : AlgebraMorphism A C) where
  factor : AlgebraMorphism B C
  commutes : Nonempty ((F.compose factor).MarkedIso G)

abbrev QuasiFunctor.extensionComplex (F : AlgebraMorphism A B) (M : Morita.RightModule A) :=
  (M ⊚ F.bimodule).c () ()

def QuasiFunctor.burst (F : AlgebraMorphism A B) (x : M.cohomology () ()) :
    AlgebraCohomology B →ₗ[ℂ] Cohomology (F.extensionComplex M) :=
  show B.cohomHom () () →ₗ[ℂ] _ from
    (barPairing x).comp (F.bimodule.rightAction (F.mark ()))

inductive FractionSpan (F : AlgebraMorphism A B) (S : Set (AlgebraCohomology B)) :
    Cohomology (F.extensionComplex M) → Prop
  | zero : FractionSpan F S 0
  | add {x y} : FractionSpan F S x → FractionSpan F S y → FractionSpan F S (x+y)
  | generator (x : M.cohomology () ()) (z) : z ∈ S → FractionSpan F S (F.burst x z)

namespace AlgebraFactorization
variable (s : AlgebraFactorization F G)

def factorMap (M : Morita.RightModule A) :
    DerivedEquivalence ((M ⊚ F.bimodule) ⊚ s.factor.bimodule) (M ⊚ G.bimodule) :=
  (barAssociator M F.bimodule s.factor.bimodule).symm.trans (s.commutes.some.eqv.prepend M)

def cohomMap (M : Morita.RightModule A) : CohomologyMap (F.extensionComplex M) (G.extensionComplex M) :=
  (s.factorMap M).cohomMap.comp (s.factor.pointedBimodule.pairRight _)

lemma map_generator (x : M.cohomology () ()) (z) :
    s.cohomMap M (F.burst x z) = G.burst x (s.factor.ring z) := by
  change (s.factorMap M).cohomMap ((x ⋈ F.mark () ◁ z.val) ⋈ s.factor.mark ()) =
    x ⋈ G.mark () ◁ s.factor.mapCohomology z.val
  erw [factorMap, Zigzag.trans_cohomMap, barAssociator_symm_pair, barPairing_balance]
  rw [← s.factor.lift_mark z.val, ← barPairing_rightAction]
  change (s.commutes.some.eqv.prepend M).cohomMap (x ⋈ (F.compose s.factor).mark
      () ◁ s.factor.mapCohomology z.val) = _
  rw [Zigzag.prepend_barPairing, Zigzag.rightAction, s.commutes.some.mark]

lemma map_point (x : M.cohomology () ()) :
    s.cohomMap M (F.pointedBimodule.pairRight M x) = G.pointedBimodule.pairRight M x := by
  change (s.factorMap M).cohomMap ((x ⋈ F.mark ()) ⋈ s.factor.mark ()) = x ⋈ G.mark ()
  erw [factorMap, Zigzag.trans_cohomMap, barAssociator_symm_pair]
  change (s.commutes.some.eqv.prepend M).cohomMap (x ⋈ (F.compose s.factor).mark ()) = _
  rw [Zigzag.prepend_barPairing, s.commutes.some.mark]

lemma coneBound (f : LeftStrict F) (h : LeftStrict s.factor)
    {n} (m : M.VanishesBelow n) : ConeBound (n+1) (s.cohomMap M) :=
  (h (f.relativeBound.apply_zero m)).comp (ConeBound.of_bij ((s.factorMap M).bijective ..))

private lemma cancel {X Y Z} {n} (f : CohomologyMap X Y) (g : CohomologyMap Y Z)
    (h : ConeBound n (g.comp f)) (p : Function.Bijective g) :
    ConeBound n f :=
  h.post (ConeBound.of_bij (g.inv_bijective p)) fun _ => g.inv_apply p _

lemma strict (b : HasModuleCounits) (d : HasCofiberModels) (f : LeftStrict F)
    (h : ∀ (M : Morita.RightModule A) n, M.VanishesBelow n → ConeBound (n+1) (s.cohomMap M)) :
    LeftStrict s.factor :=
  PointedBimodule.cofiberBound_of_strict b d (P := s.factor.pointedBimodule) f fun M n m =>
    cancel (s.factor.pointedBimodule.pairRight (M ⊚ F.bimodule)) (s.factorMap M).cohomMap (h M n m)
      ((s.factorMap M).bijective () ())

end AlgebraFactorization

end

end OAI.CategoryTheory.BigradedDG.Morita
