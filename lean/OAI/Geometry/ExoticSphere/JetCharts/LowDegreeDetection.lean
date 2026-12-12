import OAI.Geometry.ExoticSphere.JetCharts.Specialization

/-!
Factor the bottom differential through a contractible complex to detect low-degree classes by
specialization.
-/

/-! Disc factorization for the bottom differential. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open Function ModuleTests

lemma test_acyclic {A : Morita.DGAlgebra} {P : Morita.LeftModule A} (h : ∀ y : P.cohomology () (),
      y = 0)
    (M : Morita.RightModule A) (y : (M ⊚ P).cohomology () ()) :
    y = 0 := by
  have r : Morita.DerivedBasis P (fun _ : Empty => 0) (fun _ => 0) :=
    roll_of_directSumBasis (DirectSumBasis.of_directSumBasis (by simp) (fun x => ⟨0, ∅, by rw [Finset.sum_empty, h x]⟩))
      (by simp)
  obtain ⟨_, s, e⟩ := (tester_directSumBasis r M).spans y
  rw [← e]
  exact Finset.sum_eq_zero (by simp)

namespace ContractibleDisk
variable {X : ParameterSpace DilationGroup.unit} {V W : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : DifferentialFamily X V)

lemma scale_duo (L : Grading ℂ V) (K : Grading ℂ W) z v :
    scale (L.prod K) z v = (scale L z v.1, scale K z v.2) := by
  induction v using (L.prod K).induction with
  | H i v hv =>
    obtain ⟨a, b⟩ := (L.mem_prod K).mp hv
    rw [scale_on hv, scale_on a, scale_on b]; rfl
  | A => simp [*]

lemma frequency_neg_step (z : GradingTorus) : z.1.val * character z (-step) = 1 := by
  rw [← character_step, ← character_add, add_neg_cancel, character_zero]

lemma tick' (z : GradingTorus) : z.1.val * character z (-1, 0) = 1 := frequency_neg_step z

def down : DifferentialFamily X V :=
  DifferentialFamily.plain X (shiftGrading C.L (-step)) (.trivial _ _) (fun _ _ _ => rfl)

lemma down_still : ZeroDifferential (down C) := fun _ _ => rfl

def contractibleDisk : DifferentialFamily X (V × V) where
  L := (shiftGrading C.L (-step)).prod C.L
  ρ := .trivial _ _
  compat _ _ _ := rfl
  d _ := LinearMap.prod 0 (LinearMap.fst ℂ V V)
  poly _ := IsPolynomial.const _
  square _ _ := rfl
  raises z x v := by rw [scale_duo,scale_duo]; simp [scale_shiftGrading,smul_smul,tick']
  equiv _ _ _ := rfl

def inclusion : C.Hom (contractibleDisk C) where
  val x := (C.d x).prod LinearMap.id
  poly v := (C.poly v).pair (IsPolynomial.const _)
  scales z x v := by
    simp [contractibleDisk, scale_duo, scale_shiftGrading, C.raises, smul_smul,
        mul_comm (character ..), tick']
  equiv _ x v := by rw [show ∀ y, X.act () y = y from X.act_one,RationalRep.one,RationalRep.one]
  comm x v := Prod.ext (C.square x v).symm rfl

def projection : (contractibleDisk C).Hom (down C) where
  val _ := LinearMap.fst ℂ V V
  poly _ := IsPolynomial.const _
  scales z x v := by rw [show (contractibleDisk C).L = (down C).L.prod C.L from rfl,scale_duo]; rfl
  equiv _ _ _ := rfl
  comm _ _ := rfl

lemma contractibleDisk_exact (t) (h : (contractibleDisk C).diff t = 0) :
    ∃ s, (contractibleDisk C).diff s = t := by
  refine ⟨TensorProduct.map LinearMap.id ((LinearMap.snd ℂ V V).prod 0) t,
    X.evalTensor_ext fun x => ?_⟩
  have e : (X.evalTensor x t).1 = 0 := by
    have w := (contractibleDisk C).eval_diff t x
    rw [h, map_zero] at w
    exact congrArg Prod.snd w.symm
  rw [DifferentialFamily.eval_diff, X.evalTensor_map]
  exact Prod.ext e.symm rfl

lemma contractibleDisk_null (v : (coefficientModule SemidirectProduct.unit
        (contractibleDisk C)).cohomology () ()) :
    v = 0 := by
  let P := (coefficientModule SemidirectProduct.unit (contractibleDisk C)).c () ()
  let u := TrivialGauge.up (contractibleDisk C).gauge
  have w (t) : u ((contractibleDisk C).diff t) = P.d (u t) :=
    (TrivialGauge.link_up (contractibleDisk C).fit).d t
  obtain ⟨x, c, rfl⟩ := P.surj v
  obtain ⟨t, rfl⟩ := (TrivialGauge.bij_up (contractibleDisk C).gauge).2 x
  obtain ⟨s, e⟩ := contractibleDisk_exact C t
    ((TrivialGauge.bij_up _).1 ((w t).trans (c.trans (map_zero _).symm)))
  erw [← P.cl_zero (map_zero _), P.cl_eq]
  exact ⟨u s, by erw [sub_zero, ←w, e]⟩

abbrev factoredDifferential : C.Hom (down C) := (projection C).comp (ContractibleDisk.inclusion C)

lemma differential_acts_trivially (M : Morita.RightModule (ceAlgebra SemidirectProduct.unit X))
    (y) :
    applyToModule SemidirectProduct.unit (factoredDifferential C) M y = 0 := by
  rw [applyToModule_comp, test_acyclic (contractibleDisk_null C) M
      (applyToModule SemidirectProduct.unit (ContractibleDisk.inclusion C) M y), map_zero]

variable {C} {D : DifferentialFamily X W} {d : ℤ}

lemma via_slice {K} (k : C.Slice K) (i : C.Hom D)
    (u : ∀ x, ∀ v ∈ K, i.val x v = 0) :
    ∃ f : k.quot.Hom D, f.comp k.projection = i := by
  let m x := K.liftQ (i.val x) (u x)
  have e (x v) : m x (K.mkQ v) = i.val x v := rfl
  let f : k.quot.Hom D :=
    { val := m
      poly v := by obtain ⟨v,rfl⟩ := K.mkQ_surjective v; exact i.poly v
      scales z x v := by
        obtain ⟨v, rfl⟩ := K.mkQ_surjective v
        have a : scale k.quot.L z (K.mkQ v) = K.mkQ (scale C.L z v) := k.projection.scales z x v
        rw [a]; exact i.scales z x v
      equiv g x v := by
        obtain ⟨v, rfl⟩ := K.mkQ_surjective v
        have a : k.quot.ρ g (K.mkQ v) = K.mkQ (C.ρ g v) := k.projection.equiv g x v
        rw [a]; exact i.equiv g x v
      comm x v := by obtain ⟨v,rfl⟩ := K.mkQ_surjective v; exact i.comm x v }
  exact ⟨f, DifferentialFamily.Map.ext _ _ e⟩

lemma val_atmos (i : C.Hom D) {v} (h : v ∈ diagonal C.L d) (x) :
    i.val x v ∈ diagonal D.L d := by
  refine mem_diagonal.mpr fun t => ?_
  have e := i.scales (t, 1) x v
  rw [mem_diagonal.mp h t, map_smul] at e
  simpa [ParameterSpace.ν, X.dilate_one] using e

abbrev BoundedAbove (D : DifferentialFamily X W) (d : ℤ) :=
  SupportedIn D.L (fun g => totalDegree g ≤ d)

lemma via_bottom (i : C.Hom D) (h : BoundedAbove D d) :
    ∃ f : (bottom C d).Hom D, f.comp (truncateBelow C d) = i := by
  apply via_slice
  intro x v hv
  refine on_region hv (map_zero _) (by intros; simp [*]) ?_
  intro g lo w m
  refine on_region (val_atmos i (d := totalDegree g) (region_on m rfl) x) rfl (by intros; simp [*]) ?_
  intro g' e a n
  by_contra ne; exact lo.not_ge (e ▸ h n ne)

abbrev degreeQuotient (C : DifferentialFamily X V) (d : ℤ) := (higherDegrees C.L d).mkQ

lemma exists_lift (h : JetCharts.BoundedBelow C.L d) (w : V ⧸ higherDegrees C.L d) :
    ∃ v ∈ diagonal C.L d, degreeQuotient C d v = w := by
  obtain ⟨v, rfl⟩ := (higherDegrees C.L d).mkQ_surjective w
  induction v using h.induction with
  | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
  | add v u a b =>
    obtain ⟨v', m, e⟩ := a
    obtain ⟨u', n, f⟩ := b
    exact ⟨_, Submodule.add_mem _ m n, by rw [map_add, e, f, map_add]⟩
  | term g lo v m =>
    rcases lo.eq_or_lt with e|e
    · exact ⟨v, region_on m e.symm, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, by
        rw [map_zero]
        exact ((Submodule.Quotient.mk_eq_zero _).mpr (region_on m e)).symm⟩

lemma eq_zero {v : V} (m : v ∈ diagonal C.L d) (e : degreeQuotient C d v = 0) :
    v = 0 := by
  have a := mem_region.mp ((Submodule.Quotient.mk_eq_zero _).mp e)
  have b : v ∈ region C.L (fun _ => False) := mem_region.mpr fun i n =>
    (a i n).ne (mem_region.mp m i n).symm
  exact on_region b rfl (by intros; simp [*]) (fun _ h => h.elim)

open TrivialActionBasis
variable {M : Morita.RightModule (ceAlgebra SemidirectProduct.unit X)} {J : Type} [Fintype J]

lemma image {x : J → M.cohomology () ()} {z : X.X} {c : J → ℂ} {y v}
    {hc : ZeroDifferential (bottom C d)}
    (a : EvaluatedExpansion x z c hc (applyToModule SemidirectProduct.unit (truncateBelow C d) M y)
        (degreeQuotient C d v))
    (i : C.Hom D) (hd : ZeroDifferential D) (h : BoundedAbove D d) :
    EvaluatedExpansion x z c hd (applyToModule SemidirectProduct.unit i M y) (i.val z v) := by
  obtain ⟨f, rfl⟩ := via_bottom i h
  rw [applyToModule_comp]
  exact a.map f hd

lemma image_cycle {x : J → M.cohomology () ()} {z : X.X} {c : J → ℂ} {y v}
    {hc : ZeroDifferential (bottom C d)}
    (p : PureEvaluatedExpansion x z c) (s : BoundedDegrees C.L d (d+1))
    (a : EvaluatedExpansion x z c hc (applyToModule SemidirectProduct.unit (truncateBelow C d) M y)
        (degreeQuotient C d v)) :
    C.d z v = 0 := by
  have h : BoundedAbove (down C) d := by
    intro g u m n
    have l := (s (mem_shiftGrading.mp m) n).2
    rw [sub_neg_eq_add, totalDegree_add] at l
    exact le_of_add_le_add_right l
  exact p (image a (factoredDifferential C) (down_still C) h) (differential_acts_trivially C M y)

variable {I : Type} [Fintype I]
  {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  {A : ∀ i, DifferentialFamily X (U i)}

lemma image_balances {x : J → M.cohomology () ()} {z : X.X} {c : J → ℂ}
    {y : ∀ i, Morita.Cohomology (barComplex SemidirectProduct.unit (A i) M)}
    {v : ∀ i, U i} (m : ∀ i, v i ∈ diagonal (A i).L d)
    {hc : ∀ i, ZeroDifferential (bottom (A i) d)}
    (p : PureEvaluatedExpansion x z c)
    (a : ∀ i, EvaluatedExpansion x z c (hc i) (applyToModule SemidirectProduct.unit
          (truncateBelow (A i) d) M (y i))
      (degreeQuotient (A i) d (v i)))
    (j : ∀ i, (A i).Hom D)
    (h : JetCharts.BoundedBelow D.L d)
    (e : (∑ i, applyToModule SemidirectProduct.unit (j i) M (y i)) = 0) :
    (∑ i, (j i).val z (v i)) = 0 := by
  have w := evaluate_bottom h
  apply eq_zero (C := D) (Submodule.sum_mem _ (fun i _ => val_atmos (j i) (m i) z))
  rw [map_sum]
  refine p (EvaluatedExpansion.sum (fun i => image (a i) ((truncateBelow D d).comp (j i))
    (evaluate_zeroDifferential w) (w.mono (fun _ => Eq.le)))) ?_
  simp only [applyToModule_comp, ←map_sum, e, map_zero]

/-- If the pointwise joint family detects cycles on the bottom degree, the induced family after
any testing retains that whole row. -/
lemma broke (t : IdealHasZero X.O) (s : ∀ i, BoundedDegrees (A i).L d (d+1))
    (j : ∀ i, (A i).Hom D)
    (h : JetCharts.BoundedBelow D.L d)
    (detect : ∀ z (v : ∀ i, U i), (∀ i, v i ∈ diagonal (A i).L d) →
      (∀ i, (A i).d z (v i) = 0) →
      (∑ i, (j i).val z (v i)) = 0 →
      ∀ i, v i = 0)
    {b} (l : M.VanishesBelow b) :
    VanishesBelow (fun i => evaluatePolynomialHom SemidirectProduct.unit (j i)) M (b+(d+1)) := by
  rw [vanishesBelow_action]
  intro g lo y gy sum
  by_contra! n
  have n' : ∃ i, applyToModule SemidirectProduct.unit (truncateBelow (A i) d) M (y i) ≠ 0 := by
    obtain ⟨i, a⟩ := n
    exact ⟨i, fun e => a (truncateBelow_monic _ (respectsLowerBound X) (s i) M l lo (gy i) e)⟩
  have w i := boundedDegrees_boundedBelow (s i)
  obtain ⟨z, u, ⟨i, ne⟩, J, inst, x, c, p, e⟩ :=
    evaluatedExpansion_family t (fun i => evaluate_zeroDifferential (evaluate_bottom (w i))) _ n'
  choose v m a using fun i => exists_lift (w i) (u i)
  simp only [← a] at e
  apply ne
  rw [← a, detect z v m (fun i => image_cycle p (s i) (e i))
    (image_balances m p e j h sum), map_zero]

end ContractibleDisk
end JetCharts

end

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open OAI.RepresentationTheory.Graded.GL2Jet Function GaugeSpace

namespace FixedBase

abbrev ClosedFixedBase (X : GaugeSpace) := (∀ g x, X.act g x = x) ∧ ClosedCoordinates X.O

abbrev trivialAction (X : GaugeSpace) := X.actionSpace DilationGroup.unit

abbrev BaseMap (X Y : GaugeSpace) := (trivialAction X).Map (trivialAction Y) (.id _)

abbrev GaugeSection (X Y : GaugeSpace) := (trivialAction X).Map Y.rove trivialToJet.p

variable {X Y Z : GaugeSpace}

abbrev DetectsRetracts (p : BaseMap X Y) :=
  StableClosure (ceAlgebraHom (.id SemidirectProduct.unit) p)

lemma detectsRetracts_comp {p : BaseMap X Y} {q : BaseMap Y Z} (u : DetectsRetracts p)
    (v : DetectsRetracts q) :
    DetectsRetracts (q.comp p) := by
  have h := v.trans u
  rwa [←ceAlgebraHom_comp] at h

lemma detectsRetracts_id (X : GaugeSpace) : DetectsRetracts (X := X) (Y := X) (.id _) := by
  unfold DetectsRetracts
  rw [ceAlgebraHom_id]
  exact fun _ _ _ h M _ => h M

lemma fall (r : SquareRootCover X) :
    DetectsRetracts (r.projection.actionSpace DilationGroup.unit DilationGroup.unit (.id _)) := by
  let v (i : Bool) : invariantAlgebra (trivialAction r.cover) :=
    ⟨(r.basisTerm i).val, TrivialGauge.mem _ _⟩
  have w :
      DegreeZeroBasis (r.projection.actionSpace DilationGroup.unit DilationGroup.unit (.id _)) v :=
    ⟨r.degreeZeroBasis.degree, r.degreeZeroBasis.directSumBasis⟩
  exact w.stableClosure SemidirectProduct.unit

def pullSeries (w : ClosedFixedBase X) (f : GaugeSection X Y) :
    Y.invariantSeriesAlgebra →ₐ[ℂ] X.invariantSeriesAlgebra where
  toFun t := ⟨fun x => t.val (f x),
    (invariantSeries t).regular_coefficients.comp f.reg,
    fun _ _ => by erw [f.dilate,(invariantSeries t).scale],
    fun _ _ => by rw [w.1]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma one_more (w : ClosedFixedBase X) (f : GaugeSection X Y) (t : SquareRootCover Y) :
    ∃ (Z : GaugeSpace) (p : BaseMap Z X) (g : GaugeSection Z t.cover),
      ClosedFixedBase Z ∧ DetectsRetracts p ∧ ∀ z, t.projection (g z) = f (p z) := by
  let r : SquareRootCover X := ⟨_, t.unit.map (pullSeries w f)⟩
  let p : BaseMap r.cover X := r.projection.actionSpace _ _ _
  let g : GaugeSection r.cover t.cover :=
    { toFun := fun z => ⟨f (p z), r.rootFunction.val z, z.square⟩
      reg := t.reg_cover (f.reg.comp p.reg) (IsPolynomial.scalar.mpr r.rootFunction.property)
      dilate := fun a z => t.ext ((f.comp p).dilate a z) rfl
      act := fun a z => t.ext ((f.comp p).act a z) rfl }
  exact ⟨r.cover, p, g, ⟨r.trivial w.1, r.closedCoordinates w.2⟩, fall r, fun _ => rfl⟩

lemma gather (w : ClosedFixedBase X) {I : Type} (f : I → GaugeSection X Y) (t : SquareRootCover Y)
    (s : Finset I) :
    ∃ (Z : GaugeSpace) (p : BaseMap Z X), ClosedFixedBase Z ∧ DetectsRetracts p ∧
      ∀ i ∈ s, ∃ g : GaugeSection Z t.cover, ∀ z, t.projection (g z) = f i (p z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨X,.id _,w,detectsRetracts_id X,by simp⟩
  | insert i s _ ih =>
    obtain ⟨Z, p, w', d, h⟩ := ih
    obtain ⟨Z', q, g, v, e, b⟩ := one_more w' ((f i).comp p) t
    refine ⟨Z', p.comp q, v, detectsRetracts_comp e d, fun j m => ?_⟩
    rcases Finset.mem_insert.mp m with rfl|m
    · exact ⟨g, b⟩
    · obtain ⟨g', a⟩ := h j m
      exact ⟨g'.comp q, fun z => a (q z)⟩

lemma order_all (w : ClosedFixedBase X) (s : Surface) (d : Bool)
    (f : GaugeSection X (holonomyCover s d)) :
    ∃ (Z : GaugeSpace) (p : BaseMap Z X), ClosedFixedBase Z ∧ DetectsRetracts p ∧
      ∀ i, ∃ g : GaugeSection Z (holonomyCover .annulus d),
        ∀ z, underlyingHolonomy .annulus d (g z) = legMap s i (underlyingHolonomy s d
            (f (p z))) := by
  let u i : GaugeSection X (localHolonomies .annulus d) :=
    (legW s d i).actionMap.comp ((holonomyRoot s d).projection.actionMap.comp f)
  obtain ⟨Z, p, v, e, h⟩ := gather w u (holonomyRoot .annulus d) Finset.univ
  refine ⟨Z, p, v, e, fun i => ?_⟩
  obtain ⟨g, a⟩ := h i (Finset.mem_univ _)
  exact ⟨g, fun z => congrArg (stripHolonomies .annulus d) (a z)⟩

end FixedBase
end JetCharts

end

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open ModuleTests OAI.RepresentationTheory.Graded.GL2Jet

lemma ModuleTests.VanishesBelow.square {A B T : Morita.DGAlgebra} {I : Type} [Fintype I]
    {P : Representation A} {Q : Representation B} {R : Representation T} {U : I → Representation T}
    {f : I → (A ⟶ B)} {g : B ⟶ T} {k : I → (A ⟶ T)}
    {j : ∀ i, CoefficientMap (f i) P Q} (l : CoefficientMap g Q R)
    {t : ∀ i, CoefficientMap (𝟙 _) (U i) R} {s : ∀ i, CoefficientMap (k i) P (U i)}
    {M d} (b : VanishesBelow t M d)
    (e : ∀ i, pairMap (s i) ≫ pairMap (t i) = pairMap (j i) ≫ pairMap l)
    (n : ∀ i, InjectiveBelow (s i) M d) :
    VanishesBelow j (M.resR g) d :=
  VanishesBelow.of_post (v := l) ((b.pre (u := s) n).change e)

namespace LowDegreeTest
variable {X Y : ParameterSpace dilationGroup} {Z : ParameterSpace DilationGroup.unit}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : DifferentialFamily X V} {D : DifferentialFamily Y W}

abbrev SectionMap (Z : ParameterSpace DilationGroup.unit) (Y : ParameterSpace dilationGroup) :=
  Z.Map Y trivialToJet.p

abbrev restrictAlong (f : SectionMap Z X) (C : DifferentialFamily X V) :=
  C.base f trivialToJet.arrow

abbrev changeCoefficients (f : SectionMap Z X) (C : DifferentialFamily X V) :=
  JetCharts.changeCoefficients trivialToJet f C

variable (p : SectionMap Z Y) {f : Y.Map X (.id _)}

def route (j : C.Map D f) :
    (restrictAlong (f.comp p) C).Hom (restrictAlong p D) where
  val z := j.val (p z)
  poly v := (j.poly v).comp p.reg
  scales a z v := by rw [p.ν]; exact j.scales _ _ _
  equiv a z v := by rw [p.act]; exact j.equiv _ _ _
  comm _ _ := j.comm _ _

lemma square (j : C.Map D f) :
    pairMap (LowDegreeTest.changeCoefficients (f.comp p) C) ≫
      pairMap (evaluatePolynomialHom SemidirectProduct.unit (route p j)) =
    pairMap (evaluatePolynomialMap (.id GL2Jet.split) j) ≫
      pairMap (LowDegreeTest.changeCoefficients p D) := by
  unfold LowDegreeTest.changeCoefficients JetCharts.changeCoefficients
  erw [render_map, render_hom, render_map, render_map, ← cePairHom_comp, ← cePairHom_comp]
  exact cePairHom_congr (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

variable {M : Morita.RightModule (ceAlgebra SemidirectProduct.unit Z)}

lemma family {I : Type} [Fintype I] {k : I → Y.Map X (.id _)}
    (t : IdealHasZero Z.O)
    (j : ∀ i, C.Map D (k i))
    {d b} (s : BoundedDegrees C.L d (d+1)) (h : JetCharts.BoundedBelow D.L d)
    (detect : ∀ z (v : I → V), (∀ i, v i ∈ diagonal C.L d) →
      (∀ i, C.d (k i (p z)) (v i) = 0) →
      (∑ i, (j i).val (p z) (v i)) = 0 →
      ∀ i, v i = 0)

    (n : ∀ i, InjectiveBelow (LowDegreeTest.changeCoefficients ((k i).comp p) C) M (b+(d+1)))
    (l : M.VanishesBelow b) :
    VanishesBelow (fun i => evaluatePolynomialMap (.id GL2Jet.split) (j i)) (M.resR (ceAlgebraHom trivialToJet p)) (b+(d+1)) :=
  (ContractibleDisk.broke t (d := d) (fun _ => s) (fun i => route p (j i)) h detect l).square
    (LowDegreeTest.changeCoefficients p D) (fun i => square p (j i)) n

lemma narrow_via (g : Y.Map X (.id _)) (e : ℤ)
    (v : ActsBijectively (pairMap (JetCharts.changeCoefficients (.id GL2Jet.split) g C)))
    (n : InjectiveBelow (LowDegreeTest.changeCoefficients p (C.rebase g)) M e) :
    InjectiveBelow (LowDegreeTest.changeCoefficients (g.comp p) C) M e := by
  refine ((InjectiveBelow.of_actsBijectively v _ e).trans n).change ?_
  unfold LowDegreeTest.changeCoefficients JetCharts.changeCoefficients
  erw [pairMap_then, render_map, render_map, render_map, ← cePairHom_comp]
  exact cePairHom_congr (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

set_option backward.isDefEq.respectTransparency false in
lemma stableClosure_comp (g : Y.Map X (.id _)) {s}
    (v : StableClosure (ceAlgebraHom (.id GL2Jet.split) g) s)
    (w : StableClosure (ceAlgebraHom trivialToJet p)) :
    StableClosure (ceAlgebraHom trivialToJet (g.comp p)) s := by
  have h := v.trans w
  rwa [←ceAlgebraHom_comp] at h

lemma narrow (L : Morita.FractionCalculus) (s : Surface) (t : IdealHasZero Z.O)
    (C : DifferentialFamily (gaugeAction s) V) {d b} (r : BoundedDegrees C.L d (d+1))
    (f : SectionMap Z (gaugeAction s))
    (lift : ∃ g : SectionMap Z (holonomyCover s true).rove, ∀ z, underlyingHolonomy s true (g z) =
        f z)
    (l : M.VanishesBelow b) :
    InjectiveBelow (LowDegreeTest.changeCoefficients f C) M (b+(d+1)) := by
  obtain ⟨g, e⟩ := lift
  obtain rfl : f = (underlyingHolonomy s true).actionMap.comp g := f.ext _ (fun z => (e z).symm)
  exact narrow_via g _ _ (forgetRootMap_actsBijectively s true L C)
    (TrivialActionBasis.entry trivialToJet g M (hasInvariantBasis_holonomyCover s true) t r l)

abbrev pantsSection (Z : ParameterSpace DilationGroup.unit) := SectionMap Z (gaugeAction .pants)

open FixedBase

lemma exists_pantsSection (L : Morita.FractionCalculus) :
    ∃ (Z : ParameterSpace DilationGroup.unit) (p : pantsSection Z), IdealHasZero Z.O ∧
      StableClosure (ceAlgebraHom trivialToJet p) (LocalModule
          (surfaceAlgebras.algebraDenominators .pants true)) ∧
      (∀ z, DensePair (p z 0) (p z 1)) ∧
      (∀ i, ∃ g : SectionMap Z (holonomyCover .annulus true).rove,
        ∀ z, underlyingHolonomy .annulus true (g z) = legMap .pants i (p z)) := by
  obtain ⟨Z, r, w, h, u⟩ :=
    order_all (X := parameterCover .pants true) ⟨parameterCover_trivial _ _, parameterCover_closedCoordinates _ _⟩ _ _ (pairSection .pants true)
  let q : SectionMap (trivialAction Z) (holonomyCover .pants true).rove :=
    (pairSection .pants true).comp r
  refine ⟨trivialAction Z, (underlyingHolonomy .pants true).actionMap.comp q, w.2.idealHasZero, ?_,
      ?_, u⟩
  · refine stableClosure_comp q _ (forgetRootMap_stableClosure .pants true L) ?_
    have a :=
      (PolynomialDescent.stableClosure trivialToJet (polynomialDescentPair .pants true
            (by decide))).trans h
    rwa [←ceAlgebraHom_comp] at a
  · intro z
    have a := underlyingHolonomy_orbitRepresentative .pants true (r z)
    change DensePair (underlyingHolonomy .pants true (orbitRepresentative .pants true (r z)) 0)
      (underlyingHolonomy .pants true (orbitRepresentative .pants true (r z)) 1)
    rw [a]
    intro V _ _ _ ρ _
    exact OrbitSection.dense .pants (by decide) (r z) ρ

end LowDegreeTest

namespace CoefficientFamilies
variable (e : CoefficientFamilies)

abbrev spark (i : Legs .pants) := evaluatePolynomialMap (.id GL2Jet.split) (e.collar i)

lemma boundedDegrees_thin (h : e.Band) (s : Surface) :
    BoundedDegrees (e.thin s).differentialFamily.L 1 2 :=
  fun _ _ a b => (h s 0 2 a b).2

lemma family_broke (L : Morita.FractionCalculus) (h : e.Band) (j : e.Eye)
    (R : Morita.RightModule (ceAlgebra GL2Jet.split (gaugeAction .pants)))
    (t : LocalModule (surfaceAlgebras.algebraDenominators .pants true) R) (b)
      (l : R.VanishesBelow b) :
    VanishesBelow e.spark R (b+2) := by
  obtain ⟨Z, p, T, k, d, w⟩ := LowDegreeTest.exists_pantsSection L
  refine k (retractStable_vanishesBelow e.spark (b+2)) ?_ R t l
  intro M low
  exact LowDegreeTest.family p T e.collar (e.boundedDegrees_thin h .annulus) (boundedDegrees_boundedBelow
      (e.boundedDegrees_thin h .pants))
    (fun z => j (p z) (d z))
    (fun i => LowDegreeTest.narrow L .annulus T _ (e.boundedDegrees_thin h .annulus) _ (w i) low)
    low

lemma binary (L : Morita.FractionCalculus) (h : e.Band) (j : e.Eye) :
    e.layers.Binary :=
  fun R t b l => (vanishesBelow_pairMap e.spark R (b+2)).mp (e.family_broke L h j R t b l)

end CoefficientFamilies
end JetCharts

end

end OAI.Geometry.ExoticSphere
