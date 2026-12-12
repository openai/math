import OAI.Geometry.ExoticSphere.JetCharts.AbelianGauge
import OAI.Geometry.ExoticSphere.JetCharts.ExactSequences

/-!
Invariant sections define degree-zero cycles and pointwise independent bases for coefficient
modules.
-/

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

namespace ModuleTests

variable {A B : Morita.DGAlgebra} {f : A ⟶ B} {P : Representation A} {Q : Representation B}
  {I : Type}

lemma cls_left (u : CoefficientMap f P Q) (a : A.cohomHom () ())
    (x : (bimodule P).cohomology () ()) :
    cls u (a ▷ x) = Morita.CohomologyMap.ofMap (Morita.DGAlgebra.chainMap f) a ▷ cls u x := by
  obtain ⟨a, _, rfl⟩ := (A.homComplex () ()).surj a
  obtain ⟨x, _, rfl⟩ := ((bimodule P).c () ()).surj x
  exact Cochain.cl_congr _ ((clipMap u).left a x)

lemma roll_back (u : CoefficientMap f P Q) (a : (Morita.DGAlgebra.chainMap f).QuasiIso)
    (q : Bijective (cls u))
    {w : I → Degree} {y : I → (bimodule Q).cohomology () ()} (r : Morita.DerivedBasis
        (bimodule Q) w y)
    {x : I → (bimodule P).cohomology () ()} (e : ∀ i, cls u (x i) = y i) :
    Morita.DerivedBasis (bimodule P) w x := by
  let l :=
    LinearEquiv.ofBijective (Morita.CohomologyMap.ofMap (Morita.DGAlgebra.chainMap f)).toLinearMap
    (mapH_bijective _ a)
  let m := LinearEquiv.ofBijective (cls u).toLinearMap q

  apply roll_of_directSumBasis
  · refine (regular_directSumBasis r).via (Equiv.refl _) l.symm m.symm ?_
    intro i b
    obtain ⟨b, rfl⟩ := l.surjective b
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, ←e]
    exact (cls_left u b (x i)).symm
  · intro i
    apply (cls u).reflects_degree q.1
    rw [e]
    exact r.degree i

end ModuleTests

variable {P N G P' N' G' : Type}
  [Group P] [Group N] [Group G] [Group P'] [Group N'] [Group G']
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
  {X : ParameterSpace S} {Y : ParameterSpace S'}
  {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  {C : DifferentialFamily X V} {D : DifferentialFamily Y W}

/-- Equivariant section. -/
abbrev Invariants (C : DifferentialFamily X V) := C.gauge.invariants

def ZeroDifferential.cycle (h : ZeroDifferential C) (B : SemidirectProduct S R O) :
    Invariants C →ₗ[ℂ] (coefficientModule B C).cohomology () () where
  toFun s := ((coefficientModule B C).c () ()).cl (HorizontalForms.hold B C.gauge s)
    (HorizontalForms.hold_cycle C.fit (h.diff _))

  map_add' s t := by erw [← Cochain.cl_add]; exact Cochain.cl_congr _ (map_add ..)
  map_smul' z s := by set_option backward.isDefEq.respectTransparency false in rw [RingHom.id_apply, ← Cochain.cl_smul]; exact Cochain.cl_congr _ (map_smul ..)

lemma ZeroDifferential.cycle_gr (h : ZeroDifferential C) {g} (s : Invariants C)
    (gs : s.val ∈ C.levels.component g) :
    Morita.Homogeneous g (h.cycle B s) :=
  Cochain.cl_G _ _ (HorizontalForms.hold_grade C.fit gs)

def evaluateInvariant (C : DifferentialFamily X V) (x : X.X) : Invariants C →ₗ[ℂ] V :=
  X.evalTensor x ∘ₗ (Invariants C).subtype

lemma evaluateInvariant_act (s : Invariants C) (p x) :
    evaluateInvariant C (X.act p x) s = C.ρ p (evaluateInvariant C x s) := by
  have t := C.eval_gauge p s.val (X.act p x)
  rw [s.property p, ← X.act_mul, inv_mul_cancel, X.act_one] at t
  exact t

section
variable {p : P' →* P} {f : Y.Map X p}

def pullInvariants (F : C.Map D f) : Invariants C →ₗ[ℂ] Invariants D :=
  (F.pull ∘ₗ (Invariants C).subtype).codRestrict _ fun s g => by
    change D.gauge g (F.pull s.val) = F.pull s.val
    rw [← F.gauge, s.property]

lemma evaluateInvariant_pullInvariants (F : C.Map D f) (s : Invariants C) (y) :
    evaluateInvariant D y (pullInvariants F s) = F.val y (evaluateInvariant C (f y) s) :=
  F.eval_pull _ _

end

section

variable {m : B'.Map B} {f : Y.Map X m.p}

lemma mapSections_hold (F : C.Map D f) (s : Invariants C) :
    mapSections m F (HorizontalForms.hold B C.gauge s) =
      HorizontalForms.hold B' D.gauge (pullInvariants F s) := by
  refine Subtype.ext ?_
  rw [mapSections_val, HorizontalForms.hold_val, HorizontalForms.hold_val, SemidirectProduct.Map.raw_tmul, map_one]; rfl

lemma quill_pullInvariants (F : C.Map D f) (h : ZeroDifferential C) (k : ZeroDifferential D)
    (s : Invariants C) :
    cls (evaluatePolynomialMap m F) (h.cycle B s) = k.cycle B' (pullInvariants F s) :=
  Cochain.cl_congr _ (mapSections_hold F s)

lemma PolynomialDescent.pullInvariants_surjective (h : PolynomialDescent m f)
    (C : DifferentialFamily X V) :
    Surjective (pullInvariants (C.toBase f m.arrow)) := by
  intro s
  have l := h.induced_toBase C
  obtain ⟨x, e⟩ := (SemidirectProduct.Map.induced_iff.mp l).1 (fun _ => s.val)
    (IsPolynomial.const _) (fun g _ => (s.property g).symm)
  have hx : x ∈ Invariants C := fun g =>
    l.unique (fun p => by rw [← RationalRep.mul, e, e])
  have e₁ := e 1
  rw [RationalRep.one] at e₁
  exact ⟨⟨x, hx⟩, Subtype.ext e₁⟩

end

/-- Freedom on all single bidegrees, by sections pointwise independent. -/
def HasInvariantBasis (B : SemidirectProduct S R O) (X : ParameterSpace S) :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (C : DifferentialFamily X V) {g},
    PureDegree C.L g → ∀ h : ZeroDifferential C, ∃ (I : Type) (s : I → Invariants C),
      (∀ x, LinearIndependent ℂ (fun i => evaluateInvariant C x (s i))) ∧
      Morita.DerivedBasis (coefficientModule B C) (fun _ => g) (fun i => h.cycle B (s i))

lemma HasInvariantBasis.respectsLowerBound (h : HasInvariantBasis B X) : RespectsLowerBound B X :=
  respectsLowerBound_of_pureDegree B fun C _ hg => by
    obtain ⟨_, _, _, r⟩ := h C hg (evaluate_zeroDifferential (pureDegree_evaluate hg))
    exact rel_directSumBasis r (fun _ => le_rfl)

lemma PolynomialDescent.hasInvariantBasis {m : B'.Map B} {f : Y.Map X m.p}
    (h : PolynomialDescent m f) (cov : ∀ x, ∃ p y, CoordinateEq X.O (X.act p (f y)) x)
    (t : HasInvariantBasis B' Y) : HasInvariantBasis B X := by
  intro V _ _ C g sg b
  have l : ZeroDifferential (C.base f m.arrow) := fun _ => b _
  obtain ⟨I, u, j, r⟩ := t (C.base f m.arrow) sg l
  choose s e using fun i => h.pullInvariants_surjective C (u i)
  refine ⟨I, s, ?_, ?_⟩

  · intro x
    obtain ⟨p, y, k⟩ := cov x
    apply LinearIndependent.of_comp (C.ρ p⁻¹)
    convert j y using 1
    funext i
    rw [←e, evaluateInvariant_pullInvariants]
    have v : evaluateInvariant C (X.act p (f y)) (s i) = evaluateInvariant C x (s i) :=
      k.poly (X.poly_evalTensor _)
    rw [Function.comp_apply, ← v, evaluateInvariant_act, ← RationalRep.mul, inv_mul_cancel, RationalRep.one]; rfl
  · have sg' : JetCharts.BoundedBelow C.L (totalDegree g) :=
      (pureDegree_evaluate sg).mono (fun _ => Eq.ge)
    refine roll_back (evaluatePolynomialMap m (C.toBase f m.arrow))
      h.quasi_algebra (mapH_bijective _ (h.quasiIso_cePairHom_toBase sg')) r ?_
    intro i
    rw [quill_pullInvariants _ b l, e]

end JetCharts

end

/-! Single coefficients in the presence of trivial action on the framing space and torus (or
trivial) group. -/

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open Function ModuleTests

namespace InvariantBasis

variable {P N G : Type}
  [CommGroup P] [CommGroup N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {X : ParameterSpace S}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {B : SemidirectProduct S R O}
  {C : DifferentialFamily X V}

def TrivialOnKernel (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :=
  ∀ n v, C.ρ (B.inc n) v = v

lemma single_trivialOnKernel (B : SemidirectProduct S R O) {g} (h : PureDegree C.L g) :
    TrivialOnKernel B C := by
  intro n v
  obtain ⟨_, _, c, w, e, t⟩ := (B.arrow.compat C.compat).homogeneous_coaction (pureDegree_mem h v)
  have j (i) : ev n (c i) = ev 1 (c i) := by
    obtain ⟨r, cr, wr, -, ne⟩ := t i
    have z := h wr ne
    have l : loopDegree r = 0 := sub_eq_self.mp z
    rw [l] at cr
    rw [← R.positive_scalar B.positive cr]
    simp
  have q := (e n).trans ((Finset.sum_congr rfl
    (fun i _ => congrArg (· • w i) (j i))).trans (e 1).symm)
  exact q.trans (RationalRep.one _ _)

abbrev TrivialAction (X : ParameterSpace S) := ∀ p x, X.act p x = x

abbrev FixedVectors (C : DifferentialFamily X V) := C.ρ.invariants

def constantSection (C : DifferentialFamily X V) : FixedVectors C →ₗ[ℂ] Invariants C :=
  ((TensorProduct.mk ℂ X.CoordinateRing V 1) ∘ₗ (FixedVectors C).subtype).codRestrict _ fun v
    g => by
    change X.inducedAction.tensor C.ρ g (1 ⊗ₜ[ℂ] v.val) = _
    simp [v.property g, X.compatibleAction_coordinateRing.acts.one]

lemma constantSection_evaluateInvariant (x) (v : FixedVectors C) :
    evaluateInvariant C x (constantSection C v) = v.val := by
  change X.evalTensor x (1 ⊗ₜ[ℂ] _) = _
  rw [X.evalTensor_tmul, map_one, one_smul]; rfl

lemma constantSection_grade {g} (v : FixedVectors C) (m : v.val ∈ C.L.component g) :
    (constantSection C v).val ∈ C.levels.component g := by
  rw [←zero_add g]
  exact degree_tmul X.coordinateDGA.one_mem m

def constantCycle (B : SemidirectProduct S R O) (h : ZeroDifferential C) :
    FixedVectors C →ₗ[ℂ] (coefficientModule B C).cohomology () () :=
  h.cycle B ∘ₗ constantSection C

lemma constantCycle_grade (h : ZeroDifferential C) {g} (v : FixedVectors C)
    (m : v.val ∈ C.L.component g) :
    Morita.Homogeneous g (constantCycle B h v) :=
  h.cycle_gr _ (constantSection_grade v m)

def tensorAction (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :
    CESections B X ⊗[ℂ] FixedVectors C →ₗ[ℂ] CEComponents B C :=
  TensorProduct.lift (((sectionAction B C).flip ∘ₗ HorizontalForms.hold B C.gauge ∘ₗ constantSection
        C).flip)

lemma tensorAction_tmul (a : CESections B X) (v : FixedVectors C) :
    tensorAction B C (a ⊗ₜ[ℂ] v) = sectionAction B C a (HorizontalForms.hold B C.gauge
        (constantSection C v)) :=
  TensorProduct.lift.tmul ..

abbrev reassociate (_B : SemidirectProduct S R O) (X : ParameterSpace S) (V : Type) [AddCommGroup V]
    [Module ℂ V] :=
  (TensorProduct.assoc ℂ (R.Form True) X.CoordinateRing V).symm

lemma reassociate_tensorAction (t) :
    reassociate B X V (tensorAction B C t).val =
      TensorProduct.map (inclusion B X) (FixedVectors C).subtype t := by
  induction t with
  | add => simp [*]
  | tmul a v =>
    rw [tensorAction_tmul, TensorProduct.map_tmul, sectionAction_val, HorizontalForms.hold_val]
    induction inclusion B X a with
    | add => simp [TensorProduct.add_tmul, *]
    | tmul b f =>
      rw [cup_tmul, mul_one, DifferentialFamily.scalar_apply,
        show (constantSection C v).val = 1 ⊗ₜ[ℂ] v.val from rfl, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
      exact TensorProduct.assoc_symm_tmul ..

lemma tensorAction_injective : Injective (tensorAction B C) :=
  fun _ _ e => tensor_inj inclusion_injective (FixedVectors C).subtype_injective <| by
    rw [←reassociate_tensorAction, ←reassociate_tensorAction, e]

lemma reassociate_swapMatrix (g t) :
    reassociate B X V (B.diagonalAction C.gauge g t) =
      TensorProduct.map (B.diagonalAction X.inducedAction g) (C.ρ (B.con g))
        (reassociate B X V t) := by
  induction t with
  | add => simp [*]
  | tmul a v =>
    induction v with
    | add => simp only [map_add,TensorProduct.tmul_add, *]
    | tmul f v => simp [reassociate,B.diagonalAction_tmul]

lemma force (d : TrivialAction X) (p v) : X.inducedAction p v = v :=
  X.eval_ext fun x => by rw [X.eval_inducedAction,d]

lemma tensorAction_surjective (d : TrivialAction X) (h : TrivialOnKernel B C) :
    Surjective (tensorAction B C) := by
  intro y
  have l : reassociate B X V y.val ∈
      (TensorProduct.map (B.sections X.inducedAction).subtype (FixedVectors C).subtype).range := by
    refine (tensor_inv (B.diagonalAction X.inducedAction).act C.ρ.act (RationalRep.one _) C.ρ.one
      (fun _ => .rfl) (fun _ => .rfl) _).mpr ?_
    intro g p
    induction p using B.cases with
    | h j n =>
      have z (g) : B.diagonalAction X.inducedAction g = LinearMap.id :=
        LinearMap.ext fun _ => AbelianGauge.invariantHomogeneous B (fun _ => force d _) _ g
      have v : C.ρ (B.con j * B.inc n) = C.ρ (B.con j) :=
        LinearMap.ext fun _ => by rw [RationalRep.mul,h]
      rw [z g, ← z j, v, ← reassociate_swapMatrix, y.property]

  obtain ⟨t, e⟩ := l
  exact ⟨t, Subtype.ext ((reassociate B X V).injective ((reassociate_tensorAction t).trans e))⟩

lemma trivialAction_d (d : TrivialAction X) (a) :
    (ceDifferential B X).d a = 0 :=
  AbelianGauge.ce_d B X.compatibleAction_coordinateRing.compatibleAction (fun _ => force d _)
    (fun _ => rfl) _

lemma trivialAction_d_page (d : TrivialAction X) (h : TrivialOnKernel B C) (k : ZeroDifferential C)
    (x) :
    (B.ce C.fit).d x = 0 := by
  refine AbelianGauge.ce_d B C.fit (fun n t => X.evalTensor_ext fun v => ?_) k.diff x
  rw [C.eval_gauge, d, h]

def basisEquiv (D : Cochain) (h : ∀ v, D.d v = 0) :
    D ≃ₗ[ℂ] Morita.Cohomology D :=
  LinearEquiv.ofBijective
    { toFun := fun v => D.cl v (h v)
      map_add' := fun _ _ => D.cl_add _ _
      map_smul' := fun _ _ => D.cl_smul _ _ }
    ⟨fun x y e => by
      obtain ⟨a, t⟩ := (D.cl_eq (h x) (h y)).mp e
      exact sub_eq_zero.mp (t.symm.trans (h a)), fun y => by
      obtain ⟨a, -, rfl⟩ := D.surj y; exact ⟨a, rfl⟩⟩

lemma constantCycle_roll (d : TrivialAction X) (h : TrivialOnKernel B C) (k : ZeroDifferential C)
    {I : Type} (b : Module.Basis I ℂ (FixedVectors C)) {w : I → Degree}
    (m : ∀ i, (b i).val ∈ C.L.component (w i)) :
    Morita.DerivedBasis (coefficientModule B C) w (fun i => constantCycle B k (b i)) := by
  apply roll_of_directSumBasis _ (fun i => constantCycle_grade k (b i) (m i))
  let r :=
    LinearEquiv.ofBijective (tensorAction B C) ⟨tensorAction_injective, tensorAction_surjective d h⟩
  let e := basisEquiv (ceAlgebra B X).complex (trivialAction_d d)
  let p := basisEquiv ((coefficientModule B C).c () ()) (trivialAction_d_page d h k)
  refine (DirectSumBasis.basisRight (X := CESections B X) b).via (Equiv.refl _) e
    (r.trans p) ?_
  intro i a
  exact Cochain.cl_congr _ (tensorAction_tmul a (b i))

lemma hasInvariantBasis (d : TrivialAction X) : HasInvariantBasis B X := by
  intro V _ _ C g sg k
  let b := Module.Free.chooseBasis ℂ (FixedVectors C)
  exact ⟨_, fun i => constantSection C (b i), fun x => by
      simp only [constantSection_evaluateInvariant]
      exact b.linearIndependent.map' (FixedVectors C).subtype (LinearMap.ker_eq_bot.mpr
          (FixedVectors C).subtype_injective),
    constantCycle_roll d (single_trivialOnKernel B sg) k b (fun _ => pureDegree_mem sg _)⟩

end InvariantBasis

open OAI.RepresentationTheory.Graded.GL2Jet

lemma hasInvariantBasis_holonomyCover (s : Surface) (d : Bool) :
    HasInvariantBasis GL2Jet.split (holonomyCover s d).rove := by
  by_cases hs : s = .annulus
  · subst s
    refine (polynomialDescentAnnulus d).hasInvariantBasis (fun x => ?_)
      (InvariantBasis.hasInvariantBasis (fun _ _ => rfl))
    obtain ⟨p, k⟩ := orbitRepresentative_covers .annulus d x
    exact ⟨p, orbitMap .annulus d x, k⟩
  · refine (polynomialDescentPair s d hs).hasInvariantBasis (fun x => ?_)
      (InvariantBasis.hasInvariantBasis (fun _ _ => rfl))
    obtain ⟨p, k⟩ := orbitRepresentative_covers s d x
    exact ⟨p, orbitMap s d x, k⟩

lemma CoefficientFamilies.weightBounds (e : CoefficientFamilies) (L : Morita.FractionCalculus)
    (h : e.Band) :
    e.layers.WeightBounds :=
  e.weightBounds_of_respectsLowerBound L (fun s => HasInvariantBasis.respectsLowerBound
      (hasInvariantBasis_holonomyCover s false)) h

namespace TrivialActionBasis
open InvariantBasis

lemma graded_basis {V : Type} [AddCommGroup V] [Module ℂ V] (L : Grading ℂ V) :
    ∃ (I : Type) (b : Module.Basis I ℂ V) (w : I → Degree), ∀ i, b i ∈ L.component (w i) := by
  obtain ⟨s,k,e,h⟩ := exists_linearIndependent ℂ {v | ∃ g, v ∈ L.component g}
  have t : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe, e]
    intro v hv; clear hv
    induction v using L.induction with
    | H _ _ m => exact Submodule.subset_span ⟨_,m⟩
    | A _ _ a b => exact Submodule.add_mem _ a b
  let b := Module.Basis.mk h t
  have m (i) : ∃ g, b i ∈ L.component g := by
    simpa [b] using k i.property
  choose w u using m
  exact ⟨_, b, w, u⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {X : ParameterSpace DilationGroup.unit} {C : DifferentialFamily X V}

def fixedVectorEquiv (C : DifferentialFamily X V) : V ≃ₗ[ℂ] FixedVectors C :=
  (LinearEquiv.ofBijective (FixedVectors C).subtype
    ⟨(FixedVectors C).subtype_injective, fun v => ⟨⟨v, fun _ => C.ρ.one v⟩, rfl⟩⟩).symm

lemma fixedVectorEquiv_val (C : DifferentialFamily X V) (v : V) : (fixedVectorEquiv C v).val = v :=
  (fixedVectorEquiv C).symm_apply_apply v

def constantSection (C : DifferentialFamily X V) : V →ₗ[ℂ] Invariants C :=
  InvariantBasis.constantSection C ∘ₗ (fixedVectorEquiv C).toLinearMap

lemma constantSection_evaluateInvariant (C : DifferentialFamily X V) (x v) :
    evaluateInvariant C x (TrivialActionBasis.constantSection C v) = v :=
  (InvariantBasis.constantSection_evaluateInvariant x (fixedVectorEquiv C v)).trans
    (fixedVectorEquiv_val C v)

def constantCycle (k : ZeroDifferential C) :
    V →ₗ[ℂ] (coefficientModule SemidirectProduct.unit C).cohomology () () :=
  k.cycle SemidirectProduct.unit ∘ₗ TrivialActionBasis.constantSection C

lemma roll (k : ZeroDifferential C) :
    ∃ (I : Type) (b : Module.Basis I ℂ V) (w : I → Degree),
      Morita.DerivedBasis (coefficientModule SemidirectProduct.unit C) w
        (fun i => TrivialActionBasis.constantCycle k (b i)) := by
  obtain ⟨I, b, w, t⟩ := graded_basis C.L
  have m (i) : (b.map (fixedVectorEquiv C) i).val ∈ C.L.component (w i) := by
    simpa [fixedVectorEquiv_val] using t i
  exact ⟨I, b, w, by
    simpa only [Module.Basis.map_apply] using!
      constantCycle_roll (B := SemidirectProduct.unit) (fun _ => X.act_one)
        (fun _ => C.ρ.one) k (b.map (fixedVectorEquiv C)) m⟩

lemma respectsLowerBound (X : ParameterSpace DilationGroup.unit) :
    RespectsLowerBound SemidirectProduct.unit X :=
  HasInvariantBasis.respectsLowerBound (hasInvariantBasis (fun _ => X.act_one))

variable (M : Morita.RightModule (ceAlgebra SemidirectProduct.unit X))

lemma extraction (k : ZeroDifferential C) (l : V →ₗ[ℂ] ℂ) :
    ∃ p : Morita.Cohomology (barComplex SemidirectProduct.unit C M) →ₗ[ℂ] M.cohomology () (),
      ∀ x v, p (x ⋈ TrivialActionBasis.constantCycle k v) = l v • x := by
  obtain ⟨I, b, w, r⟩ := roll k
  have h := tester_directSumBasis r M
  let p := Finsupp.lsum ℂ (fun i => l (b i) • LinearMap.id) ∘ₗ h.equiv.symm.toLinearMap
  refine ⟨p, fun x => ?_⟩
  suffices e : p ∘ₗ Morita.barPairing x ∘ₗ TrivialActionBasis.constantCycle k = l.smulRight x from
    LinearMap.congr_fun e
  refine b.ext fun i => ?_
  have z : h.equiv.symm (x ⋈ TrivialActionBasis.constantCycle k (b i)) = Finsupp.single i x :=
    h.equiv.symm_apply_eq.mpr (h.equiv_single i x).symm
  change Finsupp.lsum ℂ _ (h.equiv.symm _) = l (b i) • x
  rw [LinearMap.comp_apply, z, Finsupp.lsum_single]; rfl

end TrivialActionBasis

end JetCharts

end

end OAI.Geometry.ExoticSphere
