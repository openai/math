import OAI.CategoryTheory.BigradedDG.Morita.BimoduleFractions
import OAI.CategoryTheory.FilteredDG.ColumnModule
import OAI.CategoryTheory.FilteredDG.TensorComparison
import OAI.Geometry.ExoticSphere.BigradedTrace.HandleComparison
import OAI.Geometry.ExoticSphere.Jet.HandleParameters

/-!
Localization transports the filtered joint handle estimate from the classical model to the pointed
module.
-/

/-! `MarkedClass` calculus for localization. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Jet.Handles.FilteredEstimate
open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.BigradedDG.Morita.Pointed Function

variable {A B C D : Morita.DGAlgebra}

def graphClass (f : Morita.AlgebraMorphism A B) : MarkedClass A B :=
  f.pointedBimodule.toPointedAlgebraHom

def adjointClass (f : Morita.AlgebraMorphism A B) : MarkedClass B A :=
  f.rightAdjointData.pointedBimodule.toPointedAlgebraHom

lemma graphClass_comp (f : Morita.AlgebraMorphism A B) (g : Morita.AlgebraMorphism B C) :
    FilteredEstimate.graphClass (f.compose g) = FilteredEstimate.graphClass f ⋈ₘ
      FilteredEstimate.graphClass g := rfl

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.QuasiFunctor.rightAdjointData

lemma graphClass_path {f g : Morita.AlgebraMorphism A B} (p : Nonempty (f.MarkedIso g)) :
    FilteredEstimate.graphClass f = FilteredEstimate.graphClass g := MarkedClass.eq_of
      (p.some.pointedBimodule ())

lemma adjointClass_right {f : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint f) :
    FilteredEstimate.adjointClass f = r.pointedBimodule.toPointedAlgebraHom :=
  (PointedFunctor.rightAdjoint_pointedFunctor f.rightAdjointData ()).symm.trans
    (PointedFunctor.rightAdjoint_pointedFunctor r ())

lemma base_change {f : Morita.AlgebraMorphism A B} {l : Morita.AlgebraMorphism A C}
    {m : Morita.AlgebraMorphism B D} {g : Morita.AlgebraMorphism C D}
    (h : Morita.BaseChangeSquare f l m g) :
    FilteredEstimate.adjointClass l ⋈ₘ FilteredEstimate.graphClass f =
      FilteredEstimate.graphClass g ⋈ₘ FilteredEstimate.adjointClass m := by
  obtain ⟨r, q, -, -, ⟨e⟩⟩ := h.horizontal
  rw [adjointClass_right r, adjointClass_right q]
  exact MarkedClass.eq_of e

lemma cancel_graphClass (localization : Morita.FractionCalculus) {f : Morita.AlgebraMorphism A B}
    {S} (h : Morita.IsLocalization S f) {x y : MarkedClass B C}
    (e : FilteredEstimate.graphClass f ⋈ₘ x = FilteredEstimate.graphClass f ⋈ₘ y) : x = y := by
  have eq :
      FilteredEstimate.adjointClass f ⋈ₘ FilteredEstimate.graphClass f = MarkedClass.unit B := by
    have w := h.counit_eq_id localization ()
    rw [PointedFunctor.rightAdjoint_pointedFunctor f.rightAdjointData] at w
    exact w
  have both := congrArg (fun z => FilteredEstimate.adjointClass f ⋈ₘ z) e
  simpa only [← MarkedClass.assoc, eq, MarkedClass.unit_compose] using both

abbrev LocalizedLeft (S : Set (Morita.AlgebraCohomology A)) (x y : MarkedClass A B) :=
  KernelClass.LocalizesLeft (X := alg A) (Y := alg B) (Morita.generatedFamilies S) x y

namespace LocalizedLeft
variable {S : Set (Morita.AlgebraCohomology A)} {x y z : MarkedClass A B}

lemma prepend {f : Morita.AlgebraMorphism C A} {T : Set (Morita.AlgebraCohomology C)}
    (d : f.ring '' T = S) (h : LocalizedLeft S x y) :
    LocalizedLeft T (FilteredEstimate.graphClass f ⋈ₘ x) (FilteredEstimate.graphClass f ⋈ₘ y) := by
  have den : f.MatchesDenominators (Morita.generatedFamilies T) (Morita.generatedFamilies S) := by
    intro i; cases i
    rw [← d, ← Morita.TensorFractions.push_generatedFamilies, Set.image_image]
    rfl
  exact KernelClass.LocalizesLeft.prepend h den

lemma pt {P Q : Morita.PointedBimodule A B () ()} (f : Morita.PointedMap P Q)
    (h : Morita.FractionCriterion S (fun s z => s.val ▷ z) (fun s z => s.val ▷ z)
      (fun z : P.bimodule.cohomology () () => f.map.cohomMap z)) :
    LocalizedLeft S P.toPointedAlgebraHom Q.toPointedAlgebraHom := by
  refine KernelClass.localizesLeft_iff.mpr ⟨f, ?_⟩
  rintro ⟨⟩ ⟨⟩
  constructor
  · intro s hs
    change s () ∈ Submonoid.closure S at hs
    change Bijective fun z : Q.bimodule.cohomology () () => (s ()).val ▷ z
    generalize s () = u at *
    induction hs using Submonoid.closure_induction with
    | mem u hu => exact h.action_bijective u hu
    | one =>
        change Bijective fun z : Q.bimodule.cohomology () () => A.one () ▷ z
        simp only [Morita.one_leftAction]; exact bijective_id
    | mul u v _ _ a b =>
        change Bijective fun z : Q.bimodule.cohomology () () => (u.val ⋄ v.val) ▷ z
        simp only [Morita.leftAction_assoc]
        exact a.comp b
  · intro x hx
    obtain ⟨s, hs, e⟩ := h.kernel_torsion x hx
    exact ⟨fun _ => s, Submonoid.subset_closure hs, e⟩
  · intro y
    obtain ⟨s, hs, e⟩ := h.clearsDenominators y
    exact ⟨fun _ => s, Submonoid.subset_closure hs, e⟩

lemma unique (h : LocalizedLeft S x y) (k : LocalizedLeft S y z) : y = z := by
  induction x using MarkedClass.ind with | mk X =>
  induction y using MarkedClass.ind with | mk Y =>
  induction z using MarkedClass.ind with | mk Z =>
  obtain ⟨p, hp⟩ := KernelClass.localizesLeft_iff.mp h
  obtain ⟨q, hq⟩ := KernelClass.localizesLeft_iff.mp k
  have bij (i j : Unit) : Bijective (q.map.cohomMap (i := i) (j := j)) :=
    ((hq i j).bijective_iff_units (map_sub _) (fun _ => map_zero _)
      (fun _ _ _ => q.map.leftAction ..)).2 (hp i j).action_bijective
  exact MarkedClass.eq_of ⟨q.map.upgrade bij, by rw [Morita.Zigzag.upgrade_cohomMap, q.map_point]⟩

variable {l : Morita.AlgebraMorphism A C}

lemma iff_adjointClass (localization : Morita.FractionCalculus)
    (hl : Morita.IsLocalization (Morita.generatedFamilies S) l) {w : MarkedClass C B} :
    LocalizedLeft S x (FilteredEstimate.graphClass l ⋈ₘ w) ↔ FilteredEstimate.adjointClass l ⋈ₘ x =
      w := by
  have h :=
    (localization.bimoduleFractions hl).localizationL_iff (i := ()) (Y := alg B) (c := x) (d := w)
  rw [PointedFunctor.rightAdjoint_pointedFunctor l.rightAdjointData] at h
  exact h

/-- The localization extended-and-restricted agrees with the mixed-fractions target, as a
pointed module. -/
lemma restrict_extend (localization : Morita.FractionCalculus)
    (hl : Morita.IsLocalization (Morita.generatedFamilies S) l) (h : LocalizedLeft S x y) :
    FilteredEstimate.graphClass l ⋈ₘ FilteredEstimate.adjointClass l ⋈ₘ x = y := by
  have e : y = FilteredEstimate.graphClass l ⋈ₘ FilteredEstimate.adjointClass l ⋈ₘ y :=
    unique h ((iff_adjointClass localization hl).mpr rfl)
  have k : FilteredEstimate.adjointClass l ⋈ₘ x = FilteredEstimate.adjointClass l ⋈ₘ y :=
    (iff_adjointClass localization hl).mp (e ▸ h)
  rw [k]
  exact e.symm

/-- In a two-step localization we can recognize even the restriction to the intermediate ring. -/
lemma aligned_extension (localization : Morita.FractionCalculus) (f : Morita.AlgebraMorphism A D)
    (g : Morita.AlgebraMorphism D C) {T}
    (hf : Morita.IsLocalization T f) (hfg : Morita.IsLocalization (Morita.generatedFamilies S)
        (f.compose g))
    {y : MarkedClass D B} (h : LocalizedLeft S x (FilteredEstimate.graphClass f ⋈ₘ y)) :
    y = FilteredEstimate.graphClass g ⋈ₘ FilteredEstimate.adjointClass (f.compose g) ⋈ₘ x := by
  apply cancel_graphClass localization hf
  rw [← MarkedClass.assoc, ← FilteredEstimate.graphClass_comp]
  exact (restrict_extend localization hfg h).symm

end LocalizedLeft

end Jet.Handles.FilteredEstimate

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Jet.Handles.FilteredEstimate
open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.tensorFamily Morita.tensorMapFamily
  Morita.includeFactor Morita.includeLeft Morita.includeRight

/-! ## Intrinsic parameters -/

namespace Rephase
open Function

variable {E : Morita.DGAlgebra} (b : SlotEstimate E)

abbrev inclusion : Morita.CohomologyMap (b.parameters.homComplex () ()) (E.homComplex () ()) :=
  b.slotMap.mapCohomology

lemma delta_eq_zero (g : Degree) {x : b.parameters.cohomHom () ()} (h : Morita.Homogeneous g x)
    (ne : x ≠ 0) :
    totalDegree g = 0 := by
  obtain ⟨n, rfl⟩ := b.mild.supported h ne
  change _*n+_*n = 0
  omega

lemma inclusion_injective : Injective (inclusion b) := by
  apply (inclusion b).toLinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let X := (b.parameters.homComplex () ()).coh.cx.toGrading
  let Y := (E.homComplex () ()).coh.cx.toGrading
  apply X.induction_proj (· = 0) rfl (fun x y hx hy => by rw [hx, hy, add_zero])
  intro g
  by_contra ne
  have gr : Morita.Homogeneous g (X.proj g x) := X.mem_component.mpr (X.proj_idempotent ..)
  apply ne
  apply b.control.inj (by rw [delta_eq_zero b g gr ne];decide) gr
  exact (X.map_proj Y (inclusion b).toLinearMap (fun _ _ => (inclusion b).map_degree) g x).trans
    (by rw [hx, map_zero])

lemma lift_exists (f : Morita.CohomologyMap (E.homComplex () ()) (E.homComplex () ()))
    (x : b.parameters.cohomHom () ()) :
    ∃ y, inclusion b y = f (inclusion b x) := by
  induction x using (b.parameters.homComplex () ()).coh.cx.toGrading.induction with
  | A x y ih jh =>
    obtain ⟨x', hx⟩ := ih
    obtain ⟨y', hy⟩ := jh
    exact ⟨x'+y', by simp [hx, hy]⟩
  | H g x hx =>
    by_cases h : x = 0
    · exact ⟨0, by simp [h]⟩
    exact (b.control.surj (by rw [delta_eq_zero b g hx h];decide)
      (f.map_degree ((inclusion b).map_degree hx))).imp fun _ a => a.2

variable (f : Morita.CohomologyMap (E.homComplex () ()) (E.homComplex () ()))

def restrictAction :
    Morita.CohomologyMap (b.parameters.homComplex () ()) (b.parameters.homComplex () ()) where
  toFun x := (lift_exists b f x).choose
  map_add' x y := by
    apply inclusion_injective
    rw [(lift_exists b f _).choose_spec, map_add, map_add, map_add,
      (lift_exists b f _).choose_spec, (lift_exists b f _).choose_spec]
  map_smul' r x := by
    apply inclusion_injective
    rw [(lift_exists b f _).choose_spec, map_smul, map_smul, map_smul,
        (lift_exists b f _).choose_spec]
    rfl
  graded := by
    intro g x hx
    apply (inclusion b).reflects_degree (inclusion_injective b)
    change Morita.Homogeneous g (inclusion b (lift_exists b f x).choose)
    rw [(lift_exists b f _).choose_spec]
    exact f.map_degree ((inclusion b).map_degree hx)

lemma restrictAction_ok (x : b.parameters.cohomHom () ()) :
    inclusion b (restrictAction b f x) = f (inclusion b x) :=
  (lift_exists b f x).choose_spec

lemma restrictAction_bijective (bf : Bijective f) : Bijective (restrictAction b f) := by
  constructor
  · intro x y e
    exact inclusion_injective b (bf.injective (by rw [← restrictAction_ok, ← restrictAction_ok, e]))
  · intro x
    refine ⟨restrictAction b (f.inv bf) x, inclusion_injective b ?_⟩
    rw [restrictAction_ok, restrictAction_ok, Morita.CohomologyMap.apply_inv]

def opp : Morita.CohomologyMap (E.homComplex () ()) (E.op.homComplex () ()) :=
  Morita.CohomologyMap.id _

lemma turn_inclusion (x y : b.parameters.cohomHom () ()) :
    opp (inclusion b y) ⋄ opp (inclusion b x)
      = opp (inclusion b x ⋄ inclusion b y) := by
  induction x using (b.parameters.homComplex () ()).coh.cx.toGrading.induction with
  | A x x' ih jh => simp [ih,jh]
  | H g x hx =>
    by_cases nx : x = 0
    · simp [nx]
    induction y using (b.parameters.homComplex () ()).coh.cx.toGrading.induction with
    | A y y' ih jh => simp [ih,jh]
    | H h y hy =>
      have eq :=
        (E.compPair () () ()).braided_H ((inclusion b).map_degree hx) ((inclusion b).map_degree hy)
      have : koszulSign g h = 1 := by
        obtain ⟨n, rfl⟩ := b.mild.supported hx nx
        change (-1 : ℂ) ^ ((-2*n)*h.1) = 1
        rw [zpow_mul, zpow_mul]
        norm_num
      rw [this, one_smul] at eq
      exact eq

lemma descend (L : Morita.AntidiagonalMorphismClassification) (bf : Bijective f)
    (unit : f (E.one ()) = E.one ())
    (prod : ∀ x y, restrictAction b f (x ⋄ y) = restrictAction b f x ⋄ restrictAction b f y) :
    ∃ s : Morita.AlgebraMorphism b.parameters b.parameters, s.FullyFaithful ∧ ∀ x,
      inclusion b (s.mapCohomology x) = f (inclusion b x) := by
  have one : restrictAction b f (b.parameters.one ()) = b.parameters.one () := by
    apply inclusion_injective
    rw [restrictAction_ok]
    change f (b.slotMap.mapCohomology (b.parameters.one ())) = b.slotMap.mapCohomology
      (b.parameters.one ())
    rw [Morita.QuasiFunctor.mapCohomology_one]
    exact unit
  let a : Morita.AlgebraCohomology b.parameters →ₐ[ℂ] Morita.AlgebraCohomology b.parameters :=
    AlgHom.ofLinearMap (restrictAction b f).toLinearMap one prod
  obtain ⟨s, hs⟩ := (L b.mild b.mild.vanishesBelow).2 a (fun _ _ => (restrictAction b f).map_degree)
  have e : (s.mapCohomology (i := ()) (i' := ())) = restrictAction b f :=
    DFunLike.ext _ _ (fun x => DFunLike.congr_fun hs x)
  refine ⟨s, ?_, ?_⟩
  · rintro ⟨⟩ ⟨⟩
    rw [e]
    exact restrictAction_bijective _ _ bf
  intro x
  rw [e, restrictAction_ok]

lemma inclusion_mul (x y : b.parameters.cohomHom () ()) :
    inclusion b (x ⋄ y) = inclusion b x ⋄ inclusion b y :=
  b.slotMap.mapCohomology_mul x y

lemma positive (L : Morita.AntidiagonalMorphismClassification) (F : Morita.AlgebraMorphism E E)
    (hf : F.FullyFaithful) :
    ∃ s : Morita.AlgebraMorphism b.parameters b.parameters, s.FullyFaithful ∧ ∀ x :
      Morita.AlgebraCohomology b.parameters,
      b.slotMap.ring (s.ring x) = F.ring (b.slotMap.ring x) := by
  change ∃ s : Morita.AlgebraMorphism b.parameters b.parameters, s.FullyFaithful ∧ ∀ x,
    inclusion b (s.mapCohomology x) = F.mapCohomology (inclusion b x)
  apply descend b F.mapCohomology L (hf () ()) (F.mapCohomology_one ())
  intro x y
  apply inclusion_injective
  rw [restrictAction_ok, inclusion_mul, inclusion_mul, restrictAction_ok, restrictAction_ok]
  exact F.mapCohomology_mul _ _

lemma negative (L : Morita.AntidiagonalMorphismClassification) (F : Morita.AlgebraMorphism E.op E)
    (hf : F.FullyFaithful) :
    ∃ s : Morita.AlgebraMorphism b.parameters b.parameters, s.FullyFaithful ∧ ∀ x :
      Morita.AlgebraCohomology b.parameters,
      b.slotMap.ring (s.ring x) = F.ring (Morita.toEnd (b.slotMap.ring x).val) := by
  change ∃ s : Morita.AlgebraMorphism b.parameters b.parameters, s.FullyFaithful ∧ ∀ x,
    inclusion b (s.mapCohomology x) = (F.mapCohomology.comp opp) (inclusion b x)
  apply descend b (F.mapCohomology.comp opp) L (hf () ()) (F.mapCohomology_one ())
  intro x y
  have xy : x ⋄ y = y ⋄ x := b.mild.comm x y
  rw [xy]
  apply inclusion_injective
  rw [restrictAction_ok, inclusion_mul, inclusion_mul, restrictAction_ok, restrictAction_ok,
      Morita.CohomologyMap.comp_apply, ← turn_inclusion]
  exact F.mapCohomology_mul _ _

lemma exists_trace_preserving_turn (L : Morita.AntidiagonalMorphismClassification) {t}
    (g : BigradedTrace.CoordinateChange (E := E) t) (eq : b.mark = t) :
    ∃ s : Morita.AlgebraMorphism b.parameters b.parameters, s.FullyFaithful ∧
      s.ring b.generators.constantTerm = b.generators.constantTerm ∧ ∀ x,
      b.slotMap.ring (s.ring x) = g.f (b.slotMap.ring x) := by
  suffices ∃ s :
      Morita.AlgebraMorphism b.parameters b.parameters, s.FullyFaithful ∧ ∀ x,
        b.slotMap.ring (s.ring x) = g.f (b.slotMap.ring x) by
    obtain ⟨s, ff, h⟩ := this
    refine ⟨s, ff, inclusion_injective b ?_, h⟩
    change b.slotMap.ring (s.ring b.generators.constantTerm) =
      b.slotMap.ring b.generators.constantTerm
    rw [h]
    change g.f b.mark = b.mark
    rw [eq, g.same]
  rcases g.repr with ⟨F,ff,e⟩|⟨F,ff,e⟩
  · obtain ⟨s, h, k⟩ := positive b L F ff
    exact ⟨s, h, fun x => (k x).trans (e _)⟩
  · obtain ⟨s, h, k⟩ := negative b L F ff
    exact ⟨s, h, fun x => (k x).trans (e _)⟩

end Rephase

open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions JetCharts JetCharts.parameterAlgebra
  BigradedTrace Charge.Collar OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule

abbrev Nonnegative (A : Morita.DGAlgebra) := Morita.VanishesBelow (A.homComplex () ()) 0

lemma loc_nonnegative (localization : Morita.FractionCalculus) {A B : Morita.DGAlgebra}
    (d : Nonnegative A)
    {F : Morita.AlgebraMorphism A B} {S} (h : Morita.IsLocalization S F) : Nonnegative B :=
  ((h.relativeBound localization).vanishesBelow d () ()).of_inj
    (f := .atLeft (F.bimodule.pairRight ..) (F.degree_mark ())) (F.universal ..).injective

lemma both_nonnegative {A : Morita.DGAlgebra} (d : Nonnegative A) :
    Nonnegative (Morita.envelopingAlgebra A) :=
  CategoryTheory.FilteredDG.vanishesBelow_tensor d d

variable {c : SurfaceAlgebras} {a : c.Layers} {A E : Morita.DGAlgebra}
  {t : Morita.AlgebraCohomology E}

structure ClassicalComparison (s : HandleCharts a A) where
  nonnegative : Nonnegative (handleTensor c)
  target_nonnegative : Nonnegative A
  μ : Morita.AlgebraMorphism (Morita.envelopingAlgebra (handleTensor c)) (handleTensor c)
  left (x) : μ.ring ((Morita.includeLeft _ _).ring x) = x
  right (x : Morita.AlgebraCohomology (handleTensor c)) : μ.ring ((Morita.includeRight _ _).ring (Morita.toEnd x.val)) = x
  map : Morita.AlgebraMorphism (Morita.envelopingAlgebra (handleTensor c)) (Morita.envelopingAlgebra A)
  sends i k l n : map.ring (side i (legJet c k l n)) = side i (s.jetCoeff k l n)

variable {s : HandleCharts a A} {b : SlotEstimate E} {p : HandleCoefficient t A}

structure LocalizedComparison (d : ClassicalComparison s) (p : HandleCoefficient t A)
    (b : SlotEstimate E) (u : Morita.JetLocalization b.generators handleIndices) where
  via : Morita.AlgebraMorphism annularJets u.target
  raw : Morita.AlgebraMorphism annularJets (Morita.envelopingAlgebra (handleTensor c))
  baseChange : FreeBaseChange (handleDenominators c) (raw.compose d.μ) via
  align : FilteredEstimate.graphClass (Morita.tensorPowerMap (Fin 9) b.slotMap) ⋈ₘ p.coeff.toPointedAlgebraHom =
    FilteredEstimate.graphClass u.map ⋈ₘ FilteredEstimate.adjointClass via ⋈ₘ FilteredEstimate.graphClass raw ⋈ₘ FilteredEstimate.graphClass d.map ⋈ₘ Charge.Diagonal.diagonalClass A

namespace ClassicalComparison
variable (d : ClassicalComparison s)

lemma fold (i x) : d.μ.ring (side i x) = x := by
  unfold side
  split
  · exact d.right x
  · exact d.left x

include d in

lemma op_centralEven {x : Morita.AlgebraCohomology (handleTensor c)} (h : CentralAntidiagonal x) :
    CentralAntidiagonal (Morita.toEnd x.val : Morita.AlgebraCohomology (handleTensor c).op) := by
  let f := d.μ.ring.comp (Morita.includeRight _ _).ring
  have eq (x : Morita.AlgebraCohomology (handleTensor c)) : f (Morita.toEnd x.val) = x := d.right x
  have inj : Function.Injective f := by
    change Function.Injective (fun x : Morita.AlgebraCohomology (handleTensor c) => f
        (Morita.toEnd x.val))
    intro x y e
    exact (eq x).symm.trans (e.trans (eq y))
  refine ⟨h.degree, fun y => inj ?_⟩
  rw [map_mul, map_mul, eq]
  exact h.comm _

def PreservesVariables (o : LegOrdering) (w : Morita.AlgebraMorphism annularJets
      (Morita.envelopingAlgebra (handleTensor c))) :
    Prop :=
  ∀ k l n, w.ring ((jetCoordinate (o ⟨k, l⟩)).coefficient n) =
    side (o ⟨k, l⟩) (legJet c k l n)

include d in
lemma raw (evenSource : Morita.AntidiagonalMorphismClassification) (hs : c.Compatible)
    (o : LegOrdering) :
    ∃ w : Morita.AlgebraMorphism annularJets (Morita.envelopingAlgebra (handleTensor c)),
      PreservesVariables o w := by
  let y := fun i n => side i (legJet c (o.symm i).1 (o.symm i).2 n)
  obtain ⟨w, h⟩ := from_vars evenSource (both_nonnegative d.nonnegative) y
    (by
      intro i n
      unfold y side
      split
      · exact Morita.JetEvaluation.map_degree _ _ (gr_legJet c _ _ n)
      · exact Morita.JetEvaluation.map_degree _ _ (gr_legJet c _ _ n))
    (by
      intro i n
      unfold y side
      split
      · exact (d.op_centralEven (centralEven_legJet hs _ _ n)).includeRight _
      · exact (centralEven_legJet hs _ _ n).includeLeft _)
  exact ⟨w, fun k l n => by rw [h]; unfold y; rw [Equiv.symm_apply_apply]⟩

lemma legwise {o : LegOrdering} {w : Morita.AlgebraMorphism annularJets
      (Morita.envelopingAlgebra (handleTensor c))} (hw : PreservesVariables o w) :
    Legwise o (w.compose d.μ) := by
  intro k l n
  rw [Morita.comp_algebraMap, hw k l n, d.fold]

end ClassicalComparison

namespace Cross

variable {marks : ℕ → Morita.AlgebraCohomology E} (x : OrderedHandleLegs p marks a)

def VariableAgreement (b : SlotEstimate E) (r : LegLocalizations b) : Prop :=
  ∀ i n, b.slotMap.ring ((r.leg i).ring (annularParameter.coefficient n)) =
    (x.twist i).f (marks n)

variable (d : ClassicalComparison x.handleCharts) (m : JointLocalization p)
    {w : Morita.AlgebraMorphism annularJets (Morita.envelopingAlgebra (handleTensor c))}

/-- The mixed denominators are exactly order-zero parameters. -/
lemma denominators_eq (hw : ClassicalComparison.PreservesVariables x.order w) :
    (w.compose d.map).ring '' jointDenominators = m.parameterMap '' handleIndices := by
  rw [jointDenominators, Set.image_image]
  suffices (w.compose d.map).ring.comp base = m.parameterMap by rw [← this]; rfl
  apply MvPolynomial.algHom_ext
  intro i
  obtain ⟨⟨k, l⟩, rfl⟩ := x.order.surjective i
  rw [AlgHom.comp_apply, Morita.comp_algebraMap, base_X, Morita.JetEvaluation.constantTerm,
      hw k l 0,
    d.sends, x.base, m.parameterMap_X]

variable {r : LegLocalizations b} (g : ProductLocalization r)

/-- The two ways of computing the action of *all* the parameters on localized coefficients agree
as arrows. -/
lemma square (localization : Morita.FractionCalculus)
    (evenSource : Morita.AntidiagonalMorphismClassification)
    (hw : ClassicalComparison.PreservesVariables x.order w) (ht : VariableAgreement x b r) :
    FilteredEstimate.graphClass ((w.compose d.map).compose m.envelopingMap) =
      FilteredEstimate.graphClass ((g.parameterMap.compose
            (Morita.tensorPowerMap _ b.slotMap)).compose p.jointAction) := by
  apply graphClass_path
  apply (evenSource (evenDiagonal _) (both_nonnegative
      (loc_nonnegative localization d.target_nonnegative (p.joint.endMap_isLocalization ())))).1
  apply hom_ext
  intro i n
  obtain ⟨⟨k, l⟩, rfl⟩ := x.order.surjective i
  rw [Morita.comp_algebraMap, Morita.comp_algebraMap, hw k l n, d.sends, m.parameterMap_apply]
  rw [Morita.comp_algebraMap, Morita.comp_algebraMap, g.sends, Morita.tensorPowerMap_include,
      ht _ n, ← Morita.comp_algebraMap,
    Morita.algebraMap_eq_of_equivalent (p.restrict_eq _).some]
  exact (x.leg k l n).symm

include m in

lemma left_localized (localization : Morita.FractionCalculus)
    (evenSource : Morita.AntidiagonalMorphismClassification)
    (hw : ClassicalComparison.PreservesVariables x.order w) (ht : VariableAgreement x b r) :
    LocalizedLeft jointDenominators
      (FilteredEstimate.graphClass w ⋈ₘ FilteredEstimate.graphClass d.map ⋈ₘ
          Charge.Diagonal.diagonalClass A)
      (FilteredEstimate.graphClass g.parameterMap ⋈ₘ FilteredEstimate.graphClass
          (Morita.tensorPowerMap (Fin 9) b.slotMap) ⋈ₘ p.coeff.toPointedAlgebraHom) := by
  have wet : LocalizedLeft (m.parameterMap '' handleIndices) (Charge.Diagonal.diagonalClass A)
      (FilteredEstimate.graphClass m.envelopingMap ⋈ₘ p.reg.module.toPointedAlgebraHom) := by
    obtain ⟨X, Y, e, e', f, h⟩ := m.fractions
    change Y.toPointedAlgebraHom = FilteredEstimate.graphClass m.envelopingMap ⋈ₘ _ at e'
    rw [← e, ← e']
    exact LocalizedLeft.pt f h
  have step := LocalizedLeft.prepend (denominators_eq x d m hw) wet
  rw [← MarkedClass.assoc, ← FilteredEstimate.graphClass_comp,
      square x d m g localization evenSource hw ht] at step
  simp only [FilteredEstimate.graphClass_comp, MarkedClass.assoc] at step
  exact step

include m in
lemma exists_comparison (localization : Morita.FractionCalculus)
    (evenSource : Morita.AntidiagonalMorphismClassification)
    (baseChange : Morita.LocalizationBaseChange)
    (hs : c.Compatible) (framedIsotopy_chain : c.LocalizedCalculations)
    (ht : VariableAgreement x b r) (u : Morita.JetLocalization b.generators handleIndices) :
    Nonempty (FilteredEstimate.LocalizedComparison d p b u) := by
  obtain ⟨w, hw⟩ := d.raw evenSource hs x.order
  obtain ⟨g⟩ := LegLocalizations.exists_product_localization evenSource r
  obtain ⟨S, -, h⟩ := g.loc
  obtain ⟨promo⟩ :=
    (d.legwise hw).exists_free_base_change localization evenSource baseChange hs framedIsotopy_chain (g.joint u)
  exact ⟨⟨_, w, promo, LocalizedLeft.aligned_extension localization g.parameterMap u.map h
    (g.joint u) (left_localized x d m g localization evenSource hw ht)⟩⟩

end Cross

open Skein.EnhancedSewing

variable {H : Morita.PerfectHulls} {b' : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b'} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {w : AnnularAction H b' pin}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {m : AnnularComparison a j pin} (score : m.LocalizedComparison)
    (slotCmp : JetBounds.LocalizedComparison w score.record)

lemma map_jet (n : ℕ) :
    slotCmp.slotEstimate.slotMap.ring (slotCmp.slotEstimate.generators.coefficient n) = post w m n := by
  change (score.record.localizedHolonomy.compose slotCmp.comparison).ring
    (score.record.parameterLocalization.map.ring (m.signal.generators.coefficient n)) = _
  rw [Morita.comp_algebraMap, ← Morita.comp_algebraMap score.record.parameterLocalization.map,
      Morita.algebraMap_eq_of_equivalent score.record.chart.some,
    Morita.comp_algebraMap, ← Morita.comp_algebraMap, Morita.algebraMap_eq_of_equivalent slotCmp.path.some, Morita.comp_algebraMap]
  have eq : m.signal.holonomy.ring (m.signal.generators.coefficient n)
      = (quasiFunctorClass m.comparison).algebraMap ((c.legSeries .annulus 0).coefficient n) := by
    change (representative m.annularMap).ring (annularParameter.coefficient n) = _
    rw [m.annularMap_seq, (Represents.representative m.comparison).ring]
    rfl
  rw [eq]
  rfl

lemma exists_localized_comparison (localization : Morita.FractionCalculus)
    (evenSource : Morita.AntidiagonalMorphismClassification)
    (baseChange : Morita.LocalizationBaseChange)
    {p : HandleCoefficient w.parameter A} (handleCmp : HandleComparison p m)
    (d : ClassicalComparison handleCmp.orderedHandleLegs.handleCharts)
    (u : Morita.JetLocalization slotCmp.slotEstimate.generators handleIndices) :
    Nonempty (FilteredEstimate.LocalizedComparison d p slotCmp.slotEstimate u) := by
  choose σ ff keep twists using
    fun i => Rephase.exists_trace_preserving_turn slotCmp.slotEstimate evenSource (handleCmp.orderedHandleLegs.twist i) slotCmp.slotEstimate_mark
  obtain ⟨r, legs⟩ := LegLocalizations.shift (b := slotCmp.slotEstimate)
    (representative score.parametersMap) score.localizes_parameters (fun _ => rfl) σ ff keep
  have ht : Cross.VariableAgreement handleCmp.orderedHandleLegs slotCmp.slotEstimate r := fun i n => by
    rw [legs, twists, map_jet]
  exact Cross.exists_comparison handleCmp.orderedHandleLegs d handleCmp.jointLocalization localization
    evenSource baseChange m.compatible score.calculations ht u

end Jet.Handles.FilteredEstimate

namespace Jet.Handles.FilteredEstimate
open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds BigradedTrace JetCharts
  Charge.Collar OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.tensorFamily Morita.tensorMapFamily
  Morita.includeFactor Morita.includeLeft Morita.includeRight
attribute [local irreducible] Morita.QuasiFunctor.rightAdjointData

variable {c : SurfaceAlgebras} {a : c.Layers} {A E B G : Morita.DGAlgebra}
  {t : Morita.AlgebraCohomology E}
variable {s : HandleCharts a A} {d : ClassicalComparison s}
variable {p : HandleCoefficient t A} {b : SlotEstimate E}

/-- `MarkedClass` of a free left module. -/
abbrev free (A : Morita.DGAlgebra) := (Morita.pointedCorepresentable A ()).toPointedAlgebraHom

structure FilteredBound (d : ClassicalComparison s) where
  layer : ℕ → ℕ → Morita.LeftModule (handleTensor c)
  layer_bound (p n r) : layerBound p n r → TensorBound (handleDenominators c) (layer p n) r
  comparison :
    MarkedClass.HasRefinement (FilteredEstimate.graphClass d.μ ⋈ₘ free (handleTensor c))
      (FilteredEstimate.graphClass d.map ⋈ₘ Charge.Diagonal.diagonalClass A)
      (fun p n => FilteredEstimate.graphClass d.μ ⋈ₘ (layer p n).zeroMark)

lemma graphClass_free (f : Morita.AlgebraMorphism A B) :
    FilteredEstimate.graphClass f ⋈ₘ free B = (f.markedColumn ()).toPointedAlgebraHom :=
  CategoryTheory.FilteredDG.tensor_repr_eq_column f

open OAI.CategoryTheory.BigradedDG.Morita.Pointed in
lemma adjointClass_free (f : Morita.AlgebraMorphism A B) :
    FilteredEstimate.adjointClass f ⋈ₘ free A = free B := by
  have h := (f.pointed ()).rightAdjoint_basepointEvaluation
  erw [PointedFunctor.rightAdjoint_pointedFunctor f.rightAdjointData,
      CategoryTheory.FilteredDG.class_corepresentable,
      CategoryTheory.FilteredDG.class_corepresentable] at h
  exact h

lemma bound_after_extension {S : Set (Morita.AlgebraCohomology A)} (f : Morita.AlgebraMorphism A B)
    (units : ∀ x ∈ S, IsUnit (f.ring x))
    {M : Morita.LeftModule A} {r} (tone : TensorBound S M r) :
    (FilteredEstimate.adjointClass f ⋈ₘ M.zeroMark).RelativeBound r := by
  rw [FilteredEstimate.adjointClass, Morita.Bimodule.zeroMark, ← MarkedClass.comp_eq,
      MarkedClass.relativeBound_iff]
  exact (tone.carry f.rightAdjointData).rel (by rintro _ ⟨x, hx, rfl⟩; exact units x hx)

/-- `Morita.DerivedBasis` test in terms of the chain-level insertion pairing. -/
structure HomogeneousBasis {I : Type} (deg : I → Degree) (X Y Z : Cochain)
    (p : Pairing X Y Z) (e : I → Morita.Cohomology Y) : Prop where
  independent (x : I → Morita.Cohomology X) (s : Finset I) :
    (∑ i ∈ s, p.H.e (x i) (e i)) = 0 → ∀ i ∈ s, x i = 0
  spans (g y) : Morita.Homogeneous g y →
    ∃ (s : Finset I) (x : I → Morita.Cohomology X),
      (∀ i, Morita.Homogeneous (g - deg i) (x i)) ∧ ∑ i ∈ s, p.H.e (x i) (e i) = y

def HasHomogeneousBasis {I : Type} (A : Morita.DGAlgebra) (deg : I → Degree)
    (L : CategoryTheory.BigradedDG.LeftModule A.semicategory)
    (e : I → Morita.Cohomology (L.C ())) : Prop :=
  (∀ i, Morita.Homogeneous (deg i) (e i)) ∧
    ∀ T : Morita.RightModule A, HomogeneousBasis deg _ _ _ (((T.underlying.right ()).barData L).at0
        ()) e

lemma basis_iff {I : Type} (M : Morita.Bimodule A B) (deg : I → Degree)
    (e : I → M.cohomology () ()) :
    Morita.DerivedBasis M deg e ↔ HasHomogeneousBasis A deg (M.underlying.left ()) e :=
  ⟨fun h => ⟨h.degree, fun T => ⟨h.independent T, h.spans T⟩⟩,
   fun ⟨g, b⟩ => ⟨g, fun T => (b T).independent, fun T => (b T).spans⟩⟩

lemma basis_representable {I : Type} {F : Morita.AlgebraMorphism A B} {deg : I → Degree}
    {e : I → F.bimodule.cohomology () ()} (h : Morita.DerivedBasis F.bimodule deg e) :
    Morita.DerivedBasis (F.markedColumn ()).bimodule deg e :=
  (basis_iff (F.markedColumn ()).bimodule deg e).mpr ((basis_iff F.bimodule deg e).mp h)

namespace FreeBaseChange
variable {f : Morita.AlgebraMorphism A B} {j : Morita.AlgebraMorphism A G} {S}
    (z : FreeBaseChange S f j)

abbrev classical : Morita.PointedLeftModule G () := z.extension.markedColumn ()

abbrev entry (i : HandleLabels) : z.classical.bimodule.cohomology () () :=
  z.extension.mark () ◁ (z.basis i).val

lemma identity :
    z.entry (fun _ => (false, false)) = z.classical.point := by
  rw [entry, z.unit_eq_basis]
  exact Morita.rightAction_one _

lemma basis_classical : Morita.DerivedBasis z.classical.bimodule (fun _ => 0) z.entry :=
  basis_representable z.free.basis

lemma rel : (FilteredEstimate.graphClass z.extension).RelativeBound 0 := by
  rw [FilteredEstimate.graphClass, MarkedClass.relativeBound_iff]
  exact ((z.extension.markedColumn_cofiberBound () 0).mp
    (z.free.cofiberBound _ z.unit_eq_basis rfl _ (fun _ _ => le_refl 0))).relativeBound

lemma classical_eq :
    FilteredEstimate.adjointClass j ⋈ₘ FilteredEstimate.graphClass f ⋈ₘ FilteredEstimate.free B =
      z.classical.toPointedAlgebraHom := by
  rw [← MarkedClass.assoc, base_change z.beck_chevalley, MarkedClass.assoc, adjointClass_free]
  exact graphClass_free z.extension

include z in
lemma bound_under_base_change {M : Morita.LeftModule B} {r} (tone : TensorBound S M r) :
    (FilteredEstimate.adjointClass j ⋈ₘ FilteredEstimate.graphClass f ⋈ₘ M.zeroMark).RelativeBound
      r := by
  rw [← MarkedClass.assoc, base_change z.beck_chevalley, MarkedClass.assoc]
  simpa only [zero_add] using z.rel.compose (bound_after_extension z.localization z.units tone)

end FreeBaseChange

namespace LocalizedComparison

variable {u : Morita.JetLocalization b.generators handleIndices}
  (l : FilteredEstimate.LocalizedComparison d p b u)

abbrev localized : MarkedClass u.target OAI.CategoryTheory.BigradedDG.Morita.scalarAlgebra :=
  FilteredEstimate.adjointClass l.via ⋈ₘ FilteredEstimate.graphClass l.raw ⋈ₘ
    FilteredEstimate.graphClass d.map ⋈ₘ Charge.Diagonal.diagonalClass A

def moduleLift : u.ModuleLift b.slotMap p.coeff where
  lifted := l.localized.rep
  restrict_eq := by
    apply MarkedClass.eq_iff.mp
    rw [MarkedClass.comp_eq, MarkedClass.comp_eq, MarkedClass.rep_eq]
    exact l.align

lemma filtered (r : FilteredBound d) :
    MarkedClass.HasRefinement l.baseChange.classical.toPointedAlgebraHom
      l.moduleLift.lifted.toPointedAlgebraHom
      (fun p n => FilteredEstimate.adjointClass l.via ⋈ₘ FilteredEstimate.graphClass
          (l.raw.compose d.μ) ⋈ₘ (r.layer p n).zeroMark) := by
  rw [← l.baseChange.classical_eq,
    show l.moduleLift.lifted.toPointedAlgebraHom = l.localized from l.localized.rep_eq]
  simp only [FilteredEstimate.graphClass_comp, MarkedClass.assoc]
  exact (r.comparison.prepend _).prepend _

lemma exists_filtration (r : FilteredBound d) :
    ∃ v : Morita.PointedFiltration l.baseChange.classical l.moduleLift.lifted,
      RelativeLayerBounds v := by
  obtain ⟨v, h⟩ := (l.filtered r).refinementData
  refine ⟨v, fun p n i hi => ?_⟩
  rw [← MarkedClass.relativeBound_zero, h]
  exact l.baseChange.bound_under_base_change (r.layer_bound p n i hi)

attribute [local irreducible] SlotEstimate.parameterRing

lemma estimate_of_layer_bounds (r : FilteredBound d)
    (jetLoc : Morita.JetLocalizations) (l : FilteredEstimate.LocalizedComparison d p b
        (b.parameterRing jetLoc handleIndices)) :
    Nonempty (HandleChart b jetLoc p) := by
  obtain ⟨v, h⟩ := l.exists_filtration r
  exact ⟨⟨l.moduleLift, l.baseChange.classical, l.baseChange.entry, l.baseChange.identity,
    l.baseChange.basis_classical, v, h⟩⟩

end LocalizedComparison

end Jet.Handles.FilteredEstimate

end

end OAI.Geometry.ExoticSphere
