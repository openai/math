import OAI.Geometry.ExoticSphere.Width.JointCap
import OAI.Geometry.ExoticSphere.Width.TubeActions

/-!
Realize the page series in the double centralizer of the operators on the localized cap. Compare the
resulting actions along the matched tubes.
-/

/-!
## `FrickeAction` from an operator calculation

Take the double centralizer as scalar algebra.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Width.CapAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Sweep

section

variable {A B : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]

private lemma exists_series_of_bounded {t : TraceVariable → ℤ → A}
    (pole : ∃ n, ∀ s i, n < i → t s i = 0) :
    ∃ u : TraceVariable → Algebra.LaurentSeriesAtInfinity A, t = fun s i => u s i := by
  obtain ⟨n, h⟩ := pole
  exact ⟨fun s => ⟨t s, n, fun _ hi => h _ _ hi⟩, rfl⟩

private lemma series_cubic {t : TraceVariable → Algebra.LaurentSeriesAtInfinity A}
    (h : FrickeRelations fun s i => t s i) : PageSeries.CubicIdentities t where
  p_inverse := Algebra.LaurentSeriesAtInfinity.ext (congrFun h.punit)
  q_inverse := Algebra.LaurentSeriesAtInfinity.ext (congrFun h.qunit)
  a_sq := Algebra.LaurentSeriesAtInfinity.ext (congrFun h.asq)
  b_sq := Algebra.LaurentSeriesAtInfinity.ext (congrFun h.bsq)
  d_sq := Algebra.LaurentSeriesAtInfinity.ext (congrFun h.dsq)
  eqn := by
    rw [← map_ofNat (Algebra.LaurentSeriesAtInfinity.const (A := A))]
    exact Algebra.LaurentSeriesAtInfinity.ext (congrFun h.fricke)

private lemma reflect_cubic (f : A →ₐ[ℂ] B) (hf : Function.Injective f)
    {t : TraceVariable → ℤ → A} (h : FrickeRelations (fun s i => f (t s i))) :
    FrickeRelations t := by
  obtain ⟨n, g⟩ := h.boundedAbove
  obtain ⟨u, rfl⟩ :=
    exists_series_of_bounded (t := t) ⟨n, fun s i hi => hf ((g _ _ hi).trans (map_zero _).symm)⟩
  exact ((PageSeries.CubicIdentities.iff f hf (fun s => Eq.refl
          (Algebra.LaurentSeriesAtInfinity.mapAlg f (u s)))).mpr
    (series_cubic h)).to_cubic

private lemma push_cubic (f : A →ₐ[ℂ] B)
    {t : TraceVariable → ℤ → A} (h : FrickeRelations t) :
    FrickeRelations (fun s i => f (t s i)) := by
  obtain ⟨u, rfl⟩ := exists_series_of_bounded h.boundedAbove
  have c := series_cubic h
  apply PageSeries.CubicIdentities.to_cubic (t := fun s => Algebra.LaurentSeriesAtInfinity.mapAlg f
      (u s))
  constructor
  · rw [← map_mul, c.p_inverse, Algebra.LaurentSeriesAtInfinity.mapAlg_eq, ← map_pow]
    exact Algebra.LaurentSeriesAtInfinity.mapAlg_single ..
  · rw [← map_mul, c.q_inverse, Algebra.LaurentSeriesAtInfinity.mapAlg_eq, ← map_pow]
    exact Algebra.LaurentSeriesAtInfinity.mapAlg_single ..
  · rw [← map_mul, ← map_mul, c.a_sq]
  · rw [← map_mul, ← map_mul, c.b_sq]
  · rw [← map_mul, c.d_sq]
  · simpa only [map_add, map_mul, map_sub, map_ofNat] using congrArg
      (Algebra.LaurentSeriesAtInfinity.mapAlg f) c.eqn

lemma push_square (f : A →ₐ[ℂ] B)
    {g : CoefficientMap A} (h : SatisfiesFricke g) : SatisfiesFricke (f.comp g) :=
  fun r => push_cubic f (h r)

lemma reflect_square (f : A →ₐ[ℂ] B) (hf : Function.Injective f)
    {g : CoefficientMap A} (h : SatisfiesFricke (f.comp g)) : SatisfiesFricke g :=
  fun r => reflect_cubic f hf (h r)

private def bicommutant (S : Set A) : Subalgebra ℂ A :=
  Subalgebra.centralizer ℂ S.centralizer

private lemma enters (S : Set A) {x} (h : x ∈ S) : x ∈ bicommutant S :=
  Set.subset_centralizer_centralizer h

private lemma commutes {S : Set A} (h : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    IsMulCommutative (bicommutant S) :=
  ⟨⟨fun x y => Subtype.ext (y.2 x (fun _ hz => x.2 _ (fun _ hw => h _ hw _ hz)))⟩⟩

private lemma unit {S : Set A} (x : bicommutant S) (h : IsUnit (x : A)) :
    IsUnit x :=
  isUnit_iff_exists.mpr
    ⟨⟨↑(h.unit⁻¹), fun y hy => Commute.units_inv_right (u := h.unit) (x.2 y hy)⟩,
     Subtype.ext h.unit.val_inv, Subtype.ext h.unit.inv_val⟩

end

variable {I : Type} {A : Morita.IndexedCategory I} {V : Type} [AddCommGroup V] [Module ℂ V]
  (v : CentralModes A) (P : Morita.RightModule A) (i : I)

private lemma actions_commute (e : P.cohomology () i ≃ₗ[ℂ] V)
    (u : Mode → Module.End ℂ V)
    (hears : ∀ a x, e (x ◁ (v a).val i) = u a (e x))
    (a b : Mode) :
    Commute (u a) (u b) :=
  DFunLike.ext _ _ (by
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hears, ← hears, ← hears, ← hears,
      Morita.rightAction_assoc, Morita.rightAction_assoc, (v b).comm])

private lemma locallyNilpotent_conj (e : P.cohomology () i ≃ₗ[ℂ] V)
    (d : Module.End ℂ V) (h : Morita.LocallyNilpotent d) :
    Morita.LocallyNilpotent (e.symm.conjAlgEquiv ℂ d) := by
  have step : Function.Semiconj e (e.symm.conjAlgEquiv ℂ d) d :=
    fun x => e.apply_symm_apply _
  intro x
  obtain ⟨n, en⟩ := h (e x)
  refine ⟨n, e.injective ?_⟩
  rw [step.iterate_right, en, map_zero]

open scoped IsMulCommutative in

def scalarAction (e : P.cohomology () i ≃ₗ[ℂ] V)
    (g : CoefficientMap (Module.End ℂ V)) (square : SatisfiesFricke g) (wet : InvertsDenominators g)
    (u : Mode → Module.End ℂ V)
    (hears : ∀ a x, e (x ◁ (v a).val i) = u a (e x))
    (comm : ∀ p a, Commute (g p) (u a))
    (nil : ∀ s n, Morita.LocallyNilpotent (g (tauX s n) - u (s, n) : Module.End ℂ V)) :
    FrickeAction v P i := by
  let S := Set.range g ∪ Set.range u
  haveI : IsMulCommutative (bicommutant S) := commutes (by
    rintro _ (⟨p,rfl⟩|⟨a,rfl⟩) _ (⟨q,rfl⟩|⟨b,rfl⟩)
    · exact (Commute.all _ _).map g
    · exact comm ..
    · exact (comm ..).symm
    · exact actions_commute v P i e u hears a b)
  exact {
    R := bicommutant S
    action := (e.symm.conjAlgEquiv ℂ).toAlgHom.comp (bicommutant S).val
    scalar a := ⟨u a, enters _ (Or.inr ⟨a, rfl⟩)⟩
    action_eq a x := show e.symm (u a (e x)) = _ by rw [← hears,e.symm_apply_apply]
    coefficients := g.codRestrict _ (fun p => enters _ (Or.inl ⟨p, rfl⟩))
    relations := reflect_square (bicommutant S).val Subtype.val_injective square
    invert p hp := unit _ (wet p hp)
    difference_locallyNilpotent s n := locallyNilpotent_conj P i e _ (nil s n)
  }

end Width.CapAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Width.CapAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Sweep
open Skein.EnhancedSewing Decomposition Manifold.Gluing Manifold.Cutting

section

variable {U V : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

private lemma locallyNilpotent_surj {f : Module.End ℂ U} {g : Module.End ℂ V}
    (e : U →ₗ[ℂ] V) (surj : Function.Surjective e)
    (step : Function.Semiconj e f g)
    (h : Morita.LocallyNilpotent f) : Morita.LocallyNilpotent g := by
  intro y
  obtain ⟨x, rfl⟩ := surj y
  obtain ⟨n, q⟩ := h x
  exact ⟨n, by rw [← step.iterate_right, q, map_zero]⟩

private lemma locallyNilpotent_after_localization {f : Module.End ℂ U} {g : Module.End ℂ V}
    {D : Type} {S : Set D} {act : D → U → U} {z : D → Module.End ℂ V}
    (e : U →ₗ[ℂ] V) (wash : Morita.FractionCriterion S act (fun d => z d) e)
    (step : Function.Semiconj e f g)
    (comm : ∀ d, Commute (z d) g)
    (h : Morita.LocallyNilpotent f) : Morita.LocallyNilpotent g := by
  intro y
  obtain ⟨d, hd, x, hx⟩ := wash.clearsDenominators y
  obtain ⟨n, q⟩ := h x
  have c : Function.Commute (z d) g := fun u => DFunLike.congr_fun (comm d).eq u
  exact ⟨n, (wash.action_bijective d hd).injective
      (by rw [c.iterate_right, hx, ← step.iterate_right, q, map_zero, map_zero])⟩

end

section

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i : I} {j : J}
open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

private def endAction (P : Morita.LeftModule A) (i : I) :
    Morita.CohomologyEnd A i →ₐ[ℂ] Module.End ℂ (P.cohomology i ()) := by
  let f : Morita.CohomologyEnd A i →ₗ[ℂ] Module.End ℂ (P.cohomology i ()) := P.leftAction
  exact AlgHom.ofLinearMap f (DFunLike.ext _ _ Morita.one_leftAction)
    (fun a b => DFunLike.ext _ _ (Morita.leftAction_assoc a.val b.val))

private def rightFactor (A : Morita.IndexedCategory I) (i : I) (B : Morita.IndexedCategory J)
    (j : J) :
    Morita.CohomologyEnd B j →ₐ[ℂ] Morita.CohomologyEnd (A ⊠ B) (i, j) := by
  let f : Morita.CohomologyEnd B j →ₗ[ℂ] Morita.CohomologyEnd (A ⊠ B) (i, j) :=
    tensorClass (A.one i)
  refine AlgHom.ofLinearMap f rfl (fun a b => Eq.symm ?_)
  exact (crossProduct_mul _ a.val _ b.val (.inr pure_one)).trans <|
    congrArg (fun u => tensorClass u (a.val ⋄ b.val)) (Morita.id_cohomComp _)

private lemma factors_commute (a : A.cohomHom i i) (g : EvenAntidiagonal a)
    (b : Morita.CohomologyEnd B j) :
    Commute (rightFactor A i B j b) (tensorClass a (B.one j)) := by
  change (A ⊠ B).mul (tensorClass (A.one i) b.val) (tensorClass a (B.one j)) =
    (A ⊠ B).mul (tensorClass a (B.one j)) (tensorClass (A.one i) b.val)
  rw [crossProduct_mul _ _ _ _ (.inr g), crossProduct_mul _ _ _ _ (.inl pure_one),
    Morita.id_cohomComp, Morita.cohomComp_id, Morita.id_cohomComp, Morita.cohomComp_id]

end

variable {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
  {M : Manifold.Collars.OrientedBody b} {h : PhaseMode}
  {R : PhasedCategories} {p : PhasedPoints h b}
  (c : Gluing) (s : Manifold.Collars.OrientedCut Y M.neg M)
  (x : PhasedTangle (endAt M.neg p)) (y : PhasedTangle (endAt M p))

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology PhasedCategories.unrev
  DoubleModule.doubleMapLinear

section

variable {c s}
  (d : DoubleModule R c s h)

private lemma raw_surj {U V X : Type} {A : Morita.IndexedCategory U} {B : Morita.IndexedCategory V}
    {C : Morita.IndexedCategory X}
    {pair : U × V → X} {r : U → V} {t : ℤ}
    (a : Morita.QuasiFunctor (A ⊠ B) C pair) (m : Morita.LeftModule C)
    (z : Morita.QuasiFunctor A B.op r) (e : Morita.DerivedEquivalence (z.bimodule.shiftQ t)
        (a.pullbackBimodule m)) i j :
    Function.Surjective (Morita.PairingComparison.comparison a m z e i j) := by
  intro w
  obtain ⟨u, q⟩ := (e.bijective i j).surjective (a.intoPullback m w)
  obtain ⟨f, rfl⟩ := (z.universal i j).surjective u
  exact ⟨f,(Morita.PairingComparison.comparison_def ..).trans <|
    (congrArg (a.evalPullback m) q).trans (a.evalPullback_intoPullback m w)⟩

lemma doubleMapLinear_surjective : Function.Surjective (d.doubleMapLinear x y) := by
  unfold DoubleModule.doubleMapLinear
  exact raw_surj _ _ _ _ _ _

lemma doubleMapLinear_bottom (a : (R.C (endAt M.neg p)).cohomHom x x)
    (g : Morita.TensorFractions.EvenAntidiagonal a)
    (f : (R.C (endAt M p)).cohomHom (PhasedTangle.unminus x) y) :
    (c.gluingFunctor R s p).mapCohomology₂ a ((R.C _).one y) ▷ d.doubleMapLinear x y f =
      d.doubleMapLinear x y (f ⋄ Morita.PairingComparison.unop _
          ((R.unrev (endAt M p)).mapCohomology a)) := by
  induction f using ((R.C _).homComplex _ _).coh.cx.toGrading.induction with
  | H _ _ hf =>
    obtain ⟨n, ha⟩ := g
    rw [d.doubleMapLinear_apply, d.doubleMapLinear_apply, d.left_doubleMap ha hf, koszulSign_comm,
        Morita.CentralFractions.antidiagonal_cross,
      one_smul]
  | A _ _ u v => rw [map_add,map_add,u,v,map_add,LinearMap.add_apply,map_add]

lemma doubleMapLinear_top (a : (R.C (endAt M p)).cohomHom y y)
    (f : (R.C (endAt M p)).cohomHom (PhasedTangle.unminus x) y) :
    (c.gluingFunctor R s p).mapCohomology₂ ((R.C _).one x) a ▷ d.doubleMapLinear x y f =
      d.doubleMapLinear x y (a ⋄ f) := by
  induction a using ((R.C _).homComplex _ _).coh.cx.toGrading.induction with
  | H _ _ ha =>
    induction f using ((R.C _).homComplex _ _).coh.cx.toGrading.induction with
    | H _ _ hf =>
      rw [d.doubleMapLinear_apply, d.doubleMapLinear_apply, d.right_doubleMap ha hf]
    | A _ _ u v => rw [map_add,map_add,u,v,map_add,map_add]
  | A _ _ u v =>
    unfold Morita.QuasiFunctor.mapCohomology₂ at *
    rw [map_add, map_add, map_add, LinearMap.add_apply, u, v, map_add, LinearMap.add_apply, map_add]

end

variable (σ : PageDenominators (R.C (endAt M p)))

def joinedEndMap :
    Morita.CohomologyEnd (R.C (endAt M p)) y →ₐ[ℂ] Morita.CohomologyEnd (R.closedCategory h Y)
      (c.join s p x y) :=
  ((c.gluingFunctor R s p).onEnd (x, y)).comp (rightFactor _ _ _ _)

def joinedRow : CoefficientMap (Morita.CohomologyEnd (R.closedCategory h Y) (c.join s p x y)) :=
  (joinedEndMap c s x y).comp (σ.data y)

/-- An arrow on a joined object is read as a signal at one input. -/
def ComputesCoefficient (k : PolynomialRing) (w : (R.closedCategory h Y).cohomHom (c.join s p x y)
      (c.join s p x y)) :
    Prop :=
  w = (c.gluingFunctor R s p).mapCohomology₂ ((R.C _).one x) (σ.data y k).val ∨
  ∃ a : (R.C (endAt M.neg p)).cohomHom x x, Morita.TensorFractions.EvenAntidiagonal a ∧
    Morita.PairingComparison.unop _ ((R.unrev (endAt M p)).mapCohomology a) =
      (σ.data (PhasedTangle.unminus x) k).val ∧
    w = (c.gluingFunctor R s p).mapCohomology₂ a ((R.C _).one y)

variable {c s} (d : DoubleModule R c s h)

lemma commuting_differences (k k') (w : Morita.CohomologyEnd (R.closedCategory h Y)
      (c.join s p x y))
    (h : ComputesCoefficient c s x y σ k w.val) :
    Commute (joinedRow c s x y σ k') w := by
  rcases h with q|⟨a,g,_,q⟩
  · exact (show w = joinedRow c s x y σ k from q) ▸ (Commute.all k' k).map (joinedRow c s x y σ)
  · change w = _ at q
    subst w
    exact (factors_commute a g (σ.data y k')).map ((c.gluingFunctor R s p).onEnd (x, y))

lemma old_locallyNilpotent (k) (w : Morita.CohomologyEnd (R.closedCategory h Y) (c.join s p x y))
    (r : ComputesCoefficient c s x y σ k w.val) :
    Morita.LocallyNilpotent ((endAction d.prism _) (joinedRow c s x y σ k - w)) := by
  rcases r with q|⟨a,g,u,q⟩
  · rw [show w = joinedRow c s x y σ k from q, sub_self, map_zero]
    exact fun _ => ⟨1, rfl⟩
  rw [map_sub]
  apply locallyNilpotent_surj (f := Morita.TensorFractions.commutator
      (σ.data (PhasedTangle.unminus x) k).val (σ.data y k).val)
    (d.doubleMapLinear x y) (doubleMapLinear_surjective x y d) _ (σ.locallyNilpotent k (PhasedTangle.unminus x) y)
  intro z
  change d.doubleMapLinear x y (_ ⋄ z - z ⋄ _) =
    (show d.prism.cohomology (c.join s p x y) () from (c.gluingFunctor R s p).mapCohomology₂ ((R.C _).one x) (σ.data y k).val ▷ d.doubleMapLinear x y z) -
      w.val ▷ d.doubleMapLinear x y z
  rw [map_sub, q, doubleMapLinear_top, ← u, ← doubleMapLinear_bottom x y d a g z]
  rfl

variable {P : Morita.LeftModule (R.closedCategory h Y)} (f : Morita.DerivedMap d.prism P)

def LocalizedAction : Prop :=
  Morita.FractionCriterion {k | Denominator k}
    (fun k z => (joinedRow c s x y σ k).val ▷ z)
    (fun k z => (joinedRow c s x y σ k).val ▷ z)
    (fun z : d.prism.cohomology (c.join s p x y) () => f.cohomMap z)

lemma new_locallyNilpotent (h : LocalizedAction x y σ d f)
    (k) (w : Morita.CohomologyEnd (R.closedCategory _ Y) (c.join s p x y))
    (r : ComputesCoefficient c s x y σ k w.val) :
    Morita.LocallyNilpotent ((endAction P _) (joinedRow c s x y σ k - w)) :=
  locallyNilpotent_after_localization (z := fun q => (endAction P _) (joinedRow c s x y σ q))
    f.cohomMap.toLinearMap h
    (fun _ => f.leftAction _ _) (fun q =>
      (((Commute.all _ _).map (joinedRow c s x y σ)).sub_right
        (commuting_differences x y σ k q w r)).map _)
    (old_locallyNilpotent x y σ d k w r)

def localizedOperators {I : Type} {A : Morita.IndexedCategory I} (v : CentralModes A)
    (N : Morita.RightModule A) (i : I)
    (rise : LocalizedAction x y σ d f)
    (e : N.cohomology () i ≃ₗ[ℂ] P.cohomology (c.join s p x y) ())
    (w : Mode → (R.closedCategory h Y).cohomHom (c.join s p x y) (c.join s p x y))
    (hears : ∀ a z, e (z ◁ (v a).val i) = w a ▷ e z)
    (reads : ∀ a, ComputesCoefficient c s x y σ (tauX a.1 a.2) (w a)) :
    FrickeAction v N i :=
  let u := endAction P (c.join s p x y)
  scalarAction v N i e (u.comp (joinedRow c s x y σ))
    (push_square u (push_square (joinedEndMap c s x y) (σ.cubic y)))
    (fun k hk => (Module.End.isUnit_iff _).mpr (rise.action_bijective k hk))
    (fun a => u (w a)) hears
    (fun k a => (commuting_differences x y σ _ k _ (reads a)).map u)
    (fun t n => by
      rw [AlgHom.comp_apply, ← map_sub]
      exact new_locallyNilpotent x y σ d f rise _ _ (reads (t, n)))

end Width.CapAction

end

end OAI.Geometry.ExoticSphere

/-! Geometric criterion (`representsSignal`, `MatchesLowerSlices`). -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Width.CapAction
open Manifold.Gluing Manifold.Cutting Set Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence Decomposition
  Skein.EnhancedSewing AnnularWords Sweep Skein.CylinderMovie TorusCollar

variable {R : PhasedCategories} {A : CylinderAlgebra .lifted} {M : Models} {rail : CylinderOps}
variable {T : SweepSystem R rail M}
variable {H : PhasedComparison R A} {G : Reflection A}

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

def LowerSliceIncluded {Y : Type} (a f : (torusBand M).X → Y) : Prop :=
  ∃ (d : Band) (k : M.torus.X → M.torus.X), ∀ t < d, ∃ u, ∀ z, a (z, t) = f (k z, u)

lemma range_within {U V : Type} {a : (torusBand M).X → V} (j : U → V)
    (f : (torusBand M).X → U) (h : FactorsThroughProduct a (j ∘ f)) :
    range a ⊆ range j := by
  obtain ⟨_, _, rfl⟩ := h
  rintro _ ⟨_, rfl⟩
  exact ⟨_, rfl⟩

section

variable {s t : PhasedSite .lifted} (x : PhasedTangle s) (a : UnaryOp s t)

lemma pull (h : UnitSlice M rail (a.obj x))
    (f : (torusBand M).X → s.piece.inside.X)
    (w : FactorsThroughProduct h.f (a.embedding.f ∘ f)) :
    ∃ k : UnitSlice M rail x, FactorsThroughProduct k.f f ∧ h = k.push a := by
  obtain ⟨j, g, we⟩ := w
  have eq : h.f = a.embedding.f ∘ (f ∘ Prod.map j g) := we
  let e : Sweep.TorusCollar M s :=
    ⟨f ∘ Prod.map j g,
      a.embedding.preservesOrientation.of_comp_left a.embedding.inj (eq ▸ h.placement.embedding.preservesOrientation),
      Injective.of_comp (f := a.embedding.f) (eq ▸ h.placement.embedding.inj)⟩
  obtain ⟨u, ue, rfl⟩ := UnitSlice.pull a h e eq
  exact ⟨u, ⟨j, g, ue⟩, rfl⟩

lemma low_hit (c : ClosedCollar M s)
    (f : (torusBand M).X → t.piece.inside.X)
    (w : LowerSliceIncluded (a.embedding.f ∘ c.f) f) (rail : CylinderOps) :
    ∃ h : UnitSlice M rail (a.obj x), FactorsThroughProduct h.f (a.embedding.f ∘ c.f) ∧
      FactorsThroughProduct h.f f := by
  obtain ⟨d, j, w⟩ := w
  obtain ⟨p, h⟩ := c.through
  obtain ⟨u, k⟩ := h x
  obtain ⟨l, lt⟩ := exists_lt (min d u)
  obtain ⟨v, g, eq, mem⟩ := CollarEmbedding.subcollar_unitSlice rail lt
    (fun _ m => k _ (lt_min_iff.mp m.2).2)
  choose b hb using fun r => w (g r) (lt_min_iff.mp (mem ⟨r, rfl⟩).2).1
  refine ⟨v.push a, FactorsThroughProduct.post (show FactorsThroughProduct v.f c.f from ⟨id, g, eq⟩)
      _, j, b, ?_⟩
  rw [UnitSlice.push_f, eq]
  exact funext fun ⟨z, r⟩ => hb r z

end

section

variable {W : Manifold.Collars.OrientedManifold 3} {b : OpenManifold 2}
  {L N : Manifold.Collars.OrientedBody b}
  (c : Gluing) (s : Manifold.Collars.OrientedCut W L N) (p : PhasedPoints .lifted b)
  (x : PhasedTangle (endAt L p)) (y : PhasedTangle (endAt N p))
  (X : Morita.LeftModule (R.closedCategory .lifted W))

def gluingIso :
    (c.restrictModule s p X).cohomology x y ≃ₗ[ℂ] X.cohomology (c.join s p x y) () :=
  (LinearEquiv.ofBijective (c.out s X).toLinearMap
    ((c.gluingFunctor R s p).intoPullback_bij X)).symm

lemma gluingIso_sweepCoeff (H : PhasedComparison R A) (sound : IndependentOfSlice T)
    (u : ClosedCollar M (endAt N p)) (n)
    (h : UnitSlice M rail (c.join s p x y))
    (w : FactorsThroughProduct h.f (s.right.f ∘ u.f))
    (z : (c.restrictModule s p X).cohomology x y) :
    gluingIso c s p x y X (z ◁ Morita.opposite _ (u.mode T n y)) =
      h.mode T n ▷ gluingIso c s p x y X z := by
  rw [← (c.embeddings_eq s p).2] at w
  rw [← u.placed H sound ((c.pair s p).slotR x) h w]
  let e := gluingIso c s p x y X
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact (congrArg (· ◁ Morita.opposite _ (u.mode T n y)) (e.symm_apply_apply z).symm).trans
    (out_right_slot s c H X (d := u.mode T n y) (UnitSlice.gr ..) (even n) _).symm

end

section

variable {W : Manifold.Collars.OrientedManifold 3} {b : OpenManifold 2}
  {N : Manifold.Collars.OrientedBody b}
variable (c : Gluing) (s : Manifold.Collars.OrientedCut W N.neg N) (p : PhasedPoints .lifted b)
variable (x : PhasedTangle (endAt N.neg p)) (y : PhasedTangle (endAt N p))

abbrev torusMap (N : Manifold.Collars.OrientedBody b) (M : Models) :=
  (torusBand M).X → (Manifold.Collars.CollaredPiece.mk b N).inside.X

variable (σ : PageDenominators (R.C (endAt N p))) (t : BoundaryLoop)
variable (f : torusMap N M)

def representsSignal (T : SweepSystem R rail M) : Prop :=
  ∀ y (h : UnitSlice M rail y), FactorsThroughProduct h.f f → ∀ n,
    h.mode T n = (σ.data y (tauX t n)).val

def InEitherPage (a : (torusBand M).X → W.X) : Prop :=
  FactorsThroughProduct a (s.left.f ∘ f) ∨ FactorsThroughProduct a (s.right.f ∘ f)

lemma inEitherPage_safe {z : PhasedTangle (closedSite .lifted W)} (h : UnitSlice M rail z)
    (w : InEitherPage s f h.f) :
    AvoidsCore s h :=
  w.elim (fun q => avoidsCore_l _ _ (range_within _ _ q))
    (fun q => avoidsCore_r _ _ (range_within _ _ q))

lemma inEitherPage_mono {a d} (k : FactorsThroughProduct d a)
    (h : InEitherPage s f a) : InEitherPage s f d :=
  Or.imp k.trans k.trans h

lemma computesCoefficient_sweepCoeff (re : H.Reflects G) (sy : ReflectionInvariant T)
    (ex : representsSignal p σ t f T)
    (h : UnitSlice M rail (c.join s p x y))
    (w : InEitherPage s f h.f) (n) :
    ComputesCoefficient c s x y σ (tauX t n) (h.mode T n) := by
  rcases w with w|w
  · rw [← (c.embeddings_eq s p).1] at w
    obtain ⟨k, hk, rfl⟩ := pull x ((c.pair s p).slotL y) h f w
    have e : OppositeOrientation (endAt N.neg p) _ := N.orientation.neg_neg
    have we : FactorsThroughProduct (k.reflect e).f f :=
      FactorsThroughProduct.trans ⟨_, _, k.reflect_f e⟩ hk
    refine Or.inr ⟨k.mode T n, ⟨-n, ?_⟩,
      (k.reflect_operator re sy e n).symm.trans (ex _ (k.reflect e) we n), ?_⟩
    · rw [show Morita.CentralFractions.antidiagonal (-n) =
          Morita.denominatorDegree
          n by simp [Morita.CentralFractions.antidiagonal, Morita.denominatorDegree]]
      exact k.gr ..
    · exact (UnitSlice.push_operator H k ((c.pair s p).slotL y) T n).trans
        (H.freezeL (c.pair s p) (k.mode T n) y).symm
  · rw [← (c.embeddings_eq s p).2] at w
    obtain ⟨k, hk, rfl⟩ := pull y ((c.pair s p).slotR x) h f w
    refine Or.inl ?_
    rw [← ex y k hk n]
    exact (UnitSlice.push_operator H k ((c.pair s p).slotR x) T n).trans
      (H.freezeR (c.pair s p) x (k.mode T n)).symm

local instance : Finite Loop :=
  Finite.of_surjective ![Loop.a, .b, .d] (fun
    | .a => ⟨0,rfl⟩
    | .b => ⟨1,rfl⟩
    | .d => ⟨2,rfl⟩)

variable [CompactSpace b.X]

lemma compareEquator (re : H.Reflects G) (sound : IndependentOfSlice T) (sy : ReflectionInvariant T)
    (rig : c.PreservesSeam)
    (d : DoubleModule R c s .lifted)
    (X : Morita.LeftModule (R.closedCategory .lifted W))
    (g : Morita.DerivedMap d.prism X)
    (row : ∀ p : PhasedPoints .lifted b, PageDenominators (R.C (endAt N p)))
    (rise : ∀ p x y, LocalizedAction x y (row p) d g)
    (fl : BoundaryLoop → torusMap N M)
    (exp : ∀ p t, representsSignal p (row p) t (fl t) T)
    {I : Type} {D : Morita.IndexedCategory I} (v : CentralModes D) (P : Morita.RightModule D)
      (i : I)
    (z : PhasedTangle (closedSite .lifted W))
    (e : P.cohomology () i ≃ₗ[ℂ] X.cohomology z ())
    (hit : BoundaryLoop → UnitSlice M rail z)
    (w : ∀ t, InEitherPage s (fl t) (hit t).f)
    (hears : ∀ a q, e (q ◁ (v a).val i) = (hit a.1).mode T a.2 ▷ e q) :
    Nonempty (FrickeAction v P i) := by
  obtain ⟨p, x, y, u, k⟩ := exists_cut_preserving_modes s rig H sound z hit
    (fun t => inEitherPage_safe s _ _ (w t))
  choose h sub ties using k
  refine ⟨localizedOperators x y (row p) d g v P i (rise p x y)
    (e.trans (LinearEquiv.ofBijective _ (u.leftAction_bijective X ())))
    (fun a => (h a.1).mode T a.2) ?_
    (fun a => computesCoefficient_sweepCoeff c s p x y (row p) a.1 (fl a.1) re sy (exp p a.1) _
      (inEitherPage_mono s _ (sub a.1) (w a.1)) a.2)⟩
  intro a q
  change u.val ▷ e (q ◁ (v a).val i) = (h a.1).mode T a.2 ▷ u.val ▷ e q
  rw [hears, ← Morita.leftAction_assoc, ties, Morita.leftAction_assoc]

end

section

variable {W : Manifold.Collars.OrientedManifold 3} {b : OpenManifold 2}
  {N : Manifold.Collars.OrientedBody b}
variable (c : Gluing) (s : Manifold.Collars.OrientedCut W N.neg N)
variable [CompactSpace b.X]

def lowerSliceInPage (f : torusMap N M) (a : (torusBand M).X → W.X) : Prop :=
  LowerSliceIncluded a (s.left.f ∘ f) ∨ LowerSliceIncluded a (s.right.f ∘ f)

variable {V : OpenManifold 2} {I J : Manifold.Collars.OrientedBody V}
  (l : Manifold.Collars.OrientedCut W I J) (q : PhasedPoints .lifted V)
    (x : PhasedTangle (endAt I q)) (y : PhasedTangle (endAt J q))

omit [CompactSpace b.X] in
lemma lowerSliceInPage_hit (f : torusMap N M)
    (u : ClosedCollar M (endAt J q))
    (w : lowerSliceInPage s f (l.right.f ∘ u.f)) (rail : CylinderOps) :
    ∃ h : UnitSlice M rail (c.join l q x y),
      FactorsThroughProduct h.f (l.right.f ∘ u.f) ∧ InEitherPage s f h.f := by
  rw [← (c.embeddings_eq l q).2] at w ⊢
  rcases w with w|w
  · obtain ⟨h, k, z⟩ := low_hit y ((c.pair l q).slotR x) u _ w rail
    exact ⟨h, k, Or.inl z⟩
  · obtain ⟨h, k, z⟩ := low_hit y ((c.pair l q).slotR x) u _ w rail
    exact ⟨h, k, Or.inr z⟩

def tubeOperators (H : PhasedComparison R A) (sound : IndependentOfSlice T)
    (u : BoundaryLoop → ClosedCollar M (endAt J q)) :
    CentralModes (R.C (endAt J q)).op :=
  fun a => oppositeAction ((u a.1).centralMode H sound a.2)

attribute [local irreducible] Gluing.restrictModule

def two_cuts (re : H.Reflects G) (sound : IndependentOfSlice T) (sy : ReflectionInvariant T)
    (rig : c.PreservesSeam)
    (d : DoubleModule R c s .lifted)
    (X : Morita.LeftModule (R.closedCategory .lifted W))
    (g : Morita.DerivedMap d.prism X)
    (row : ∀ p : PhasedPoints .lifted b, PageDenominators (R.C (endAt N p)))
    (rise : ∀ p x y, LocalizedAction x y (row p) d g)
    (fl : BoundaryLoop → torusMap N M)
    (exp : ∀ p t, representsSignal p (row p) t (fl t) T)
    (u : BoundaryLoop → ClosedCollar M (endAt J q))
    (w : ∀ t, lowerSliceInPage s (fl t) (l.right.f ∘ (u t).f)) :
    FrickeAction (tubeOperators q H sound u) ((c.restrictModule l q X).row x) y :=
  let data := fun t => lowerSliceInPage_hit c s l q x y _ (u t) (w t) rail
  (compareEquator c s re sound sy rig d X g row rise fl exp (tubeOperators q H sound u)
      ((c.restrictModule l q X).row x) y (c.join l q x y)
    (gluingIso c l q x y X) (fun t => (data t).choose)
    (fun t => (data t).choose_spec.2)
    (fun a z => gluingIso_sweepCoeff c l q x y X H sound (u a.1) a.2 _ (data a.1).choose_spec.1 z)).some

end

variable {K : Skein.BallOperations} {Q : FilmEvaluation K R} (s : Detection.SewnEvaluation Q)
  {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p} {c : CapDecomposition b}
    (e : EastCharts c)

abbrev TorusMaps (M : Models) :=
  BoundaryLoop → torusMap e.barCharts.page.toCollaredPiece.cell M

open Manifold.TorusGluing

def pipeEmbedding (b : BarDecomposition p) (i : Match) : Angles × Band → r.barPiece.bd.X :=
  r.matchToBar ∘ (b.pipes.component i).point ∘ (Cylinder.manifold smoothTorus).inner.f

def MatchesLowerSlices (f : TorusMaps (M := M) e) : Prop :=
  ∀ t, lowerSliceInPage e.barCharts.cut (f t) (pipeEmbedding b (matchingIndex t))

lemma match_tube_embedding (q : BoundaryMarkings r) (i : Match) :
    (s.polygonGluing r).left.right.f ∘ (PolygonOperators.matchTube M b q i).f =
      pipeEmbedding b i := by
  rw [(s.polygonGluing r).left.viaRight, (s.polygonGluing r).read_left.2]
  exact funext fun z => congrArg r.matchToBar ((b.pipes.component i).bodyMap.formula z)

variable {l : Detection.TraceMovies K (s := r.positiveBoundary) emptyTangle}

def actionOnMatches (re : H.Reflects G) (sound : IndependentOfSlice T) (sy : ReflectionInvariant T)
    (rig : s.sewing.gluing.PreservesSeam) (w : Detection.SlotWindows M p l)
    (rows : PageRows R e)
    (β : PageLocalization s e rows)
    (f : TorusMaps e M)
    (low : MatchesLowerSlices e f)
    (exp : ∀ q t, representsSignal q (rows q) t (f t) T) :
    β.UniformWidthBound (PolygonOperators.operators b s re sound sy rig w) :=
  have : CompactSpace e.barCharts.page.toCollaredPiece.bd.X := e.barCharts.page.compact_edge
  fun q x y => two_cuts s.sewing.gluing e.barCharts.cut (s.polygonGluing r).left q x y
    re sound sy rig (s.sewing.doubleModule e.barCharts.cut .lifted) β.page β.change rows
      β.localizesBar f exp
    (fun t => PolygonOperators.matchTube M b q (matchingIndex t))
    (fun t => by rw [match_tube_embedding]; exact low t)

end Width.CapAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Width.CapAction
open Manifold.Gluing Manifold.Cutting
open OAI.Algebra.BigradedComplex Incidence Decomposition Skein.EnhancedSewing AnnularWords Sweep
  Skein.CylinderMovie TorusCollar
open PageSeries Decomposition.Bars

lemma socket_self : ∀ i b, matchingIndex (i, generator b) = selfMatch i b := by decide

lemma socket_side : ∀ i, matchingIndex (i, .d) = peripheralMatch i := by decide

variable {M : Models}

lemma low_arm (i : Handle) (b : Bool) :
    LowerSliceIncluded (M := M) (pipeEmbedding decomposition (matchingIndex (i, generator b)))
      (cutMap (pageEnd b) ∘ branch (i, generator b)) := by
  rw [socket_self]
  refine ⟨0, (matchMatrix i (endMatchIndex b)).act, fun h _ =>
    ⟨⟨-h.val/2,by constructor <;> linarith [h.prop.1,h.prop.2]⟩,fun z => ?_⟩⟩
  exact selfMatch_eq i b z (ClosedBand.into h) _ (by change 2 * (-h.val/2) = -h.val; ring)

variable (cap : CapDecomposition decomposition)

abbrev basicCut := cap.eastCharts .basic .basic

lemma lowerSliceInPage_branch : MatchesLowerSlices (M := M) (basicCut cap) branch := by
  rintro ⟨i, l⟩
  cases l
  · exact Or.inr (low_arm i false)
  · exact Or.inl (low_arm i true)
  · rw [socket_side]
    refine Or.inr ⟨0, (matchMatrix i 2).act, fun h hh => ?_⟩
    obtain ⟨u, c⟩ := parameterEq_depth (ClosedBand.into h) hh
    exact ⟨slotDepth u, fun z => perimeter_eq i z _ u c⟩

variable {P : TangleCategories} {L : PhaseLift P}
    {rail : CylinderOps} {T : SweepSystem L.phased rail M}
    {K : Skein.BallOperations} {Q : FilmEvaluation K L.phased}
    {A : CylinderAlgebra .lifted} {H : PhasedComparison L.phased A} {G : Reflection A}
    {l : Detection.TraceMovies K (s := heightSplitting.positiveBoundary) emptyTangle}

def localizedCapAction
    (s : Detection.SewnEvaluation Q) (re : H.Reflects G) (sound : IndependentOfSlice T)
      (sy : ReflectionInvariant T)
    (rig : s.sewing.gluing.PreservesSeam) (w : Detection.SlotWindows M Seams.decomposition l)
    (D : SweepHypotheses L)
    (β : PageLocalization s (basicCut cap) (pageRows stripPlacements D))
    (ro : Skein.SweepTrace.LiftsTorusTrace L D.bareSweep T)
    (ret : ReparamInvariant T) :
    β.UniformWidthBound (PolygonOperators.operators decomposition s re sound sy rig w) :=
  actionOnMatches s (basicCut cap) re sound sy rig w (pageRows stripPlacements D) β branch
    (lowerSliceInPage_branch cap)
    (fun q t y h a n => (stripFamilies stripPlacements q).hit_coeff_eq D H ro ret t y h a n)

end Width.CapAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Width

def jointCapAction : jointCapChange.UniformWidthBound polygonOperators :=
  CapAction.localizedCapAction (L := Excision.phaseLift) (T :=
      Sweep.cyclicSweep Annulus.parallelCores.models) Decomposition.Caps.decomposition
    Excision.sewingEvaluations (Excision.Chamber.reflection.reflects .lifted)
    PolygonOperators.compatibleWithTubes PolygonOperators.symmetric PolygonOperators.rigid
      (Annulus.TorusCharts.charts Annulus.parallelCores.models)
    PageSeries.sweepHypotheses jointCapChange (Sweep.agreesOnTorus Annulus.parallelCores.models)
      (TorusCollar.sweepLaws_reparamInvariant Sweep.sweep_graph_descent)

end Width

end

end OAI.Geometry.ExoticSphere
