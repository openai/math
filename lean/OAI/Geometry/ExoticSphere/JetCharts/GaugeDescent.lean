import OAI.Geometry.ExoticSphere.JetCharts.CoefficientLayers
import OAI.Geometry.ExoticSphere.JetCharts.InvariantSections
import OAI.Geometry.ExoticSphere.JetCharts.OrbitSections
import OAI.RepresentationTheory.Graded.Shapiro

/-!
Descend equivariant sections on a space of holonomies and identify their pullbacks along legs and
reversal.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

variable {P N G P' N' G' : Type}
  [Group P] [Group N] [Group G] [Group P'] [Group N'] [Group G']
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
  {X : ParameterSpace S} {Y : ParameterSpace S'}
  {V : Type} [AddCommGroup V] [Module ℂ V]

structure PolynomialDescent (m : B.Map B') (f : X.Map Y m.p) : Prop where
  shadow : m.HasEquivariantProjection
  extends_poly : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] {a : P' × X.X → W},
    IsPolynomial (S'.O.prod X.O) a →
    (∀ g k x, a (g*m.p k, x) = a (g, X.act k x)) →
    ∃ b, IsPolynomial Y.O b ∧ ∀ g x, b (Y.act g (f x)) = a (g, x)
  detects : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] {a : Y.X → W}, IsPolynomial Y.O a →
    (∀ g x, a (Y.act g (f x)) = 0) → ∀ y, a y = 0

namespace PolynomialDescent

variable {m : B.Map B'} {f : X.Map Y m.p} (h : PolynomialDescent m f)

include h

lemma induced_take :
    m.Induced Y.inducedAction X.inducedAction f.take.toLinearMap := by
  rw [SemidirectProduct.Map.induced_iff]
  constructor
  · intro θ polyθ eqθ
    have pol : IsPolynomial (S'.O.prod X.O) (fun p => X.eval p.2 (θ p.1⁻¹)) :=
      (polyθ.comp (S'.regular.reg_inv.comp IsRegular.fst)).app
        (l := fun p => (X.eval p.2).toLinearMap) fun t => (X.poly_eval t).comp IsRegular.snd
    obtain ⟨b, polb, eb⟩ := h.extends_poly pol (by
      intro g k x; dsimp only
      rw [mul_inv_rev, ←map_inv, eqθ, X.eval_inducedAction, inv_inv])
    refine ⟨Y.toCoordinateRing ⟨b, IsPolynomial.scalar.mp polb⟩, fun g => X.eval_ext fun x => ?_⟩
    rw [AlgHom.toLinearMap_apply, f.eval_take, Y.eval_inducedAction, Y.eval_toCoordinateRing]
    change b _ = _
    simpa using eb g⁻¹ x
  · intro s e
    have z := h.detects (Y.poly_eval s) fun g x => by
      have p := congrArg (X.eval x) (e g⁻¹)
      rwa [AlgHom.toLinearMap_apply, f.eval_take, Y.eval_inducedAction, inv_inv, map_zero] at p
    exact Y.eval_ext fun y => (z y).trans (map_zero _).symm

lemma induced_toBase (D : DifferentialFamily Y V) :
    m.Induced D.gauge (D.base f m.arrow).gauge (D.toBase f m.arrow).pull := by
  have eval (g t x) : X.evalTensor x ((D.toBase f m.arrow).pull (D.gauge g t)) =
      D.ρ g (Y.evalTensor (Y.act g⁻¹ (f x)) t) := by
    rw [DifferentialFamily.Map.eval_pull, D.eval_gauge]; rfl
  rw [SemidirectProduct.Map.induced_iff]
  constructor
  · intro θ polyθ eqθ
    have pol : IsPolynomial (S'.O.prod X.O) (fun p => D.ρ p.1 (X.evalTensor p.2 (θ p.1⁻¹))) :=
      ((polyθ.comp (S'.regular.reg_inv.comp IsRegular.fst)).app
        (l := fun p => X.evalTensor p.2) fun t => (X.poly_evalTensor t).comp IsRegular.snd).app
        (l := fun p => D.ρ p.1) fun v => (D.ρ.poly v).comp IsRegular.fst
    obtain ⟨b, polb, eb⟩ := h.extends_poly pol (by
      intro g k x; dsimp only
      rw [mul_inv_rev, ←map_inv, eqθ, DifferentialFamily.eval_gauge, inv_inv]
      change D.ρ _ (D.ρ (m.p k⁻¹) _) = _
      rw [←RationalRep.mul, map_inv, mul_inv_cancel_right])
    refine ⟨Y.writeVector b, fun g => X.evalTensor_ext fun x => ?_⟩
    rw [eval, Y.evalTensor_writeVector polb, eb, inv_inv, ←RationalRep.mul, mul_inv_cancel,
        RationalRep.one]
  · intro t e
    have z := h.detects (Y.poly_evalTensor t) fun g x => by
      have u := congrArg (X.evalTensor x) (e g⁻¹)
      rw [eval, inv_inv, map_zero] at u
      have u' := congrArg (D.ρ g) u
      rwa [←RationalRep.mul, mul_inv_cancel, RationalRep.one, map_zero] at u'
    exact Y.evalTensor_ext fun y => (z y).trans (map_zero _).symm

lemma quasi_algebra :
    (Morita.DGAlgebra.chainMap (ceAlgebraHom m f)).QuasiIso := by
  have fl : BoundedBelow X.coordinateDGA.toComplex 0 :=
    X.within_coordinateRing.mono (by rintro _ ⟨n, rfl⟩; rw [delta_loop])
  have s :=
    SemidirectProduct.Map.shapiro h.shadow Y.compatibleAction_coordinateRing.compatibleAction
      X.compatibleAction_coordinateRing.compatibleAction
    (a := f.take.toLinearMap) fl f.inducedAction_take f.dmap_take.chainCompatible h.induced_take
  exact s.quasi

lemma quasiIso_cePairHom_toBase {D : DifferentialFamily Y V} {k : ℤ}
    (fl : SupportedIn D.L (fun i => k ≤ totalDegree i)) :
    ((cePairHom m (D.toBase f m.arrow)).app ()).QuasiIso := by
  have fl' : BoundedBelow (D.base f m.arrow).cx k :=
    DifferentialFamily.within_levels fl
  have s := SemidirectProduct.Map.shapiro h.shadow D.fit (D.base f m.arrow).fit
    fl' (mapSections_equivariant m _) (D.toBase f m.arrow).link (h.induced_toBase D)
  exact s.quasi

end PolynomialDescent

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
open OAI.RepresentationTheory.Graded.GL2Jet

namespace GaugeSpace

def rove (X : GaugeSpace) : ParameterSpace GL2Jet.dilationGroup where
  X := X.X
  O := X.O
  dilate := X.scale
  reg_dilate := X.reg_scale
  dilate_one := X.scale_one
  dilate_mul := X.scale_mul
  act := X.act
  reg_act := X.reg_act
  act_one := X.act_one
  act_mul := X.act_mul
  dilate_act := X.scale_act

variable {X Y : GaugeSpace}

def Map.actionMap (f : X.Map Y) : X.rove.Map Y.rove (.id _) :=
  ⟨f, f.reg, f.scale, f.act⟩

def castStone (X : GaugeSpace) : X.O ≃ₐ[ℂ] X.rove.CoordinateRing := X.rove.toCoordinateRing

lemma InvariantHomogeneous.invariant {a : X.O} {i : ℤ} (h : X.InvariantHomogeneous a i) :
    X.castStone a ∈ invariantAlgebra X.rove :=
  mem_invariantAlgebra.mpr h.act

lemma InvariantHomogeneous.grade {a : X.O} {i : ℤ} (h : X.InvariantHomogeneous a i) :
    X.castStone a ∈ X.rove.levelsOfFunctions.component (loopDegree i) :=
  (X.rove.mem_loop_coordinateRing ..).mpr h.scale

def invariantMap (X : GaugeSpace) (h : ∀ g x, X.act g x = x) :
    X.O →ₐ[ℂ] invariantAlgebra X.rove :=
  X.castStone.toAlgHom.codRestrict _ fun a => mem_invariantAlgebra.mpr fun g x =>
    congrArg a.val (h g x)

/-- Parameter polynomial writing on any point space over the parameters. -/
def Map.parameterMap {I : Type} (f : X.Map (params I)) :
    JetPolynomials.P I →ₐ[ℂ] invariantAlgebra X.rove :=
  ((invariantAlgebraMap f.actionMap).comp ((params I).invariantMap (fun _ _ => rfl))).comp
    (evaluatePolynomial I)

lemma Map.parameterMap_val {I : Type} (f : X.Map (params I)) (p : JetPolynomials.P I) :
    (f.parameterMap p).val = X.castStone (f.pull (evaluatePolynomial I p)) := rfl

def Map.includeParameters {I : Type} (f : X.Map (params I)) :
    JetPolynomials.P I →ₐ[ℂ] CESections GL2Jet.split X.rove :=
  (JetCharts.invariantMap GL2Jet.split X.rove).comp f.parameterMap

lemma Map.dmap_includeParameters {I : Type} (f : X.Map (params I)) :
    IsDGMap (JetPolynomials.grade I).zeroDifferential (ceDifferential GL2Jet.split X.rove)
      f.includeParameters := by
  refine JetPolynomials.dMap _ ?_ (fun _ => invariantMap_cycle _)
  rintro ⟨i, n⟩
  apply invariantMap_grade
  change (f.parameterMap (MvPolynomial.X (i, n))).val ∈ _
  rw [f.parameterMap_val, evaluatePolynomial_x]
  exact ((invariantHomogeneous_coefficient i n).pull f).grade

def Map.parameterDGHom {I : Type} (f : X.Map (params I)) :
    parameterAlgebra I ⟶ ceAlgebra GL2Jet.split X.rove :=
  ofDGAlgebraFun f.dmap_includeParameters

lemma Map.parameterDGHom_pools {I : Type} (f : X.Map (params I)) (p : JetPolynomials.P I) :
    (toArrow f.parameterDGHom).ring (parameterAlgebra.gradedInclusion p) =
      invariantClass GL2Jet.split X.rove (f.parameterMap p) :=
  ofDGAlgebraArr_cycleClass f.dmap_includeParameters (x := p) rfl

end GaugeSpace

abbrev gaugeAction (s : Surface) := (holonomies s).rove

def mixedTraceInvariant (s : Surface) : invariantAlgebra (gaugeAction s) :=
  ⟨_, (invariantHomogeneous_holonomiesB s).invariant⟩

def surfaceAlgebras : SurfaceAlgebras where
  algebra s := ceAlgebra GL2Jet.split (gaugeAction s)
  parameterHom s := (legParameters s).parameterDGHom
  legHom s i := ceAlgebraHom (.id GL2Jet.split) (legMap s i).actionMap
  revHom := ceAlgebraHom (.id GL2Jet.split) JetCharts.reverse.actionMap
  scalingHom z := ceAlgebraHom (.dilate GL2Jet.split z) ((gaugeAction .annulus).scaling z)
  mixedTrace := invariantClass GL2Jet.split (gaugeAction .pants) (mixedTraceInvariant .pants)

def parameterInvariant (s : Surface) (i : Legs s) (n : ℕ) : invariantAlgebra (gaugeAction s) :=
  (legParameters s).parameterMap (MvPolynomial.X (i, n))

lemma parameterInvariant_val (s : Surface) (i : Legs s) (n : ℕ) :
    (parameterInvariant s i n).val =
      (holonomies s).castStone ((legParameters s).pull (coefficient i n)) := by
  rw [parameterInvariant, GaugeSpace.Map.parameterMap_val, evaluatePolynomial_x]

lemma surfaceAlgebras_write (s : Surface) (p : JetPolynomials.P (Legs s)) :
    (surfaceAlgebras.parameterArrow s).ring (parameterAlgebra.gradedInclusion p) =
      invariantClass GL2Jet.split (gaugeAction s) ((legParameters s).parameterMap p) :=
  (legParameters s).parameterDGHom_pools p

lemma surfaceAlgebras_projection (s : Surface) (i : Legs s) (n : ℕ) :
    (surfaceAlgebras.legSeries s i).coefficient n =
      invariantClass GL2Jet.split (gaugeAction s) (parameterInvariant s i n) := by
  change (surfaceAlgebras.parameterArrow s).ring ((parameterAlgebra.jetCoordinate i).coefficient
      n) = _
  rw [parameterAlgebra.jetCoordinate_x]
  exact surfaceAlgebras_write ..

lemma surfaceAlgebras_leg (s : Surface) (i : Legs s) (n : ℕ) :
    (surfaceAlgebras.leg s i).ring ((surfaceAlgebras.legSeries .annulus 0).coefficient n) =
      (surfaceAlgebras.legSeries s i).coefficient n := by
  rw [surfaceAlgebras_projection, surfaceAlgebras_projection]
  have h : invariantAlgebraMap (legMap s i).actionMap (parameterInvariant .annulus 0 n) =
      parameterInvariant s i n := by
    apply Subtype.ext
    rw [invariantAlgebraMap_val, parameterInvariant_val, parameterInvariant_val]; rfl
  exact (cePullback_invariantClass (.id GL2Jet.split) (legMap s i).actionMap _).trans (congrArg _ h)

lemma surfaceAlgebras_rev (x : Morita.AlgebraCohomology (jets .annulus)) :
    surfaceAlgebras.rev.ring ((surfaceAlgebras.parameterArrow .annulus).ring x) =
      (surfaceAlgebras.parameterArrow .annulus).ring x := by
  obtain ⟨p, rfl⟩ := parameterAlgebra.gradedInclusion_bijective.2 x
  rw [surfaceAlgebras_write]
  have h :
      invariantAlgebraMap JetCharts.reverse.actionMap ((legParameters .annulus).parameterMap p) =
        (legParameters .annulus).parameterMap p := by
    apply Subtype.ext
    rw [invariantAlgebraMap_val, GaugeSpace.Map.parameterMap_val]
    exact (gaugeAction .annulus).eval_ext fun x =>
      congrArg (evaluatePolynomial (Legs .annulus) p).val (count_reverse x)
  exact (cePullback_invariantClass (.id GL2Jet.split) JetCharts.reverse.actionMap _).trans
    (congrArg _ h)

lemma surfaceAlgebras_zoom (z : ℂˣ) (n : ℕ) :
    (surfaceAlgebras.scaling z).ring ((surfaceAlgebras.legSeries .annulus 0).coefficient n) =
      ((z : ℂ)^n) • (surfaceAlgebras.legSeries .annulus 0).coefficient n := by
  have h :
      invariantAlgebraMap ((gaugeAction .annulus).scaling z) (parameterInvariant .annulus 0 n) =
      ((z : ℂ)^n) • parameterInvariant .annulus 0 n := by
    apply Subtype.ext
    rw [invariantAlgebraMap_val]
    change _ = ((z : ℂ)^n) • (parameterInvariant .annulus 0 n).val
    rw [parameterInvariant_val]
    apply (gaugeAction .annulus).eval_ext
    intro x
    rw [map_smul, smul_eq_mul, ←zpow_natCast]
    exact ((invariantHomogeneous_coefficient _ n).pull (legParameters .annulus)).scale z x
  rw [surfaceAlgebras_projection]
  exact ((cePullback_invariantClass (.dilate GL2Jet.split z) ((gaugeAction .annulus).scaling z)
        _).trans
    (congrArg _ h)).trans (map_smul ..)

lemma surfaceAlgebras_zoom_one : surfaceAlgebras.scalingHom 1 = 𝟙 _ :=
  (ceAlgebraHom_congr (c := .dilate GL2Jet.split (1 : ℂˣ))
    (d := .id GL2Jet.split) (g := .id (gaugeAction .annulus))
    (f := (gaugeAction .annulus).scaling 1) GL2Jet.dilationGroup.dilate_one (gaugeAction .annulus).dilate_one).trans
      (ceAlgebraHom_id ..)

lemma mixedTraceInvariant_sq : mixedTraceInvariant .pants ^ 2 =
    (legParameters .pants).parameterMap (JetPolynomials.base (∏ i, MvPolynomial.X i)) := by
  have k : evaluatePolynomial (Legs .pants) (JetPolynomials.base (∏ i, MvPolynomial.X i)) =
      coefficient 0 0 * coefficient 1 0 * coefficient 2 0 := by
    rw [map_prod, map_prod]
    simp only [JetPolynomials.base_X, evaluatePolynomial_x]
    exact Fin.prod_univ_three _
  apply Subtype.ext
  rw [GaugeSpace.Map.parameterMap_val, k, ←holonomiesB_sq, map_pow]
  rfl

lemma surfaceAlgebras_b_sq :
    surfaceAlgebras.mixedTrace ^ 2 =
      (surfaceAlgebras.parameterArrow .pants).ring (parameterAlgebra.base (∏ i,
            MvPolynomial.X i)) := by
  rw [parameterAlgebra.base, AlgHom.comp_apply, surfaceAlgebras_write, ←mixedTraceInvariant_sq,
      map_pow]
  rfl

lemma surfaceAlgebras_b_gr : Morita.Homogeneous 0 surfaceAlgebras.mixedTrace.val :=
  invariantClass_gr (x := mixedTraceInvariant .pants)
    ((invariantHomogeneous_holonomiesB .pants).grade)

lemma surfaceAlgebras_central (s x y) : Commute ((surfaceAlgebras.parameterArrow s).ring x) y := by
  obtain ⟨p, rfl⟩ := parameterAlgebra.gradedInclusion_bijective.2 x
  rw [surfaceAlgebras_write]
  exact invariantClass_comm ..

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open OAI.RepresentationTheory.Graded.GL2Jet

namespace GaugeSpace

variable {P : Type} [Group P]

/-- View the graded space, trivializing the action. -/
def actionSpace (X : GaugeSpace) (S : DilationGroup P) : ParameterSpace S where
  X := X.X
  O := X.O
  dilate := X.scale
  reg_dilate := X.reg_scale
  dilate_one := X.scale_one
  dilate_mul := X.scale_mul
  act _ x := x
  reg_act := IsRegular.snd
  act_one _ := rfl
  act_mul _ _ _ := rfl
  dilate_act _ _ _ := rfl

def Map.actionSpace {P' : Type} [Group P'] {X Y : GaugeSpace}
    (f : X.Map Y) (S : DilationGroup P) (T : DilationGroup P') (p : P →* P') :
    (X.actionSpace S).Map (Y.actionSpace T) p :=
  ⟨f, f.reg, f.scale, fun _ _ => rfl⟩

end GaugeSpace

variable (s : Surface) (d : Bool)

abbrev parameterAction := (parameterCover s d).actionSpace DilationGroup.unit

abbrev viewAnnulus := (parameterCover .annulus d).actionSpace torDilationGroup

abbrev trivialToJet := SemidirectProduct.Map.one SemidirectProduct.unit GL2Jet.split

def pairSection :
    (parameterAction s d).Map (holonomyCover s d).rove trivialToJet.p :=
  ⟨orbitRepresentative s d, reg_orbitRepresentative s d, scale_orbitRepresentative s d,
    fun _ _ => ((holonomyCover s d).act_one _).symm⟩

def scopeAnnulus :
    (viewAnnulus d).Map (holonomyCover .annulus d).rove torPinch.p :=
  ⟨orbitRepresentative .annulus d, reg_orbitRepresentative .annulus d,
      scale_orbitRepresentative .annulus d, fun g z => (orbitRepresentative_invariantHomogeneous d g
        z).symm⟩

lemma polynomialDescentPair (hs : s ≠ .annulus) :
    PolynomialDescent trivialToJet (pairSection s d) where
  shadow := ⟨_, IsRegular.const (), fun _ _ => rfl⟩
  extends_poly ha _ := orbitRepresentative_functions ha (fun e => (hs e).elim)
  detects ha := orbitRepresentative_ext s d ha (IsPolynomial.const 0)

lemma shadowAnnulus : torPinch.HasEquivariantProjection := by
  refine ⟨fun g => (torKernelPart g⁻¹)⁻¹, torBasedJets.regular.reg_inv.comp
    (reg_torKernelPart.comp proj_regular.reg_inv), ?_⟩
  intro n y
  dsimp only
  rw [mul_inv_rev, ←map_inv, ←map_inv]
  change (torKernelPart (_ * GL2.diagFirst (n⁻¹).val))⁻¹ = _
  rw [torKernelPart_mul, mul_inv_rev, inv_inv]

lemma polynomialDescentAnnulus : PolynomialDescent torPinch (scopeAnnulus d) where
  shadow := shadowAnnulus
  extends_poly ha e := orbitRepresentative_functions ha fun _ => e
  detects ha := orbitRepresentative_ext .annulus d ha (IsPolynomial.const 0)

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

section
variable {P N G P' N' G' : Type}
  [Group P] [Group N] [Group G] [Group P'] [Group N'] [Group G']
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
  {X : ParameterSpace S} {Y : ParameterSpace S'}

lemma ceAlgebra_conjugate (m n : B.Map B')
    (f : X.Map Y m.p) (t : X.Map Y n.p)
    (g : G')
    (np : ∀ y, CoordinateEq R'.O (m.n y) (B'.reductiveAction.ad g (n.n y)))
    (pt : ∀ x, CoordinateEq Y.O (f x) (Y.act (B'.con g) (t x))) :
    ceAlgebraHom m f = ceAlgebraHom n t := by
  have fo (a) : m.forms a = n.forms (B'.reductiveAction.forms True g⁻¹ a) := by
    have e : m.forms = n.forms.comp ((B'.reductiveAction.arrow g⁻¹⁻¹).formMap id) := by
      apply (R'.tau_gen True).ext
      intro b
      rw [AlgHom.comp_apply, m.forms_tau, DilationGroup.DilationMap.formMap_tau, n.forms_tau,
          inv_inv]
      exact congrArg (R.tau True) (ev_ext fun y => np y b.property)
    rw [e]; rfl
  have coeff (b) : f.take.toLinearMap b = t.take.toLinearMap (Y.inducedAction (B'.con g⁻¹) b) := by
    refine X.eval_ext fun x => ?_
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, f.eval_take, t.eval_take,
        Y.eval_inducedAction,
      map_inv, inv_inv]
    exact (pt x).poly (Y.poly_eval b)
  have eq (a) : m.raw f.take.toLinearMap a =
      n.raw t.take.toLinearMap (B'.diagonalAction Y.inducedAction g⁻¹ a) := by
    induction a with
    | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
    | tmul =>
      rw [SemidirectProduct.Map.raw_tmul, B'.diagonalAction_tmul, SemidirectProduct.Map.raw_tmul,
          fo, coeff]
  refine Morita.DGAlgebra.hom_ext fun z => inclusion_injective (B := B) (X := X) ?_
  change inclusion B X (pullCESections m f z) = inclusion B X (pullCESections n t z)
  have e : B'.diagonalAction Y.inducedAction g⁻¹ (inclusion B' Y z) = inclusion B' Y z :=
    (show CESections B' Y from z).property _
  erw [inclusion_pullCESections, eq, e]; exact (inclusion_pullCESections ..).symm

end

open OAI.RepresentationTheory.Graded.GL2Jet OAI.RepresentationTheory.Algebraic.GL2

/-- Torus inversion. -/
def invertTorus : torSplit.Map torSplit where
  p := invMonoidHom
  n := invMonoidHom
  g := invMonoidHom
  arrow := ⟨torDilationGroup.regular.reg_inv, fun _ _ => (map_inv ..).symm⟩
  inc x := (map_inv torSplit.inc x).symm
  con x := (map_inv torSplit.con x).symm

lemma swapMatrix_coordinateEq (n : TorN) :
    CoordinateEq basedJets.O (torPinch.n n) (GL2Jet.split.reductiveAction.ad swapMatrix
        (torPinch.n (invertTorus.n n))) := by
  rintro _ ⟨f, hf, rfl⟩
  refine eq_of_Ad (IsPolynomial.scalar.mpr hf) (fun _ _ => DFunLike.congr_fun ?_ _)
  change Ad (torPinch.n n).val = Ad (GL2Jet.split.reductiveAction.ad swapMatrix
      (torPinch.n (invertTorus.n n))).val
  rw [basedJets_ad, con_swapMatrix, torPinch_n, torPinch_n, swapMatrix_pinch]
  change Ad _ = Ad (diagFirst (n.val⁻¹)⁻¹)
  rw [inv_inv]

variable (d : Bool)

lemma invertTorus_swap :
    ceAlgebraHom (.id GL2Jet.split) (holonomyRoot .annulus d).swap.actionMap ≫
      ceAlgebraHom torPinch (scopeAnnulus d) =
      ceAlgebraHom torPinch (scopeAnnulus d) ≫
        ceAlgebraHom invertTorus ((parameterRoot .annulus d).swap.actionSpace torDilationGroup
            torDilationGroup invertTorus.p) := by
  erw [←ceAlgebraHom_comp, ←ceAlgebraHom_comp]
  refine ceAlgebra_conjugate _ _ _ _ swapMatrix swapMatrix_coordinateEq (fun z a _ => ?_)
  exact congrArg a (orbitRepresentative_swap d z)

lemma invertTorus_invertWithRoot :
    ceAlgebraHom (.id GL2Jet.split) (invertWithRoot d).actionMap ≫ ceAlgebraHom torPinch
      (scopeAnnulus d) =
      ceAlgebraHom torPinch (scopeAnnulus d) ≫
        ceAlgebraHom invertTorus ((GaugeSpace.Map.id _).actionSpace torDilationGroup
            torDilationGroup invertTorus.p) := by
  erw [←ceAlgebraHom_comp, ←ceAlgebraHom_comp]
  exact ceAlgebra_conjugate _ _ _ _ swapMatrix swapMatrix_coordinateEq
    (orbitRepresentative_invertWithRoot d)

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

variable {P N G : Type} [Group P] [Group N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G} (B : SemidirectProduct S R O)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {d : ℤ} {X : ParameterSpace S} {C : DifferentialFamily X V}

abbrev BoundedBelow (L : Grading ℂ V) (d : ℤ) := SupportedIn L fun i => d ≤ totalDegree i

lemma boundedBelow_stone (X : ParameterSpace S) : BoundedBelow X.levelsOfFunctions 0 := by
  intro _ _ hx hn
  obtain ⟨_, rfl⟩ := X.within_coordinateRing hx hn
  rw [delta_loop]

private lemma boundedBelow_tensor {i j : Degree} (hi : 0 ≤ totalDegree i) (hj : d ≤ totalDegree j) :
    d ≤ totalDegree (i+j) := by
  unfold totalDegree at *
  dsimp; omega

lemma boundedBelow_sections (h : BoundedBelow C.L d) : BoundedBelow C.cx.toGrading d :=
  (boundedBelow_stone X).tensor h (fun _ _ => boundedBelow_tensor)

lemma boundedBelow_form (h : R.Positive) : BoundedBelow (R.formGrading True) 0 := by
  intro _ _ hx hn
  obtain ⟨_, _, rfl, _⟩ := RepresentationTheory.CurrentAlgebra.positive_component h True hx hn
  rw [RepresentationTheory.CurrentAlgebra.δ_bidegree]
  exact Int.natCast_nonneg _

lemma boundedBelow_ce {ρ : RationalRep S.O V} {D : Complex ℂ V} (h : S.CompatibleAction D ρ)
    (hr : BoundedBelow D.toGrading d) : BoundedBelow (B.ce h).toGrading d := by
  intro i x hx hn
  exact (boundedBelow_form B.positive).tensor hr (r := fun i => d ≤ totalDegree i)
    (fun _ _ => boundedBelow_tensor)
    ((B.mem_ce h).mp hx) (fun k => hn (Subtype.ext k))

lemma depth_boundedBelow (D : Complex ℂ V) (h : BoundedBelow D.toGrading d) :
    Morita.VanishesBelow (Cochain.bundle D) d := by
  intro i low x hx
  obtain ⟨y, hy, _, rfl⟩ := (Cochain.bundle D).surj_G hx
  have : y = 0 := of_not_not fun k => low.not_ge (h hy k)
  subst y
  exact Cochain.cl_zero ..

lemma ceAlgebra_depth (X : ParameterSpace S) : Morita.VanishesBelow (ceAlgebra B X).complex 0 :=
  depth_boundedBelow _ (boundedBelow_ce B X.compatibleAction_coordinateRing.compatibleAction
      (boundedBelow_stone _))

theorem surfaceAlgebras_compatible : surfaceAlgebras.Compatible where
  depth _ := ceAlgebra_depth GL2Jet.split _
  central := surfaceAlgebras_central
  leg := surfaceAlgebras_leg
  rev := surfaceAlgebras_rev
  scaling := surfaceAlgebras_zoom
  scaling_one := surfaceAlgebras_zoom_one
  b_gr := surfaceAlgebras_b_gr
  b_square := surfaceAlgebras_b_sq

def inducedModule (C : DifferentialFamily X V) : Morita.LeftModule (ceAlgebra B X) :=
  Morita.Bimodule.fromLeft (ceModule B C).toLeftModule (ceModule B C).unit

lemma coefficientModule_lower (h : BoundedBelow C.L d) : (inducedModule B C).VanishesBelow d :=
  fun _ _ => depth_boundedBelow _ (boundedBelow_ce B C.fit (boundedBelow_sections h))

open OAI.RepresentationTheory.Graded.GL2Jet

structure Layer (s : Surface) where
  V : Type
  [plus : AddCommGroup V]
  [lin : Module ℂ V]
  differentialFamily : DifferentialFamily (gaugeAction s) V

attribute [instance] Layer.plus Layer.lin

def Layer.Band {s} (l : Layer s) (p n : ℕ) :=
  SupportedIn l.differentialFamily.L (fun i => 2*(p+1) ≤ n ∧ (n : ℤ) - ((p : ℤ)+1) ≤ totalDegree i ∧
      totalDegree i ≤ (n : ℤ))

lemma Layer.Band.reach {s} {l : Layer s} {p n : ℕ} {d} (h : l.Band p n)
    (f : JetBounds.layerBound p n d) :
    BoundedBelow l.differentialFamily.L d := by
  intro i x hx hn
  have k := h hx hn
  exact (f k.1).trans k.2.1

/-- Input layers and collars. -/
structure CoefficientFamilies where
  layer : ∀ s, ℕ → ℕ → Layer s
  collar (i : Legs .pants) :
    (layer .annulus 0 2).differentialFamily.Map (layer .pants 0 2).differentialFamily (legMap .pants i).actionMap

namespace CoefficientFamilies

variable (e : CoefficientFamilies)

def Band : Prop := ∀ s p n, (e.layer s p n).Band p n

def layers : surfaceAlgebras.Layers where
  moduleAt s p n := ceModule GL2Jet.split (e.layer s p n).differentialFamily
  collar i := ceModuleHom (.id GL2Jet.split) (e.collar i)

lemma edge_vanishesBelow (h : e.Band) (s p n d) (f : JetBounds.layerBound p n d) :
    (e.layers.edge s p n).VanishesBelow d :=
  coefficientModule_lower GL2Jet.split ((h s p n).reach f)

end CoefficientFamilies

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
open OAI.RepresentationTheory.Graded.GL2Jet

/-- Detect invariants on graded projective representations by testing just these two elements. -/
def DensePair (x y : InvertibleSeries) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Grading ℂ V} {ρ : RationalRep proj V},
    GL2Jet.dilationGroup.Compat L ρ → ∀ v, ρ x v = v → ρ y v = v → v ∈ ρ.invariants

namespace CoefficientFamilies

variable (e : CoefficientFamilies)

abbrev thin (s : Surface) := e.layer s 0 2

/-- Joint independence on degree-one cycles at dense pairs. -/
def Eye : Prop :=
  ∀ (x : (gaugeAction .pants).X), DensePair (x 0) (x 1) →
    ∀ (v : Legs .pants → (e.thin .annulus).V),
    (∀ i, v i ∈ diagonal (e.thin .annulus).differentialFamily.L 1) →
    (∀ i, (e.thin .annulus).differentialFamily.d (legMap .pants i x) (v i) = 0) →
    (∑ i, (e.collar i).val x (v i)) = 0 →
    ∀ i, v i = 0

lemma eye_of_fox {V : Type} [AddCommGroup V] [Module ℂ V] {L : Grading ℂ V}
    {ρ : RationalRep proj V} (hc : GL2Jet.dilationGroup.Compat L ρ)
    (U : Set V)
    (stable : ∀ g v, v ∈ U → ρ g v ∈ U)
    (none : ∀ v ∈ U, v ∈ ρ.invariants → v = 0)
    (a : V → (e.thin .annulus).V)
    (zero : a 0 = 0)
    (cycle : ∀ (x : (gaugeAction .annulus).X) (w : (e.thin .annulus).V),
      w ∈ diagonal (e.thin .annulus).differentialFamily.L 1 → (e.thin .annulus).differentialFamily.d x w = 0 →
      ∃ v ∈ U, a v = w ∧ ρ (x 0) v = v)
    (l r : V → (e.thin .pants).V)
    (sep : ∀ u ∈ U, ∀ v ∈ U, ∀ u' ∈ U, ∀ v' ∈ U,
      l u + r v = l u' + r v' → u = u' ∧ v = v')
    (entry : ∀ (x : (gaugeAction .pants).X), ∀ w ∈ U,
      (e.collar 0).val x (a w) = l w ∧
      (e.collar 1).val x (a w) = r w ∧
      (e.collar 2).val x (a w) =
        -(l (ρ ((x 1 * x 0)⁻¹) w) + r (ρ ((x 1)⁻¹) w))) :
    e.Eye := by
  intro x hx v h₁ h₂ h₃
  choose u hu ha hfix using fun i => cycle (legMap .pants i x) (v i) (h₁ i) (h₂ i)
  have k0 : ρ (x 0) (u 0) = u 0 := hfix 0
  have k1 : ρ (x 1) (u 1) = u 1 := hfix 1
  have k2 : ρ ((x 1 * x 0)⁻¹) (u 2) = u 2 := hfix 2
  have eq :
      (e.collar 0).val x (v 0) + (e.collar 1).val x (v 1) + (e.collar 2).val x (v 2) = 0 :=
    (Fin.sum_univ_three (fun i => (e.collar i).val x (v i))).symm.trans h₃
  rw [←ha 0, ←ha 1, ←ha 2, (entry x _ (hu 0)).1, (entry x _ (hu 1)).2.1,
    (entry x _ (hu 2)).2.2, k2, ←sub_eq_add_neg, sub_eq_zero] at eq
  obtain ⟨h0, h1⟩ := sep _ (hu 0) _ (hu 1) _ (hu 2) _ (stable _ _ (hu 2)) eq
  have e1 : u 1 = u 2 := by rw [←k1,h1,←ρ.mul,mul_inv_cancel,ρ.one]
  rw [h0] at k0
  rw [e1] at k1
  have z := none _ (hu 2) (hx hc _ k0 k1)
  have hz : ∀ i, u i = 0 := triple (h0.trans z) (e1.trans z) z
  intro i; rw [←ha i, hz, zero]

end CoefficientFamilies
end JetCharts

end

end OAI.Geometry.ExoticSphere
