import OAI.Geometry.ExoticSphere.JetCharts.SquareRootCovers

/-!
Leg traces, the mixed trace, and the commutator trace specify parameters for localized holonomy
pairs.
-/

/-! Holonomies to parameters. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet PowerSeries

def legParameters (s : Surface) : (holonomies s).Map (parameters s) where
  toFun x i := traceProduct (leg s i x)
  reg := regular_seriesCoordinates fun i => ser_traceProduct.comp (reg_leg s i)
  scale z x := funext fun i => by
    have h : leg s i ((holonomies s).scale z x) = dilate z (leg s i x) :=
      (legWord_map _ s i x).symm
    rw [h]
    exact zoom_traceProduct ..
  act g x := funext fun i => by
    have h : leg s i ((holonomies s).act g x) = g * leg s i x * g⁻¹ :=
      (legWord_map (MulAut.conj g).toMonoidHom s i x).symm
    rw [h]
    exact traceProduct_conj ..

lemma count_reverse (x : (holonomies .annulus).X) :
    legParameters .annulus (reverse x) = legParameters .annulus x :=
  funext fun _ => traceProduct_inv _

private lemma pair_pick (s : Surface) :
    IsRegular (holonomies s).O (proj.prod proj) (fun x => (x 0, x 1)) := by
  have e (i : Edges s) : IsRegular (holonomies s).O proj (fun x => x i) :=
    IsRegular.eval (fun _ => proj) i
  exact (e 0).pair (e 1)

def holonomiesB (s : Surface) : (holonomies s).O :=
  ⟨fun x => _root_.PowerSeries.constantCoeff (mixedTrace (x 0) (x 1)),
   IsPolynomial.scalar.mp (ser_mixedTrace.comp (pair_pick s)).constantCoeff⟩

lemma constantCoeff_rescale (z : ℂ) (x : Series) :
    constantCoeff (rescale z x) = constantCoeff x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]

lemma invariantHomogeneous_holonomiesB (s : Surface) :
    (holonomies s).InvariantHomogeneous (holonomiesB s) 0 := by
  refine ⟨fun g x => ?_, fun z x => ?_⟩
  · exact congrArg _root_.PowerSeries.constantCoeff (mixedTrace_conj (x 0) (x 1) g)
  · rw [zpow_zero, one_mul]
    change _root_.PowerSeries.constantCoeff (mixedTrace (dilate z (x 0)) (dilate z (x 1))) = _
    rw [zoom_mixedTrace, constantCoeff_rescale]
    rfl

lemma mark_const (s : Surface) (i : Legs s) (x : (holonomies s).X) :
    ((legParameters s).pull (coefficient i 0)).val x = traceProduct (base (leg s i x)) := by
  change _root_.PowerSeries.coeff 0 (traceProduct _) = _
  rw [coeff_zero_eq_constantCoeff, const_traceProduct]

lemma b_const (s : Surface) (x : (holonomies s).X) :
    (holonomiesB s).val x = mixedTrace (base (x 0)) (base (x 1)) :=
  const_mixedTrace ..

lemma pants_eq (x : (holonomies .pants).X) :
    mixedTrace (x 0) (x 1) ^ 2 =
      legParameters _ x 0 * legParameters _ x 1 * legParameters _ x 2 := by
  rw [mixedTrace_sq, ← traceProduct_inv (x 1 * x 0)]
  rfl

lemma holonomiesB_sq : holonomiesB .pants ^ 2 =
    (legParameters .pants).pull (coefficient 0 0 * coefficient 1 0 * coefficient 2 0) := by
  apply Subtype.ext
  funext x
  change _root_.PowerSeries.constantCoeff (mixedTrace (x 0) (x 1)) ^ 2 =
    _root_.PowerSeries.coeff 0 _ * _root_.PowerSeries.coeff 0 _ * _root_.PowerSeries.coeff 0 _
  rw [←map_pow, pants_eq, map_mul, map_mul, coeff_zero_eq_constantCoeff]

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

variable {I J : Type}

def parameterDenominators (I : Type) (d : Bool) : Set (params I).O :=
  evaluateConstantCoeffs I '' resonancePolynomials I ∪ {a | d = true ∧ ∃ i, a = coefficient i 1}

variable (s : Surface) (d : Bool)

lemma parameterDenominators_countable [Countable I] : (parameterDenominators I d).Countable :=
  (countable_resonancePolynomials.image _).union
    ((Set.countable_range (fun i => coefficient i 1)).mono
    (by rintro _ ⟨_,i,rfl⟩; exact ⟨i,rfl⟩))

lemma parameterDenominators_homogeneous :
    (params I).HomogeneousDenominators (parameterDenominators I d) := by
  rintro _ (⟨p,_,rfl⟩|⟨_,i,rfl⟩)
  · exact ⟨0, constantCoeffs_invariant p⟩
  · exact ⟨_, invariantHomogeneous_coefficient i 1⟩

lemma parameterDenominators_map (f : I → J) :
    Set.MapsTo (paramsMap f).pull (parameterDenominators I d) (parameterDenominators J d) := by
  rintro _ (⟨p,hp,rfl⟩|⟨e,i,rfl⟩)
  · rw [evaluateConstantCoeffs_map]
    exact .inl ⟨_, resonancePolynomials_rename f hp, rfl⟩
  · exact .inr ⟨e, f i, rfl⟩

def holonomyDenominators (s : Surface) (d : Bool) : Set (holonomies s).O :=
  (legParameters s).pull '' parameterDenominators _ d

lemma holonomyDenominators_homogeneous :
    (holonomies s).HomogeneousDenominators (holonomyDenominators s d) :=
  (parameterDenominators_homogeneous d).pull (legParameters s)

def localParameters := (parameterDenominators_homogeneous (I := Legs s) d).localization

def localHolonomies := (holonomyDenominators_homogeneous s d).localization

def stripParameters : (localParameters s d).Map (parameters s) :=
  (parameterDenominators_homogeneous d).strip

def stripHolonomies : (localHolonomies s d).Map (holonomies s) :=
  (holonomyDenominators_homogeneous s d).strip

def localLegParameters : (localHolonomies s d).Map (localParameters s d) :=
  GaugeSpace.localizationMap _ _ (legParameters s) (Set.mapsTo_image ..)

lemma parameters_localizationMap :
    GaugeSpace.LocalizationMap (stripParameters s d) (parameterDenominators _ d) :=
  (parameterDenominators_homogeneous d).localizationMap
    (closedCoordinates_params _).detectsLocalization (parameterDenominators_countable d)

lemma holonomies_localizationMap :
    GaugeSpace.LocalizationMap (stripHolonomies s d) (holonomyDenominators s d) :=
  (holonomyDenominators_homogeneous s d).localizationMap (detectsLocalization_matrixTuples _)
    ((parameterDenominators_countable d).image _)

lemma closedCoordinates_localParameters : ClosedCoordinates (localParameters s d).O :=
  localizeCoordinates.closedCoordinates _ (parameterDenominators_countable d)
    (closedCoordinates_params _)

def legW (i : Legs s) : (localHolonomies s d).Map (localHolonomies .annulus d) :=
  GaugeSpace.localizationMap _ _ (legMap s i) (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, parameterDenominators_map d (fun _ => i) ha, rfl⟩)

def reverseW : (localHolonomies .annulus d).Map (localHolonomies .annulus d) :=
  GaugeSpace.localizationMap _ _ reverse (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, ha, Subtype.ext ?_⟩
    funext x
    rw [GaugeSpace.Map.pull_apply, GaugeSpace.Map.pull_apply, GaugeSpace.Map.pull_apply, count_reverse])

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Series variables and invariants on the two walls. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet GaugeSpace PowerSeries

def coordinateSeries {I : Type} (i : I) : (params I).invariantSeriesAlgebra :=
  ⟨fun x => x i, coordinate_regularSeries i, fun _ _ => rfl, fun _ _ => rfl⟩

def localParameter (s : Surface) (d : Bool) (i : Legs s) :
    (localParameters s d).invariantSeriesAlgebra :=
  (stripParameters s d).pullSeries (coordinateSeries i)

lemma localParameter_eval (s d i x) :
    (localParameters s d).evaluateInvariant x (localParameter s d i) = x.val i := rfl

lemma localParameter_first (s i x) :
    coeff 1 ((localParameters s true).evaluateInvariant x (localParameter s true i)) ≠ 0 :=
  x.property _ (.inr ⟨rfl, i, rfl⟩)

variable (s : Surface) (d : Bool)

lemma localParameter_ne (i) {z : ℂ} (h : z ∈ resonantTraces) (x) :
    constantCoeff ((localParameters s d).evaluateInvariant x (localParameter s d i)) ≠ z := by
  have mem : MvPolynomial.X i - MvPolynomial.C z ∈ resonancePolynomials (Legs s) :=
    .inl (.inl ⟨(i, ⟨z, h⟩), rfl⟩)
  have hh := x.property _ (.inl ⟨_, mem, rfl⟩)
  rw [evaluateConstantCoeffs_val, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hh
  exact sub_ne_zero.mp hh

lemma localParameter_unit (i : Legs s) : IsUnit (localParameter s d i) :=
  invariantSeriesAlgebra_unit_constantCoeff (closedCoordinates_localParameters s d).idealHasZero _
    (localParameter_ne s d i resonantTraces_zero)

lemma localParameter_diff (i : Legs s) : IsUnit (localParameter s d i - 4) := by
  refine invariantSeriesAlgebra_unit_constantCoeff (closedCoordinates_localParameters s
      d).idealHasZero _ (fun x => ?_)
  rw [constantCoeff_val, map_sub, map_ofNat, map_sub, map_ofNat]
  exact sub_ne_zero.mpr (localParameter_ne s d i resonantTraces_four x)

open MvPolynomial in
lemma localParameter_p (i j k : Legs s) :
    IsUnit (pantsDiscriminant (localParameter s d i) (localParameter s d j)
        (localParameter s d k)) := by
  refine invariantSeriesAlgebra_unit_constantCoeff (closedCoordinates_localParameters s
      d).idealHasZero _ (fun x => ?_)
  have mem : pantsDiscriminant (MvPolynomial.X i) (MvPolynomial.X j) (MvPolynomial.X k)
      ∈ resonancePolynomials (Legs s) :=
    .inl (.inr ⟨(i, j, k), rfl⟩)
  have h := x.property _ (.inl ⟨_, mem, rfl⟩)
  rw [evaluateConstantCoeffs_val] at h; rw [constantCoeff_val]
  simpa only [pantsDiscriminant, map_sub, map_pow, map_add, map_mul, map_ofNat, localParameter_eval,
      aeval_X] using h

open MvPolynomial in
lemma localParameter_d (i j k : Legs s) :
    IsUnit (handleDiscriminant (localParameter s d i) (localParameter s d j)
        (localParameter s d k)) := by
  refine invariantSeriesAlgebra_unit_constantCoeff (closedCoordinates_localParameters s
      d).idealHasZero _ (fun x => ?_)
  have mem : handleDiscriminant (MvPolynomial.X i) (MvPolynomial.X j) (MvPolynomial.X k)
      ∈ resonancePolynomials (Legs s) :=
    .inr ⟨(i, j, k), rfl⟩
  have h := x.property _ (.inl ⟨_, mem, rfl⟩)
  rw [evaluateConstantCoeffs_val] at h; rw [constantCoeff_val]
  simpa only [handleDiscriminant, map_sub, map_pow, map_add, map_mul, map_ofNat,
      localParameter_eval, aeval_X] using h

private lemma pair_reg :
    IsRegular (holonomies s).O (proj.prod proj) (fun x => (x 0, x 1)) := by
  have e (i : Edges s) : IsRegular (holonomies s).O proj (fun x => x i) :=
    IsRegular.eval (fun _ => proj) i
  exact (e 0).pair (e 1)

def legInvariantB : (localHolonomies s d).invariantSeriesAlgebra :=
  (stripHolonomies s d).pullSeries
    ⟨fun x => mixedTrace (x 0) (x 1), ser_mixedTrace.comp (u := fun x : (holonomies s).X => (x 0,
            x 1)) (pair_reg s),
     fun z x => zoom_mixedTrace (x 0) (x 1) z, fun g x => mixedTrace_conj (x 0) (x 1) g⟩

def legInvariantD : (localHolonomies .handle d).invariantSeriesAlgebra :=
  (stripHolonomies .handle d).pullSeries
    ⟨fun x => commutatorTrace (x 0) (x 1), ser_commutatorTrace.comp (u := fun x :
          (holonomies .handle).X => (x 0, x 1)) (pair_reg .handle),
     fun z x => zoom_commutatorTrace (x 0) (x 1) z,
     fun g x => by
       have e (a b : InvertibleSeries) :
           commutatorTrace (g*a*g⁻¹) (g*b*g⁻¹) = commutatorTrace a b := by
         rw [fricke, fricke, traceProduct_conj, traceProduct_conj, mixedTrace_conj,
           show g*b*g⁻¹ * (g*a*g⁻¹) = g*(b*a)*g⁻¹ by simp [mul_assoc], traceProduct_conj]
       exact e (x 0) (x 1)⟩

lemma mixedTrace_constantCoeff :
    (localHolonomies s d).constantCoeff (legInvariantB s d) = (stripHolonomies s d).pull
      (holonomiesB s) := rfl

def legInvariant (i : Legs s) : (localHolonomies s d).invariantSeriesAlgebra :=
  (localLegParameters s d).pullSeries (localParameter s d i)

lemma legInvariantB_pants : legInvariantB .pants d ^ 2 =
    legInvariant .pants d 0 * legInvariant .pants d 1 * legInvariant .pants d 2 := by
  apply evaluateInvariant_ext; intro x
  rw [map_pow, map_mul, map_mul]
  exact pants_eq x.val

lemma legInvariantD_sq : legInvariantD d ^ 2 = legInvariant .handle d 2 := by
  apply evaluateInvariant_ext; intro x
  rw [map_pow]
  exact commutatorTrace_sq (x.val 0) (x.val 1)

lemma legInvariantB_handle :
    legInvariantB .handle d ^ 2 - legInvariant .handle d 0 * legInvariant .handle d 1 *
      legInvariantB .handle d +
    legInvariant .handle d 0 * legInvariant .handle d 1 *
      (legInvariant .handle d 0 + legInvariant .handle d 1 - 2 - legInvariantD d) = 0 := by
  apply evaluateInvariant_ext; intro x
  simp only [map_pow, map_mul, map_sub, map_add, map_ofNat, map_zero]
  exact handle_eq (x.val 0) (x.val 1)

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Tables over the parameter spaces. The annulus table is trivial, the pants table uses one
twin, the handle table two successive twins. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet GaugeSpace PowerSeries

structure OrbitParameters (s : Surface) (d : Bool) where
  parameterSpace : GaugeSpace
  trivial (g x) : parameterSpace.act g x = x
  closedCoordinates : ClosedCoordinates parameterSpace.O
  legMap : parameterSpace.Map (localParameters s d)
  quotientMap : (localHolonomies s d).Map parameterSpace
  commutes (x) : legMap (quotientMap x) = localLegParameters s d x
  mixedTrace : parameterSpace.invariantSeriesAlgebra
  mixedTrace_eq : s ≠ .annulus → quotientMap.pullSeries mixedTrace = legInvariantB s d

namespace OrbitParameters

variable (d : Bool)

def annulus : OrbitParameters .annulus d where
  parameterSpace := localParameters .annulus d
  trivial _ _ := rfl
  closedCoordinates := closedCoordinates_localParameters ..
  legMap := .id _
  quotientMap := localLegParameters .annulus d
  commutes _ := rfl
  mixedTrace := 0
  mixedTrace_eq h := False.elim (h rfl)

def pantsCover : SquareRootCover (localParameters .pants d) where
  radicand := localParameter _ d 0 * localParameter _ d 1 * localParameter _ d 2
  unit := ((localParameter_unit ..).mul (localParameter_unit ..)).mul (localParameter_unit ..)

lemma pantsCover_sq :
    (legInvariantB .pants d)^2 = (localLegParameters .pants d).pullSeries
      (pantsCover d).radicand := by
  unfold pantsCover
  change _ = (localLegParameters .pants d).pullSeries (_*_ * _)
  rw [map_mul, map_mul]
  exact legInvariantB_pants d

def pants : OrbitParameters .pants d where
  parameterSpace := (pantsCover d).cover
  trivial := (pantsCover d).trivial (fun _ _ => rfl)
  closedCoordinates := (pantsCover d).closedCoordinates (closedCoordinates_localParameters ..)
  legMap := (pantsCover d).projection
  quotientMap := (pantsCover d).rootLift (localLegParameters .pants d) _ (pantsCover_sq d)
  commutes _ := rfl
  mixedTrace := (pantsCover d).root
  mixedTrace_eq _ := (pantsCover d).rootLift_pullSeries ..

section
variable {A : Type} [CommRing A]

def disc (u v D : A) := (u*v)^2 - 4*(u*v)*(u+v-2-D)

lemma unit_disc {u v D w : A}
    (hu : IsUnit u) (hv : IsUnit v)
    (hd : D^2 = w) (hb : IsUnit (handleDiscriminant u v w)) :
    IsUnit (disc u v D) := by
  subst w
  have k : disc u v D * (u*v - 4*(u+v-2+D)) = u*v * handleDiscriminant u v (D^2) := by
    unfold disc handleDiscriminant; ring
  apply isUnit_of_mul_isUnit_left (y := u*v - 4*(u+v-2+D))
  rw [k]; exact (hu.mul hv).mul hb

lemma eq_disc {u v D B : A} (h : B^2 - u*v*B + u*v*(u+v-2-D) = 0) :
    (2*B-u*v)^2 = disc u v D := by
  unfold disc
  linear_combination 4*h

lemma change_disc {u v D D' : A} (h : disc u v D = disc u v D')
    (k : IsUnit (4*(u*v))) : D = D' := by
  apply k.mul_right_inj.mp
  unfold disc at h
  linear_combination h

end

def commutatorCover : SquareRootCover (localParameters .handle d) where
  radicand := localParameter _ d 2
  unit := localParameter_unit ..

def liftCommutator : (localHolonomies .handle d).Map (commutatorCover d).cover :=
  (commutatorCover d).rootLift (localLegParameters .handle d) (legInvariantD d) (legInvariantD_sq d)

def traceSeries (i : Legs .handle) : (commutatorCover d).cover.invariantSeriesAlgebra :=
  (commutatorCover d).projection.pullSeries (localParameter .handle d i)

lemma liftCommutator_pullSeries_root :
    (liftCommutator d).pullSeries (commutatorCover d).root = legInvariantD d :=
  (commutatorCover d).rootLift_pullSeries ..

lemma liftCommutator_pullSeries_traceSeries (i) :
    (liftCommutator d).pullSeries (traceSeries d i) = legInvariant .handle d i := rfl

lemma brick_traceSeries :
    IsUnit (handleDiscriminant (traceSeries d 0) (traceSeries d 1) (traceSeries d 2)) := by
  simpa only [handleDiscriminant, map_pow, map_sub, map_mul, map_add, map_ofNat, traceSeries] using
    (localParameter_d .handle d 0 1 2).map (commutatorCover d).projection.pullSeries

def mixedTraceCover : SquareRootCover (commutatorCover d).cover where
  radicand := disc (traceSeries d 0) (traceSeries d 1) (commutatorCover d).root
  unit := unit_disc ((localParameter_unit ..).map _) ((localParameter_unit ..).map _) (commutatorCover d).root_sq (brick_traceSeries d)

lemma mixedTraceCover_sq :
    (2*legInvariantB .handle d - legInvariant .handle d 0 * legInvariant .handle d 1)^2 =
    (liftCommutator d).pullSeries (mixedTraceCover d).radicand := by
  rw [eq_disc (legInvariantB_handle d)]
  change _ = (liftCommutator d).pullSeries (disc _ _ _)
  simp only [disc, map_pow, map_sub, map_mul, map_add, map_ofNat,
      liftCommutator_pullSeries_traceSeries, liftCommutator_pullSeries_root]

def liftPair : (localHolonomies .handle d).Map (mixedTraceCover d).cover :=
  (mixedTraceCover d).rootLift (liftCommutator d) _ (mixedTraceCover_sq d)

private lemma tag_exists :
    ∃ a : (mixedTraceCover d).cover.invariantSeriesAlgebra,
      2*a - (mixedTraceCover d).projection.pullSeries (traceSeries d 0 * traceSeries d 1) =
        (mixedTraceCover d).root := by
  obtain ⟨h, k⟩ :=
    isUnit_iff_exists_inv.mp (unit_two (mixedTraceCover d).cover.invariantSeriesAlgebra)
  refine ⟨h * ((mixedTraceCover d).root + (mixedTraceCover d).projection.pullSeries
        (traceSeries d 0 * traceSeries d 1)), ?_⟩
  rw [←mul_assoc, k, one_mul, add_sub_cancel_right]

def mixedTraceLift : (mixedTraceCover d).cover.invariantSeriesAlgebra := (tag_exists d).choose

lemma mixedTraceLift_eq :
    2*mixedTraceLift d - (mixedTraceCover d).projection.pullSeries (traceSeries d 0 *
        traceSeries d 1) = (mixedTraceCover d).root :=
  (tag_exists d).choose_spec

lemma mixedTraceLift_pullSeries :
    (liftPair d).pullSeries (mixedTraceLift d) = legInvariantB .handle d := by
  have k := congrArg (liftPair d).pullSeries (mixedTraceLift_eq d)
  rw [map_sub, map_mul, map_ofNat] at k
  have kk := k.trans ((mixedTraceCover d).rootLift_pullSeries _ _ _)
  apply (unit_two _).mul_right_inj.mp
  rw [show (liftPair d).pullSeries ((mixedTraceCover d).projection.pullSeries (traceSeries d 0 *
          traceSeries d 1)) =
      (liftCommutator d).pullSeries (traceSeries d 0 * traceSeries d 1) from rfl, map_mul, liftCommutator_pullSeries_traceSeries, liftCommutator_pullSeries_traceSeries] at kk
  exact sub_left_inj.mp kk

def handle : OrbitParameters .handle d where
  parameterSpace := (mixedTraceCover d).cover
  trivial := (mixedTraceCover d).trivial ((commutatorCover d).trivial (fun _ _ => rfl))
  closedCoordinates := (mixedTraceCover d).closedCoordinates ((commutatorCover d).closedCoordinates (closedCoordinates_localParameters ..))
  legMap := (commutatorCover d).projection.comp (mixedTraceCover d).projection
  quotientMap := liftPair d
  commutes _ := rfl
  mixedTrace := mixedTraceLift d
  mixedTrace_eq _ := mixedTraceLift_pullSeries d

end OrbitParameters

def orbitParameters : ∀ s d, OrbitParameters s d
  | .annulus,d => .annulus d
  | .pants,d => .pants d
  | .handle,d => .handle d

variable (d : Bool)

open OrbitParameters

lemma orbitParameters_pants :
    (orbitParameters .pants d).legMap.FiniteBasis (fun bit : Bool =>
      if bit then (orbitParameters .pants d).parameterSpace.constantCoeff (orbitParameters .pants d).mixedTrace else 1) := by
  change (pantsCover d).projection.FiniteBasis (fun bit : Bool =>
    if bit then (pantsCover d).cover.constantCoeff (pantsCover d).root else 1)
  rw [(pantsCover d).root_constantCoeff]
  exact (pantsCover d).finiteBasis

lemma orbitParameters_handle :
    ∃ b : Bool × Bool → (orbitParameters .handle d).parameterSpace.O, b (false, false) = 1 ∧
      (orbitParameters .handle d).legMap.FiniteBasis b :=
  ⟨_,show (mixedTraceCover d).projection.pull 1 * 1 = 1 by rw [mul_one,map_one],
    (mixedTraceCover d).finiteBasis.comp (commutatorCover d).finiteBasis⟩

namespace OrbitParameters

variable {d} {s : Surface}

structure Profile (b : OrbitParameters s d) (x : (holonomies s).X) (t : b.parameterSpace.X) :
    Prop where
  first_traceProduct : traceProduct (x 0) = (b.legMap t).val 0
  second_traceProduct : traceProduct (x 1) = (b.legMap t).val 1
  mixedTrace_eq : s ≠ .annulus → JetCharts.mixedTrace (x 0) (x 1) = b.parameterSpace.evaluateInvariant t b.mixedTrace

lemma profile_plate (b : OrbitParameters s d) (p : (localHolonomies s d).X) :
    b.Profile p.val (b.quotientMap p) where
  first_traceProduct := by rw [b.commutes]; cases s <;> rfl
  second_traceProduct := by rw [b.commutes]; cases s <;> rfl
  mixedTrace_eq h := by
    rw [←GaugeSpace.Map.pullSeries_evaluateInvariant, b.mixedTrace_eq h]
    rfl

def Realized (b : OrbitParameters s d) (x : (holonomies s).X) (t : b.parameterSpace.X) :=
  ∃ p : (localHolonomies s d).X, p.val = x ∧ b.quotientMap p = t

private lemma exists_localized_holonomy (x : (holonomies s).X) (z : (localParameters s d).X)
    (h : legParameters s x = z.val) :
    ∃ p : (localHolonomies s d).X, p.val = x ∧ localLegParameters s d p = z := by
  have k : ∀ f ∈ holonomyDenominators s d, f.val x ≠ 0 := by
    rintro _ ⟨f, hf, rfl⟩
    rw [GaugeSpace.Map.pull_apply, h]
    exact z.property f hf
  exact ⟨⟨x, k⟩, rfl, Subtype.ext h⟩

lemma val_unit (z : (localParameters s d).X) (i : Legs s) :
    IsUnit (z.val i) :=
  (localParameter_unit s d i).map ((localParameters s d).evaluateInvariant z)

lemma root_ext {S : GaugeSpace} (t : SquareRootCover S) {p q : t.cover.X}
    (h : t.projection p = t.projection q)
    (k : t.cover.evaluateInvariant p t.root = t.cover.evaluateInvariant q t.root) : p = q := by
  apply t.ext h
  rw [←t.root_constantCoeff, constantCoeff_val, constantCoeff_val, k]

lemma pantsCover_point (t : (pantsCover d).cover.X) :
    ((pantsCover d).cover.evaluateInvariant t (pantsCover d).root)^2 =
      ((pantsCover d).projection t).val 0 * ((pantsCover d).projection t).val 1 *
        ((pantsCover d).projection t).val 2 := by
  rw [←map_pow, (pantsCover d).root_sq, GaugeSpace.Map.pullSeries_evaluateInvariant]
  change (localParameters .pants d).evaluateInvariant _ (_*_ * _) = _
  rw [map_mul, map_mul, localParameter_eval, localParameter_eval, localParameter_eval]

lemma pantsCover_count {x t} (h : (pants d).Profile x t) :
    legParameters .pants x = ((pants d).legMap t).val := by
  have k : JetCharts.mixedTrace (x 0) (x 1) = (pantsCover d).cover.evaluateInvariant t (pantsCover d).root :=
    h.mixedTrace_eq (by decide)
  funext i
  revert i
  refine triple h.first_traceProduct h.second_traceProduct ?_
  have unit := (val_unit ((pants d).legMap t) 0).mul (val_unit ((pants d).legMap t) 1)
  apply unit.mul_right_inj.mp
  calc
    _ = JetCharts.mixedTrace (x 0) (x 1)^2 := by rw [pants_eq,←h.first_traceProduct,←h.second_traceProduct]; rfl
    _ = _ := by rw [k]; exact pantsCover_point t

lemma pantsCover_real {x t} (h : (pants d).Profile x t) :
    (pants d).Realized x t := by
  obtain ⟨p, rfl, k⟩ := exists_localized_holonomy x ((pants d).legMap t) (pantsCover_count h)
  refine ⟨p, rfl, root_ext (pantsCover d) k ?_⟩
  exact (((pants d).profile_plate p).mixedTrace_eq (by decide)).symm.trans
    (h.mixedTrace_eq (by decide))

lemma commutatorCover_point (t : (commutatorCover d).cover.X) :
    ((commutatorCover d).cover.evaluateInvariant t (commutatorCover d).root)^2 =
      ((commutatorCover d).projection t).val 2 := by
  rw [←map_pow, (commutatorCover d).root_sq, GaugeSpace.Map.pullSeries_evaluateInvariant]
  exact localParameter_eval ..

abbrev rootSeries (t : (handle d).parameterSpace.X) : Series :=
  (commutatorCover d).cover.evaluateInvariant ((mixedTraceCover d).projection t)
    (commutatorCover d).root

lemma mixedTraceCover_point (t : (handle d).parameterSpace.X) :
    ((mixedTraceCover d).cover.evaluateInvariant t (mixedTraceCover d).root)^2 =
      disc (((handle d).legMap t).val 0) (((handle d).legMap t).val 1) (rootSeries t) := by
  erw [←map_pow, (mixedTraceCover d).root_sq, GaugeSpace.Map.pullSeries_evaluateInvariant]
  change (commutatorCover d).cover.evaluateInvariant _ (disc _ _ _) = _
  simp only [disc, map_pow, map_mul, map_sub, map_add, map_ofNat]
  rfl

lemma mixedTraceCover_profile_point {x t} (h : (handle d).Profile x t) :
    2*JetCharts.mixedTrace (x 0) (x 1) - traceProduct (x 0) * traceProduct (x 1) =
      (mixedTraceCover d).cover.evaluateInvariant t (mixedTraceCover d).root := by
  erw [h.mixedTrace_eq (by decide), h.first_traceProduct, h.second_traceProduct, ←mixedTraceLift_eq,
      map_sub, map_mul, map_ofNat,
    GaugeSpace.Map.pullSeries_evaluateInvariant, map_mul]
  rfl

lemma mixedTraceCover_d {x t} (h : (handle d).Profile x t) :
    commutatorTrace (x 0) (x 1) = rootSeries t := by
  have k := eq_disc (handle_eq (x 0) (x 1))
  rw [mixedTraceCover_profile_point h, h.first_traceProduct, h.second_traceProduct,
      mixedTraceCover_point] at k
  apply change_disc k.symm
  have u4 : IsUnit (4 : Series) := by
    rw [show (4 : Series) = 2*2 by norm_num]
    exact (unit_two _).mul (unit_two _)
  exact u4.mul ((val_unit _ _).mul (val_unit _ _))

lemma mixedTraceCover_count {x t} (h : (handle d).Profile x t) :
    legParameters .handle x = ((handle d).legMap t).val := by
  apply funext
  refine triple h.first_traceProduct h.second_traceProduct ?_
  calc
    _ = commutatorTrace (x 0) (x 1)^2 := (commutatorTrace_sq ..).symm
    _ = _ := by rw [mixedTraceCover_d h]; exact commutatorCover_point ((mixedTraceCover d).projection t)

lemma mixedTraceCover_real {x t} (h : (handle d).Profile x t) :
    (handle d).Realized x t := by
  obtain ⟨p, rfl, k⟩ := exists_localized_holonomy x ((handle d).legMap t) (mixedTraceCover_count h)
  have h' := (handle d).profile_plate p
  refine ⟨p, rfl, root_ext (mixedTraceCover d) ?_ ?_⟩
  · exact root_ext (commutatorCover d) k ((mixedTraceCover_d h').symm.trans (mixedTraceCover_d h))
  · exact (mixedTraceCover_profile_point h').symm.trans (mixedTraceCover_profile_point h)

lemma realized {x t} (h : (orbitParameters s d).Profile x t) :
    (orbitParameters s d).Realized x t := by
  cases s
  · change (annulus d).Realized x t
    refine exists_localized_holonomy x ((annulus d).legMap t) ?_
    funext i
    obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    exact h.first_traceProduct
  · exact pantsCover_real h
  · exact mixedTraceCover_real h

end OrbitParameters
end JetCharts

end

end OAI.Geometry.ExoticSphere
