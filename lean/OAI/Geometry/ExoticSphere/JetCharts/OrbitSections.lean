import OAI.Geometry.ExoticSphere.JetCharts.JetDensity
import OAI.Geometry.ExoticSphere.JetCharts.NormalizedPairs
import OAI.Geometry.ExoticSphere.JetCharts.OrbitParameters

/-!
A square root of the trace discriminant orders the eigenvalues. Normalized representatives on the
cover parametrize the gauge orbits.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet GaugeSpace

variable (s : Surface) (d : Bool)

def parameterRoot : SquareRootCover (orbitParameters s d).parameterSpace where
  radicand := (orbitParameters s d).legMap.pullSeries (localParameter s d 0 * (localParameter s d 0 - 4))
  unit := ((localParameter_unit ..).mul (localParameter_diff ..)).map _

/-- Same square root on holonomy wall. -/
def holonomyRoot : SquareRootCover (localHolonomies s d) where
  radicand := (orbitParameters s d).quotientMap.pullSeries (parameterRoot s d).radicand
  unit := (parameterRoot s d).unit.map _

abbrev parameterCover := (parameterRoot s d).cover

abbrev holonomyCover := (holonomyRoot s d).cover

lemma parameterCover_trivial (g z) : (parameterCover s d).act g z = z :=
  (parameterRoot s d).trivial (orbitParameters s d).trivial ..

lemma parameterCover_closedCoordinates : ClosedCoordinates (parameterCover s d).O :=
  (parameterRoot s d).closedCoordinates (orbitParameters s d).closedCoordinates

def orbitMap : (holonomyCover s d).Map (parameterCover s d) :=
  (parameterRoot s d).lift ((orbitParameters s d).quotientMap.comp (holonomyRoot s d).projection) _
    (holonomyRoot s d).rootFunction_invariantHomogeneous (holonomyRoot s d).rootFunction_sq

lemma orbitMap_projection (p) :
    (parameterRoot s d).projection (orbitMap s d p) = (orbitParameters s d).quotientMap
      ((holonomyRoot s d).projection p) := rfl

lemma orbitMap_swap (p) :
    orbitMap s d ((holonomyRoot s d).swap p) = (parameterRoot s d).swap (orbitMap s d p) :=
  (parameterRoot s d).ext rfl rfl

lemma orbitMap_act (g p) : orbitMap s d ((holonomyCover s d).act g p) = orbitMap s d p := by
  rw [(orbitMap s d).act, parameterCover_trivial]

def underlyingHolonomy : (holonomyCover s d).Map (holonomies s) :=
  (stripHolonomies s d).comp (holonomyRoot s d).projection

def forgetRoot : (parameterCover s d).Map (localParameters s d) :=
  (orbitParameters s d).legMap.comp (parameterRoot s d).projection

lemma forgetRoot_orbitMap (p) :
    forgetRoot s d (orbitMap s d p) = localLegParameters s d ((holonomyRoot s d).projection p) :=
  (orbitParameters s d).commutes _

lemma holonomyCover_ext {p q : (holonomyCover s d).X}
    (hx : underlyingHolonomy s d p = underlyingHolonomy s d q)
    (hz : orbitMap s d p = orbitMap s d q) : p = q :=
  (holonomyRoot s d).ext (Subtype.ext hx) (congrArg (parameterRoot s d).rootFunction.val hz)

lemma holonomyCover_exists {x : (holonomies s).X} {z : (parameterCover s d).X}
    (h : (orbitParameters s d).Profile x ((parameterRoot s d).projection z)) :
    ∃ p : (holonomyCover s d).X, underlyingHolonomy s d p = x ∧ orbitMap s d p = z := by
  obtain ⟨q, rfl, hq⟩ := OrbitParameters.realized h
  have k : ((parameterRoot s d).rootFunction.val z)^2 =
      ((localHolonomies s d).constantCoeff (holonomyRoot s d).radicand).val q :=
    z.square.trans (congrArg ((orbitParameters s d).parameterSpace.constantCoeff (parameterRoot s d).radicand).val hq.symm)
  exact ⟨⟨q, _, k⟩, rfl, (parameterRoot s d).ext hq rfl⟩

lemma holonomyCover_profile (p : (holonomyCover s d).X) :
    (orbitParameters s d).Profile (underlyingHolonomy s d p) ((parameterRoot s d).projection
        (orbitMap s d p)) :=
  (orbitParameters s d).profile_plate _

lemma reg_holonomyCover {X : Type} {O : CoordinateRing X} {f : X → (holonomyCover s d).X}
    (hx : IsRegular O (holonomies s).O (fun x => underlyingHolonomy s d (f x)))
    (hz : IsRegular O (parameterCover s d).O (fun x => orbitMap s d (f x))) :
    IsRegular O (holonomyCover s d).O f := by
  refine (holonomyRoot s d).reg_cover (localizeCoordinates.lift (holonomyDenominators s d) hx ?_)
    (IsPolynomial.scalar.mpr (hz (parameterRoot s d).rootFunction.property))
  rintro _ ⟨a, ha, rfl⟩
  refine ((localizeCoordinates.poly_back _ _ ha).comp ((forgetRoot s d).reg.comp hz)).congr
    (fun x => ?_)
  rw [forgetRoot_orbitMap]; rfl

lemma reverseW_plate (p : (localHolonomies .annulus d).X) :
    (orbitParameters .annulus d).quotientMap (reverseW d p) =
      (orbitParameters .annulus d).quotientMap p :=
  Subtype.ext (count_reverse p.val)

def invertWithRoot : (holonomyCover .annulus d).Map (holonomyCover .annulus d) :=
  (holonomyRoot .annulus d).lift ((reverseW d).comp (holonomyRoot .annulus d).projection) _
    (holonomyRoot .annulus d).rootFunction_invariantHomogeneous <| by
      rw [(holonomyRoot .annulus d).rootFunction_sq]
      apply Subtype.ext; funext p
      exact congrArg ((orbitParameters .annulus d).parameterSpace.constantCoeff
          (parameterRoot .annulus d).radicand).val
        (reverseW_plate d ((holonomyRoot .annulus d).projection p)).symm

lemma invertWithRoot_underlyingHolonomy (p) :
    underlyingHolonomy .annulus d (invertWithRoot d p) = reverse
      (underlyingHolonomy .annulus d p) := rfl

lemma invertWithRoot_orbitMap (p) :
    orbitMap .annulus d (invertWithRoot d p) = orbitMap .annulus d p :=
  (parameterRoot .annulus d).ext (reverseW_plate d _) rfl

def CoordinateEq {X : Type} (O : CoordinateRing X) (x y : X) : Prop :=
  ∀ ⦃a⦄, a ∈ O → a x = a y

lemma CoordinateEq.poly {X : Type} {O : CoordinateRing X} {x y : X} (h : CoordinateEq O x y)
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : X → V} (hf : IsPolynomial O f) :
    f x = f y := by
  induction hf with
  | gen hs _ => simp only [h hs]
  | add _ _ hx hy => simp only [hx,hy]

lemma holonomyCover_coordinateEq {p q : (holonomyCover s d).X}
    (hx : ∀ e', Ad (underlyingHolonomy s d p e') = Ad (underlyingHolonomy s d q e'))
    (hz : orbitMap s d p = orbitMap s d q) :
    CoordinateEq (holonomyCover s d).O p q := by
  let E : CoordinateRing (holonomyCover s d).X := {
    carrier := {f | f p = f q}
    mul_mem' ha hb := congrArg₂ (·*·) ha hb
    add_mem' ha hb := congrArg₂ (·+·) ha hb
    algebraMap_mem' _ := rfl }
  change IsRegular E _ (fun x => x)
  apply reg_holonomyCover
  · exact reg_matrixTuples.mpr (fun e' _ ha =>
      eq_of_Ad (IsPolynomial.scalar.mpr ha) (fun _ _ => DFunLike.congr_fun (hx e') _))
  · exact fun a _ => congrArg a hz

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet GaugeSpace

namespace OrbitSection

lemma edge_cases (s : Surface) (p : Edges s → Prop) (hx : p 0)
    (hy : s ≠ .annulus → p 1) (i) : p i := by
  cases s
  · obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    exact hx
  all_goals
    change Fin 2 at i
    fin_cases i
    · exact hx
    · exact hy (by decide)

def evaluateMatrix (S : GaugeSpace) (x : S.X) :
    (MatrixTwo S.invariantSeriesAlgebra)ˣ →* InvertibleSeries :=
  mapMatrix (S.evaluateInvariant x).toRingHom

lemma reg_evaluateMatrix (S : GaugeSpace) (x) :
    IsRegular S.O proj (fun z => evaluateMatrix S z x) :=
  reg_full
    (RegularMatrixSeries.mk fun i j => (invariantSeries (x.val i j)).regular_coefficients)
    (RegularMatrixSeries.mk fun i j => (invariantSeries
          (x.inv i j)).regular_coefficients).to_constantCoeff

lemma scale_evaluateMatrix (S : GaugeSpace) (x) (c : ℂˣ) (z) :
    evaluateMatrix S (S.scale c z) x = dilate (c : ℂ) (evaluateMatrix S z x) := by
  apply Units.ext
  ext i j : 1
  exact (invariantSeries (x.val i j)).scale ..

variable (s : Surface) (d : Bool)

def traceSeries (i : Legs s) := (forgetRoot s d).pullSeries (localParameter s d i)

def mixedTraceSeries := (parameterRoot s d).projection.pullSeries (orbitParameters s d).mixedTrace

lemma traceSeries_unit (i) : IsUnit (traceSeries s d i) := (localParameter_unit ..).map _

lemma parameterRoot_sq :
    (parameterRoot s d).root ^ 2 = traceSeries s d 0 * (traceSeries s d 0 - 4) := by
  rw [(parameterRoot s d).root_sq]
  change (forgetRoot s d).pullSeries (_ * (_ - 4)) = _
  rw [map_mul, map_sub, map_ofNat]; rfl

def pair :
    NormalizedPair (traceSeries s d 0) (traceSeries s d 1) (mixedTraceSeries s d)
      (parameterRoot s d).root :=
  Classical.choice (NormalizedPair.exists_normalizedPair (unit_two _) (traceSeries_unit ..)
      (traceSeries_unit ..)
    (parameterRoot s d).root_unit (parameterRoot_sq ..) _)

def val (z : (parameterCover s d).X) : NormalizedPair
    ((forgetRoot s d z).val 0)
    ((forgetRoot s d z).val 1)
    ((orbitParameters s d).parameterSpace.evaluateInvariant ((parameterRoot s d).projection z)
        (orbitParameters s d).mixedTrace)
    ((parameterCover s d).evaluateInvariant z (parameterRoot s d).root) :=
  (pair s d).map ((parameterCover s d).evaluateInvariant z).toRingHom

def pairComponents (i : Edges s) : (MatrixTwo (parameterCover s d).invariantSeriesAlgebra)ˣ :=
  if i = 0 then (pair s d).x else (pair s d).y

def tuple (z : (parameterCover s d).X) : (holonomies s).X :=
  fun i => evaluateMatrix (parameterCover s d) z (pairComponents s d i)

lemma first (z) : tuple s d z 0 = (val s d z).x := by
  change evaluateMatrix _ z (pairComponents s d 0) = _
  rw [pairComponents.eq_def, ite_eq_left rfl]; rfl

lemma second (h : s ≠ .annulus) (z) : tuple s d z 1 = (val s d z).y := by
  have k : (1 : Edges s) ≠ 0 := by
    cases s
    · exact (h rfl).elim
    all_goals decide
  change evaluateMatrix _ z (pairComponents s d 1) = _
  rw [pairComponents.eq_def, ite_eq_right k]; rfl

lemma profile (z) :
    (orbitParameters s d).Profile (tuple s d z) ((parameterRoot s d).projection z) where
  first_traceProduct := by rw [first]; exact (val s d z).tx
  second_traceProduct := by
    by_cases h : s = .annulus
    · subst s
      change traceProduct (tuple .annulus d z 0) = (forgetRoot .annulus d z).val 0
      rw [first]; exact (val .annulus d z).tx
    rw [second _ _ h]
    exact (val s d z).ty
  mixedTrace_eq h := by rw [first,second _ _ h]; exact (val s d z).xy

end OrbitSection

variable (s : Surface) (d : Bool)
open OrbitSection

def orbitRepresentative (z : (parameterCover s d).X) : (holonomyCover s d).X :=
  (holonomyCover_exists s d (profile s d z)).choose

lemma underlyingHolonomy_orbitRepresentative (z) :
    underlyingHolonomy s d (orbitRepresentative s d z) = tuple s d z :=
  (holonomyCover_exists s d (profile s d z)).choose_spec.1

lemma orbitMap_orbitRepresentative (z) : orbitMap s d (orbitRepresentative s d z) = z :=
  (holonomyCover_exists s d (profile s d z)).choose_spec.2

lemma reg_orbitRepresentative :
    IsRegular (parameterCover s d).O (holonomyCover s d).O (orbitRepresentative s d) := by
  apply reg_holonomyCover
  · simp only [underlyingHolonomy_orbitRepresentative]
    exact reg_matrixTuples.mpr (fun _ => reg_evaluateMatrix _ _)
  · simp only [orbitMap_orbitRepresentative]
    exact IsRegular.id

lemma scale_orbitRepresentative (c z) :
    orbitRepresentative s d ((parameterCover s d).scale c z) = (holonomyCover s d).scale c
      (orbitRepresentative s d z) := by
  apply holonomyCover_ext
  · rw [(underlyingHolonomy s d).scale, underlyingHolonomy_orbitRepresentative,
        underlyingHolonomy_orbitRepresentative]
    exact funext fun _ => scale_evaluateMatrix ..
  · rw [(orbitMap s d).scale, orbitMap_orbitRepresentative, orbitMap_orbitRepresentative]

lemma underlyingHolonomy_act (g c i) :
    underlyingHolonomy s d ((holonomyCover s d).act g c) i = g * underlyingHolonomy s d c i *
      g⁻¹ := by
  rw [(underlyingHolonomy s d).act]; rfl

lemma underlyingHolonomy_swap (c) :
    underlyingHolonomy s d ((holonomyRoot s d).swap c) = underlyingHolonomy s d c := rfl

lemma orbitRepresentative_invariantHomogeneous (t : T) (z) :
    (holonomyCover .annulus d).act (diagFirst t) (orbitRepresentative .annulus d z) =
      orbitRepresentative .annulus d z := by
  apply holonomyCover_ext
  · funext i
    obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    rw [underlyingHolonomy_act,underlyingHolonomy_orbitRepresentative,first]
    exact NormalizedPair.invariantHomogeneous ..
  · rw [orbitMap_act]

lemma con_swapMatrix : constantUnit swapMatrix = swapMatrix := mapMatrix_swapMatrix _

lemma orbitRepresentative_swap (z) :
    (holonomyRoot .annulus d).swap (orbitRepresentative .annulus d z) =
      (holonomyCover .annulus d).act (constantUnit swapMatrix) (orbitRepresentative .annulus d
          ((parameterRoot .annulus d).swap z)) := by
  apply holonomyCover_ext
  · funext i
    obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    rw [underlyingHolonomy_swap,underlyingHolonomy_act,underlyingHolonomy_orbitRepresentative,underlyingHolonomy_orbitRepresentative,first,first,con_swapMatrix]
    refine (NormalizedPair.swap_x _ _ (unit_two _) rfl ?_).symm
    rw [←GaugeSpace.Map.pullSeries_evaluateInvariant, (parameterRoot .annulus d).swap_root, map_neg]
  · rw [orbitMap_swap, orbitMap_act, orbitMap_orbitRepresentative, orbitMap_orbitRepresentative]

lemma orbitRepresentative_invertWithRoot (z) :
    CoordinateEq (holonomyCover .annulus d).O (invertWithRoot d (orbitRepresentative .annulus d z))
      ((holonomyCover .annulus d).act (constantUnit swapMatrix)
          (orbitRepresentative .annulus d z)) := by
  apply holonomyCover_coordinateEq
  · intro i
    obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    rw [invertWithRoot_underlyingHolonomy, underlyingHolonomy_act, con_swapMatrix]
    change Ad (underlyingHolonomy .annulus d (orbitRepresentative .annulus d z) 0)⁻¹ = _
    rw [underlyingHolonomy_orbitRepresentative,first]
    exact (NormalizedPair.swapMatrix_x _).symm
  · rw [invertWithRoot_orbitMap, orbitMap_act]

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Surjectivity of frame orbits, in the projective sense. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet PowerSeries GaugeSpace

variable (s : Surface) (d : Bool)

private lemma factor (x y : InvertibleSeries)
    (h : IsUnit (pantsDiscriminant (traceProduct x) (traceProduct y) (traceProduct (y*x)⁻¹))) :
    IsUnit (commutatorTrace x y - 2) := by
  rw [traceProduct_inv, pantsDiscriminant, ←mixedTrace_sq] at h
  apply isUnit_of_mul_isUnit_left (y := traceProduct x+traceProduct y+traceProduct
      (y*x)-4+mixedTrace x y)
  rw [fricke]
  convert h using 1
  ring

lemma localHolonomies_commutatorTrace (p : (localHolonomies s d).X) (h : s ≠ .annulus) :
    IsUnit (commutatorTrace (p.val 0) (p.val 1) - 2) := by
  cases s
  · exact (h rfl).elim
  · apply factor
    have k := (localParameter_p .pants d 0 1 2).map
      ((localParameters .pants d).evaluateInvariant (localLegParameters .pants d p))
    simp only [pantsDiscriminant, map_pow, map_sub, map_add, map_mul, map_ofNat] at k
    exact k
  · apply isUnit_of_mul_isUnit_left (y := commutatorTrace (p.val 0) (p.val 1) + 2)
    rw [show ∀ x : Series, (x-2)*(x+2) = x^2-4 by intro; ring, commutatorTrace_sq]
    have k := (localParameter_diff .handle d 2).map
      ((localParameters .handle d).evaluateInvariant (localLegParameters .handle d p))
    rw [map_sub, map_ofNat] at k
    exact k

namespace OrbitSection

private lemma not_tri {x y : InvertibleSeries} (h : IsUnit (commutatorTrace x y - 2))
    (hx : x.val 1 0 = 0) : IsUnit (y.val 1 0) := by
  rw [_root_.PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  intro hy
  have hx' : (base x).val 1 0 = 0 := by
    rw [base_val, constantCoeff_apply, hx, map_zero]
  apply (h.map _root_.PowerSeries.constantCoeff).ne_zero
  rw [map_sub, map_ofNat, const_commutatorTrace, commutatorTrace_tri _ _ hx' hy, sub_self]

lemma val_h_unit (z) (h : s ≠ .annulus) : IsUnit (val s d z).h := by
  have u :
      IsUnit (commutatorTrace (underlyingHolonomy s d (orbitRepresentative s d z) 0)
          (underlyingHolonomy s d (orbitRepresentative s d z) 1) - 2) :=
    localHolonomies_commutatorTrace s d _ h
  rw [underlyingHolonomy_orbitRepresentative,first,second _ _ h] at u
  rw [←NormalizedPair.y10]
  exact not_tri u (by rw [NormalizedPair.first_normalForm]; rfl)

lemma pair_h_unit (h : s ≠ .annulus) : IsUnit (pair s d).h := by
  refine invariantSeriesAlgebra_unit (parameterCover_closedCoordinates s d).idealHasZero _
    (fun z => ?_)
  change IsUnit (((parameterCover s d).evaluateInvariant z).toRingHom _)
  rw [←NormalizedPair.map_h]
  exact val_h_unit _ _ _ h

end OrbitSection

open OrbitSection

def orbitParametrization (p : InvertibleSeries × (parameterCover s d).X) :=
  (holonomyCover s d).act p.1 (orbitRepresentative s d p.2)

lemma orbitMap_orbitParametrization (p) : orbitMap s d (orbitParametrization s d p) = p.2 := by
  rw [orbitParametrization, orbitMap_act, orbitMap_orbitRepresentative]

lemma orbitParametrization_first (p) :
    underlyingHolonomy s d (orbitParametrization s d p) 0 = p.1 * (val s d p.2).x * p.1⁻¹ := by
  rw [orbitParametrization,underlyingHolonomy_act,underlyingHolonomy_orbitRepresentative,first]

lemma orbitParametrization_second (p) (h : s ≠ .annulus) :
    underlyingHolonomy s d (orbitParametrization s d p) 1 = p.1 * (val s d p.2).y * p.1⁻¹ := by
  rw [orbitParametrization, underlyingHolonomy_act, underlyingHolonomy_orbitRepresentative,
      second _ _ h]

lemma orbitRepresentative_covers (c : (holonomyCover s d).X) :
    ∃ g : InvertibleSeries, CoordinateEq (holonomyCover s d).O (orbitParametrization s d
        (g, orbitMap s d c)) c := by
  have t := holonomyCover_profile s d c
  obtain ⟨g, x, y⟩ := (val s d (orbitMap s d c)).similar ((parameterRoot s d).root_unit.map _)
    (val_h_unit _ _ _) t.first_traceProduct t.second_traceProduct t.mixedTrace_eq
  refine ⟨g, holonomyCover_coordinateEq s d ?_ (orbitMap_orbitParametrization ..)⟩
  refine edge_cases s _ ?_ ?_
  · rw [orbitParametrization_first]
    exact x
  · intro h
    rw [orbitParametrization_second _ _ _ h]
    exact y h

lemma orbitRepresentative_ext {V : Type} [AddCommGroup V] [Module ℂ V]
    {f g : (holonomyCover s d).X → V}
    (hf : IsPolynomial (holonomyCover s d).O f) (hg : IsPolynomial (holonomyCover s d).O g)
    (h : ∀ a z, f (orbitParametrization s d (a, z)) = g (orbitParametrization s d (a, z))) :
    ∀ x, f x = g x := by
  intro x
  obtain ⟨a, ha⟩ := orbitRepresentative_covers s d x
  rw [←ha.poly hf, ←ha.poly hg, h]

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Apply density to the framed pair on the pants diamond. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet PowerSeries

lemma traceProduct_of_Ad {x y : InvertibleSeries} (h : Ad x = Ad y) :
    traceProduct x = traceProduct y := by
  ext n
  exact eq_of_Ad (ser_traceProduct n) (fun _ _ => DFunLike.congr_fun h _)

lemma traceProduct_pinch {D : Type} [CommRing D] (t : Dˣ) :
    traceProduct (diagFirst t) = 2 + t.val + t.inv := by
  rw [traceProduct, TraceIdentities.tr, TraceIdentities.tr, ←map_inv, pinch_box, pinch_box,
    Matrix.trace_fin_two, Matrix.trace_fin_two]
  change (t.val+1)*(t.inv+1) = _
  rw [add_mul, mul_add, t.val_inv]; ring

lemma traceProduct_pinch_head (t : T) :
    constantCoeff (traceProduct (diagFirst t)) = symmetrizedTrace (torBase t).val := by
  rw [const_traceProduct, base_pinch, traceProduct_pinch, symmetrizedTrace]
  simp

lemma traceProduct_pinch_first (t : T) (h : _root_.PowerSeries.coeff 1
      (traceProduct (diagFirst t)) ≠ 0) :
    coeff 1 t.val ≠ 0 := by
  intro a
  have k := congrArg (_root_.PowerSeries.coeff 1) t.val_inv
  rw [coeff_one_mul, a, zero_mul, zero_add] at k
  simp only [coeff_one, Nat.reduceEqDiff, ↓reduceIte, mul_eq_zero] at k
  have b := k.resolve_right (torBase t).ne_zero
  apply h
  rw [traceProduct_pinch, map_add, map_add, a, b, show (2 : Series) = 1+1 by norm_num]
  simp

lemma NormalizedPair.x_pinch {u v k d : Series} (l : NormalizedPair u v k d) :
    ∃ t : T, Ad l.x = Ad (diagFirst t) := by
  have h : IsUnit (l.a*l.b) := (l.det_first.trans l.dtx.symm).symm ▸ dt_unit l.x
  obtain ⟨a, ea⟩ := isUnit_of_mul_isUnit_left h
  obtain ⟨b, eb⟩ := isUnit_of_mul_isUnit_right h
  refine ⟨b⁻¹*a, Ad_smul_coordinateEq b.val ?_⟩
  rw [l.first_normalForm, pinch_box, ←ea, ←eb]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp

lemma unit_sqrt (z : Series) (hz : IsUnit z) : ∃ r : T, r.val ^ 2 = z := by
  obtain ⟨a, e⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff z) (n := 2) (by decide)
  have u : IsUnit a := unit_of_sq (by rw [e]; exact hz.map _)
  obtain ⟨q, p, -⟩ := SeriesRoots.exists_sq _ _ ((unit_two _).mul u) e
  exact ⟨(unit_of_sq (x := q) (by rwa [p])).unit, p⟩

lemma avoid_zpow (z : ℂ) (h : symmetrizedTrace z ∉ resonantTraces) (n : ℤ) (hn : n ≠ 0) :
    z ^ n ≠ 1 := by
  intro e
  apply h
  cases n with
  | ofNat n => exact symmetrizedTrace_resonantTraces (n:=n) (by change (n : ℤ) ≠ 0 at hn; omega) e
  | negSucc n =>
    rw [zpow_negSucc, inv_eq_one] at e
    exact symmetrizedTrace_resonantTraces (by omega) e

namespace OrbitSection

lemma conjugate_to_nonresonant (s d z) : ∃ t : T,
    Ad (tuple s d z 0) = Ad (diagFirst t) ∧
    (∀ n : ℤ, n ≠ 0 → (torBase t).val ^ n ≠ 1) ∧
    (d = true → coeff 1 t.val ≠ 0) := by
  rw [first]
  obtain ⟨t, ht⟩ := (val s d z).x_pinch
  refine ⟨t, ht, avoid_zpow _ ?_, fun h => traceProduct_pinch_first _ ?_⟩
  · rw [←traceProduct_pinch_head, ←traceProduct_of_Ad ht, NormalizedPair.tx]
    exact fun h => localParameter_ne s d 0 h (forgetRoot s d z) rfl
  · subst d
    rw [←traceProduct_of_Ad ht, NormalizedPair.tx]
    exact localParameter_first s 0 (forgetRoot s true z)

lemma dense (s) (hs : s ≠ .annulus) (z)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : RationalRep proj V) (v : V)
    (hx : ρ (tuple s true z 0) v = v)
    (hy : ρ (tuple s true z 1) v = v) :
    v ∈ ρ.invariants := by
  obtain ⟨t, ht, n, a⟩ := conjugate_to_nonresonant s true z
  rw [act_of_Ad _ ht] at hx
  rw [second _ _ hs] at hy
  refine jet_density unit_sqrt t n (a rfl) _ ?_ ?_ ?_ ρ v hx hy
  · rw [NormalizedPair.try', ←(val s true z).dty]
    exact dt_unit _
  · rw [NormalizedPair.y10]
    exact val_h_unit _ _ _ hs
  · rw [NormalizedPair.y01]
    exact isUnit_one

end OrbitSection
end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet GaugeSpace

lemma mat_normal : RegularMatrixSeries proj normal := by
  refine (ser_crown.comp proj_regular.reg_inv).congr (fun x => ?_)
  rfl

namespace OrbitDescent
open OrbitSection

variable {s : Surface} {d : Bool} {Q : CoordinateRing (InvertibleSeries × (parameterCover s d).X)}
    (w : IsRegular Q (holonomyCover s d).O (orbitParametrization s d))

include w

lemma evaluate : IsRegular Q (parameterCover s d).O Prod.snd := by
  have h :
      IsRegular Q (parameterCover s d).O (fun p => orbitMap s d (orbitParametrization s d p)) :=
    (orbitMap s d).reg.comp w
  simp only [orbitMap_orbitParametrization] at h
  exact h

lemma evaluate_invariantSeriesAlgebra (f : (parameterCover s d).invariantSeriesAlgebra) :
    RegularSeries Q (fun p => (parameterCover s d).evaluateInvariant p.2 f) :=
  (invariantSeries f).regular_coefficients.comp (OrbitDescent.evaluate w)

lemma strip_invariantSeriesAlgebra {f : (parameterCover s d).invariantSeriesAlgebra} (hf : IsUnit f)
    {m : InvertibleSeries × (parameterCover s d).X → MatrixSeries}
    (hm : RegularMatrixSeries Q (fun p => (parameterCover s d).evaluateInvariant p.2 f • m p)) :
    RegularMatrixSeries Q m := by
  obtain ⟨g, e⟩ := isUnit_iff_exists_inv.mp hf
  refine (RegularMatrixSeries.smul (evaluate_invariantSeriesAlgebra w g) hm).congr (fun p => ?_)
  rw [smul_smul, ←map_mul, mul_comm, e, map_one, one_smul]

lemma see_edge (i : Edges s) :
    RegularMatrixSeries Q (fun p => normal (underlyingHolonomy s d (orbitParametrization s d p)
          i)) :=
  mat_normal.comp (reg_matrixTuples.mp ((underlyingHolonomy s d).reg.comp w) i)

lemma see_flag : RegularMatrixSeries Q (fun p => flag p.1) := by
  apply strip_invariantSeriesAlgebra w (parameterRoot s d).root_unit
  refine ((see_edge w 0).sub
    (RegularMatrixSeries.smul (evaluate_invariantSeriesAlgebra w (pair s d).b) (.const 1))).congr (fun p => ?_)
  rw [orbitParametrization_first]
  exact (val s d p.2).pole _

lemma see_comp : RegularMatrixSeries Q (fun p => Ad p.1 (matrixUnit 1 1)) := by
  simp only [e_one, map_sub, map_one]
  exact (RegularMatrixSeries.const _).sub (see_flag w)

lemma see_right (hs : s ≠ .annulus) : RegularMatrixSeries Q (fun p => Ad p.1 (matrixUnit 0 1)) := by
  have l : RegularMatrixSeries Q (fun p => Ad p.1 (matrixUnit 0 0)) := see_flag w
  refine ((l.mul (see_edge w 1)).mul (see_comp w)).congr (fun p => ?_)
  rw [orbitParametrization_second _ _ _ hs, NormalizedPair.strip, NormalizedPair.y01, one_smul]

lemma see_left (hs : s ≠ .annulus) : RegularMatrixSeries Q (fun p => Ad p.1 (matrixUnit 1 0)) := by
  apply strip_invariantSeriesAlgebra w (pair_h_unit s d hs)
  have l : RegularMatrixSeries Q (fun p => Ad p.1 (matrixUnit 0 0)) := see_flag w
  refine (((see_comp w).mul (see_edge w 1)).mul l).congr (fun p => ?_)
  rw [orbitParametrization_second _ _ _ hs, NormalizedPair.strip, NormalizedPair.y10]
  rw [show (val s d p.2).h = (parameterCover s d).evaluateInvariant p.2
      (pair s d).h from NormalizedPair.map_h ..]

lemma see_proj (hs : s ≠ .annulus) : IsRegular Q proj Prod.fst := by
  refine reg_proj.mpr (fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact see_flag w
  · exact see_right w hs
  · exact see_left w hs
  · exact see_comp w

lemma see {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : InvertibleSeries × (parameterCover s d).X → V}
    (hf : IsPolynomial (proj.prod (parameterCover s d).O) f)
    (hi : s = .annulus → ∀ g (t : T) z, f (g * diagFirst t, z) = f (g, z)) :
    IsPolynomial Q f := by
  by_cases hs : s ≠ .annulus
  · exact hf.comp ((see_proj w hs).pair (OrbitDescent.evaluate w))
  let Q₁ : CoordinateRing InvertibleSeries := Q.comap (IsRegular.pre Prod.fst)
  have he : RegularMatrixSeries Q₁ flag :=
    RegularMatrixSeries.mk fun i j n =>
      IsPolynomial.scalar.mpr (show _ ∈ Q from IsPolynomial.scalar.mp ((see_flag w).entry i j n))
  have hc := poly_flag he hf.curry (fun g t => funext (hi (not_ne_iff.mp hs) g t))
  have hr : IsRegular Q Q₁ Prod.fst := fun _ h => h
  have both : IsPolynomial (Q₁.prod (parameterCover s d).O) f :=
    hc.uncurry fun g => hf.comp ((IsRegular.const g).pair IsRegular.id)
  exact both.comp (hr.pair (OrbitDescent.evaluate w))

end OrbitDescent

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma extend_poly {X Y : Type} {O : CoordinateRing X} {u : Y → X} {f : Y → V}
    (hf : IsPolynomial (O.map (IsRegular.pre u)) f) :
    ∃ g, IsPolynomial O g ∧ ∀ y, g (u y) = f y := by
  induction hf with
  | gen hs v =>
    obtain ⟨s, hs, rfl⟩ := hs
    exact ⟨_, IsPolynomial.gen hs v, fun _ => rfl⟩
  | add _ _ i j =>
    obtain ⟨_, hg, g⟩ := i
    obtain ⟨_, hh, h⟩ := j
    exact ⟨_, hg.add hh, fun y => congrArg₂ (·+·) (g y) (h y)⟩

lemma orbitRepresentative_functions {s : Surface} {d : Bool}
    {f : InvertibleSeries × (parameterCover s d).X → V}
    (hf : IsPolynomial (proj.prod (parameterCover s d).O) f)
    (hi : s = .annulus → ∀ g (t : T) z, f (g * diagFirst t, z) = f (g, z)) :
    ∃ h, IsPolynomial (holonomyCover s d).O h ∧
      ∀ g z, h (orbitParametrization s d (g, z)) = f (g, z) := by
  let Q := (holonomyCover s d).O.map (IsRegular.pre (orbitParametrization s d))
  have w : IsRegular Q (holonomyCover s d).O (orbitParametrization s d) := fun _ ha => ⟨_, ha, rfl⟩
  obtain ⟨h, poly, e⟩ := extend_poly (OrbitDescent.see w hf hi)
  exact ⟨h, poly, fun _ _ => e _⟩

end JetCharts

end

end OAI.Geometry.ExoticSphere
