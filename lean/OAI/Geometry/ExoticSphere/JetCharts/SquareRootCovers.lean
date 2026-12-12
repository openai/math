import OAI.Geometry.ExoticSphere.JetCharts.GaugeSpaces
import OAI.Geometry.ExoticSphere.JetCharts.TraceIdentities

/-!
Adjoining a square root extends the regular coordinates and the gauge action. Negation of the root
acts by a deck involution.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet

variable {X : Type} {Q : CoordinateRing X}

lemma IdealHasZero.poly_inv (h : IdealHasZero Q) {f : X → ℂ}
    (hf : IsPolynomial Q f) (hne : ∀ x, f x ≠ 0) :
    IsPolynomial Q (fun x => (f x)⁻¹) := by
  obtain ⟨b, e⟩ := isUnit_iff_exists_inv.mp (h.unit (f := ⟨f, IsPolynomial.scalar.mp hf⟩) hne)
  exact (IsPolynomial.scalar.mpr b.property).congr fun x =>
    (inv_eq_of_mul_eq_one_right (show f x * b.val x = 1 from congrArg (evaluate Q x) e)).symm

lemma IdealHasZero.ser_inv (h : IdealHasZero Q) {f : X → T}
    (hf : RegularSeries Q (fun x => (f x).val)) :
    RegularSeries Q (fun x => (f x).inv) :=
  hf.inv ((h.poly_inv hf.constantCoeff (fun x => (torBase (f x)).ne_zero)).congr
    fun x => inv_eq_of_mul_eq_one_right (torBase (f x)).val_inv)

lemma IdealHasZero.poly_matrix_inv (h : IdealHasZero Q) {f : X → G}
    (hf : IsPolynomial Q (fun x => (f x).val)) :
    IsPolynomial Q (fun x => (f x).inv) := by
  have t := hf.map (Matrix.traceLinearMap _ ℂ ℂ)

  have a : IsPolynomial Q (fun x => (f x).val.adjugate) :=
    ((t.smul (IsPolynomial.const (1 : M))).sub hf).congr
      (fun x => (TraceIdentities.adj _).symm)
  have d : IsPolynomial Q (fun x => det (f x)) := by
    have e (i j) : IsPolynomial Q (fun x => (f x).val i j) :=
      hf.map (Matrix.entryLinearMap ℂ _ i j)
    exact (((e 0 0).mul (e 1 1)).sub ((e 0 1).mul (e 1 0))).congr
      (fun _ => (Matrix.det_fin_two _).symm)
  exact ((h.poly_inv d (fun _ => det_ne _)).smul a).congr (fun x => (inv_eq _).symm)

lemma IdealHasZero.reg_proj (h : IdealHasZero Q) {f : X → InvertibleSeries}
    (hf : RegularMatrixSeries Q (fun x => (f x).val)) :
    IsRegular Q proj f :=
  reg_full hf (h.poly_matrix_inv hf.to_constantCoeff)

namespace RegularDivision

variable {E : Type}

abbrev Raw (E : Type) := params (E × Fin 2 × Fin 2)

def box (i : E) (x : (Raw E).X) : MatrixSeries := Matrix.of fun a b => x (i, a, b)

lemma boxSer (i : E) : RegularMatrixSeries (Raw E).O (box i) :=
  RegularMatrixSeries.mk (fun a b => coordinate_regularSeries (i, a, b))

def determinantCoeff (i : E) : (Raw E).O :=
  ⟨_, IsPolynomial.scalar.mp (boxSer i).det.constantCoeff⟩

lemma unit_iff (i : E) (x : (Raw E).X) :
    IsUnit (box i x) ↔ (determinantCoeff i).val x ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  rfl

def pour (x : nonvanishingLocus (Set.range (determinantCoeff (E := E)))) : (matrixTuples E).X :=
  fun i => ((unit_iff i x.val).mpr (x.property _ ⟨i, rfl⟩)).unit

lemma onto : Function.Surjective (pour (E := E)) := by
  intro f
  let x : (Raw E).X := fun p => (f p.1).val p.2.1 p.2.2
  have h : ∀ a ∈ Set.range determinantCoeff, a.val x ≠ 0 := by
    rintro _ ⟨i, rfl⟩
    exact (unit_iff i x).mp (f i).isUnit
  exact ⟨⟨x, h⟩, funext (fun _ => Units.ext rfl)⟩

end RegularDivision

open RegularDivision

lemma detectsLocalization_matrixTuples (E : Type) [Countable E] :
    DetectsLocalization (matrixTuples E).O := by
  have a :=
    localizeCoordinates.closedCoordinates _ (Set.countable_range (RegularDivision.determinantCoeff
          (E := E))) (closedCoordinates_params _)
  refine a.detectsLocalization.onto ?_ onto
  exact reg_matrixTuples.mpr (fun i => a.idealHasZero.reg_proj
      ((boxSer i).comp (localizeCoordinates.reg _)))

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts.GaugeSpace

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet PowerSeries

structure InvariantSeries (S : GaugeSpace) (f : S.X → Series) : Prop where
  regular_coefficients : RegularSeries S.O f
  scale (z x) : f (S.scale z x) = rescale (z : ℂ) (f x)
  act (g x) : f (S.act g x) = f x

def invariantSeriesAlgebra (S : GaugeSpace) : Subalgebra ℂ (S.X → Series) where
  carrier := {f | S.InvariantSeries f}
  mul_mem' {a b} x y :=
    let hx : S.InvariantSeries a := x
    let hy : S.InvariantSeries b := y
    ⟨hx.regular_coefficients.mul hy.regular_coefficients,fun _ _ => by rw [Pi.mul_apply,Pi.mul_apply,hx.scale,hy.scale,map_mul],
      fun _ _ => by rw [Pi.mul_apply,Pi.mul_apply,hx.act,hy.act]⟩
  add_mem' {a b} x y :=
    let hx : S.InvariantSeries a := x
    let hy : S.InvariantSeries b := y
    ⟨hx.regular_coefficients.add hy.regular_coefficients,fun _ _ => by rw [Pi.add_apply,Pi.add_apply,hx.scale,hy.scale,map_add],
      fun _ _ => by rw [Pi.add_apply,Pi.add_apply,hx.act,hy.act]⟩
  algebraMap_mem' z := by
    change S.InvariantSeries (fun _ => algebraMap ℂ Series z)
    rw [algebraMap_eq]
    refine ⟨.const _, fun t _ => ?_, fun _ _ => rfl⟩
    ext n
    rw [coeff_rescale, coeff_C]
    split
    · subst n; simp
    rw [mul_zero]

variable {S T : GaugeSpace}

lemma invariantSeries (t : S.invariantSeriesAlgebra) : S.InvariantSeries t.val := t.property

def evaluateInvariant (S : GaugeSpace) (x : S.X) : S.invariantSeriesAlgebra →ₐ[ℂ] Series :=
  (Pi.evalAlgHom ℂ (fun _ => Series) x).comp S.invariantSeriesAlgebra.val

lemma evaluateInvariant_ext {a b : S.invariantSeriesAlgebra} (h : ∀ x, S.evaluateInvariant x a =
      S.evaluateInvariant x b) :
    a = b := Subtype.ext (funext h)

def constantCoeff (S : GaugeSpace) : S.invariantSeriesAlgebra →ₐ[ℂ] S.O where
  toFun t := ⟨_, IsPolynomial.scalar.mp (invariantSeries t).regular_coefficients.constantCoeff⟩
  map_one' := Subtype.ext (funext fun _ => map_one _root_.PowerSeries.constantCoeff)
  map_mul' a b := Subtype.ext (funext fun x => map_mul _root_.PowerSeries.constantCoeff (a.val x) (b.val x))
  map_zero' := Subtype.ext (funext fun _ => map_zero _root_.PowerSeries.constantCoeff)
  map_add' a b := Subtype.ext (funext fun x => map_add _root_.PowerSeries.constantCoeff (a.val x) (b.val x))
  commutes' c := Subtype.ext (funext fun _ => by
    change _root_.PowerSeries.constantCoeff (algebraMap ℂ Series c) = c
    rw [algebraMap_eq]; simp)

lemma constantCoeff_val (S : GaugeSpace) (t) (x) :
    (S.constantCoeff t).val x = _root_.PowerSeries.constantCoeff (S.evaluateInvariant x t) := rfl

lemma constantCoeff_invariantHomogeneous (t : S.invariantSeriesAlgebra) :
    S.InvariantHomogeneous (S.constantCoeff t) 0 := by
  refine ⟨fun _ _ => congrArg _root_.PowerSeries.constantCoeff ((invariantSeries t).act ..),
      fun z x => ?_⟩
  rw [zpow_zero, one_mul]
  change _root_.PowerSeries.constantCoeff (t.val _) = _root_.PowerSeries.constantCoeff (t.val x)
  rw [(invariantSeries t).scale, ←coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]

def Map.pullSeries (f : S.Map T) : T.invariantSeriesAlgebra →ₐ[ℂ] S.invariantSeriesAlgebra where
  toFun t := ⟨fun x => t.val (f x),
    (invariantSeries t).regular_coefficients.comp f.reg,
    fun _ _ => by rw [f.scale,(invariantSeries t).scale],
    fun _ _ => by rw [f.act,(invariantSeries t).act]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma Map.pullSeries_constantCoeff (f : S.Map T) (t) :
    S.constantCoeff (f.pullSeries t) = f.pull (T.constantCoeff t) := rfl

lemma Map.pullSeries_evaluateInvariant (f : S.Map T) (t) (x) :
    S.evaluateInvariant x (f.pullSeries t) = T.evaluateInvariant (f x) t := rfl

lemma invariantSeriesAlgebra_unit (h : IdealHasZero S.O) (t : S.invariantSeriesAlgebra)
    (u : ∀ x, IsUnit (S.evaluateInvariant x t)) : IsUnit t := by
  let v := fun x => (u x).unit.inv
  have ev (x) : t.val x * v x = 1 := (u x).unit.val_inv
  have e : S.InvariantSeries v := by
    refine ⟨h.ser_inv (f := fun x => (u x).unit) (invariantSeries t).regular_coefficients,
      fun z x => ?_, fun g x => ?_⟩
    · apply IsUnit.mul_right_inj (u (S.scale z x)) |>.mp
      change t.val _ * _ = t.val _ * _
      rw [ev, (invariantSeries t).scale, ←map_mul, ev, map_one]

    · apply IsUnit.mul_right_inj (u (S.act g x)) |>.mp
      change t.val _ * _ = t.val _ * _
      rw [ev, (invariantSeries t).act, ev]
  exact isUnit_iff_exists_inv.mpr ⟨⟨v, e⟩, Subtype.ext (funext ev)⟩

lemma invariantSeriesAlgebra_unit_constantCoeff (h : IdealHasZero S.O)
    (t : S.invariantSeriesAlgebra)
    (u : ∀ x, (S.constantCoeff t).val x ≠ 0) : IsUnit t :=
  invariantSeriesAlgebra_unit h t (fun _ => _root_.PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (u _)))

end JetCharts.GaugeSpace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open PowerSeries

namespace SeriesRoots

open Finset

variable {R : Type} [CommRing R] (p : PowerSeries R) (a b : R)

def center (n : ℕ) :=
  ((antidiagonal n).erase (n, 0)).erase (0, n)

lemma center_lt (n : ℕ) (j : center n) :
    j.val.1 < n ∧ j.val.2 < n := by
  obtain ⟨⟨x, y⟩, h⟩ := j
  simp [center] at h
  exact show x < n ∧ y < n by omega

def rootCoeff : ℕ → R
  | 0 => a
  | n+1 =>
    (coeff (n+1) p -
      ∑ j ∈ (center (n+1)).attach, rootCoeff j.val.1 * rootCoeff j.val.2) * b
termination_by n => n
decreasing_by
  · exact (center_lt _ _).1
  · exact (center_lt _ _).2

lemma row_step (hb : b * (2*a) = 1) (n : ℕ) :
    rootCoeff p a b (n+1) * (2*a) =
      coeff (n+1) p -
      ∑ j ∈ center (n+1), rootCoeff p a b j.1 * rootCoeff p a b j.2 := by
  rw [rootCoeff, mul_assoc, hb, mul_one, ←sum_attach (center (n+1))]

lemma exists_sq (hu : IsUnit (2*a)) (e : a^2 = _root_.PowerSeries.constantCoeff p) :
    ∃ q : PowerSeries R, q^2 = p ∧ _root_.PowerSeries.constantCoeff q = a := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp hu
  let q := mk (rootCoeff p a b)
  have q0 : _root_.PowerSeries.constantCoeff q = a := by
    rw [←coeff_zero_eq_constantCoeff]
    dsimp [q]
    rw [coeff_mk, rootCoeff]
  refine ⟨q, ?_, q0⟩
  ext n
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff,map_pow,q0,e]
  | succ n =>
    simp only [q, pow_two, coeff_mul, coeff_mk]
    have i : (n+1,0) ∈ antidiagonal (n+1) := by simp
    have j : (0,n+1) ∈ (antidiagonal (n+1)).erase (n+1,0) := by simp
    rw [←sum_erase_add _ _ i, ←sum_erase_add _ _ j]
    dsimp only
    rw [show rootCoeff p a b 0 = a by rw [rootCoeff]]
    have h := row_step p a b hb n
    unfold center at h
    linear_combination h

end SeriesRoots

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet

lemma unit_two (A : Type) [CommRing A] [Algebra ℂ A] : IsUnit (2 : A) := by
  have h : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_ofNat] using h.map (algebraMap ℂ A)

lemma unit_of_sq {A : Type} [CommRing A] {x : A} (u : IsUnit (x^2)) :
    IsUnit x :=
  isUnit_of_mul_isUnit_left (show IsUnit (x*x) by rwa [←pow_two])

lemma uniq_sq {x y : Series}
    (sq : x ^ 2 = y ^ 2)
    (e : _root_.PowerSeries.constantCoeff x = _root_.PowerSeries.constantCoeff y)
    (h : _root_.PowerSeries.constantCoeff x ≠ 0) : x = y := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with e'|e'
  · exact e'
  exfalso
  apply h
  have : _root_.PowerSeries.constantCoeff x = -_root_.PowerSeries.constantCoeff x := by
    rw [e]
    nth_rw 1 [←e]
    rw [e', map_neg]
  linear_combination this / 2

namespace GaugeSpace

variable {S : GaugeSpace}

private def expandSeries (t : S.invariantSeriesAlgebra) : PowerSeries S.O :=
  PowerSeries.mk (fun n => ⟨_, IsPolynomial.scalar.mp ((invariantSeries t).regular_coefficients n)⟩)

private lemma expandSeries_const (t : S.invariantSeriesAlgebra) :
    _root_.PowerSeries.constantCoeff (expandSeries t) = S.constantCoeff t := by
  rw [←coeff_zero_eq_constantCoeff, expandSeries, coeff_mk]
  exact Subtype.ext (funext fun _ => coeff_zero_eq_constantCoeff_apply _)

private def evaluateSeries (x : S.X) : PowerSeries S.O →+* Series :=
  map (evaluate _ x).toRingHom

private lemma evaluateSeries_coeff (x : S.X) (q : PowerSeries S.O) (n) :
    coeff n (evaluateSeries x q) = (coeff n q).val x :=
  coeff_map ..

private lemma evaluateSeries_const (x : S.X) (q : PowerSeries S.O) :
    _root_.PowerSeries.constantCoeff (evaluateSeries x q) = (_root_.PowerSeries.constantCoeff q).val x := by
  simpa only [coeff_zero_eq_constantCoeff] using evaluateSeries_coeff x q 0

private lemma evaluateSeries_expandSeries (t : S.invariantSeriesAlgebra) (x) :
    evaluateSeries x (expandSeries t) = t.val x := by
  ext n
  rw [evaluateSeries_coeff, expandSeries, coeff_mk]

lemma invariantSeriesAlgebra_sqrt (t : S.invariantSeriesAlgebra) (u : IsUnit t)
    (a : S.O) (sq : a ^ 2 = S.constantCoeff t)
    (h : S.InvariantHomogeneous a 0) :
    ∃ r : S.invariantSeriesAlgebra, r ^ 2 = t ∧ S.constantCoeff r = a := by
  have aunit : IsUnit a := unit_of_sq (sq.symm ▸ u.map S.constantCoeff)
  obtain ⟨q, p, c⟩ := SeriesRoots.exists_sq (expandSeries t) a ((unit_two _).mul aunit)
    (by rw [expandSeries_const, sq])
  have p' (x) : evaluateSeries x q ^ 2 = t.val x := by rw [←map_pow,p,evaluateSeries_expandSeries]
  have c' (x) : _root_.PowerSeries.constantCoeff (evaluateSeries x q) = a.val x := by rw [evaluateSeries_const,c]
  have n (x) : _root_.PowerSeries.constantCoeff (evaluateSeries x q) ≠ 0 := by
    rw [c']; exact (aunit.map (evaluate _ x)).ne_zero
  suffices ev : S.InvariantSeries (fun x => evaluateSeries x q) from
    ⟨⟨_, ev⟩, Subtype.ext (funext p'), Subtype.ext (funext c')⟩

  refine ⟨?_, fun z x => uniq_sq ?_ ?_ (n _), fun g x => uniq_sq ?_ ?_ (n _)⟩
  · intro k
    exact (IsPolynomial.scalar.mpr (_root_.PowerSeries.coeff k q).property).congr
      (fun x => (evaluateSeries_coeff ..).symm)
  · rw [←map_pow (rescale _), p', p', (invariantSeries t).scale]
  · have r (w : Series) : _root_.PowerSeries.constantCoeff (rescale (z : ℂ) w) = _root_.PowerSeries.constantCoeff w := by
      rw [←coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]
    rw [r, c', c', h.scale, zpow_zero, one_mul]
  · rw [p', p', (invariantSeries t).act]
  · rw [c', c', h.act]

lemma uniq_invariantSeriesAlgebra_sq {r t : S.invariantSeriesAlgebra} (u : IsUnit r)
    (e : S.constantCoeff r = S.constantCoeff t)
    (p : r ^ 2 = t ^ 2) : r = t := by
  apply evaluateInvariant_ext
  intro x
  apply uniq_sq
  · rw [←map_pow, ←map_pow, p]
  · rw [←constantCoeff_val, ←constantCoeff_val, e]
  · exact ((u.map (S.evaluateInvariant x)).map _root_.PowerSeries.constantCoeff).ne_zero

end GaugeSpace
end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace JetCharts.GaugeSpace

open OAI.RepresentationTheory.Algebraic Function

variable {S T U : GaugeSpace}

lemma InvariantHomogeneous.unity (S : GaugeSpace) : S.InvariantHomogeneous 1 0 :=
  ⟨fun _ _ => rfl, fun _ _ => by rw [zpow_zero, one_mul]; rfl⟩

lemma InvariantHomogeneous.mul_flat {a b : S.O} (ha : S.InvariantHomogeneous a 0)
    (hb : S.InvariantHomogeneous b 0) :
    S.InvariantHomogeneous (a*b) 0 := by
  refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
  · exact congrArg₂ (·*·) (ha.act ..) (hb.act ..)
  · change a.val _ * b.val _ = _
    rw [ha.scale, hb.scale, zpow_zero, one_mul, one_mul, one_mul]
    rfl

structure Map.FiniteBasis (f : S.Map T) {ι : Type} [Fintype ι] (b : ι → S.O) : Prop where
  invariantHomogeneous (i) : S.InvariantHomogeneous (b i) 0
  expand : Bijective (fun a : ι → T.O => ∑ i, f.pull (a i) * b i)

lemma Map.FiniteBasis.comp {f : S.Map T} {g : T.Map U} {ι κ : Type} [Fintype ι] [Fintype κ]
    {b : ι → S.O} {c : κ → T.O} (hb : f.FiniteBasis b) (hc : g.FiniteBasis c) :
    (g.comp f).FiniteBasis (fun k : ι × κ => f.pull (c k.2) * b k.1) := by
  refine ⟨fun k => ((hc.invariantHomogeneous k.2).pull f).mul_flat (hb.invariantHomogeneous k.1),
      ?_⟩
  let e := Equiv.ofBijective _ hc.expand
  let t := Equiv.ofBijective _ hb.expand
  let p : (ι × κ → U.O) ≃ S.O :=
    ((Equiv.curry ..).trans (Equiv.piCongrRight (fun _ => e))).trans t
  suffices
      (fun a : ι × κ → U.O => ∑ i, (g.comp f).pull (a i) * (f.pull (c i.2) * b i.1)) = p by
    rw [this]; exact p.bijective
  funext a
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, f.pull (g.pull (a (i, j))) * (f.pull (c j) * b i)) =
    ∑ i, f.pull (∑ j, g.pull (a (i, j)) * c j) * b i
  simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]

structure SquareRootCover (S : GaugeSpace) where
  radicand : S.invariantSeriesAlgebra
  unit : IsUnit radicand

namespace SquareRootCover
variable (t : SquareRootCover S)

structure Point where
  x : S.X
  z : ℂ
  square : z ^ 2 = (S.constantCoeff t.radicand).val x

lemma Point.ext {t : SquareRootCover S} {p q : t.Point} (hx : p.x = q.x) (hz : p.z = q.z) :
    p = q := by cases p; cases q; congr

private def coordinates := adjoinCoordinates S.O (@Point.x S t) (fun _ : Unit => Point.z)

private lemma reg_coordinates : IsRegular t.coordinates S.O Point.x := adjoinCoordinates.reg ..

private lemma poly_coordinates : IsPolynomial t.coordinates Point.z :=
  IsPolynomial.scalar.mpr (adjoinCoordinates.key S.O (@Point.x S t) (fun _ : Unit => Point.z)
      ()).property

def cover : GaugeSpace where
  X := t.Point
  O := t.coordinates
  scale c p := ⟨S.scale c p.x, p.z, by rw [p.square, (constantCoeff_invariantHomogeneous _).scale, zpow_zero, one_mul]⟩
  act g p := ⟨S.act g p.x, p.z, by rw [p.square, (constantCoeff_invariantHomogeneous _).act]⟩
  reg_scale := adjoinCoordinates.lift (S.reg_scale.comp (IsRegular.fst.pair (t.reg_coordinates.comp IsRegular.snd)))
    (fun _ => t.poly_coordinates.comp (u := Prod.snd) IsRegular.snd)
  reg_act := adjoinCoordinates.lift (S.reg_act.comp (IsRegular.fst.pair (t.reg_coordinates.comp IsRegular.snd)))
    (fun _ => t.poly_coordinates.comp (u := Prod.snd) IsRegular.snd)
  scale_one _ := Point.ext (S.scale_one _) rfl
  act_one _ := Point.ext (S.act_one _) rfl
  scale_mul _ _ _ := Point.ext (S.scale_mul ..) rfl
  act_mul _ _ _ := Point.ext (S.act_mul ..) rfl
  scale_act _ _ _ := Point.ext (S.scale_act ..) rfl

def projection : t.cover.Map S := ⟨Point.x, t.reg_coordinates, fun _ _ => rfl, fun _ _ => rfl⟩

def rootFunction : t.cover.O := ⟨Point.z, IsPolynomial.scalar.mp t.poly_coordinates⟩

lemma rootFunction_sq : t.rootFunction ^ 2 = t.projection.pull (S.constantCoeff t.radicand) :=
  Subtype.ext (funext Point.square)

lemma rootFunction_unit : IsUnit t.rootFunction :=
  unit_of_sq (by rw [rootFunction_sq]; exact (t.unit.map _).map _)

lemma rootFunction_invariantHomogeneous : t.cover.InvariantHomogeneous t.rootFunction 0 :=
  ⟨fun _ _ => rfl, fun _ _ => by rw [zpow_zero, one_mul]; rfl⟩

lemma ext {p q : t.cover.X} (h : t.projection p = t.projection q)
    (k : t.rootFunction.val p = t.rootFunction.val q) : p = q := Point.ext h k

lemma surj : Surjective t.projection := by
  intro x
  obtain ⟨z, h⟩ :=
    IsAlgClosed.exists_pow_nat_eq ((S.constantCoeff t.radicand).val x) (n := 2) (by decide)
  exact ⟨⟨x, z, h⟩, rfl⟩

lemma pull_inj : Injective t.projection.pull := by
  intro a b h
  apply Subtype.ext; funext x
  obtain ⟨p, rfl⟩ := t.surj x
  exact congrArg (evaluate _ p) h

lemma trivial (h : ∀ g x, S.act g x = x) (g p) : t.cover.act g p = p :=
  t.ext (h ..) rfl

lemma reg_cover {X : Type} {O : CoordinateRing X} {f : X → t.cover.X}
    (hx : IsRegular O S.O (fun z => t.projection (f z)))
    (hk : IsPolynomial O (fun z => t.rootFunction.val (f z))) :
    IsRegular O t.cover.O f := adjoinCoordinates.lift hx (fun _ => hk)

lemma closedCoordinates (h : ClosedCoordinates S.O) : ClosedCoordinates t.cover.O := by
  apply adjoinCoordinates.closedCoordinates h
  intro χ x hx
  change t.cover.O →ₐ[ℂ] ℂ at χ
  change ∀ a, χ (t.projection.pull a) = a.val x at hx
  have k : χ t.rootFunction ^ 2 = (S.constantCoeff t.radicand).val x := by rw [←map_pow,t.rootFunction_sq,hx]
  exact ⟨⟨x, χ t.rootFunction, k⟩, rfl, fun _ => rfl⟩

def lift (f : T.Map S) (a : T.O) (ha : T.InvariantHomogeneous a 0)
    (k : a^2 = f.pull (S.constantCoeff t.radicand)) : T.Map t.cover where
  toFun x := ⟨f x, a.val x, congrArg (evaluate _ x) k⟩
  reg := t.reg_cover f.reg (IsPolynomial.scalar.mpr a.property)
  scale z x := t.ext (f.scale z x) (show a.val (T.scale z x) = a.val x by
    rw [ha.scale, zpow_zero, one_mul])
  act g x := t.ext (f.act g x) (ha.act g x)

def swap : t.cover.Map t.cover :=
  t.lift t.projection (-t.rootFunction)
    ⟨fun _ _ => rfl, fun _ _ => by rw [zpow_zero, one_mul]; rfl⟩
    (by rw [←t.rootFunction_sq]; ring)

lemma projection_swap (p) : t.projection (t.swap p) = t.projection p := rfl

lemma swap_rootFunction : t.swap.pull t.rootFunction = -t.rootFunction := rfl

lemma swap_pull (a) : t.swap.pull (t.projection.pull a) = t.projection.pull a := rfl

@[elab_as_elim] lemma induction
    (p : t.cover.O → Prop)
    (base : ∀ a, p (t.projection.pull a))
    (delta : p t.rootFunction)
    (add : ∀ a b, p a → p b → p (a+b))
    (mul : ∀ a b, p a → p b → p (a*b))
    (v : t.cover.O) : p v :=
  adjoinCoordinates.induction (O := S.O) (p := @Point.x S t) (f := fun _ : Unit => Point.z) p
    base (fun _ => delta) add mul v

lemma spans (a : t.cover.O) :
    ∃ x y : S.O, t.projection.pull x + t.projection.pull y * t.rootFunction = a := by
  induction a using t.induction with
  | base a => exact ⟨a,0,by simp⟩
  | delta => exact ⟨0,1,by simp⟩
  | add a b ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨z, w, rfl⟩ := hb
    exact ⟨x+z, y+w, by rw [map_add, map_add]; ring⟩
  | mul a b ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨z, w, rfl⟩ := hb
    refine ⟨x*z + y*w*S.constantCoeff t.radicand, x*w+y*z, ?_⟩
    simp only [map_add, map_mul, ←t.rootFunction_sq]
    ring

lemma sep {x y z w : S.O} (h : t.projection.pull y * t.rootFunction + t.projection.pull x =
      t.projection.pull w * t.rootFunction + t.projection.pull z) :
    x = z ∧ y = w := by
  have hh := congrArg t.swap.pull h
  simp only [map_add, map_mul, swap_pull, swap_rootFunction] at hh
  have e : t.projection.pull x = t.projection.pull z :=
    (unit_two _).mul_right_inj.mp (by linear_combination hh + h)
  rw [e] at h
  exact ⟨t.pull_inj e, t.pull_inj (t.rootFunction_unit.mul_left_inj.mp (add_right_cancel h))⟩

lemma finiteBasis :
    t.projection.FiniteBasis (fun bit : Bool => if bit then t.rootFunction else 1) := by
  constructor
  · intro bit
    cases bit
    · exact .unity _
    · exact t.rootFunction_invariantHomogeneous
  simp only [Fintype.sum_bool, Bool.false_eq_true,↓reduceIte, mul_one]
  constructor
  · intro f g h
    obtain ⟨h, k⟩ := t.sep h
    funext bit
    cases bit
    · exact h
    · exact k
  · intro a
    obtain ⟨x, y, rfl⟩ := t.spans a
    exact ⟨fun bit => if bit then y else x, add_comm ..⟩

private lemma root_exists : ∃ v : t.cover.invariantSeriesAlgebra,
    v^2 = t.projection.pullSeries t.radicand ∧ t.cover.constantCoeff v = t.rootFunction :=
  invariantSeriesAlgebra_sqrt _ (t.unit.map _) t.rootFunction t.rootFunction_sq
    t.rootFunction_invariantHomogeneous

def root : t.cover.invariantSeriesAlgebra := t.root_exists.choose

lemma root_sq : t.root^2 = t.projection.pullSeries t.radicand := t.root_exists.choose_spec.1

lemma root_constantCoeff : t.cover.constantCoeff t.root = t.rootFunction :=
  t.root_exists.choose_spec.2

lemma root_unit : IsUnit t.root :=
  unit_of_sq (by rw [t.root_sq]; exact t.unit.map _)

lemma swap_root : t.swap.pullSeries t.root = -t.root := by
  refine uniq_invariantSeriesAlgebra_sq (t.root_unit.map _) ?_ ?_
  · rw [Map.pullSeries_constantCoeff, map_neg, t.root_constantCoeff, t.swap_rootFunction]
  · rw [show (-t.root)^2 = t.root^2 by ring, ←map_pow, t.root_sq]; rfl

def rootLift (f : T.Map S) (v : T.invariantSeriesAlgebra)
    (h : v^2 = f.pullSeries t.radicand) : T.Map t.cover :=
  t.lift f (T.constantCoeff v) (constantCoeff_invariantHomogeneous v)
    (by rw [←map_pow, h, Map.pullSeries_constantCoeff])

lemma rootLift_pullSeries (f : T.Map S) (v : T.invariantSeriesAlgebra) (h) :
    (t.rootLift f v h).pullSeries t.root = v := by
  refine uniq_invariantSeriesAlgebra_sq (t.root_unit.map _) ?_ ?_
  · rw [Map.pullSeries_constantCoeff, t.root_constantCoeff]; rfl
  · rw [h, ←map_pow, t.root_sq]; rfl

end SquareRootCover
end JetCharts.GaugeSpace

end

end OAI.Geometry.ExoticSphere
