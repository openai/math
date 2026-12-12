import OAI.Algebra.Graded.KoszulDuality.ModuleHomology
import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing

/-!
Quasi-isomorphisms compare the diagonal bimodule and its two actions in different homology models.
The comparison transfers purity and bounds the diagonal part of Hochschild homology.
-/

namespace OAI.Algebra.Graded.KoszulDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

/-! Arrow realizing the comparison. -/

open BigradedComplex OAI.CategoryTheory.BigradedDG Function
variable {I : Type} {A B : Morita.IndexedCategory I} {C : PositiveCategory I} {i j : I}

structure DGQuasiIso (A B : Morita.IndexedCategory I) where
  map : ∀ i j, Hom (A.homComplex i j) (B.homComplex i j)
  mul {i j k} (x : A.homComplex j k) (y : A.homComplex i j) :
    map i k ((A.compPair ..).e x y) = (B.compPair ..).e (map _ _ x) (map _ _ y)
  unit (i : I) : map i i (A.id i) = B.id i
  bij (i j : I) : Bijective (Morita.CohomologyMap.ofMap (map i j))

namespace DGQuasiIso

variable (y : DGQuasiIso A B)

def f : Morita.DGFunctor A B := ⟨id, y.map, y.mul, y.unit⟩

def arr : Morita.QuasiFunctor A B (fun i => i) := Morita.toQuasiFunctor y.f

theorem act (x : B.cohomHom j j) (a : A.cohomHom i j) :
    (B.diagonal.resR y.f).rightAction (i := j) (j := j) (j' := i) x a =
    x ⋄ (Morita.CohomologyMap.ofMap (y.map i j) a) := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj a
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj x
  rfl

def back : Morita.QuasiFunctor B A (fun i => i) where
  bimodule := B.diagonal.resR y.f
  mark i := B.one i
  degree_mark i := B.one_degree i
  universal j i := by
    have e (a : A.cohomHom i j) := (y.act (B.one j) a).trans (Morita.id_cohomComp _)
    exact (funext e).symm ▸ y.bij i j

theorem arr_h (a : A.cohomHom i j) :
    y.arr.mapCohomology a = Morita.CohomologyMap.ofMap (y.map i j) a :=
  Morita.toQuasiFunctor_cohomology y.f i j a

theorem back_h (a : A.cohomHom i j) :
    y.back.mapCohomology (Morita.CohomologyMap.ofMap (y.map i j) a) = a := by
  apply (y.back.universal j i).injective
  dsimp only
  rw [Morita.QuasiFunctor.lift_mark]
  exact (Morita.cohomComp_id _).trans (((y.act _ a).trans (Morita.id_cohomComp _)).symm)

end DGQuasiIso

namespace HomologyModel
variable (g : HomologyModel C A)

def inclQuasiIso : DGQuasiIso (TruncCategory A) A :=
  ⟨(truncIncl A).map, (truncIncl A).map_comp, (truncIncl A).map_unit, g.truncIncl_bij⟩

def gradedQuasiIso : DGQuasiIso (TruncCategory A) C.dg :=
  ⟨g.toGraded.map, g.toGraded.map_comp, g.toGraded.map_unit, g.toGraded_bij⟩

def fromGraded : Morita.QuasiFunctor C.dg A (fun i => i) :=
  g.gradedQuasiIso.back.compose g.inclQuasiIso.arr

def toGradedArrow : Morita.QuasiFunctor A C.dg (fun i => i) :=
  g.inclQuasiIso.back.compose g.gradedQuasiIso.arr

theorem exists_common_preimage (a : Coefficients (C.A i j)) :
    ∃ z, Morita.CohomologyMap.ofMap (g.inclQuasiIso.map j i) z = (g.r i j).coordinates a ∧
      Morita.CohomologyMap.ofMap (g.gradedQuasiIso.map j i) z =
        (C.homologyModel.r i j).coordinates a := by
  obtain ⟨z, e⟩ := (g.truncIncl_bij j i).surjective ((g.r i j).coordinates a)
  refine ⟨z, e, ((g.r i j).projection_eq (C.isDegreeZero _ _) z).trans ?_⟩
  change Morita.CohomologyMap.ofMap (truncComplex _).inc z = _ at e
  rw [e, HomologyBasis.inv_coordinates]
  rfl

theorem fromGraded_h (a : Coefficients (C.A i j)) :
    g.fromGraded.mapCohomology ((C.homologyModel.r i j).coordinates a) =
      (g.r i j).coordinates a := by
  obtain ⟨z, e, p⟩ := g.exists_common_preimage a
  rw [fromGraded, Morita.QuasiFunctor.compose_h, ← p, DGQuasiIso.back_h, DGQuasiIso.arr_h, e]

theorem toGraded_h (a : Coefficients (C.A i j)) :
    g.toGradedArrow.mapCohomology ((g.r i j).coordinates a) =
      (C.homologyModel.r i j).coordinates a := by
  obtain ⟨z, e, p⟩ := g.exists_common_preimage a
  rw [toGradedArrow, Morita.QuasiFunctor.compose_h, ← e, DGQuasiIso.back_h, DGQuasiIso.arr_h, p]

theorem fromGraded_ff : g.fromGraded.FullyFaithful := by
  intro j i
  exact (Bijective.of_comp_iff _ (C.homologyModel.r i j).bij).mp
    (by rw [Function.comp_def, funext (fun a => g.fromGraded_h a)]; exact (g.r i j).bij)

theorem toGraded_ff : g.toGradedArrow.FullyFaithful := by
  intro j i
  exact (Bijective.of_comp_iff _ (g.r i j).bij).mp
    (by rw [Function.comp_def, funext (fun a => g.toGraded_h a)]; exact (C.homologyModel.r i j).bij)

end HomologyModel

def canonicalRightBasis (M : KoszulDuality.RightModule C) (h : ∀ i, IsDegreeZero (M.G i)) :
    RightBasis C.homologyModel M M.dgModule where
  r i := (h i).homologyBasis
  act _ _ := rfl
  isDegreeZero := h

def canonicalLeftBasis (N : KoszulDuality.LeftModule C) (h : ∀ i, IsDegreeZero (N.G i)) :
    LeftBasis C.homologyModel N N.dgModule where
  r i := (h i).homologyBasis
  act _ _ := rfl
  isDegreeZero := h

variable {g : HomologyModel C A} {g' : HomologyModel C B}
    (F : Morita.QuasiFunctor A B (fun i => i))
    {M : KoszulDuality.RightModule C} {P : Morita.RightModule A} {N : KoszulDuality.LeftModule C}
      {Q : Morita.LeftModule B}

def PreservesBasis (g : HomologyModel C A) (g' : HomologyModel C B)
    (F : Morita.QuasiFunctor A B (fun i => i)) :=
  ∀ {i j} (a : Coefficients (C.A i j)), F.mapCohomology ((g.r i j).coordinates a) =
    (g'.r i j).coordinates a

def RightBasis.pass (ff : F.FullyFaithful) (p : PreservesBasis g g' F) (s : RightBasis g M P) :
    RightBasis g' M (P ⊚ F.bimodule) where
  r i := (s.r i).transport
    (.atRight (P.insertPair F.bimodule () i i) (F.degree_mark i))
    ((ff.corep i).barPairing_bij P ())
  isDegreeZero := s.isDegreeZero
  act {i j} x a := by
    change (s.r j).coordinates _ ⋈ F.mark j = ((s.r i).coordinates x ⋈ F.mark i) ◁ _
    rw [s.act, Morita.barPairing_balance, Morita.barPairing_rightAction, ← p,
        Morita.QuasiFunctor.lift_mark]

def LeftBasis.pass (p : PreservesBasis g g' F) (t : LeftBasis g' N Q) :
    LeftBasis g N (F.bimodule ⊚ Q) where
  r i := (t.r i).transport (F.pull Q) (F.barPairing_bij _ i ())
  isDegreeZero := t.isDegreeZero
  act {i j} a x := by
    change F.mark i ⋈ (t.r i).coordinates _ = _ ▷ F.mark j ⋈ (t.r j).coordinates x
    rw [t.act, ← Morita.barPairing_balance, Morita.barPairing_leftAction, ← p,
        Morita.QuasiFunctor.lift_mark]

theorem hasRightBasis (g : HomologyModel C A) (M : KoszulDuality.RightModule C)
    (h : ∀ i, IsDegreeZero (M.G i)) :
    ∃ P, Nonempty (RightBasis g M P) :=
  ⟨_, ⟨(canonicalRightBasis M h).pass g.fromGraded g.fromGraded_ff g.fromGraded_h⟩⟩

theorem hasLeftBasis (g : HomologyModel C A) (N : KoszulDuality.LeftModule C)
    (h : ∀ i, IsDegreeZero (N.G i)) :
    ∃ Q, Nonempty (LeftBasis g N Q) :=
  ⟨_, ⟨(canonicalLeftBasis N h).pass g.toGradedArrow g.toGraded_h⟩⟩

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function

variable {V W : Cochain}

theorem tensor_merge : Bijective (Tensor.lift (product V W).H) := by
  have quiet : ∀ t, (tensor V.coh W.coh).d t = 0 := by
    intro t
    induction t using Tensor.induction with
    | _zero => simp
    | _prod x y => rw [Pairing.deriv]; simp
    | _add => simp [*]
  let f := Tensor.map V.liftQ W.liftQ
  have e : (mapH f).comp ((tensor V.coh W.coh).toCohomology quiet) =
      Tensor.lift (product V W).H := by
    apply CochainMap.eq_of_apply_eq
    intro x
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod x y =>
      rw [CochainMap.comp_apply, Cochain.toCohomology_cl, mapH_cl, Tensor.lift_prod]
      exact Eq.symm ((congrArg₂ (fun a b => (product V W).H.e a b)
        (V.liftQ_cl x).symm (W.liftQ_cl y).symm).trans
        ((tensor V W).cl_congr (Tensor.map_prod ..).symm))
  rw [← e]
  exact (mapH_bijective f (Tensor.quasi _ _ V.liftQ_quasi W.liftQ_quasi)).comp
    ((tensor V.coh W.coh).toCohomology_bijective _)

variable {X Y : BasedComplex}

def HomologyBasis.from (f : Coefficients X →ₗ[ℂ] Morita.Cohomology V) (b : Bijective f)
    (g : ∀ x, Morita.Homogeneous (X.degree x) (f ⌜x⌝)) : HomologyBasis X V where
  coordinates := f
  bij := b
  gr := by
    have loc : ∀ d a, X.IsHomogeneous d a → Morita.Homogeneous d (f a) := by
      intro d a ha
      rw [← extend_id a, map_extend]
      exact extend_mem fun x hx => ha _ hx ▸ g x
    intro a d
    refine ⟨fun h => ?_, loc d a⟩
    have e : f (X.levels.proj d a) = f a :=
      (X.levels.map_proj V.coh.cx.toGrading f
        (fun d a h => loc d a (BasedComplex.mem_levels.mp h)) d a).trans (V.coh.cx.mem_component.mp h)
    exact BasedComplex.mem_levels.mp (X.levels.mem_component.mpr (b.injective e))

variable (r : HomologyBasis X V) (s : HomologyBasis Y W)

def tensorBasisMap : Coefficients (X × Y) →ₗ[ℂ] tensor V.coh W.coh :=
  extendL fun p => (product V.coh W.coh).e (r.coordinates ⌜p.1⌝) (s.coordinates ⌜p.2⌝)

def crossCoefficients {X Y : Type} :
    Coefficients X →ₗ[ℂ] Coefficients Y →ₗ[ℂ] Coefficients (X × Y) :=
  extend₂ (fun x y => ⌜(x, y)⌝)

theorem tensorBasisMap_cross (a : Coefficients X) (b : Coefficients Y) :
    tensorBasisMap r s (crossCoefficients a b) = (product V.coh W.coh).e (r.coordinates a)
      (s.coordinates b) := by
  induction a using coefficients_ind' with
  | zero => simp
  | add => simp [*]
  | ket =>
    induction b using coefficients_ind' with
    | zero => simp
    | add _ _ ha hb =>
      rw [map_add, map_add, ha, hb, map_add, map_add]
    | ket => simp [crossCoefficients,extend₂_apply,tensorBasisMap,extendL_apply]

theorem tensorBasisMap_bij : Bijective (tensorBasisMap r s) := by
  constructor
  · let f := Tensor.linear (X := V.coh) (Y := W.coh)
      (crossCoefficients.compl₁₂ r.inv s.inv)
    apply LeftInverse.injective (g := f)
    intro a
    induction a using coefficients_ind' with
    | zero => simp
    | add => simp [*]
    | ket =>
      simp [tensorBasisMap, extendL_apply, f, Tensor.linear_prod, crossCoefficients, extend₂_apply]
      erw [r.inv_coordinates, s.inv_coordinates, extend_basisVec, extend_basisVec]
  · intro z
    induction z using Tensor.induction with
    | _zero => exact ⟨0,map_zero _⟩
    | _add _ _ ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a+b, map_add ..⟩
    | _prod x y =>
      obtain ⟨a, rfl⟩ := r.bij.surjective x
      obtain ⟨b, rfl⟩ := s.bij.surjective y
      exact ⟨_, tensorBasisMap_cross r s a b⟩

def tensorCoordinates :=
  (Tensor.lift (product V W).H).map.comp (tensorBasisMap r s)

theorem tensorCoordinates_cross (a : Coefficients X) (b : Coefficients Y) :
    tensorCoordinates r s (crossCoefficients a b) = Morita.crossProduct (r.coordinates a)
      (s.coordinates b) := by
  rw [tensorCoordinates, LinearMap.comp_apply, tensorBasisMap_cross]
  rfl

theorem tensorCoordinates_basisVec (x : X) (y : Y) :
    tensorCoordinates r s ⌜(x, y)⌝ = Morita.crossProduct (r.coordinates ⌜x⌝)
      (s.coordinates ⌜y⌝) := by
  simpa [crossCoefficients, extend₂_apply] using tensorCoordinates_cross r s ⌜x⌝ ⌜y⌝

theorem HomologyBasis.gr_basisVec (x : X) : Morita.Homogeneous (X.degree x) (r.coordinates ⌜x⌝) :=
  (r.gr ..).mpr (.basisVec rfl)

variable {I : Type} {C : PositiveCategory I} {A : Morita.IndexedCategory I}

abbrev enveloping (A : Morita.IndexedCategory I) := A ⊠ A.op

variable {i j k : I}

theorem op_mul {x : A.cohomHom j i} {y : A.cohomHom k j} {p q}
    (hx : Morita.Homogeneous (intShift p) x) (hy : Morita.Homogeneous (intShift q) y) :
    A.op.mul (i := i) (j := j) (k := k) y x = x ⋄ y := by
  obtain ⟨_, gx, _, rfl⟩ := hx.representative
  obtain ⟨_, gy, _, rfl⟩ := hy.representative
  have e := (A.compPair ..).braided_apply gx gy
  simp [koszulSign] at e
  exact Cochain.cl_congr _ e

theorem box_mul {i j k : I × I} {x : A.cohomHom k.2 j.2} {y : A.cohomHom i.1 j.1}
    {v : A.cohomHom j.2 i.2} {p q t}
    (hx : Morita.Homogeneous (intShift p) x) (hy : Morita.Homogeneous (intShift q) y)
      (hv : Morita.Homogeneous (intShift t) v)
    (u : A.cohomHom j.1 k.1) :
    (enveloping A).mul (i := i) (j := j) (k := k) (Morita.crossProduct u x)
      (Morita.crossProduct y v) =
      Morita.crossProduct (u ⋄ y) (v ⋄ x) := by
  rw [← op_mul hv hx]
  obtain ⟨x, gx, _, rfl⟩ := hx.representative
  obtain ⟨y, gy, _, rfl⟩ := hy.representative
  obtain ⟨u, _, rfl⟩ := (A.homComplex ..).surj u
  obtain ⟨v, _, rfl⟩ := (A.homComplex ..).surj v
  have e :=
    CategoryTheory.DGCat.DGCategory.comp_prod (A := A.toCategory) (B := A.op.toCategory) i j k gx gy
      u v
  simp [koszulSign] at e
  exact Cochain.cl_congr _ e

namespace HomologyModel
variable (g : HomologyModel C A)

def envelopeBasis (i j : I × I) :
    HomologyBasis (C.enveloping.hom i j) ((enveloping A).homComplex j i) :=
  HomologyBasis.from (tensorCoordinates (g.r i.1 j.1) (g.r j.2 i.2))
    (tensor_merge.comp (tensorBasisMap_bij _ _)) (fun x => by
      change Morita.Homogeneous (intShift (_+_)) _
      erw [tensorCoordinates_basisVec (g.r i.1 j.1) (g.r j.2 i.2) x.1 x.2, intShift_add]
      exact ((g.r ..).gr_basisVec _).crossProduct ((g.r ..).gr_basisVec _))

variable {i j k : I × I}

theorem envelopeBasis_cross (a : Coefficients (C.A i.1 j.1)) (b : Coefficients (C.A j.2 i.2)) :
    (g.envelopeBasis i j).coordinates (crossCoefficients a b) =
    Morita.crossProduct ((g.r ..).coordinates a) ((g.r ..).coordinates b) :=
      tensorCoordinates_cross ..

theorem envelopeBasis_single (x : C.enveloping.A i j) :
    (g.envelopeBasis i j).coordinates ⌜x⌝ =
    Morita.crossProduct ((g.r ..).coordinates ⌜x.1⌝) ((g.r ..).coordinates ⌜x.2⌝) :=
      tensorCoordinates_basisVec ..

theorem envelopeBasis_prod (x : C.enveloping.A i j) (y : C.enveloping.A j k) :
    (g.envelopeBasis i k).coordinates (C.enveloping.comp x y) =
    (g.envelopeBasis i j).coordinates ⌜x⌝ ⋄ (g.envelopeBasis j k).coordinates ⌜y⌝ := by
  rw [envelopeBasis_single, envelopeBasis_single]
  refine (g.envelopeBasis_cross (i := i) (j := k) (C.comp x.1 y.1) (C.comp y.2 x.2)).trans ?_
  refine Eq.trans ?_ (box_mul
    ((g.r ..).gr_basisVec x.2) ((g.r ..).gr_basisVec y.1) ((g.r ..).gr_basisVec y.2) _).symm
  rw [← g.mul, ← g.mul]
  simp [extend₂_apply]
  rfl

def envelopingModel : HomologyModel C.enveloping (enveloping A) where
  r := g.envelopeBasis
  mul a b := by
    induction a using coefficients_ind' with
    | zero => simp
    | add => simp [*]
    | ket x c =>
      rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply]
      refine congrArg (c • ·) ?_
      induction b using coefficients_ind' with
      | zero => simp
      | add => simp [*]
      | ket => rw [map_smul,map_smul,map_smul,map_smul,extend₂_apply,extend_basisVec,extend_basisVec,envelopeBasis_prod]
  one i := by
    rw [envelopeBasis_single]
    change Morita.crossProduct ((g.r ..).coordinates ⌜C.one _⌝) ((g.r ..).coordinates ⌜C.one _⌝) = _
    rw [g.one, g.one]
    rfl

theorem out_cross (x : Coefficients (C.A i.2 i.1))
    (a : Coefficients (C.A i.1 j.1)) (b : Coefficients (C.A j.2 i.2)) :
    extend₂ (X := C.delta.out.G i) (Y := C.enveloping.A i j) C.delta.out.act x
      (crossCoefficients a b) =
      extend₂ C.comp b (extend₂ C.comp x a) := by
  simp only [extend₂_apply, crossCoefficients, extend_extend, extend_basisVec]
  rw [swap b x]; simp_rw [swap b a]

theorem in_cross (a : Coefficients (C.A i.1 j.1)) (b : Coefficients (C.A j.2 i.2))
    (x : Coefficients (C.A j.1 j.2)) :
    extend₂ (X := C.enveloping.A i j) C.delta.into.act (crossCoefficients a b) x =
      extend₂ C.comp a (extend₂ C.comp x b) := by
  simp only [extend₂_apply, crossCoefficients, extend_extend, extend_basisVec]
  simp_rw [swap b x]

@[elab_as_elim]
theorem cross_ind {p : Coefficients (C.enveloping.A i j) → Prop} (z)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (pair : ∀ a b, p (crossCoefficients a b)) : p z := by
  induction z using coefficients_ind' with
  | zero => exact zero
  | add => exact add _ _ ‹_› ‹_›
  | ket x c => simpa [crossCoefficients,extend₂_apply] using pair (c • ⌜x.1⌝) ⌜x.2⌝

open OAI.Geometry.ExoticSphere.JetBounds

variable (b : HochschildModel A)

def hochschildRightBasis : RightBasis g.envelopingModel C.delta.out b.right where
  r i := (g.r i.2 i.1).transport (b.rightMap ..) (b.right_bijective ..)
  isDegreeZero _ := C.isDegreeZero _ _
  act {i j} x y := by
    change b.rightMap j.1 j.2 ((g.r ..).coordinates _) =
      b.rightMap i.1 i.2 ((g.r ..).coordinates x) ◁ (g.envelopeBasis ..).coordinates y
    induction y using cross_ind with
    | zero => simp
    | add => simp [*]
    | pair =>
      rw [out_cross, envelopeBasis_cross, g.mul, g.mul]
      exact (b.right_action ..).symm

def hochschildLeftBasis : LeftBasis g.envelopingModel C.delta.into b.left where
  r i := (g.r i.1 i.2).transport (b.leftMap ..) (b.left_bijective ..)
  isDegreeZero _ := C.isDegreeZero _ _
  act {i j} y x := by
    change b.leftMap i.2 i.1 ((g.r ..).coordinates _) =
      (g.envelopeBasis ..).coordinates y ▷ b.leftMap j.2 j.1 ((g.r ..).coordinates x)
    induction y using cross_ind with
    | zero => simp
    | add => simp [*]
    | pair =>
      rw [in_cross, envelopeBasis_cross, g.mul, g.mul]
      exact (b.left_action ..).symm

include g in
theorem hochschild_homologyIso : HomologyIso b.hochschild (Hochschild.bar C.delta).chain :=
  (barTensor_homologyIso_of_basis (g.hochschildRightBasis b) (g.hochschildLeftBasis b)).trans
    (hh_barTensor C).symm

include g in
theorem exists_hochschildModel : Nonempty (HochschildModel A) := by
  obtain ⟨P, ⟨s⟩⟩ := hasRightBasis g.envelopingModel C.delta.out (fun _ => C.isDegreeZero _ _)
  obtain ⟨Q, ⟨t⟩⟩ := hasLeftBasis g.envelopingModel C.delta.into (fun _ => C.isDegreeZero _ _)
  exact ⟨{
    right := P
    left := Q
    rightMap := fun i j => (g.r j i).changeTo (s.r (i, j))
    leftMap := fun i j => (g.r j i).changeTo (t.r (j, i))
    right_bijective := fun _ _ => HomologyBasis.bij_change ..
    left_bijective := fun _ _ => HomologyBasis.bij_change ..
    right_action := fun i j k l x y z => by
      obtain ⟨a, rfl⟩ := (g.r ..).bij.surjective x
      obtain ⟨c, rfl⟩ := (g.r ..).bij.surjective y
      obtain ⟨d, rfl⟩ := (g.r ..).bij.surjective z
      rw [← g.mul, ← g.mul, HomologyBasis.change_coordinates, HomologyBasis.change_coordinates]
      erw [← g.envelopeBasis_cross (i := (j, k)) (j := (i, l)), ← out_cross (i := (j, k))
          (j := (i, l))]
      exact (s.act ..).symm
    left_action := fun i j k l x y z => by
      obtain ⟨a, rfl⟩ := (g.r ..).bij.surjective x
      obtain ⟨c, rfl⟩ := (g.r ..).bij.surjective y
      obtain ⟨d, rfl⟩ := (g.r ..).bij.surjective z
      rw [← g.mul, ← g.mul, HomologyBasis.change_coordinates, HomologyBasis.change_coordinates]
      erw [← g.envelopeBasis_cross (i := (l, i)) (j := (k, j)), ← in_cross (i := (l, i))
          (j := (k, j))]
      exact (t.act ..).symm
  }⟩

end HomologyModel

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function OAI.Geometry.ExoticSphere.JetBounds

/-- Abstracting the choice of basis for a horizontal category. -/
structure InternalBasis (V : Cochain) where
  X : Type
  q : X → ℤ
  r : HomologyBasis (BasedComplex.zeroDiff X (fun x => intShift (q x))) V

variable {I J : Type} {A : Morita.IndexedCategory I} {i j : I}

theorem basisVec_ne_zero {X : Type} (x : X) : (⌜x⌝ : Coefficients X) ≠ 0 :=
  fun e => one_ne_zero ((Finsupp.single_eq_same ..).symm.trans (DFunLike.congr_fun e x))

theorem HomologyBasis.coordinates_ne {G : BasedComplex} {V : Cochain} (r : HomologyBasis G V)
    (x : G) :
    r.coordinates ⌜x⌝ ≠ 0 :=
  fun e => basisVec_ne_zero x (r.bij.injective (e.trans (map_zero _).symm))

theorem internalBasis {V : Cochain} (p : ℤ → Morita.Cohomology V → Prop)
    (span : Submodule.span ℂ {x : Morita.Cohomology V | ∃ q, Morita.Homogeneous (intShift q) x ∧ p q x} = ⊤) :
    ∃ s : InternalBasis V, ∀ x, p (s.q x) (s.r.coordinates ⌜x⌝) := by
  obtain ⟨b, hb, hs, h⟩ := exists_linearIndependent ℂ
    {x : Morita.Cohomology V | ∃ q, Morita.Homogeneous (intShift q) x ∧ p q x}
  rw [span] at hs
  choose q g e using show ∀ x : b, ∃ q, Morita.Homogeneous (intShift q) x.val ∧ p q x.val from
    fun x => hb x.property
  let f := Finsupp.linearCombination ℂ (Subtype.val (p := (· ∈ b)))
  have bij : Bijective f := by
    refine ⟨h, LinearMap.range_eq_top.mp ?_⟩
    rwa [Finsupp.range_linearCombination, Subtype.range_val]
  have value : ∀ x : b, f ⌜x⌝ = x := by simp [f,basisVec]
  exact ⟨⟨b, q, .from f bij (fun x => (value x).symm ▸ g x)⟩,
    fun x => show p (q x) (f _) from (value x).symm ▸ e x⟩

structure PositiveHomBases (A : Morita.IndexedCategory I) where
  s : ∀ i j, InternalBasis (A.homComplex j i)
  one : ∀ i, (s i i).X
  marks (i : I) : (s i i).q (one i) = 0 ∧ (s i i).r.coordinates ⌜one i⌝ = A.one i
  pos {i j : I} (x : (s i j).X) : 0 ≤ (s i j).q x
  eqv {i j : I} (x : (s i j).X) : (s i j).q x = 0 → i = j
  uniq {i : I} (x : (s i i).X) : (s i i).q x = 0 → x = one i

def UnitInDegreeZero (A : Morita.IndexedCategory I) (i j : I) (q : ℤ) (x : A.cohomHom j i) :=
  q = 0 → HEq x (A.one i)

theorem unitInDegreeZero_span (a : KoszulAmbient A) (i j : I) :
    Submodule.span ℂ {x | ∃ q, Morita.Homogeneous (intShift q) x ∧ UnitInDegreeZero A i j q x} = ⊤ := by
  rw [eq_top_iff]
  intro x hx_top; clear hx_top
  induction x using (A.homComplex j i).coh.cx.toGrading.induction with
  | A => exact Submodule.add_mem _ ‹_› ‹_›
  | H d x h =>
    by_cases hx : x = 0
    · exact hx.symm ▸ Submodule.zero_mem _
    have g : Morita.Homogeneous (intShift d.2) x := by
      rw [show intShift d.2 = d from Prod.ext (a.parity j i d x h hx).1.symm rfl]
      exact h
    by_cases t : d.2 = 0
    · rw [t, intShift_zero] at g
      obtain rfl := a.degree_zero_diagonal _ _ _ g hx
      obtain ⟨c, rfl⟩ := a.span _ _ g
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, A.one_degree _,
            fun _ => heq_of_eq rfl⟩)
    · exact Submodule.subset_span ⟨_, g, fun e => (t e).elim⟩

theorem positiveBasis (a : KoszulAmbient A) : Nonempty (PositiveHomBases A) := by
  choose s hs using fun i j => internalBasis _ (unitInDegreeZero_span a i j)
  have existsOne : ∀ i, ∃ x, (s i i).q x = 0 ∧ (s i i).r.coordinates ⌜x⌝ = A.one i := by
    intro i
    obtain ⟨w, hw⟩ := (s i i).r.bij.surjective (A.one i)
    obtain ⟨x, hx⟩ : ∃ x, w x ≠ 0 := by
      by_contra! h
      have e : w = 0 := Finsupp.ext h
      exact a.identity_ne_zero i (by rw [← hw, e, map_zero])
    have e : (s i i).q x = 0 :=
      congrArg Prod.snd (((s i i).r.gr w 0).mp (by rw [hw]; apply A.one_degree) x hx)
    exact ⟨x, e, eq_of_heq (hs i i x e)⟩
  choose one ho using existsOne
  exact ⟨{
    s := s
    one := one
    marks := ho
    pos := fun x => (a.parity _ _ _ _ ((s _ _).r.gr_basisVec x)
      ((s _ _).r.coordinates_ne x)).2.1
    eqv := fun {i j} x e => by
      have h : Morita.Homogeneous (intShift ((s i j).q x)) _ := (s i j).r.gr_basisVec x
      rw [e, intShift_zero] at h
      exact (a.degree_zero_diagonal _ _ _ h ((s i j).r.coordinates_ne x)).symm
    uniq := fun {i} x e => by
      have h := DFunLike.congr_fun ((s i i).r.bij.injective
        ((eq_of_heq (hs i i x e)).trans (ho i).2.symm)) x
      classical
      by_contra n
      simp [basisVec, Ne.symm n] at h
  }⟩

namespace PositiveHomBases
variable (u : PositiveHomBases A) {k : I}

def cyclicWord (x : (u.s i j).X) (y : (u.s j k).X) :=
  (u.s i k).r.inv ((u.s i j).r.coordinates ⌜x⌝ ⋄ (u.s j k).r.coordinates ⌜y⌝)

theorem coordinates_cyclicWord (a : Coefficients (u.s i j).X) (b : Coefficients (u.s j k).X) :
    (u.s i k).r.coordinates (extend₂ u.cyclicWord a b) =
    (u.s i j).r.coordinates a ⋄ (u.s j k).r.coordinates b := by
  induction a using coefficients_ind' with
  | zero => simp
  | add => simp [*]
  | ket =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply]
    refine congrArg (_ • ·) ?_
    induction b using coefficients_ind' with
    | zero => simp
    | add => simp [*]
    | ket =>
      rw [map_smul, map_smul, map_smul, map_smul, extend₂_apply, extend_basisVec, extend_basisVec,
          PositiveHomBases.cyclicWord,
        HomologyBasis.coordinates_inv]

theorem cyclicWord_coordinates (x : (u.s i j).X) (y : (u.s j k).X) :
    (u.s i k).r.coordinates (u.cyclicWord x y) =
    (u.s i j).r.coordinates ⌜x⌝ ⋄ (u.s j k).r.coordinates ⌜y⌝ := (u.s i k).r.coordinates_inv _

def positiveCategory : PositiveCategory I where
  A i j := (u.s i j).X
  q := (u.s _ _).q
  comp := u.cyclicWord
  one := u.one
  qone i := (u.marks i).1
  nonneg := u.pos
  homologyIso := u.eqv
  unique := u.uniq
  left x := (u.s _ _).r.bij.injective (by rw [cyclicWord_coordinates, (u.marks _).2, Morita.id_cohomComp])
  right x := (u.s _ _).r.bij.injective (by rw [cyclicWord_coordinates, (u.marks _).2, Morita.cohomComp_id])
  qcomp x y := by
    intro z hz
    exact congrArg Prod.snd ((u.s _ _).r.gr_inv
      (((u.s _ _).r.gr_basisVec x).mul ((u.s _ _).r.gr_basisVec y)) z hz)
  assoc x y z := by
    have e :
        extend₂ u.cyclicWord (u.cyclicWord x y) ⌜z⌝ = extend₂ u.cyclicWord ⌜x⌝ (u.cyclicWord y z) :=
      (u.s _ _).r.bij.injective (by rw [coordinates_cyclicWord, coordinates_cyclicWord, cyclicWord_coordinates, cyclicWord_coordinates, Morita.cohomComp_assoc])
    simpa only [extend₂_apply, extend_basisVec] using e

def homologyModel : HomologyModel u.positiveCategory A where
  r i j := (u.s i j).r
  one i := (u.marks i).2
  mul := u.coordinates_cyclicWord

end PositiveHomBases

variable {C : PositiveCategory I}

theorem koszulAmbient_homologyModel (a : KoszulAmbient A) : ∃ C, Nonempty (HomologyModel C A) :=
  let ⟨u⟩ := positiveBasis a; ⟨u.positiveCategory, ⟨u.homologyModel⟩⟩

def HomologyModel.parityGrading (g : HomologyModel C A) (a : KoszulAmbient A) :
    ParityGrading C where
  parity := a.sign
  even {i j} x := by
    rw [sub_right_comm]
    exact (a.parity _ _ _ _ ((g.r i j).gr_basisVec x) ((g.r i j).coordinates_ne x)).2.2

theorem HomologyIso.pull {V W : Cochain} (e : HomologyIso V W) {g} {x : Morita.Cohomology V}
    (hx : Morita.Homogeneous g x) (n : x ≠ 0) :
    ∃ y : Morita.Cohomology W, Morita.Homogeneous g y ∧ y ≠ 0 := by
  obtain ⟨f, b⟩ := e
  exact ⟨f x, f.map_degree hx, fun h => n (b.injective (h.trans (map_zero _).symm))⟩

theorem HomologyModel.pureHH (g : HomologyModel C A) (a : KoszulAmbient A) : PureHH C := by
  obtain ⟨b⟩ := g.exists_hochschildModel
  intro d x hx n
  obtain ⟨y, hy, m⟩ := (g.hochschild_homologyIso b).symm.pull hx n
  exact a.hochschild_concentrated b _ _ hy m

def HomologyModel.corner {B : Morita.IndexedCategory J} (g : HomologyModel C A) (e : J ↪ I)
    (F : Morita.QuasiFunctor B A e)
    (ff : F.FullyFaithful) : HomologyModel (C.part e) B where
  r i j := (g.r (e i) (e j)).transport (F.mapCohomology.inv (ff j i)) (F.mapCohomology.inv_bijective _)
  one i := by
    change F.mapCohomology.inv (ff _ _) ((g.r ..).coordinates ⌜C.one _⌝) = _
    apply (ff i i).injective
    rw [Morita.CohomologyMap.apply_inv, Morita.QuasiFunctor.mapCohomology_one, g.one]
  mul {i j k} a b := by
    change F.mapCohomology.inv (ff _ _) ((g.r (e i) (e k)).coordinates (extend₂ C.comp a b)) =
      F.mapCohomology.inv (ff _ _) _ ⋄ F.mapCohomology.inv (ff _ _) _
    apply (ff k i).injective
    rw [Morita.QuasiFunctor.mapCohomology_mul]
    simp only [Morita.CohomologyMap.apply_inv]
    exact g.mul a b

section
variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module ℂ V] [Module ℂ W] [Module ℂ U]

theorem injects_trans : Injects V W → Injects W U → Injects V U
  | ⟨f,h⟩,⟨g,k⟩ => ⟨g.comp f,k.comp h⟩

end

theorem HomologyIso.diag_inj {V W : Cochain} (e : HomologyIso V W) (k : ℤ) :
    Injects (diagonal V k) (diagonal W k) := by
  obtain ⟨f, h⟩ := e
  have sub : diagonal V k ≤ (diagonal W k).comap f.toLinearMap :=
    iSup_le fun d => iSup_le fun h _ hx =>
      (le_iSup₂ (f := fun d (_ : totalDegree d = k) => W.coh.G d) d h) (f.map_degree hx)
  exact ⟨(f.toLinearMap.comp (diagonal V k).subtype).codRestrict _ (fun x => sub x.property),
    fun _ _ p => Subtype.ext (h.injective (congrArg Subtype.val p))⟩

end

end OAI.Algebra.Graded.KoszulDuality
