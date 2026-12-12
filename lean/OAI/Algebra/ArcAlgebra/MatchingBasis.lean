import OAI.Algebra.ArcAlgebra.DottedCircles
import OAI.Algebra.Graded.KoszulDuality.HomologyBasis

/-!
The dot filtration identifies the graded morphism spaces for matching boundaries. The empty and
one-pair cases are computed explicitly.
-/

namespace OAI.Algebra.ArcAlgebra

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG OAI.Geometry.Skein.SignedDisk
  Graded.KoszulDuality
open scoped Classical

private lemma span_induct {X : Cochain} {I : Type} (B : Module.Basis I ℂ (Morita.Cohomology X))
    (P : Morita.Cohomology X → Prop) (base : ∀ i, P (B i)) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (c : ℂ) a, P a → P (c • a))
    (a : Morita.Cohomology X) : P a := by
  have h : a ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; trivial
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨_, rfl⟩; exact base _) zero
    (fun x y _ _ => add x y) (fun c x _ => smul c x) h

private lemma gr_induct {X : Cochain} {I : Type} (B : Module.Basis I ℂ (Morita.Cohomology X))
    (w : I → BigradedComplex.Degree) (cost : ∀ i, Morita.Homogeneous (w i) (B i)) {g}
      {a : Morita.Cohomology X} (ha : Morita.Homogeneous g a)
    (P : Morita.Cohomology X → Prop) (base : ∀ i, w i = g → P (B i)) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (c : ℂ) a, P a → P (c • a)) :
    P a := by
  rw [←X.coh.cx.mem_component.mp ha]
  refine span_induct B (fun a => P (X.coh.cx.proj g a)) ?_ ?_ ?_ ?_ a
  · intro i
    have e := X.coh.cx.mem_component.mp (cost i)
    by_cases h : g = w i
    · rw [h, e]; exact base i h.symm
    · rw [←e, X.coh.cx.proj_orthogonal _ _ _ h]
      exact zero
  · simpa
  · intro a b ha hb; simpa using add _ _ ha hb
  · intro c a h; simpa using smul c _ h

namespace MatchingBoundary

variable {n : ℕ} {r s : BoundaryList} (F : MatchingBoundary n r s) (D : FormalSector)
variable {x y z : Geometry.Skein.SignedDisk.PlanarMatching r s}

private lemma matchingHom_induct {a : matchingHom D x y} {q : ℤ}
    (ha : Morita.Homogeneous (intShift q) a)
    (P : matchingHom D x y → Prop)
    (base : ∀ d (m : ℕ), dotDegree d + 4*m = q → P (D.dottedBasis y x (d, m)))
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (c : ℂ) a, P a → P (c • a)) :
    P a :=
  gr_induct (D.dottedBasis y x) (fun w => dotDeg y x w.1 w.2) (fun _ => D.graded ..) ha P
    (fun w e => base w.1 w.2 (congrArg Prod.snd e)) zero add smul

lemma evaluateColor_gr {a : matchingHom D x y} {q : ℤ} (ha : Morita.Homogeneous (intShift q) a) :
    F.Filtered x y q (F.evaluateColor D x y a) := by
  refine matchingHom_induct D ha (fun a => F.Filtered x y q (F.evaluateColor D x y a)) ?_ ?_ ?_ ?_
  · exact fun d m e => (F.evaluateColor_grid D d m).mono (by omega)
  · rw [map_zero]; exact .zero
  · intro a b ha hb; rw [map_add]; exact ha.add hb
  · intro c a h; rw [map_smul]; exact h.smul c

lemma filtered_grid (d : Dots y x) :
    Morita.Homogeneous (intShift (dotDegree d)) (D.dottedBasis y x (d, 0)) := by
  simpa [dotDeg, intShift, dotDegree] using D.graded y x d 0

include D in
lemma filtered_mul {q t f g} (hf : F.Filtered x y q f) (hg : F.Filtered y z t g) :
    F.Filtered x z (q+t) (f*g) := by
  refine F.filtered_induct D hf (fun f => F.Filtered x z (q+t) (f*g)) ?_ ?_ ?_ ?_
  · intro d h
    refine F.filtered_induct D hg
      (fun g => F.Filtered x z (q+t) (F.atGrid D x y d*g)) ?_ ?_ ?_ ?_
    · intro e he
      rw [atGrid, atGrid, ←F.evaluateColor_mul]
      have gr := (filtered_grid D d).mul (filtered_grid D e)
      rw [show intShift (dotDegree d) + intShift (dotDegree e) = intShift (dotDegree d +
            dotDegree e) from rfl] at gr
      exact (F.evaluateColor_gr D gr).mono (add_le_add h he)
    · rw [mul_zero]; exact .zero
    · intro a b ha hb; rw [mul_add]; exact ha.add hb
    · intro c a ha; rw [mul_smul_comm]; exact ha.smul c
  · rw [zero_mul]; exact .zero
  · intro a b ha hb; rw [add_mul]; exact ha.add hb
  · intro c a ha; rw [smul_mul_assoc]; exact ha.smul c

lemma dyck_on {x : ArcAlgebra.Word} (hx : DyckPath n x) :
    ∃ w, (F.dyck w).val = x := by
  obtain ⟨w, h⟩ := F.dyck_bij.surjective ⟨x, hx⟩
  exact ⟨w, congrArg FamilyWord.val h⟩

end MatchingBoundary

lemma hasMultiplicativeFiltration (D : FormalSector) : HasMultiplicativeFiltration := by
  constructor
  apply multiplicativeFiltration_of_dyckPath
  intro n x y z q t f g hx hy hz hf hg
  obtain ⟨_, rfl⟩ := (MatchingBoundary.strip n).dyck_on hx
  obtain ⟨_, rfl⟩ := (MatchingBoundary.strip n).dyck_on hy
  obtain ⟨_, rfl⟩ := (MatchingBoundary.strip n).dyck_on hz
  exact (MatchingBoundary.strip n).filtered_mul D hf hg

namespace MatchingBoundary

variable {n : ℕ} {r s : BoundaryList} (F : MatchingBoundary n r s) (S : Sectors)
variable {x y z : Geometry.Skein.SignedDisk.PlanarMatching r s}

abbrev specializedHom (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :=
  (S.zero.cell r s).cohomology (S.zero.matching y) (S.zero.matching x)

def specialize (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    matchingHom S.formal x y →ₗ[ℂ] specializedHom S x y where
  toFun a := (S.matchingIso x).val ⋄ (Morita.toQuasiFunctor (S.reduce r s)).mapCohomology a ⋄ (S.matchingIso y).inv
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma specialize_apply (a : matchingHom S.formal x y) :
    specialize S x y a = (S.matchingIso x).val ⋄ (Morita.toQuasiFunctor
        (S.reduce r s)).mapCohomology a ⋄ (S.matchingIso y).inv := rfl

lemma specialize_grid (d : Dots y x) (m) :
    specialize S x y (S.formal.dottedBasis y x (d, m)) =
      if m = 0 then S.zero.dottedBasis y x d else 0 := by
  rw [specialize_apply, Morita.toQuasiFunctor_cohomology]; exact S.truncate ..

lemma specialize_base (d : Dots y x) :
    specialize S x y (S.formal.dottedBasis y x (d, 0)) = S.zero.dottedBasis y x d := by
  rw [specialize_grid, ite_eq_left rfl]

private lemma join_iso {I : Type} {A : Morita.IndexedCategory I} {i j k l : I}
    (g : Morita.CohomologyIso A j k) (a : A.cohomHom j l) (b : A.cohomHom i j) :
    (a ⋄ g.inv) ⋄ (g.val ⋄ b) = a ⋄ b := by
  rw [Morita.cohomComp_assoc, ←Morita.cohomComp_assoc g.inv, g.inverse_laws.2, Morita.id_cohomComp]

lemma specialize_mul (a : matchingHom S.formal x y) (b : matchingHom S.formal y z) :
    specialize S x z (a ⋄ b) = specialize S x y a ⋄ specialize S y z b := by
  symm
  rw [specialize_apply, specialize_apply, Morita.cohomComp_assoc, join_iso, specialize_apply,
      Morita.QuasiFunctor.mapCohomology_mul, Morita.cohomComp_assoc]

lemma specialize_unit (x : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    specialize S x x ((S.formal.cell r s).one _) = (S.zero.cell r s).one _ := by
  rw [specialize_apply, Morita.QuasiFunctor.mapCohomology_one, Morita.id_cohomComp,
      (S.matchingIso x).inverse_laws.1]

abbrev arrowCoordinates (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :=
  ArrowCoefficients n (F.dyck x).val (F.dyck y).val

abbrev gradedProjection (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) (q : ℤ) :
    Raw →ₗ[ℂ] F.arrowCoordinates x y :=
  gradedCoefficients n _ _ q

def basisMap (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    specializedHom S x y →ₗ[ℂ] F.arrowCoordinates x y :=
  (S.zero.dottedBasis y x).constr ℂ
    (fun d => F.gradedProjection x y (dotDegree d) (F.atGrid S.formal x y d))

lemma basisMap_grid (d : Dots y x) :
    F.basisMap S x y (S.zero.dottedBasis y x d) =
      F.gradedProjection x y (dotDegree d) (F.atGrid S.formal x y d) := by
  rw [basisMap, Module.Basis.constr_basis]

lemma basisMap_specialize {q : ℤ} {a : matchingHom S.formal x y}
    (ha : Morita.Homogeneous (intShift q) a) :
    F.basisMap S x y (specialize S x y a) =
      F.gradedProjection x y q (F.evaluateColor S.formal x y a) := by
  let := hasMultiplicativeFiltration S.formal
  refine matchingHom_induct S.formal ha
    (fun a => F.basisMap S x y (specialize S x y a) =
      F.gradedProjection x y q (F.evaluateColor S.formal x y a)) ?_ ?_ ?_ ?_
  · intro d m e
    rw [specialize_grid]
    split
    next h =>
      subst m
      rw [basisMap_grid, show dotDegree d = q by omega]
    next =>
      rw [map_zero]
      exact ((F.evaluateColor_grid S.formal d m).gradedCoefficients_zero (by omega)).symm
  · simp
  · intro _ _ ha hb; simp [ha, hb]
  · intro _ _ ha; simp [ha]

lemma basisMap_one (x : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    F.basisMap S x x ((S.zero.cell r s).one _) = ⌜BasisArrow.unit (F.dyck x).balanced⌝ := by
  rw [←specialize_unit]
  have gr := (S.formal.cell r s).underlying.one_degree (S.formal.matching x)
  rw [show (0 : BigradedComplex.Degree) = intShift 0 from rfl] at gr
  rw [F.basisMap_specialize S gr, F.evaluateColor_one]
  exact gradedCoefficients_unit _

lemma basisMap_base_mul (d : Dots y x) (e : Dots z y) :
    F.basisMap S x z (S.zero.dottedBasis y x d ⋄ S.zero.dottedBasis z y e) =
    extend₂ composeBasis (F.basisMap S x y (S.zero.dottedBasis y x d))
      (F.basisMap S y z (S.zero.dottedBasis z y e)) := by
  let := hasMultiplicativeFiltration S.formal
  have gd := filtered_grid S.formal d
  have ge := filtered_grid S.formal e
  have gr := gd.mul ge
  rw [show intShift (dotDegree d) + intShift (dotDegree e) = intShift (dotDegree d +
        dotDegree e) from rfl] at gr
  rw [←specialize_base, ←specialize_base,
    ←specialize_mul, F.basisMap_specialize S gr, F.basisMap_specialize S gd, F.basisMap_specialize S ge, F.evaluateColor_mul]
  exact (composeBasis_m (F.evaluateColor_gr _ gd) (F.evaluateColor_gr _ ge)).symm

lemma basisMap_mul (a : specializedHom S x y) (b : specializedHom S y z) :
    F.basisMap S x z (a ⋄ b) =
      extend₂ composeBasis (F.basisMap S x y a) (F.basisMap S y z b) := by
  let P (a : specializedHom S x y) (b : specializedHom S y z) :=
    F.basisMap S x z (a ⋄ b) =
      extend₂ composeBasis (F.basisMap S x y a) (F.basisMap S y z b)
  refine span_induct (S.zero.dottedBasis y x) (fun a => P a b) ?_ ?_ ?_ ?_ a
  · intro d
    refine span_induct (S.zero.dottedBasis z y) (P _)
      (F.basisMap_base_mul S d) ?_ ?_ ?_ b
    · simp [P]
    · unfold P
      intro _ _ h g; simp only [map_add, h, g]
    · unfold P
      intro _ _ h; simp only [map_smul, h]
  · simp [P]
  · unfold P
    intro _ _ h g; simp only [map_add, LinearMap.add_apply, h, g]
  · unfold P
    intro _ _ h; simp only [map_smul, LinearMap.smul_apply, h]

lemma basisMap_range {q f} (h : F.Filtered x y q f) :
    ∃ a : specializedHom S x y, Morita.Homogeneous (intShift q) a ∧ F.basisMap S x y a =
      F.gradedProjection x y q f := by
  let := hasMultiplicativeFiltration S.formal
  refine F.filtered_induct S.formal h
    (fun f => ∃ a, Morita.Homogeneous (intShift q) a ∧ F.basisMap S x y a = F.gradedProjection x y q f)
    ?_ ?_ ?_ ?_
  · intro d le
    rcases lt_or_eq_of_le le with lt|rfl
    · exact ⟨_, .zero, (map_zero _).trans
          ((F.evaluateColor_grid S.formal d 0).gradedCoefficients_zero lt).symm⟩
    · refine ⟨_, ?_, F.basisMap_grid S d⟩
      simpa [intShift, dotDegree, dotDeg] using S.zero.graded y x d
  · exact ⟨_, .zero, by simp⟩
  · rintro _ _ ⟨a, ha, h⟩ ⟨b, hb, g⟩
    exact ⟨_, ha.add hb, by rw [map_add, map_add, h, g]⟩
  · rintro c _ ⟨a, ha, h⟩
    exact ⟨_, ha.smul c, by rw [map_smul, map_smul, h]⟩

lemma basisMap_surj (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    Function.Surjective (F.basisMap S x y) := by
  let := hasMultiplicativeFiltration S.formal
  intro v
  change v ∈ LinearMap.range (F.basisMap S x y)
  induction v using coefficients_ind with
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | smul _ _ h => exact Submodule.smul_mem _ _ h
  | ket a =>
    obtain ⟨b, _, e⟩ := F.basisMap_range S a.filtered_of_degree
    exact ⟨b, e.trans (gradedCoefficients_basisFunction _)⟩

lemma basisMap_bij (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    Function.Bijective (F.basisMap S x y) := by
  let e : specializedHom S x y ≃ₗ[ℂ] F.arrowCoordinates x y :=
    (S.zero.dottedBasis y x).equiv Finsupp.basisSingleOne (F.dotWords x y)
  have i : Function.Injective ((F.basisMap S x y).comp e.symm.toLinearMap) :=
    LinearMap.injective_iff_surjective.mpr ((F.basisMap_surj S x y).comp e.symm.surjective)
  refine ⟨fun a b h => ?_, F.basisMap_surj S x y⟩
  apply e.injective
  apply i
  simpa using h

lemma basisMap_gr (a : specializedHom S x y) (g : BigradedComplex.Degree) :
    Morita.Homogeneous g a ↔ SupportedOn (F.basisMap S x y a) (fun k => intShift k.Q = g) := by
  let := hasMultiplicativeFiltration S.formal
  constructor
  · intro ha
    have cost (d) : Morita.Homogeneous (intShift (dotDegree d)) (S.zero.dottedBasis y x d) := by
      simpa [intShift, dotDegree, dotDeg] using S.zero.graded y x d
    refine gr_induct (S.zero.dottedBasis y x) (fun d => intShift (dotDegree d)) cost ha
      (fun a => SupportedOn (F.basisMap S x y a) (fun k => intShift k.Q = g)) ?_ ?_ ?_ ?_
    · rintro d rfl; rw [basisMap_grid]; exact on_gradedCoefficients.mono fun _ e => by rw [e]
    · rw [map_zero]; exact .zero
    · intro _ _ h u; rw [map_add]; exact h.add u
    · intro _ _ h; rw [map_smul]; exact h.smul _
  · intro h
    by_cases ne : F.basisMap S x y a = 0
    · rw [(F.basisMap_bij S x y).injective (ne.trans (map_zero _).symm)]
      exact .zero
    obtain ⟨k, hk⟩ := (Finsupp.support_nonempty_iff.mpr ne)
    obtain rfl := h k (Finsupp.mem_support_iff.mp hk)
    have eq := h.mono (q := fun l => l.Q = k.Q) fun _ e => congrArg Prod.snd e
    obtain ⟨b, hb, e⟩ := F.basisMap_range S (filtered_expandBasis (eq.mono fun _ h => h.le))
    exact (F.basisMap_bij S x y).injective (e.trans (gradedCoefficients_expandBasis eq)) ▸ hb

variable [HasMultiplicativeFiltration]

def record (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    HomologyBasis ((dyckCategory n).hom (F.dyck x) (F.dyck y))
    ((S.zero.cell r s).homComplex (S.zero.matching y) (S.zero.matching x)) where
  coordinates := (LinearEquiv.ofBijective _ (F.basisMap_bij S x y)).symm
  bij := (LinearEquiv.ofBijective _ (F.basisMap_bij S x y)).symm.bijective
  gr k g := by
    rw [F.basisMap_gr]
    have e := (LinearEquiv.ofBijective _ (F.basisMap_bij S x y)).apply_symm_apply k
    exact iff_of_eq (congrArg (fun v : F.arrowCoordinates x y => SupportedOn v fun t => intShift
          t.Q = g) e)

lemma basisMap_evaluation (v : F.arrowCoordinates x y) :
    F.basisMap S x y ((F.record S x y).coordinates v) = v :=
  (LinearEquiv.ofBijective _ (F.basisMap_bij S x y)).apply_symm_apply v

end MatchingBoundary

abbrev reindexCategory {I J : Type} (C : PositiveCategory I) (e : J ↪ I) : PositiveCategory J where
  A i j := C.A (e i) (e j)
  q := C.q
  comp := C.comp
  one i := C.one (e i)
  left := C.left
  right := C.right
  assoc := C.assoc
  qcomp := C.qcomp
  qone _ := C.qone _
  nonneg := C.nonneg
  homologyIso a h := e.injective (C.homologyIso a h)
  unique := C.unique

namespace MatchingBoundary

variable {n : ℕ} {r s : BoundaryList} (F : MatchingBoundary n r s) (S : Sectors)
  [HasMultiplicativeFiltration]

abbrev matchingCategory : PositiveCategory (Geometry.Skein.SignedDisk.PlanarMatching r s) :=
  reindexCategory (dyckCategory n) F.equiv.symm.toEmbedding

def onMatches :
    HomologyModel F.matchingCategory ((S.zero.cell r s).underlying.restrict S.zero.matching) where
  r := F.record S
  mul {x y z} a b := by
    change (F.record S x z).coordinates (extend₂ composeBasis a b) =
      (F.record S x y).coordinates a ⋄ (F.record S y z).coordinates b
    apply (F.basisMap_bij S x z).injective
    erw [basisMap_evaluation, basisMap_mul, basisMap_evaluation, basisMap_evaluation]
    rfl
  one x := by
    change (F.record S x x).coordinates _ = (S.zero.cell r s).one _
    apply (F.basisMap_bij S x x).injective
    erw [basisMap_evaluation, basisMap_one]
    rfl

def homologyModel :
    HomologyModel (dyckCategory n) ((S.zero.cell r s).underlying.restrict
        (fun x => S.zero.matching (F.equiv x))) := by
  let e : Dyck n ↪ Dyck n :=
    F.equiv.toEmbedding.trans F.equiv.symm.toEmbedding
  have idn : reindexCategory (dyckCategory n) e = dyckCategory n := by
    have h : e = Function.Embedding.refl _ :=
      DFunLike.ext _ _ (fun x => F.equiv.symm_apply_apply x)
    rw [h]; rfl
  rw [←idn]
  exact {
    r := fun x y => (F.onMatches S).r (F.equiv x) (F.equiv y)
    mul := fun {x y z} =>
      (F.onMatches S).mul (i := F.equiv x) (j := F.equiv y) (k := F.equiv z)
    one := fun x => (F.onMatches S).one (F.equiv x)
  }

end MatchingBoundary

def emptyWord : Word := fun _ => false

def peak : Word := insertPair 0 false emptyWord

lemma dyckPath_emptyWord : DyckPath 0 emptyWord := by
  refine ⟨⟨fun _ _ => rfl, by simp⟩, ?_⟩
  intro k hk; rw [show k = 0 by omega]; simp

lemma dyckPath_peak : DyckPath 1 peak :=
  (dyckPath_insertPair (n := 0) (by omega)).mpr dyckPath_emptyWord

lemma dyck_emptyWord (x : Dyck 0) : x.val = emptyWord := x.balanced.zero

lemma dyck_peak (x : Dyck 1) : x.val = peak := by
  obtain ⟨i, hi, p, h⟩ := DyckPath.peak (n := 0) x.mem
  have := x.balanced
  rw [h, balanced_insertPair hi] at this
  rw [h, this.zero, show i = 0 by omega]
  rfl

abbrev uniqueZero : Unique (Dyck 0) where
  default := ⟨_, dyckPath_emptyWord⟩
  uniq x := FamilyWord.ext (dyck_emptyWord x)

abbrev uniqueOne : Unique (Dyck 1) where
  default := ⟨_, dyckPath_peak⟩
  uniq x := FamilyWord.ext (dyck_peak x)

variable [HasMultiplicativeFiltration]

lemma unitZero (x : Dyck 0) (a : (dyckCategory 0).A x x) : a = (dyckCategory 0).one x :=
  BasisArrow.ext (a.commonLabel.1.balanced.zero.trans x.balanced.zero.symm)

lemma exists_degree_two_end (x : Dyck 1) : ∃ a : (dyckCategory 1).A x x,
    (dyckCategory 1).q a = 2 ∧ ∀ b : (dyckCategory 1).A x x, b = (dyckCategory 1).one x ∨ b =
      a := by
  obtain ⟨x, h⟩ := x
  obtain rfl : x = peak := dyck_peak ⟨x, h⟩
  have hi : 0 ≤ 2 * 0 := Nat.zero_le _
  have e : AdmissibleLabel 1 peak (insertPair 0 true emptyWord) :=
    (admissibleLabel_insertPair hi).mpr dyckPath_emptyWord.balanced.admissibleLabel
  refine ⟨⟨_, e, e⟩, ?_, ?_⟩
  · change arrowDegree 1 (insertPair 0 false emptyWord) (insertPair 0 false emptyWord)
      (insertPair 0 true emptyWord) = 2
    rw [arrowDegree_insertPair hi]
    simp [bit, arrowDegree]
  · rintro ⟨p, f, g⟩
    obtain ⟨t, p, rfl⟩ := f.inserted hi
    obtain rfl : p = emptyWord := ((balanced_insertPair hi).mp f.balanced).zero
    cases t
    · exact .inl rfl
    · exact .inr rfl

end

end OAI.Algebra.ArcAlgebra
