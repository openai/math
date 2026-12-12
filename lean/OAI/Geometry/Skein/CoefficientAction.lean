import OAI.Geometry.Skein.Projection.Subdivision
import OAI.Geometry.Skein.SignedMovie.Gauge
import OAI.LinearAlgebra.NormalizedCircuit

/-!
Field automorphisms fixing the Lee roots act on movie matrices, cycles and graded homology.
-/

namespace OAI.Geometry.Skein.CoefficientAction

noncomputable section

open Function
open scoped Matrix BigOperators

variable (ρ : ℂ ≃+* ℂ)

section Matrices
variable {X Y Z : Type*}

def mapMatrix (f : Matrix X Y ℂ) : Matrix X Y ℂ := f.map ρ

lemma mapMatrix_apply (f : Matrix X Y ℂ) i j : mapMatrix ρ f i j = ρ (f i j) := rfl

lemma mapMatrix_mul [Fintype Y] (f : Matrix X Y ℂ) (g : Matrix Y Z ℂ) :
    mapMatrix ρ (f * g) = mapMatrix ρ f * mapMatrix ρ g := by
  ext i j
  simp [mapMatrix_apply, Matrix.mul_apply, _root_.map_sum]

lemma mapMatrix_one [DecidableEq X] : mapMatrix ρ (1 : Matrix X X ℂ) = 1 :=
  Matrix.map_one _ (map_zero ρ) (map_one ρ)

lemma mapMatrix_zero : mapMatrix ρ (0 : Matrix X Y ℂ) = 0 := by
  ext
  simp [mapMatrix_apply]

lemma mapMatrix_sub (f g : Matrix X Y ℂ) : mapMatrix ρ (f-g) = mapMatrix ρ f - mapMatrix ρ g := by
  ext
  simp [mapMatrix_apply]

lemma mapMatrix_smul (a : ℂ) (f : Matrix X Y ℂ) : mapMatrix ρ (a • f) = ρ a • mapMatrix ρ f := by
  ext
  simp [mapMatrix_apply]

lemma mapMatrix_inv_left [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : Matrix X Y ℂ} {g : Matrix Y X ℂ} (hg : g * f = 1) (hf : f * g = 1)
    (h : mapMatrix ρ f = f) : mapMatrix ρ g = g := by
  have k := congrArg (mapMatrix ρ) hg
  rw [mapMatrix_mul, h, mapMatrix_one] at k
  rw [← Matrix.mul_one (mapMatrix ρ g), ← hf, ← Matrix.mul_assoc, k, Matrix.one_mul]

end Matrices

open Lee

def FixesLeeRoots : Prop := ∀ p, ρ (leeRoot p) = leeRoot p

variable (P : FixesLeeRoots ρ)
include P

omit P in
lemma map_sign (p : Color) : ρ (sign p) = sign p := by
  cases p <;> simp only [sign_true, sign_false, map_neg, map_one]

lemma map_factor (a p : Bool) : ρ (factor a p) = factor a p := by
  cases a <;> simp only [factor_unit, factor_dot, map_inv₀, map_div₀, map_sign, P _]

lemma map_monomial {T : Type*} [Fintype T] (a b : Colors T) : ρ (monomial a b) = monomial a b := by
  unfold monomial
  rw [_root_.map_prod]
  exact Finset.prod_congr rfl fun _ _ => map_factor ρ P _ _

lemma mem_filtration {T : Type*} [Fintype T] (q : ℤ) {x : Amplitude (Colors T)}
    (h : x ∈ filtration T q) : ρ ∘ x ∈ filtration T q := by
  refine filtration_induct (P := fun x => ρ ∘ x ∈ filtration T q) q ?_ ?_ ?_ ?_ h
  · rw [show ρ ∘ (0 : Amplitude (Colors T)) = 0 from funext fun _ => map_zero ρ]
    exact Submodule.zero_mem _
  · intro a ha
    rw [show ρ ∘ monomial a = monomial a from funext (map_monomial ρ P a)]
    exact monomial_mem_filtration q a ha
  · intro x y hx hy
    rw [show ρ ∘ (x + y) = (ρ ∘ x) + (ρ ∘ y) from funext fun _ => map_add ρ _ _]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    rw [show ρ ∘ (c • x) = ρ c • (ρ ∘ x) from funext fun _ => map_mul ρ _ _]
    exact Submodule.smul_mem _ _ hx

open Lee.Complexes Lee.Complexes.Matching Lee.Complexes.GradedSum Lee.Complexes.ChainComplex
variable {A B : Type} [Fintype A] [Finite B]

lemma mapMatrix_mem_filteredMaps {X Y : Matching A B} {f : StateMatrix X Y} {q : ℤ}
    (h : f ∈ Matching.filteredMaps X Y q) :
    mapMatrix ρ f ∈ Matching.filteredMaps X Y q := by
  rw [Matching.mem_filteredMaps_iff] at *
  constructor
  · intro a b hn
    change ρ (f b a) = 0
    rw [h.1 a b hn, map_zero]
  have e : normalizedEntry (mapMatrix ρ f) = ρ ∘ normalizedEntry f := funext fun p => by
    simp only [normalizedEntry, comp_apply, mapMatrix_apply, map_div₀]
    have y : ρ (boundaryFactor p.source.L) = boundaryFactor p.source.L := by
      unfold boundaryFactor
      rw [_root_.map_prod]
      exact Finset.prod_congr rfl fun _ _ => P _
    rw [y]
  obtain ⟨_, h⟩ := h
  rw [e]
  rw [ColoringSystem.knownFiltration (orbitCoordinates X Y)] at *
  apply (ColoringSystem.Coordinates.filtration_eq_pullback _).mpr
  exact mem_filtration ρ P _ ((ColoringSystem.Coordinates.filtration_eq_pullback _).mp h)

lemma mapMatrix_mem_bigradedMaps {F G : GradedSum A B} {f : Maps F G} {h q : ℤ}
    (hf : f ∈ GradedSum.filteredMaps F G h q) :
    mapMatrix ρ f ∈ GradedSum.filteredMaps F G h q := by
  obtain ⟨i, j⟩ := GradedSum.mem_filteredMaps_iff.mp hf
  have row_eq (x y) : row (F := F) (G := G) (mapMatrix ρ f) x y = mapMatrix ρ (row f x y) := rfl
  refine GradedSum.mem_filteredMaps_iff.mpr ⟨fun x y l => ?_, fun x y => ?_⟩
  · rw [row_eq, i x y l, mapMatrix_zero]
  rw [row_eq]
  exact mapMatrix_mem_filteredMaps ρ P (j _ _)

variable {M N : ChainComplex A B}

omit P in
def FixesDifferential (M : ChainComplex A B) := mapMatrix ρ M.d = M.d

omit P in
lemma mapMatrix_diff (kM : FixesDifferential ρ M) (kN : FixesDifferential ρ N) (f : M.Matrices N)
    (h : ℤ) :
    mapMatrix ρ (M.homDifferential N h f) = M.homDifferential N h (mapMatrix ρ f) := by
  simp only [homDifferential_apply, mapMatrix_mul, mapMatrix_smul, mapMatrix_sub]
  unfold FixesDifferential at kM kN
  rw [kM, kN, show ρ (χ h) = χ h by simp [χ]]

lemma mapMatrix_chainMap (kM : FixesDifferential ρ M) (kN : FixesDifferential ρ N)
    {f : M.Matrices N} {h q}
    (hf : f ∈ M.Hom N h q) : mapMatrix ρ f ∈ M.Hom N h q := by
  refine (mem_hom_iff ..).mpr ⟨mapMatrix_mem_bigradedMaps ρ P (show f ∈ _ from hf.1), ?_⟩
  rw [← mapMatrix_diff _ kM kN, ((mem_hom_iff M N).mp hf).2, mapMatrix_zero]

lemma mapMatrix_homotopic (kM : FixesDifferential ρ M) (kN : FixesDifferential ρ N)
    {f g : M.Matrices N} {h q}
    (hf : M.Homotopic N h q f g) : M.Homotopic N h q (mapMatrix ρ f) (mapMatrix ρ g) := by
  obtain ⟨x, w, j⟩ := hf
  exact ⟨_, mapMatrix_mem_bigradedMaps ρ P w, by rw [← mapMatrix_sub, j, mapMatrix_diff _ kM kN]⟩

open Classical Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle Lee.Diagram

omit P in
lemma fixesDifferential_comp {A B C : Boundary} {M : TangleComplex A B} {N : TangleComplex B C}
    (k : FixesDifferential ρ M) (l : FixesDifferential ρ N) : FixesDifferential ρ (M◇N) := by
  change mapMatrix ρ (tensorMap 0 M.d (1 : N.Matrices N) + tensorMap 1 (1 : M.Matrices M) N.d) = _
  unfold FixesDifferential at k l
  ext i j
  change ρ ((tensorMap 0 M.d (1 : N.Matrices N) + tensorMap 1 (1 : M.Matrices M) N.d) i j) =
    (tensorMap 0 M.d (1 : N.Matrices N) + tensorMap 1 (1 : M.Matrices M) N.d) i j
  have m (x y) : ρ (M.d x y) = M.d x y := Matrix.ext_iff.mpr k x y
  have n (x y) : ρ (N.d x y) = N.d x y := Matrix.ext_iff.mpr l x y
  have r (i j : M.gradedSum.State) [DecidableEq M.gradedSum.State] :
      ρ ((1 : M.Matrices M) i j) = (1 : M.Matrices M) i j :=
    Matrix.ext_iff.mpr (mapMatrix_one ρ) i j
  have r' (i j : N.gradedSum.State) [DecidableEq N.gradedSum.State] :
      ρ ((1 : N.Matrices N) i j) = (1 : N.Matrices N) i j :=
    Matrix.ext_iff.mpr (mapMatrix_one ρ) i j
  simp only [Matrix.add_apply, tensorMap_at, χ, map_add, map_mul, map_zpow₀, map_neg, map_one, m, n,
      r, r']

set_option backward.isDefEq.respectTransparency false in
lemma fixesDifferential_crossing (n : ℕ) (i : Position n) (e : Bool) (k : ℤ) :
    FixesDifferential ρ (shiftedCrossing i e k) := by
  unfold FixesDifferential
  ext x y
  simp only [mapMatrix_apply, shiftedCrossing, crossingDifferential, saddleMatrix, Matrix.of_apply]
  split_ifs <;> first | exact P _ | exact map_zero _

lemma fixesDifferential_word {A B : Diagram.OrientedBoundary} (x : Diagram.Word A B) :
    FixesDifferential ρ x.basedComplex.complex := by
  induction x with
  | nil a => exact mapMatrix_zero ρ
  | cons f x h =>
    apply fixesDifferential_comp ρ (M := f.basedComplex.complex) (N := x.basedComplex.complex) _ h
    cases f with
    | cup => exact mapMatrix_zero ρ
    | cap => exact mapMatrix_zero ρ
    | cross => exact fixesDifferential_crossing ρ P _ _ _ _

end

end OAI.Geometry.Skein.CoefficientAction

namespace OAI.Geometry.Skein.CoefficientAction

noncomputable section

open Filter _root_.Topology Function
open scoped ContDiff _root_.Topology Matrix Classical
open Lee Lee.BasedTangle Lee.Diagram Lee.Complexes
open Projection
variable (ρ : ℂ ≃+* ℂ) (P : FixesLeeRoots ρ) {A B C : OrientedBoundary}

def mapMovie (b : MovieMap A B) : MovieMap A B :=
  ⟨b.source, b.target, b.q, _, mapMatrix_chainMap ρ P (fixesDifferential_word ρ P b.source)
      (fixesDifferential_word ρ P b.target) b.isChainMap⟩

lemma mapMovie_homotopic {b c : MovieMap A B} (h : b.Homotopic c) :
    (mapMovie ρ P b).Homotopic (mapMovie ρ P c) := by
  cases h
  exact .mk (mapMatrix_homotopic ρ P (fixesDifferential_word ρ P _) (fixesDifferential_word ρ P _)
      (by assumption))

lemma mapMovie_verticalComp (b c : MovieMap A B) (m : b.target = c.source) :
    mapMovie ρ P (b.vcomp c) = (mapMovie ρ P b).vcomp (mapMovie ρ P c) := by
  cases b; cases c; cases m
  rw [MovieMap.vcomp_mk]
  unfold mapMovie
  rw [MovieMap.vcomp_mk]
  exact MovieMap.eq_mk rfl (mapMatrix_mul ρ _ _)

lemma mapMovie_horizontalComp (b : MovieMap A B) (c : MovieMap B C) :
    mapMovie ρ P (b.horizontalComp c) = (mapMovie ρ P b).horizontalComp (mapMovie ρ P c) := by
  let t (p : MovieMap A C) : MovieMap A C := ⟨p.source, p.target, p.q, p.f, p.isChainMap⟩
  change t (mapMovie ρ P (b.horizontalComp c)) = t ((mapMovie ρ P b).horizontalComp
      (mapMovie ρ P c))
  apply MovieMap.eq_mk rfl
  ext i j
  change ρ ((b.horizontalComp c).f i j) = ((mapMovie ρ P b).horizontalComp (mapMovie ρ P c)).f i j
  erw [MovieMap.horizontal_apply, MovieMap.horizontal_apply, map_mul]; rfl

variable {a b l r : ℝ} {W : FramedSurface} {p : MovieMap A B} {s : Bool}

lemma realizes_mapMovie (h : RealizesMap W a b l r p) : RealizesMap W a b l r (mapMovie ρ P p) := by
  refine ⟨h.boundaryReadings, h.eulerCount, ?_, ?_, h.degree_eq⟩
  · intro i j n
    exact h.support (i := i) (j := j) fun w => n ((congrArg ρ w).trans (map_zero ρ))
  intro i j f hit fade
  obtain ⟨nz, happy⟩ := h.unique_coeff (i := i) (j := j) (f := f) hit fade
  exact ⟨fun n => nz (ρ.injective (n.trans (map_zero ρ).symm)),
    fun e s => (congrArg ρ (happy e s)).trans (map_one ρ)⟩

lemma tiled_mapMovie (h : TiledMap s W a b l r p) : TiledMap s W a b l r (mapMovie ρ P p) := by
  induction h with
  | single x a u => exact .single (realizes_mapMovie _ P x) a u
  | v x y ix iy => rw [mapMovie_verticalComp _ _ _ _ (x.boundaries_match y)]; exact ix.v iy
  | row _ _ ix iy => rw [mapMovie_horizontalComp]; exact ix.row iy
  | eqv _ h i => exact i.eqv (mapMovie_homotopic _ P h)

lemma closedTiling_mapMovie {p : ClosedMap} (h : ClosedTiling s W a b p) :
    ClosedTiling s W a b (mapMovie ρ P p) := by
  obtain ⟨l, r, b, t⟩ := h
  exact ⟨_, _, b, tiled_mapMovie _ P t⟩

end

end OAI.Geometry.Skein.CoefficientAction

namespace OAI.Geometry.Skein.CoefficientAction

noncomputable section

open Function
open scoped Matrix Classical

open SignedMovie
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
variable (ρ : ℂ ≃+* ℂ) (P : FixesLeeRoots ρ)
variable {X Y : FilteredComplex} {s : ClosedTangles.RealizedComplex X}
  {t : ClosedTangles.RealizedComplex Y}

def FixedBasis (s : ClosedTangles.RealizedComplex X) :=
  mapMatrix ρ s.realization.toBasisMaps.matrix = s.realization.toBasisMaps.matrix

def FixedComplex (X : FilteredComplex) := mapMatrix ρ X.d = X.d

lemma mapMatrix_changeBasis (f : s.word.basedComplex.complex.Matrices t.word.basedComplex.complex)
    (a : FixedBasis ρ s) (b : FixedBasis ρ t) :
    mapMatrix ρ (s.realization.inBasis t.realization.toBasisMaps f) =
      s.realization.inBasis t.realization.toBasisMaps (mapMatrix ρ f) := by
  have i := mapMatrix_inv_left ρ t.realization.basisMaps_inverse.2 t.realization.basisMaps_inverse.1 b
  dsimp only [FixedBasis] at *
  unfold ClosedTangles.BasisMaps.inBasis
  rw [mapMatrix_mul, mapMatrix_mul, i, a]
include P
lemma fixedComplex (k : FixedBasis ρ s) : FixedComplex ρ X := by
  unfold FixedComplex
  rw [← s.realization.differential_eq, mapMatrix_changeBasis ρ _ k k,
      show mapMatrix ρ s.word.basedComplex.complex.d = _ from fixesDifferential_word ρ P s.word]

omit P in
lemma fixedBasis_zero : FixedBasis ρ ClosedTangles.RealizedComplex.vacuum := by
  change mapMatrix ρ ClosedTangles.vacuumBasisMaps.matrix = ClosedTangles.vacuumBasisMaps.matrix
  ext i j
  rw [mapMatrix_apply, ClosedTangles.vacuum_matrix, map_one]

omit P in
lemma mapMatrix_tensor (A B C D : Khovanov.GradedBasis) (p : ℤ) (x : A.Matrices B)
    (y : C.Matrices D) :
    mapMatrix ρ (GradedBasis.gradedTensor p x y) = GradedBasis.gradedTensor (X := A) (X' := B)
      (Y := C) (Y' := D) p (mapMatrix ρ x) (mapMatrix ρ y) := by
  ext i j
  simp only [GradedBasis.gradedTensor, mapMatrix_apply, Matrix.of_apply, Complexes.χ, map_mul,
      map_zpow₀, map_neg, map_one]

omit P in
lemma fixedBasis_pair (a : FixedBasis ρ s) (b : FixedBasis ρ t) : FixedBasis ρ (s.pair t) := by
  unfold FixedBasis at *
  change mapMatrix ρ (ClosedTangles.TangleBasisMaps.pair s.realization.toBasisMaps
      t.realization.toBasisMaps).matrix = _
  change _ = (ClosedTangles.TangleBasisMaps.pair s.realization.toBasisMaps
      t.realization.toBasisMaps).matrix
  rw [ClosedTangles.TangleBasisMaps.matrix_tensor]
  rw (transparency := .default) [show ∀ (m n i j : Type) (x : Matrix m n ℂ) (p : i → m) (q : j → n),
          mapMatrix ρ (x.submatrix p q) = (mapMatrix ρ x).submatrix p q from fun _ _ _ _ _ _ _ => rfl,
     mapMatrix_tensor, a, b]
  rfl

lemma map_gaugeScalar (x y : ClosedTangles.ClosedWord) (q : ℤ) :
    ρ (Gauge.scalar x y q) = Gauge.scalar x y q := by
  have w (x : ClosedTangles.ClosedWord) : ρ (Gauge.circleWeight x) = Gauge.circleWeight x := by
    unfold Gauge.circleWeight
    simp only [_root_.map_prod]
    exact Finset.prod_congr rfl fun _ _ => P _
  simp only [Gauge.scalar, Gauge.objectFactor, map_mul, map_div₀, w, map_zpow₀, P true]

omit P
variable {ρ} (i : FixedComplex ρ X) (j : FixedComplex ρ Y)

def mapChainMap (f : FilteredMap X Y) : FilteredMap X Y where
  shift := f.shift
  matrix := mapMatrix ρ f.matrix
  isFilteredMap := by
    unfold FixedComplex at *
    refine ⟨fun x y h => f.isFilteredMap.1 x y ?_, ?_⟩
    · exact fun k => h ((congrArg ρ k).trans (map_zero ρ))
    have a := congrArg (mapMatrix ρ) f.isFilteredMap.2
    rwa [mapMatrix_mul, mapMatrix_mul, i, j] at a

variable {i j}
include i j P

lemma realizes_mapChainMap (a : FixedBasis ρ s) (b : FixedBasis ρ t)
    {p : Diagram.MovieMap emptyBoundary emptyBoundary} {f : FilteredMap X Y}
      (e : SignedMovie.Realizes s t p f) :
    SignedMovie.Realizes s t (mapMovie _ P p) (mapChainMap i j f) := by
  obtain ⟨l, m, rfl⟩ := e
  cases m
  rename_i q f k u m
  set T := mapMatrix ρ f
  let w :=
    mapMatrix_chainMap ρ P (fixesDifferential_word ρ P s.word) (fixesDifferential_word ρ P t.word) k
  have g := Realizes.realizes_conjugateMap s t q T w
  convert g using 1
  · rfl
  apply FilteredMap.ext
  · exact u
  unfold mapChainMap Gauge.normalize Realizes.conjugateMap FilteredMap.evaluate FilteredMap.scale
    Gauge.normalize
  dsimp only
  erw [m, u, mapMatrix_smul, map_gaugeScalar ρ P, mapMatrix_changeBasis ρ _ a b]
  rfl

end

end OAI.Geometry.Skein.CoefficientAction

namespace OAI.Geometry.Skein.CoefficientAction

noncomputable section

open Function
open scoped BigOperators Matrix DirectSum Classical

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles SignedMovie
variable (ρ : ℂ ≃+* ℂ)
variable {X Y : FilteredComplex}

def mapVector (X : FilteredComplex) : X.Chains →ₛₗ[ρ.toRingHom] X.Chains where
  toFun x := ρ ∘ x
  map_add' _ _ := funext fun _ => map_add ρ _ _
  map_smul' _ _ := funext fun _ => map_mul ρ _ _

lemma mapMatrix_gradedPart (d : Bidegree) (A B : Khovanov.GradedBasis) (f : A.Matrices B) :
    mapMatrix ρ (A.gradedPart B d f) = A.gradedPart B d (mapMatrix ρ f) := by
  ext; simp only [mapMatrix_apply, GradedBasis.coeff]; split <;> simp only [map_zero]

lemma mapVector_mulVec (f : X.Matrices Y) (x : X.Chains) :
    mapVector ρ Y (f *ᵥ x) = mapMatrix ρ f *ᵥ (mapVector ρ X x) := by
  ext i
  change ρ ((f *ᵥ x) i) = _
  simp only [Matrix.mulVec, dotProduct, mapMatrix_apply, mapVector]
  apply Eq.trans (_root_.map_sum ρ _ _) ?_
  exact Finset.sum_congr rfl fun _ _ => map_mul ρ _ _

lemma mapVector_diff (i : FixedComplex ρ X) (x : X.Chains) :
    X.differential (mapVector ρ X x) = mapVector ρ X (X.differential x) := by
  rw [FilteredComplex.differential, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      mapVector_mulVec (Y := X),
      FilteredComplex.gradedDifferential, mapMatrix_gradedPart, show mapMatrix ρ X.d = X.d from i]

lemma isCycle_mapVector (i : FixedComplex ρ X) {t : Bidegree} {x} (h : X.Cycle t x) :
    X.Cycle t (mapVector ρ X x) :=
  ⟨fun j n => (congrArg ρ (h.1 j n)).trans (map_zero ρ), by rw [mapVector_diff ρ i, h.2, map_zero]⟩

variable {ρ}

def mapModBoundaries (i : FixedComplex ρ X) :
    X.ChainsModBoundaries →ₛₗ[ρ.toRingHom] X.ChainsModBoundaries :=
  (LinearMap.range X.differential).mapQ _ (mapVector ρ X) fun _ ⟨y, hy⟩ =>
    ⟨_, (mapVector_diff _ i y).trans (congrArg (mapVector ρ X) hy)⟩

lemma mapModBoundaries_class (i : FixedComplex ρ X) (x : X.Chains) :
    mapModBoundaries i (X.cls x) = X.cls (mapVector ρ X x) := rfl

def mapGradedHomology (i : FixedComplex ρ X) (t : Bidegree) :
    HomologyPiece X t →ₛₗ[ρ.toRingHom] HomologyPiece X t :=
  ((mapModBoundaries i).domRestrict (X.homology t)).codRestrict (X.homology t) fun u => by
    obtain ⟨y, h, v⟩ := X.mem_homology_iff.mp u.prop
    refine X.mem_homology_iff.mpr ⟨_, isCycle_mapVector ρ i h, (?_ : _ = mapModBoundaries i u.val)⟩
    rw [←v]; rfl

lemma gradedPart_mapChainMap (i : FixedComplex ρ X) (j : FixedComplex ρ Y) (f : FilteredMap X Y) :
    mapMatrix ρ f.associatedGraded = (mapChainMap i j f).associatedGraded := mapMatrix_gradedPart ..

lemma mapGradedHomology_natural (i : FixedComplex ρ X) (j : FixedComplex ρ Y) (f : FilteredMap X Y)
    (t : Bidegree)
    (x : HomologyPiece X t) : mapGradedHomology j _ (f.degreeMap t x) =
      (mapChainMap i j f).degreeMap t (mapGradedHomology i t x) := by
  obtain ⟨y, h, v⟩ := X.mem_homology_iff.mp x.prop
  apply Subtype.ext
  change mapModBoundaries j (f.degreeMap t x).val =
    (((mapChainMap i j f).degreeMap t (mapGradedHomology i t x)).val)
  rw [f.degreeMap_class t x v.symm]
  have eq : ((mapGradedHomology i t) x).val = X.cls (mapVector ρ X y) := by
    change mapModBoundaries i x.val = _
    rw [←v]; rfl
  rw [FilteredMap.degreeMap_class _ t _ eq]
  rw [mapModBoundaries_class]
  exact congrArg Y.cls (show _ from (mapVector_mulVec ρ (X := X) (Y := Y) f.associatedGraded y).trans (by rw [gradedPart_mapChainMap i j f]; rfl))

variable {I : Type} {L : List I} {E : I → FilteredComplex}
variable (k : ∀ i, FixedComplex ρ (E i))
include k

def mapCycleInput {i} (x : CycleInput E i) : CycleInput E i :=
  ⟨_, _, isCycle_mapVector ρ (k _) x.isCycle⟩

def mapInputs : ∀ {l}, CycleList E l → CycleList E l
  | _, .nil => .nil
  | _, .cons x r => .cons (mapCycleInput k x) (mapInputs r)

def mapEntry (x : Entry E) : Entry E := ⟨_, x.label.1, mapGradedHomology (k _) _ x.label.2⟩

lemma mapInputs_entries (x : CycleList E L) :
    (mapInputs k x).entries = x.entries.map (mapEntry k) := by
  induction x with
  | nil => rfl
  | cons x y iy => rw [mapInputs,CycleList.entries_cons,CycleList.entries_cons,List.map_cons,iy]; rfl

lemma mapInputs_degree (x : CycleList E L) : (mapInputs k x).grade = x.grade := by
  induction x with
  | nil => rfl
  | cons x y iy => rw [mapInputs,CycleList.grade,CycleList.grade,iy]; rfl

lemma mapInputs_vector (x : CycleList E L) :
    (mapInputs k x).tensorVector = mapVector ρ _ x.tensorVector := by
  induction x with
  | nil => exact funext fun _ => (map_one ρ).symm
  | cons x y iy =>
    rw [mapInputs, CycleList.tensorVector, CycleList.tensorVector, iy]
    exact funext fun p => (map_mul ρ _ _).symm

lemma mapInputs_classes {n : ℕ} (l : Fin n → I) (j : Fin n → Bidegree)
    (x : ∀ i, (E (l i)).homology (j i)) {w : CycleList E (List.ofFn l)}
    (h : w.entries = CycleList.ofFamily (f := E) (b := l) (j := j) x) :
    (mapInputs k w).entries = CycleList.ofFamily (f := E) (b := l) (j := j)
      (fun i => mapGradedHomology (k (l i)) _ (x i)) := by
  rw [mapInputs_entries, h, CycleList.ofFamily, CycleList.ofFamily, List.map_ofFn]; rfl

end

end OAI.Geometry.Skein.CoefficientAction

/-! Action on `Homology` evaluated on generators. -/

namespace OAI.Geometry.Skein.CoefficientAction

noncomputable section

open Function
open scoped Classical DirectSum

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles SignedMovie
variable {ρ : ℂ ≃+* ℂ} {X Y : FilteredComplex}
variable (i : FixedComplex ρ X) (j : FixedComplex ρ Y) {t : Bidegree}

def mapHomology : Homology X →ₛₗ[ρ.toRingHom] Homology X :=
  ((Homology.ofTotal X).comp (mapModBoundaries i)).comp (Homology.toTotal X)

lemma mapHomology_inclusion (x : HomologyPiece X t) :
    mapHomology i (Homology.incl X t x) = Homology.incl X t (mapGradedHomology i t x) := by
  simp only [mapHomology, LinearMap.comp_apply, Homology.toTotal_incl]
  exact Eq.trans (congrArg (Homology.ofTotal X) (Homology.toTotal_incl (X := X) (t := t)
        (x := mapGradedHomology i t x)).symm) (Homology.ofTotal_toTotal _)

lemma mapHomology_class (x : X.Chains) (v : X.Cycle t x) :
    mapHomology i (Homology.cycleClass t x v) = Homology.cycleClass t (mapVector ρ X x)
      (isCycle_mapVector ρ i v) := by
  unfold Homology.cycleClass
  rw [mapHomology_inclusion]
  rfl

lemma mapHomology_natural (f : FilteredMap X Y) (t : Bidegree) (x : HomologyPiece X t) :
    mapHomology j (f.homologyMap (Homology.incl X t x)) = (mapChainMap i j f).homologyMap
      (mapHomology i (Homology.incl X t x)) := by
  rw [FilteredMap.homologyMap_incl, mapHomology_inclusion, mapHomology_inclusion,
      FilteredMap.homologyMap_incl, mapGradedHomology_natural]

  rfl

lemma class_congr {p q : Bidegree} (e : p = q) {x y : X.Chains} (c : x = y) {a : X.Cycle p x}
    {b : X.Cycle q y} :
    Homology.cycleClass p x a = Homology.cycleClass q y b := by
  subst c e; rfl

variable {I : Type} {L : List I} {E : I → FilteredComplex}
variable (k : ∀ i, FixedComplex ρ (E i)) (i : FixedComplex ρ (tensorList E L))

lemma mapHomology_input (x : CycleList E L) :
    mapHomology i (Homology.cycleClass x.grade x.tensorVector x.isCycle) = Homology.cycleClass
      (mapInputs k x).grade (mapInputs k x).tensorVector (mapInputs k x).isCycle := by
  rw [mapHomology_class]
  exact class_congr (mapInputs_degree k x).symm (mapInputs_vector k x).symm

end

end OAI.Geometry.Skein.CoefficientAction

/-!
## Fixed spacings on signed ordinary labels

Construct fixed-coefficient bases in the presence of the *actual homology quotient*.
-/

namespace OAI.Geometry.Skein.CoefficientAction

open Function Set Finsupp
open scoped BigOperators Matrix DirectSum Classical
open OAI.Geometry.Skein.Lee OAI.Geometry.Skein.Lee.Khovanov
  OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles OAI.Geometry.Skein.SignedMovie
noncomputable section

variable {ι : Type} (ρ : ι → ℂ ≃+* ℂ) (X : FilteredComplex) (p : ∀ i, FixedComplex (ρ i) X)
  (j : Bidegree)

theorem span_fixedHomology : Submodule.span ℂ {x : HomologyPiece X j | ∀ i, mapGradedHomology (p i) j x=x}=⊤ := by
  let Q : (X.Index →₀ ℂ) ≃ₗ[ℂ] X.Chains := linearEquivFunOnFinite ℂ ℂ X.Index
  let R := (X.cycles j).comap Q.toLinearMap
  let H := HomologyPiece X j
  let M := Submodule.span ℂ {x : H | ∀ i, mapGradedHomology (p i) j x=x}
  let g := X.cls.comp Q.toLinearMap
  have h (i : ι) (u : X.Index →₀ ℂ) :
      Q (LinearAlgebra.Finsupp.mapCoefficients (ρ i) u) = mapVector (ρ i) X (Q u) := rfl
  have F (i : ι) (u : X.Index →₀ ℂ) (l : u ∈ R) :
      LinearAlgebra.Finsupp.mapCoefficients (ρ i) u ∈ R := by
    change Q _ ∈ X.cycles j
    rw [h]; exact isCycle_mapVector (ρ i) (p i) l
  have s : R ≤ (M.map (X.homology j).subtype).comap g := by
    intro x hx
    let v : Set (X.Index →₀ ℂ) := {u | LinearAlgebra.Finsupp.IsNormalizedCircuit R u ∧ ↑u.support ⊆ ↑x.support}
    have u : x ∈ Submodule.span ℂ v :=
      LinearAlgebra.Finsupp.IsNormalizedCircuit.mem_span hx Subset.rfl
    apply (show Submodule.span ℂ v ≤ _ from Submodule.span_le.mpr ?_) u
    intro x k
    let y := Q x
    let Y : H := ⟨g x, ⟨y, (k.1 : LinearAlgebra.Finsupp.IsNormalizedCircuit R x).mem, rfl⟩⟩
    refine ⟨Y, Submodule.subset_span ?_, rfl⟩
    intro i
    apply Subtype.ext
    change mapModBoundaries (p i) (X.cls y) = X.cls y
    rw [mapModBoundaries_class]
    exact congrArg X.cls ((h i x).symm.trans (congrArg Q
          (LinearAlgebra.Finsupp.IsNormalizedCircuit.mapCoefficients_eq_self (ρ i) k.1 (F i))))
  apply top_unique
  intro a _
  obtain ⟨x, c, k⟩ := X.mem_homology_iff.mp a.prop
  obtain ⟨y, fy, r⟩ := (show g (Q.symm x) ∈ M.map (X.homology j).subtype from s (by
    change Q (Q.symm x) ∈ X.cycles j; rw [Q.apply_symm_apply]; exact c))
  rw [show y = a from Subtype.ext ((show y.val = X.cls (Q (Q.symm x)) from r).trans
    ((congrArg X.cls (Q.apply_symm_apply x)).trans k))] at fy
  exact fy

end

end OAI.Geometry.Skein.CoefficientAction
