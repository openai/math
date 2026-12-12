import OAI.Geometry.Skein.SignedDisk.WebSector.Trace

/-!
The color matrix model realizes the formal and specialized web sectors on boundary matchings.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

open OAI.CategoryTheory.TwistedComplex TangleMovie.Foam

namespace MatchingModel
variable {r s : BoundaryList} {S : WebModel} (M : MatchingModel S r s)
variable {x y z : PlanarMatching r s} {X : Type}

abbrev diagram (x : PlanarMatching r s) := S.diagram (M.representative x)

lemma boundaryColors_inj : Function.Injective
    (M.boundaryColors (x := x) (X := X)) := by
  intro a b e
  exact (M.extends_colors x (M.boundaryColors a) (M.reads a)).unique rfl e.symm

open OAI.CategoryTheory.BigradedDG.BarData

abbrev cover (x y : PlanarMatching r s) (X : Type) := Lee.Complexes.Matching.CompatiblePair (M.diagram x) (M.diagram y) X

lemma match_boundaryColors (a : M.cover x y X) :
    M.boundaryColors a.source = M.boundaryColors a.target :=
  (M.aligned ..).1 ⟨a.left_eq, a.right_eq⟩

lemma cover_inj {a b : M.cover x y X} (h : M.boundaryColors a.source = M.boundaryColors b.source) :
    a = b := by
  have hi := M.boundaryColors_inj h
  rw [match_boundaryColors, match_boundaryColors M b] at h
  have hj := M.boundaryColors_inj h
  cases a; cases b; congr

def condense (a : M.cover x y X) : Circles x y → X :=
  Quot.lift (M.boundaryColors a.source) (by
    rintro i j (rfl|rfl)
    · exact (M.reads a.source i).symm
    · rw [match_boundaryColors]; exact (M.reads a.target i).symm)

lemma condense_bij :
    Function.Bijective (M.condense (x := x) (y := y) (X := X)) := by
  constructor
  · intro a b e
    exact M.cover_inj (funext fun i => congrFun e (prCircle x y i))
  · intro p
    let q := p ∘ prCircle x y
    obtain ⟨a, ha⟩ := (M.extends_colors x q (fun i => congrArg p
      (Quot.sound (.inl rfl)).symm)).exists
    obtain ⟨b, hb⟩ := (M.extends_colors y q (fun i => congrArg p
      (Quot.sound (.inr rfl)).symm)).exists
    obtain ⟨l, t⟩ := (M.aligned a b).2 (ha.trans hb.symm)
    exact ⟨⟨a, b, l, t⟩, funext fun i => Quot.inductionOn i (fun j => congrFun ha j)⟩

def expand (x y : PlanarMatching r s) (X : Type) : (Circles x y → X) ≃ M.cover x y X :=
  (Equiv.ofBijective _ M.condense_bij).symm

lemma boundaryColors_expand (p : Circles x y → X) :
    M.boundaryColors (M.expand x y X p).source = p ∘ prCircle x y :=
  funext fun i => congrFun ((M.expand x y X).symm_apply_apply p) (prCircle x y i)

def circleIdentification (x y : PlanarMatching r s) :
    ((S.diagram (M.representative x)).pairSystem (S.diagram (M.representative y))).Coordinates
      (Circles x y) where
  equiv := M.expand x y
  natural := fun {X Y} f p => by
    apply M.cover_inj
    change M.boundaryColors (M.expand x y Y (f ∘ p)).source =
      M.boundaryColors ((M.expand x y X p).source.recolor f)
    erw [boundaryColors_expand, M.natural, boundaryColors_expand]; rfl

lemma degree (c : Dots x y) (n : ℕ) :
    qDegree (DottedBasis.degree (M.circleIdentification x y) c n) = dotDeg x y c n := by
  obtain ⟨e, _⟩ := M.inward x
  unfold DottedBasis.degree DiskBasis.degree dotDeg colorDegree
  rw [add_comm (Lee.degree _), Fintype.card_congr e]; rfl

def extendColoring (x : PlanarMatching r s) (p : Colors (Endpoint r s)) (h : compatible x p) :
    (M.diagram x).State :=
  (M.extends_colors x p h).exists.choose

lemma extendColoring_boundaryColors (p : Colors (Endpoint r s)) (h : compatible x p) :
    M.boundaryColors (M.extendColoring x p h) = p :=
  (M.extends_colors x p h).exists.choose_spec

def toMatrix (x y : PlanarMatching r s) :
    (M.diagram x).StateMatrix (M.diagram y) →ₗ[ℂ] Amplitude (Colors (Endpoint r s)) where
  toFun f p := if h : compatible x p ∧ compatible y p then f (M.extendColoring y p h.2) (M.extendColoring x p h.1) else 0
  map_add' := by
    intro f g; ext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' := by
    intro c f; ext p
    simp only [Pi.smul_apply]
    split_ifs <;> simp

lemma toMatrix_eq (f : (M.diagram x).StateMatrix (M.diagram y)) (p) :
    M.toMatrix x y f p = if h : compatible x p ∧ compatible y p then
      f (M.extendColoring y p h.2) (M.extendColoring x p h.1) else 0 := rfl

lemma toMatrix_val (f : (M.diagram x).StateMatrix (M.diagram y)) (p)
    {i : (M.diagram x).State} {j : (M.diagram y).State}
    (hi : M.boundaryColors i = p) (hj : M.boundaryColors j = p) :
    M.toMatrix x y f p = f j i := by
  have hx : compatible x p := hi ▸ M.reads i
  have hy : compatible y p := hj ▸ M.reads j
  rw [toMatrix_eq, dite_eq_left ⟨hx, hy⟩]
  congr 1
  · exact M.boundaryColors_inj ((M.extendColoring_boundaryColors ..).trans hj.symm)
  · exact M.boundaryColors_inj ((M.extendColoring_boundaryColors ..).trans hi.symm)

lemma toMatrix_one (x : PlanarMatching r s) (p) (h : compatible x p) :
    M.toMatrix x x 1 p = 1 := by rw [toMatrix_eq,dite_eq_left ⟨h,h⟩,Matrix.one_apply_eq]

lemma toMatrix_mul {f : (M.diagram x).StateMatrix (M.diagram y)}
    (g : (M.diagram y).StateMatrix (M.diagram z))
    (hf : f ∈ Lee.Complexes.Matching.supportedMaps _ _) (p) :
    M.toMatrix x z (g*f) p = M.toMatrix y z g p * M.toMatrix x y f p := by
  rw [toMatrix_eq, toMatrix_eq, toMatrix_eq]
  by_cases h : compatible x p ∧ compatible z p
  · rw [dite_eq_left h, Matrix.mul_apply]
    have van (j : (M.diagram y).State) (hj : M.boundaryColors j ≠ p) :
        f j (M.extendColoring x p h.1) = 0 := by
      apply hf
      intro e
      exact hj (((M.aligned ..).1 e).symm.trans (M.extendColoring_boundaryColors ..))
    by_cases k : compatible y p
    · rw [dite_eq_left ⟨k, h.2⟩, dite_eq_left ⟨h.1, k⟩]
      exact Finset.sum_eq_single (M.extendColoring y p k) (fun j _ ne => by
        rw [van j (fun e => ne (M.boundaryColors_inj (e.trans (M.extendColoring_boundaryColors ..).symm))), mul_zero])
        (fun hn => (hn (Finset.mem_univ _)).elim)
    · rw [dite_eq_right (fun e => k e.1), MulZeroClass.zero_mul]
      exact Finset.sum_eq_zero fun j _ => by
        rw [van j (fun e => k (e ▸ M.reads j)), mul_zero]
  · rw [dite_eq_right h]
    by_cases k : compatible x p
    · rw [dite_eq_right (fun e => h ⟨k, e.2⟩), MulZeroClass.zero_mul]
    · rw [dite_eq_right (show ¬(compatible x p ∧ compatible y p) from fun e => k e.1), mul_zero]

lemma toMatrix_cell (c p : Dots x y) :
    M.toMatrix x y (DiskBasis.basisMatrix (M.circleIdentification x y) c) (p ∘ prCircle x y) =
      colorVector (prCircle x y ∘ (Subtype.val : Sites r s → _)) c p := by
  let d := M.expand x y Color p
  have hi : M.boundaryColors d.source = p ∘ prCircle x y := M.boundaryColors_expand p
  have hj : M.boundaryColors d.target = p ∘ prCircle x y := (M.match_boundaryColors d).symm.trans hi
  have hd : (∏ b : Sites r s, leeRoot (p (prCircle x y b))) = Lee.Complexes.Matching.boundaryFactor d.source.L := by
    obtain ⟨e, h⟩ := M.inward x
    exact Fintype.prod_equiv e _ _ fun b =>
      congrArg leeRoot ((congrFun hi b).symm.trans (h d.source b))
  rw [toMatrix_val M _ _ hi hj]
  refine (DiskBasis.boundaryFactor_mul_normalizedEntries (M.circleIdentification x y)
      (DiskBasis.basisMatrix _ c) p).symm.trans ?_
  rw [DiskBasis.normalizedEntries_basisMatrix]
  exact congrArg (· * monomial c p) hd.symm

end MatchingModel

end

end OAI.Geometry.Skein.SignedDisk.WebSector

namespace OAI.Geometry.Skein.SignedDisk.WebSector

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

open OAI.CategoryTheory.TwistedComplex TangleMovie.Foam

namespace MatchingModel
variable {S : WebModel} {r s : BoundaryList} (M : MatchingModel S r s)
variable {b : Base} {I : Type} {x y : PlanarMatching r s}

abbrev object (b : Base) (x : PlanarMatching r s) : S.complexes b := S.web b (M.representative x)

def basis (A : DottedBasis.BasisIndex b I (Circles x y)) :
    Module.Basis I ℂ ((S.complexes b).cohomology (M.object b x) (M.object b y)) :=
  (DottedBasis.basis (M.circleIdentification x y) A).map homologyEquiv

lemma basis_apply (A : DottedBasis.BasisIndex b I (Circles x y)) (i : I) :
    M.basis A i = homologyEquiv (DottedBasis.monomial b (M.circleIdentification x y) (A.dots i)
        (A.exponent i)) := by
  rw [basis, Module.Basis.map_apply, DottedBasis.basis_apply]

lemma gr_basis (A : DottedBasis.BasisIndex b I (Circles x y)) (i : I) :
    Morita.Homogeneous (dotDeg x y (A.dots i) (A.exponent i)) (M.basis A i) := by
  rw [basis_apply, ← M.degree]
  exact gr_homologyEquiv (DottedBasis.loc_monomial ..)

def realize (x y : PlanarMatching r s) :
    (S.complexes .formal).cohomology (M.object .formal x) (M.object .formal y) →ₗ[ℂ] Amplitude
      (Colors (Endpoint r s)) :=
  (M.toMatrix x y).comp (evaluate.comp homologyEquiv.symm.toLinearMap)

lemma realize_homologyEquiv (f : (S.category .formal).homComplex (M.representative x)
      (M.representative y)) :
    M.realize x y (homologyEquiv f) = M.toMatrix x y (evaluate f) :=
  congrArg (fun u => M.toMatrix x y (evaluate u)) (homologyEquiv.symm_apply_apply f)

lemma realize_supp (x y : PlanarMatching r s) (f) (p) (h : M.realize x y f p ≠ 0) :
    compatible x p ∧ compatible y p := by
  obtain ⟨f, rfl⟩ := homologyEquiv.surjective f
  rw [realize_homologyEquiv, toMatrix_eq] at h
  split_ifs at h with k
  · exact k
  · exact (h rfl).elim

lemma realize_basis (d p : Dots x y) (n : ℕ) :
    M.realize x y (M.basis (DottedBasis.formal _) (d, n)) (p ∘ prCircle x y) =
      colorVector (prCircle x y ∘ (Subtype.val : Sites r s → _)) d p := by
  rw [basis_apply, realize_homologyEquiv, DottedBasis.monomial, evaluate_ofMatrix]
  exact toMatrix_cell ..

lemma realize_id (x : PlanarMatching r s) (p) (h : compatible x p) :
    M.realize x x ((S.complexes .formal).one _) p = 1 := by
  rw [← homologyEquiv_e, realize_homologyEquiv, evaluate_e]
  exact M.toMatrix_one x p h

lemma realize_mul (x y z : PlanarMatching r s) (f g) (p) :
    M.realize x z (g ⋄ f) p = M.realize y z g p * M.realize x y f p := by
  obtain ⟨f, rfl⟩ := homologyEquiv.surjective f
  obtain ⟨g, rfl⟩ := homologyEquiv.surjective g
  rw [← homologyEquiv_mul, realize_homologyEquiv, realize_homologyEquiv, realize_homologyEquiv,
      evaluate_mul]
  exact toMatrix_mul _ _ (evalMatrix_weighted f) _

lemma truncate (d : Dots x y) (n : ℕ) :
    (baseChangeIso (M.representative y)).iso.val ⋄
        Morita.BundledCategory.StrictFunctor.mapCohomology (reduce S)
          (M.basis (DottedBasis.formal _) (d, n)) ⋄ (baseChangeIso (M.representative x)).iso.inv =
      if n = 0 then M.basis (DottedBasis.special _) d else 0 := by
  rw [basis_apply, reduction_homologyEquiv, DottedBasis.specialize_monomial]
  split_ifs with h
  · subst n; rw [basis_apply]; rfl
  · change homologyEquiv (DottedBasis.monomial .special (M.circleIdentification x y) d n) = 0
    rw [DottedBasis.vanishes _ _ h, map_zero]

end MatchingModel

namespace WebOperations
variable (L : WebOperations)

def sector (b : Base) : Sector where
  cell r s := (L.webModels r s).complexes b
  shift _ _ := shift _
  matching := (L.matchingModel _ _).object b
  gen _ _ := decomposition_generates _ L.decompositions b
  through r := (L.webModels r r).web b (L.through r)
  stack r s t := (L.stack r s t).onComplexes b
  beside r s u v := (L.beside r s u v).onComplexes b

def zero : ReducedSector where
  toSector := L.sector .special
  dottedBasis x y := (L.matchingModel _ _).basis (DottedBasis.special (Circles x y))
  graded x y := (L.matchingModel _ _).gr_basis (DottedBasis.special (Circles x y))

def formal : FormalSector where
  toSector := L.sector .formal
  dottedBasis x y := (L.matchingModel _ _).basis (DottedBasis.formal (Circles x y))
  graded x y d n := (L.matchingModel _ _).gr_basis (DottedBasis.formal (Circles x y)) (d, n)
  colorEval := (L.matchingModel _ _).realize
  colorEval_dottedBasis _ _ d n p := (L.matchingModel _ _).realize_basis d p n
  colorEval_supp := (L.matchingModel _ _).realize_supp
  colorEval_mul := (L.matchingModel _ _).realize_mul
  colorEval_id := (L.matchingModel _ _).realize_id

def sectors : Sectors where
  formal := L.formal
  zero := L.zero
  reduce r s := reduce (L.webModels r s)
  matchingIso x := (baseChangeIso ((L.matchingModel _ _).representative x)).iso
  truncate _ _ := (L.matchingModel _ _).truncate

end WebOperations

end

end OAI.Geometry.Skein.SignedDisk.WebSector

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

def webSectors : Sectors := WebSector.operations.sectors

end

end OAI.Geometry.Skein.SignedDisk
