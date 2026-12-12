import OAI.Geometry.Skein.DiagramComposition
import OAI.Geometry.Skein.Lee.AssociatedGraded

/-!
Choosing a basis for the loops realizes a closed tangle complex as a based Khovanov complex. This
construction respects tensor products.
-/

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

abbrev emptyBoundary : OrientedBoundary := ⟨0, Fin.elim0⟩

abbrev EmptyEndpoints := emptyBoundary.basedBoundary.incoming ⊕ emptyBoundary.basedBoundary.outgoing

abbrev ClosedComplex := ChainComplex EmptyEndpoints EmptyEndpoints

instance : IsEmpty EmptyEndpoints :=
  ⟨Sum.elim (fun i => Fin.elim0 i.val) (fun j => Fin.elim0 j.val)⟩

abbrev ClosedWord := Word emptyBoundary emptyBoundary

abbrev emptyWord := Word.nil emptyBoundary

structure ReferenceComplex where
  complex : ClosedComplex
  state : complex.States
  degree_bound : ∀ h q (f : complex.Matrices complex), f ∈ complex.filteredMaps complex h q → f state state ≠ 0 → h = 0 ∧ 0 ≤ q

/-- Homogeneous basis, witnesses from/to the empty shape. Also gives an invertible change of
coordinates in the raw coloring spaces. Constant quantum shifts allowed. -/
structure BasisMaps (U : ReferenceComplex) (P : ClosedComplex) (X : GradedBasis) where
  shift : ℤ
  col : X.Index → U.complex.Matrices P
  row : X.Index → P.Matrices U.complex
  col_filtered : ∀ i, col i ∈ U.complex.filteredMaps P (X.h i) (X.q i+shift)
  row_filtered : ∀ i, row i ∈ P.filteredMaps U.complex (-X.h i) (-(X.q i+shift))

namespace BasisMaps
variable {U : ReferenceComplex} {P P' P'' : ClosedComplex} {X Y Z : GradedBasis}
variable (M : BasisMaps U P X) (N : BasisMaps U P' Y)

def matrix : Matrix P.States X.Index ℂ := Matrix.of fun j i => M.col i j U.state

def inverseMatrix : Matrix X.Index P.States ℂ := Matrix.of fun j i => M.row j U.state i

def AreInverses := M.matrix * M.inverseMatrix = 1 ∧ M.inverseMatrix * M.matrix = 1

def inBasis (k : P.Matrices P') : X.Matrices Y := N.inverseMatrix * k * M.matrix

theorem weighted {p q : ℤ} {x : P.Matrices P'} (v : x ∈ P.filteredMaps P' p q) :
    X.Filtered Y (p, M.shift+q-N.shift) (M.inBasis N x) := by
  intro j i h
  have k := U.degree_bound _ _ _
    (GradedSum.mul_filtered (GradedSum.mul_filtered (N.row_filtered j) v) (M.col_filtered i)) (by
      simpa only [inBasis, Matrix.mul_apply, matrix, inverseMatrix, Matrix.of_apply] using h)
  dsimp only
  constructor <;> omega

variable {M N}

lemma mul (v : N.AreInverses) (L : BasisMaps U P'' Z) (x : P'.Matrices P'') (y : P.Matrices P') :
    M.inBasis L (x*y) = N.inBasis L x * M.inBasis N y := by
  unfold inBasis
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc N.matrix N.inverseMatrix _, v.1, Matrix.one_mul]

lemma id (h : M.AreInverses) : M.inBasis M 1 = 1 := by simp [inBasis, h.2]

def complex (h : M.AreInverses) : FilteredComplex where
  __ := X
  d := M.inBasis M P.d
  weighted := by simpa using M.weighted M P.d_filtered
  d_sq_zero := by rw [← mul h,P.d_sq_zero]; simp [inBasis]

end BasisMaps

structure Realization (U : ReferenceComplex) (P : ClosedComplex) (X : FilteredComplex)
    extends BasisMaps U P X.toGradedBasis where
  basisMaps_inverse : toBasisMaps.AreInverses
  differential_eq : toBasisMaps.inBasis toBasisMaps P.d = X.d

namespace Realization
variable {U : ReferenceComplex} {P P' : ClosedComplex} {X Y : FilteredComplex}
variable (M : Realization U P X) (N : Realization U P' Y)

lemma isChainMap_inBasis {p : ℤ} {x : P.Matrices P'} (v : x ∈ P.Hom P' 0 p) :
    X.IsChainMap Y (M.shift+p-N.shift) (M.inBasis N.toBasisMaps x) := by
  refine ⟨M.weighted N.toBasisMaps v.1, ?_⟩
  rw [←N.differential_eq, ←M.differential_eq, ← BasisMaps.mul N.basisMaps_inverse, ← BasisMaps.mul M.basisMaps_inverse,
    ChainComplex.hom0_comm v]

lemma homotopic_inBasis {p : ℤ} {x y} (v : P.Homotopic P' 0 p x y) :
    X.Homotopic Y (M.shift+p-N.shift)
      (M.inBasis N.toBasisMaps x) (M.inBasis N.toBasisMaps y) := by
  obtain ⟨k, u, e⟩ := v
  have j := M.weighted N.toBasisMaps u
  refine ⟨_, (show Khovanov.quantumShift (M.shift+p-N.shift) - δ =
        ((0 : ℤ)-1, M.shift+p-N.shift) by simp [Khovanov.quantumShift]).symm ▸ j, ?_⟩
  rw [←N.differential_eq, ←M.differential_eq, ← BasisMaps.mul N.basisMaps_inverse, ← BasisMaps.mul M.basisMaps_inverse]
  rw [ChainComplex.homDifferential_apply, zero_sub, χ_neg, χ_one, neg_one_smul, sub_neg_eq_add] at e
  simp only [BasisMaps.inBasis, ← Matrix.sub_mul, ← Matrix.mul_sub, e, Matrix.mul_add,
      Matrix.add_mul]

end Realization

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

universe u
open Complexes.GradedSum

def emptyColoring {α : Sort u} : EmptyEndpoints→α := fun x => (IsEmpty.false x).elim

def vacuumReference : ReferenceComplex :=
  let x : Matching EmptyEndpoints EmptyEndpoints := Matching.through (Equiv.refl EmptyEndpoints)
  let m : ClosedComplex := {
    gradedSum := { Vertex := Unit, finiteVertex := inferInstance, resolution := fun _ => x, h := 0, q := 0 }
    d := 0
    d_filtered := Submodule.zero_mem _
    d_sq_zero := Matrix.zero_mul _ }
  let z : ThroughMatching x (Equiv.refl EmptyEndpoints) :=
    Components.throughComponents (Equiv.refl EmptyEndpoints) Empty
  let s : x.State := z.extend emptyColoring
  { complex := m
    state := ⟨(), s⟩
    degree_bound := by
      intro h q f g k
      constructor
      · have e := (GradedSum.mem_filteredMaps_iff.mp g).homological () ()
        exact not_not.mp fun t => k (Matrix.ext_iff.mpr
          (e (by simp [m, Ne.symm t])) s s)
      have v := (GradedSum.mem_filteredMaps_iff.mp g).filtered () ()
      by_contra! l
      exact k (Matrix.ext_iff.mpr
        (eq_zero_below_minimum (z.pairCoordinates z)
          (by simpa [minimalDegree,m] using l) v) s s) }

abbrev emptyShape := vacuumReference.complex.gradedSum.resolution ()

def vacuumMatching : ThroughMatching emptyShape (Equiv.refl EmptyEndpoints) :=
  Components.throughComponents (Equiv.refl EmptyEndpoints) Empty

instance : Unique vacuumReference.complex.States :=
  ⟨⟨vacuumReference.state⟩,fun ⟨(),_⟩ => Sigma.ext rfl <| heq_of_eq <| vacuumMatching.unique <| Subsingleton.elim _ _⟩

variable {P : ClosedComplex}

variable {C : P.gradedSum.Vertex → Type} [ft : ∀ i, Fintype (C i)]
variable (w : ∀ i, Components (P.gradedSum.resolution i) (Equiv.refl EmptyEndpoints) (C i))

def fromVac (i : P.gradedSum.Vertex) (a : Colors (C i)) : vacuumReference.complex.Matrices P :=
  Matrix.of fun ⟨j, b⟩ _ => if e : i = j then monomial (e ▸ a) ((w j).loop b) else 0

@[simp]
lemma from_row (i a) : GradedSum.row (fromVac w i a) i () =
    ThroughMatching.loopMatrix emptyShape (w i) a := by
  ext b v; simp only [GradedSum.row, fromVac, Matrix.of_apply,↓reduceDIte, ThroughMatching.loopMatrix, ite_eq_left (Subsingleton.elim _ _)]

lemma from_other (i j : P.gradedSum.Vertex) (a : Colors (C i)) (h : i ≠ j) :
    GradedSum.row (fromVac w i a) j () = 0 := by
  ext; simp [GradedSum.row, fromVac, h]

lemma fromVac_filtered (i : P.gradedSum.Vertex) (a : Colors (C i)) :
    fromVac w i a ∈ vacuumReference.complex.filteredMaps P (P.gradedSum.h i) (P.gradedSum.q i +
        degree a) := by
  refine ⟨fun j ⟨⟩ p =>
    from_other w _ _ a (fun e => p (by change _ = _+0; rw [e, add_zero])),
    fun j ⟨⟩ => ?_⟩

  by_cases e : i = j; swap
  · rw [from_other _ _ _ _ e];exact Submodule.zero_mem _
  subst j
  rw [from_row]
  change _ ∈ Matching.filteredMaps _ _ (_+_+0 - _)
  rw [add_zero, add_sub_cancel_left]
  exact ThroughMatching.loopMatrix_filtered vacuumMatching _ _

def toVac i (a : Colors (C i)) := (fromVac w i (fun l => !(a l))).transpose

lemma toVac_filtered i (a : Colors (C i)) :
    toVac w i a ∈ P.filteredMaps vacuumReference.complex (-P.gradedSum.h i)
      (-(P.gradedSum.q i + degree a)) := by
  let m := fromVac w i (ThroughMatching.complement a)
  obtain ⟨s, t⟩ :=
    GradedSum.mem_filteredMaps_iff.mp (fromVac_filtered w i (ThroughMatching.complement a))
  refine ⟨fun j l h =>
    (show GradedSum.row (toVac w i a) j l = (GradedSum.row m l j).transpose from rfl).trans
    (by rw [show GradedSum.row m l j=0 from s _ _ (by omega), Matrix.transpose_zero]),?_⟩
  intro j k
  specialize t k j
  change (GradedSum.row m k j).transpose ∈ Matching.filteredMaps _ _ _
  cases j; unfold m
  by_cases h : i = k
  · subst k
    rw [ThroughMatching.degree_complement] at t
    convert transpose_filtered t using 2
    change _-0 = _+0 - _
    ring
  rw [from_other _ _ _ _ h, Matrix.transpose_zero]; exact Submodule.zero_mem _

variable {X : GradedBasis}

def coloringBasisMaps (b : ℤ) (e : (Σ i, Colors (C i)) ≃ X.Index)
    (h : ∀ i a, X.degree (e ⟨i, a⟩) =
      (P.gradedSum.h i, P.gradedSum.q i + degree a - b)) :
    BasisMaps vacuumReference P X where
  shift := b
  col k := fromVac w (e.symm k).1 (e.symm k).2
  row k := toVac w (e.symm k).1 (e.symm k).2
  col_filtered k := by
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
    unfold GradedBasis.h GradedBasis.q
    rw [e.symm_apply_apply, h]
    simp only [sub_add_cancel]
    exact fromVac_filtered ..
  row_filtered k := by
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
    unfold GradedBasis.h GradedBasis.q
    rw [e.symm_apply_apply, h]
    simp only [sub_add_cancel]
    exact toVac_filtered ..

variable [∀ i, DecidableEq (C i)]

theorem coloringBasisMaps_inverse {b e h} : (coloringBasisMaps (X := X) w b e h).AreInverses := by
  let L := coloringBasisMaps w b e h
  have k : L.inverseMatrix * L.matrix = 1 := by
    ext j i
    obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective j
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective i
    simp only [Matrix.mul_apply, L, BasisMaps.inverseMatrix, BasisMaps.matrix, coloringBasisMaps,
        Matrix.of_apply]
    rw [e.symm_apply_apply, e.symm_apply_apply]
    change GradedSum.row (toVac w j a*fromVac w i c) () () vacuumReference.state.snd
      vacuumReference.state.snd = _
    erw [row_mul, Finset.sum_eq_single i]
    · have t : GradedSum.row (toVac w j a) () i =
          (GradedSum.row (fromVac w j (ThroughMatching.complement a)) i ()).transpose := rfl
      rw [t]
      by_cases y : j = i; swap
      · rw [from_other _ _ _ _ y, transpose_zero, Matrix.zero_mul]
        simp [y]; rfl
      subst i
      rw [from_row, from_row, ThroughMatching.loopMatrix_orthogonal vacuumMatching]
      simp [Matrix.one_apply]
      split
      · exact Matrix.one_apply_eq _
      rfl
    · intro z _ y
      rw [from_other _ _ _ _ y.symm, Matrix.mul_zero]
    simp
  let m : P.States ≃ X.Index :=
    Equiv.trans (Equiv.sigmaCongrRight fun i => {
       toFun := fun s => (w i).loop s
       invFun := fun s => (w i).coloringEquiv _ (emptyColoring, s)
       left_inv := fun s => by
         exact Eq.trans (by dsimp; rw [Subsingleton.elim s.L (emptyColoring (α := Bool))]) ((w i).extend_restrict s)
       right_inv := fun s => (w i).loop_at _ _
    }) e
  let f : Matrix X.Index X.Index ℂ := L.inverseMatrix.submatrix id m.symm
  let g := L.matrix.submatrix m.symm id
  have t : f*g=1 := by unfold f g; rw [submatrix_mul_equiv,k]; simp
  refine ⟨?_, k⟩
  have t := mul_eq_one_comm.mp t
  unfold g f at t
  rw [← show ⇑(Equiv.refl X.Index) = id from rfl, submatrix_mul_equiv] at t
  ext i j
  obtain ⟨i, rfl⟩ := m.symm.surjective i
  obtain ⟨j, rfl⟩ := m.symm.surjective j
  exact (Matrix.ext_iff.mpr t i j).trans (by simp [Matrix.one_apply])

lemma enlarge {A B} [Fintype A] [Finite B] {x y : Matching A B} {p q : ℤ} (u : p ≤ q)
    {f : x.StateMatrix y} (i : f ∈ x.filteredMaps y p) : f ∈ x.filteredMaps y q := by
  obtain ⟨a, b⟩ := Matching.mem_filteredMaps_iff.mp i
  rw [Matching.mem_filteredMaps_iff]
  refine ⟨a, ?_⟩
  rw (transparency := .default) [ColoringSystem.knownFiltration (orbitCoordinates x y :
        (x.pairSystem y).Coordinates _), ColoringSystem.Coordinates.filtration_eq_pullback] at *
  exact filtration_mono _ (by omega) b

theorem monotone_filteredMaps {A B} [Fintype A] [Finite B] {M N : ChainComplex A B} {h p q}
    (e : p ≤ q) :
    M.filteredMaps N h p ≤ M.filteredMaps N h q := by
  intro f u
  obtain ⟨a, b⟩ := GradedSum.mem_filteredMaps_iff.mp u
  exact ⟨a, fun j i => enlarge (by omega) (b j i)⟩

namespace BasisMaps
variable {Y : GradedBasis} {S : ClosedComplex} (M : BasisMaps vacuumReference P X)
  (N : BasisMaps vacuumReference S Y)

def embed (f : X.Matrices Y) : P.Matrices S := N.matrix * f * M.inverseMatrix

theorem filtered_embed {h q} {f : X.Matrices Y} (u : X.Filtered Y (h, q) f) :
    M.embed N f ∈ P.filteredMaps S h (q + N.shift - M.shift) := by
  rw [show M.embed N f = ∑ i,∑ j, f j i • (N.col j * M.row i) by
    ext a b
    simp only [embed, matrix, inverseMatrix, Matrix.sum_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Finset.sum_eq_single vacuumReference.state]; ring
    · intro m _ e; exact (e (Subsingleton.elim _ _)).elim
    intro h; exact (h (Finset.mem_univ vacuumReference.state)).elim]
  apply Submodule.sum_mem;intro i _
  apply Submodule.sum_mem;intro j _
  by_cases e : f j i = 0; simp [e]
  obtain ⟨a, b⟩ := u j i e
  dsimp only at a b
  have k := mul_filtered (N.col_filtered j) (M.row_filtered i)
  rw [show _ = _ from (sub_eq_add_neg (Y.h j) _).symm, a, add_sub_cancel_left] at k
  exact Submodule.smul_mem _ _ (monotone_filteredMaps (M := P) (N := S) (by omega) k)

end BasisMaps

structure CircleDecompositions(P : ClosedComplex) where
 circles : P.gradedSum.Vertex → Type
 finiteCircles : ∀i, Fintype (circles i)
 components : ∀i, Components (P.gradedSum.resolution i) (.refl EmptyEndpoints) (circles i)
attribute [instance] CircleDecompositions.finiteCircles

def CircleDecompositions.arbitrary(P : ClosedComplex) : CircleDecompositions P := by
 let v (i) := Components.exists_components (P.gradedSum.resolution i)
 exact ⟨_, fun i => @Fintype.ofFinite _ (v i).choose_spec.1,
    fun i => (Subsingleton.elim _ _ : (v i).choose_spec.2.choose = Equiv.refl EmptyEndpoints) ▸
       (v i).choose_spec.2.choose_spec.some⟩

namespace CircleDecompositions
variable (l : CircleDecompositions P) (b : ℤ)

def gradedBasis : GradedBasis where
  Index := Σi, Colors (l.circles i)
  degree x := (P.gradedSum.h x.fst, P.gradedSum.q x.fst+degree x.snd-b)

def basisMaps : BasisMaps vacuumReference P (l.gradedBasis b) :=
 coloringBasisMaps l.components b (.refl _) (fun _ _ => rfl)

lemma areInverses : (l.basisMaps b).AreInverses := coloringBasisMaps_inverse _

def complex := (l.basisMaps b).complex (l.areInverses b)

def realization : Realization vacuumReference P (l.complex b) :=
  ⟨l.basisMaps b, l.areInverses b, rfl⟩

end CircleDecompositions

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

open GradedBasis

abbrev PreservesDegree {X Y : GradedBasis} (m : X.Matrices Y) := ∀j i, m j i ≠ 0 → Y.h j = X.h i

lemma tensor_mul_right {X X' X'' Y Y' Y'' : GradedBasis} {a : X.Matrices X'} (h : PreservesDegree a)
    (s : ℤ)
    (f : X'.Matrices X'') (g : Y'.Matrices Y'') (b : Y.Matrices Y') :
    gradedTensor s f g * gradedTensor 0 a b =
       gradedTensor s (f*a) (g*b) := by
  ext j i
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [gradedTensor, Matrix.of_apply, Matrix.mul_apply, zero_mul, χ_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl <| fun u _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases z : a t i.1 = 0
  · simp [z]
  rw [h _ _ z];ring

lemma tensor_mul_left {X X' X'' Y Y' Y'' : GradedBasis} {a : X.Matrices X'} (s : ℤ)
    (f : X'.Matrices X'') (g : Y'.Matrices Y'') (b : Y.Matrices Y') :
    gradedTensor 0 f g * gradedTensor s a b =
       gradedTensor s (f*a) (g*b) := by
  ext j i;rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [gradedTensor, Matrix.of_apply, Matrix.mul_apply, zero_mul, χ_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl <| fun _ _=>Finset.sum_congr rfl fun _ _=>by ring

variable {x y a b : ClosedWord}

def wordBasis (x : ClosedWord) : GradedBasis where
 Index := x.State
 degree v := (Tangle.homologicalDegree x.basedComplex.complex v, 0)

abbrev tensorBasis (x y : ClosedWord) :=
 GradedBasis.tensor (wordBasis x) (wordBasis y)

variable (x y) in
def tensorIndexEquiv : (wordBasis (x.cat y)).Index ≃ (tensorBasis x y).Index where
 toFun i := (x.firstState y i, x.secondState y i)
 invFun i := x.glueStates y i.1 i.2 (Subsingleton.elim ..)
 left_inv i:=(x.cat y).state_ext (((x.left_glueStates ..).trans (x.first y i).symm))
   ((x.pair_glueStates ..).2.2.trans (x.pair_components y i).2.2.symm)
 right_inv _i := Prod.ext (Word.first_glueStates ..) (Word.second_glueStates ..)

def tensorMatrix (n : ℤ) (f : (wordBasis x).Matrices (wordBasis a))
    (g : (wordBasis y).Matrices (wordBasis b)) :
   (wordBasis (x.cat y)).Matrices (wordBasis (a.cat b)) :=
 submatrix (gradedTensor n f g) (tensorIndexEquiv a b) (tensorIndexEquiv x y)

def tensorMap (n : ℤ) (f : x.basedComplex.complex.Matrices a.basedComplex.complex)
    (g : y.basedComplex.complex.Matrices b.basedComplex.complex) :
    (x.basedComplex ⋆ y.basedComplex).complex.Matrices (a.basedComplex ⋆ b.basedComplex).complex :=
      Tangle.tensorMap n f g

def transportedTensor (n : ℤ) (f : x.basedComplex.complex.Matrices a.basedComplex.complex)
    (g : y.basedComplex.complex.Matrices b.basedComplex.complex) :=
 (a.concatEquiv b).basedEquiv.homotopyEquiv.forward * (ClosedTangles.tensorMap n f g *
     (x.concatEquiv y).basedEquiv.homotopyEquiv.inverse)

lemma transportedTensor_eq_matrix (n : ℤ) (f : x.basedComplex.complex.Matrices
      a.basedComplex.complex) (g : y.basedComplex.complex.Matrices b.basedComplex.complex) :
 transportedTensor n f g = ClosedTangles.tensorMatrix n f g := by
 ext i j
 unfold transportedTensor
 rw [←Matrix.mul_assoc, (Word.concatEquiv ..).inverse_permutation.last]
 let u := Word.concatEquiv a b
 erw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (u.equiv.symm i) (Finset.mem_univ _)]
 · rw [u.forward_permutation.entry_eq, ite_eq_left (by show u.equiv _ = _;exact u.equiv.apply_symm_apply _), one_mul]
   unfold ClosedTangles.tensorMap
   erw [tensorMap_at, ←mul_assoc];rfl
 intro z _ e
 rw [u.forward_permutation.entry_eq, ite_eq_right (fun h => e (u.equiv.eq_symm_apply.mpr h)),
     zero_mul]

lemma transportedTensor_filtered {p q u v : ℤ}
    {f : x.basedComplex.complex.Matrices a.basedComplex.complex}
    {g : y.basedComplex.complex.Matrices b.basedComplex.complex}
 (s : f ∈ x.basedComplex.complex.filteredMaps a.basedComplex.complex p q)(t : g ∈
     y.basedComplex.complex.filteredMaps b.basedComplex.complex u v) :
 transportedTensor u f g ∈ (x.cat y).basedComplex.complex.filteredMaps
   (a.cat b).basedComplex.complex (p+u) (q+v) := by
 have h :
     ClosedTangles.tensorMap u f g ∈ (x.basedComplex ⋆ y.basedComplex).complex.filteredMaps
       (a.basedComplex ⋆ b.basedComplex).complex (p+u) (q+v) :=
     (Boundary.gluing emptyBoundary.basedBoundary.toBoundary ..).tensor_filtered s t
 have k :=
   GradedSum.mul_filtered (a.concatEquiv b).forward_permutation.chain.1
     (GradedSum.mul_filtered h (x.concatEquiv y).inverse_permutation.chain.1)
 simpa using! k

lemma diff_pair (x y : ClosedWord) :
 (x.cat y).basedComplex.complex.d = ClosedTangles.tensorMatrix 0 x.basedComplex.complex.d (y := y)
   (b := y) 1 +
   ClosedTangles.tensorMatrix 1 (x := x) (a := x) 1 y.basedComplex.complex.d := by
 erw[← transportedTensor_eq_matrix, ← transportedTensor_eq_matrix]
 unfold transportedTensor
 erw [← Matrix.mul_add, ← Matrix.add_mul]

 erw [ChainComplex.hom0_comm (x.concatEquiv y).inverse_permutation.chain, ←Matrix.mul_assoc,
     (x.concatEquiv y).symm.inverse_identities]
 simp

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

open GradedBasis
variable {x y a b : ClosedWord} {X Y A B : GradedBasis}

abbrev TangleBasisMaps (x : ClosedWord) (X : GradedBasis) :=
  BasisMaps vacuumReference x.basedComplex.complex X

namespace TangleBasisMaps

lemma preservesDegree_inverse (w : TangleBasisMaps x X) :
    PreservesDegree (Y := wordBasis x) w.matrix := by
 intro j i h;exact ((GradedSum.preserves (w.col_filtered i) h).height).trans (add_zero _)

lemma preservesDegree_matrix (w : TangleBasisMaps x X) :
    PreservesDegree (X := wordBasis x) w.inverseMatrix := by
 intro j i h
 have m : (0 : ℤ) = -X.h j+(wordBasis x).h i := (GradedSum.preserves (w.row_filtered j) h).height
 omega

def pair (w : TangleBasisMaps x X) (v : TangleBasisMaps y Y) :
    TangleBasisMaps (x.cat y) (X.tensor Y) where
 shift := w.shift+v.shift
 col i := transportedTensor (x := emptyWord) (y := emptyWord) (Y.h i.2) (w.col i.1) (v.col i.2)
 row i := χ ((-Y.h i.2)*X.h i.1) •
    transportedTensor (a := emptyWord) (b := emptyWord) (-Y.h i.2) (w.row i.1) (v.row i.2)
 col_filtered i := by
   change _ ∈ vacuumReference.complex.filteredMaps _ (X.h i.1+Y.h i.2) (X.q i.1+Y.q i.2+_)
   rw[add_add_add_comm]
   exact transportedTensor_filtered (x := emptyWord) (y := emptyWord) (w.col_filtered i.1)
     (v.col_filtered i.2)
 row_filtered i := Submodule.smul_mem _ _ (by
    have h :=
      transportedTensor_filtered (a := emptyWord) (b := emptyWord) (w.row_filtered i.1)
        (v.row_filtered i.2)
    rw[← neg_add, ←neg_add, add_add_add_comm] at h

    exact h)

instance : Unique (wordBasis emptyWord).Index :=
  inferInstanceAs (Unique vacuumReference.complex.States)

set_option backward.isDefEq.respectTransparency false in
lemma matrix_tensor (w : TangleBasisMaps x X) (v : TangleBasisMaps y Y) :
    (TangleBasisMaps.pair w v).matrix = (gradedTensor 0 (X' := wordBasis x)
        (Y' := wordBasis y) w.matrix v.matrix).submatrix (tensorIndexEquiv x y) id := by
 ext j i
 simp only [BasisMaps.matrix, TangleBasisMaps.pair, submatrix_apply, GradedBasis.gradedTensor,
     of_apply, zero_mul, χ_zero, id_eq, one_mul]
 erw [transportedTensor_eq_matrix, ClosedTangles.tensorMatrix, Matrix.submatrix_apply, gradedTensor,
     of_apply]
 simp only [show (wordBasis emptyWord).h ((tensorIndexEquiv emptyWord emptyWord
         vacuumReference.state).1) = 0 from rfl, mul_zero, χ_zero, one_mul]
 rw[Subsingleton.elim ((tensorIndexEquiv emptyWord emptyWord vacuumReference.state).1)
     vacuumReference.state, Subsingleton.elim
     ((tensorIndexEquiv emptyWord emptyWord vacuumReference.state).2) vacuumReference.state]

set_option backward.isDefEq.respectTransparency false in
lemma inverseMatrix_tensor(w : TangleBasisMaps x X) (v : TangleBasisMaps y Y) :
    (TangleBasisMaps.pair w v).inverseMatrix = (gradedTensor 0 (X := wordBasis x)
        (Y := wordBasis y) w.inverseMatrix v.inverseMatrix).submatrix id
      (tensorIndexEquiv x y) := by
 ext i j
 simp only [BasisMaps.inverseMatrix, TangleBasisMaps.pair, submatrix_apply,
     GradedBasis.gradedTensor, of_apply, zero_mul, χ_zero, id_eq, one_mul, Matrix.smul_apply,
     smul_eq_mul]
 erw [transportedTensor_eq_matrix, ClosedTangles.tensorMatrix, Matrix.submatrix_apply, gradedTensor,
     of_apply]

 erw[Subsingleton.elim ((tensorIndexEquiv emptyWord emptyWord vacuumReference.state).1)
     vacuumReference.state, Subsingleton.elim
     ((tensorIndexEquiv emptyWord emptyWord vacuumReference.state).2) vacuumReference.state]
 by_cases z : w.row i.1 vacuumReference.state ((tensorIndexEquiv x y) j).1 = 0; simp [z]
 rw[preservesDegree_matrix w i.1 _ (show w.inverseMatrix i.1 ((tensorIndexEquiv x y) j).1 ≠
       0 from z) |>.symm]
 rw[← mul_assoc, ← mul_assoc]
 rw [χ_flat, one_mul]

section
variable {U V P Q : GradedBasis} {I J : Type}[Fintype I][Fintype J]

lemma stack_move
  (a : X.Matrices U) (b : Y.Matrices V)(c : P.Matrices A)(d : Q.Matrices B)(f : U.Matrices P)(g :
      V.Matrices Q)
  (p : I≃(U.tensor V).Index)(q : J≃(P.tensor Q).Index)(n : ℤ)
  (h : PreservesDegree a) :
  (submatrix (gradedTensor 0 c d) id q * submatrix (gradedTensor n f g) q p) *
    submatrix (gradedTensor 0 a b) p id =
    gradedTensor n (c*f*a) (d*g*b) := by
 rw[submatrix_mul_equiv, submatrix_mul_equiv, tensor_mul_left, tensor_mul_right h]
 rfl

omit [Fintype J] in
lemma stack_inv {a : X.Matrices U} {b : Y.Matrices V} {c : U.Matrices X} {d : V.Matrices Y}
   (u : c*a = 1) (v : d*b = 1) [DecidableEq J]
   (p : J≃(X.tensor Y).Index) (q : I≃(U.tensor V).Index) :
    submatrix (gradedTensor 0 c d) p q * submatrix (gradedTensor 0 a b) q p = 1 := by
 rw[submatrix_mul_equiv, tensor_mul_left, u, v, one_gradedTensor]
 ext; simp [Matrix.one_apply]

end

lemma pair_areInverses (w : TangleBasisMaps x X) (v : TangleBasisMaps y Y) (h : w.AreInverses)
    (i : v.AreInverses) :
    (TangleBasisMaps.pair w v).AreInverses := by
 unfold BasisMaps.AreInverses
 rw[inverseMatrix_tensor, matrix_tensor]
 constructor
 · exact stack_inv (U := X) (V := Y) (X := wordBasis x) (Y := wordBasis y) h.1 i.1
     (tensorIndexEquiv x y) (.refl _)
 · exact stack_inv (U := wordBasis x) (V := wordBasis y) (X := X) (Y := Y) h.2 i.2 (.refl _)
     (tensorIndexEquiv x y)

variable (w : TangleBasisMaps x X) (v : TangleBasisMaps y Y) (p : TangleBasisMaps a A)
  (q : TangleBasisMaps b B)

lemma paired_at (n : ℤ) (u : x.basedComplex.complex.Matrices a.basedComplex.complex)
    (t : y.basedComplex.complex.Matrices b.basedComplex.complex) :
  (TangleBasisMaps.pair w v).inBasis (TangleBasisMaps.pair p q) (transportedTensor n u t) =
    gradedTensor n (w.inBasis p u) (v.inBasis q t) := by
  rw [BasisMaps.inBasis, matrix_tensor, inverseMatrix_tensor, transportedTensor_eq_matrix]
  exact stack_move w.matrix v.matrix p.inverseMatrix q.inverseMatrix u t (tensorIndexEquiv x y)
    (tensorIndexEquiv a b) n (U := wordBasis x) (V := wordBasis y) (P := wordBasis a)
    (Q := wordBasis b) (preservesDegree_inverse w)

end TangleBasisMaps

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles
