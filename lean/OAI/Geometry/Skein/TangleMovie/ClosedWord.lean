import OAI.Geometry.Skein.SignedMovie.ChangeOfBasis
import OAI.Geometry.Skein.TangleMovie.Equivariant

/-!
The filtered Lee matrix of a closed word gives its associated graded matrix. Taking cycles modulo
boundaries identifies word homology with the Khovanov homology of each realization.
-/

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

variable {U V W X Y Z : FilteredComplex}

open Equivariant
open Lee.Khovanov.ClosedTangles (RealizedComplex)
variable (s : RealizedComplex X) (t : RealizedComplex Y) (r : RealizedComplex Z)

open Matrix SignedMovie.Gauge

def leeMatrix (q : ℤ) (f : WordMaps s.word t.word) : X.Matrices Y :=
    scalar s.word t.word q • s.realization.inBasis t.realization.toBasisMaps (toOrdinary f)

def wordMatrix (q : ℤ) (f : X.Matrices Y) : WordMaps s.word t.word :=
   fromOrdinary (s.realization.embed t.realization.toBasisMaps ((scalar s.word t.word q)⁻¹ • f))

lemma leeMatrix_wordMatrix (q) (f : X.Matrices Y) : leeMatrix s t q (wordMatrix s t q f) = f := by
   rw [leeMatrix, wordMatrix, toOrdinary_fromOrdinary, ClosedTangles.BasisMaps.inBasis,
       ClosedTangles.BasisMaps.embed]
   simp only [Matrix.mul_assoc, ← Matrix.mul_assoc t.realization.inverseMatrix t.realization.matrix
       _, t.realization.basisMaps_inverse.2, s.realization.basisMaps_inverse.2]
   simp only [Matrix.mul_one, Matrix.one_mul, smul_inv_smul₀ (scalar_ne_zero _ _ _)]

lemma wordMatrix_leeMatrix (q) (f : WordMaps s.word t.word) :
    wordMatrix s t q (leeMatrix s t q f) = f := by
   rw [wordMatrix, leeMatrix, inv_smul_smul₀ (scalar_ne_zero _ _ _),
       ClosedTangles.BasisMaps.inBasis, ClosedTangles.BasisMaps.embed]
   simp only [Matrix.mul_assoc, ← Matrix.mul_assoc t.realization.matrix t.realization.inverseMatrix
       _, t.realization.basisMaps_inverse.1, s.realization.basisMaps_inverse.1]
   simp only [Matrix.mul_one, Matrix.one_mul, fromOrdinary_toOrdinary]

lemma leeMatrix_add (q) (f g : WordMaps s.word t.word) :
   leeMatrix s t q (f+g) = leeMatrix s t q f + leeMatrix s t q g := by
   simp only [leeMatrix, toOrdinary_add, ClosedTangles.BasisMaps.inBasis, Matrix.add_mul,
       Matrix.mul_add, smul_add]

lemma leeMatrix_sub (q) (f g : WordMaps s.word t.word) :
   leeMatrix s t q (f-g) = leeMatrix s t q f - leeMatrix s t q g := by
   simp only [leeMatrix, toOrdinary_sub, ClosedTangles.BasisMaps.inBasis, Matrix.sub_mul,
       Matrix.mul_sub, smul_sub]

lemma leeMatrix_smul (q) (c : ℂ) (f : WordMaps s.word t.word) :
   leeMatrix s t q (c • f) = c • leeMatrix s t q f := by
   simp only [leeMatrix, toOrdinary_smul, ClosedTangles.BasisMaps.inBasis, Matrix.mul_smul,
       Matrix.smul_mul]
   exact smul_comm ..

lemma leeMatrix_mul (p q) (g : WordMaps t.word r.word) (f : WordMaps s.word t.word) :
   leeMatrix s r (p+q) (g*f) = leeMatrix t r p g * leeMatrix s t q f := by
   rw [leeMatrix, leeMatrix, leeMatrix, toOrdinary_mul,
       (s.realization.toBasisMaps.mul t.realization.basisMaps_inverse), Matrix.mul_smul, Matrix.smul_mul]
   rw [smul_smul, ←scalar_comp, add_comm]

lemma leeMatrix_one : leeMatrix s s 0 1 = 1 := by
   rw [leeMatrix, toOrdinary_one, scalar_self, one_smul]
   exact s.realization.id s.realization.basisMaps_inverse

lemma leeMatrix_d : leeMatrix s s 0 (d _) = X.d := by
   rw [leeMatrix, toOrdinary_d, scalar_self, one_smul, s.realization.differential_eq]

lemma leeMatrix_tensor (i : RealizedComplex V) (j : RealizedComplex W) (n p q : ℤ)
    (f : WordMaps s.word t.word) (g : WordMaps i.word j.word) :
   leeMatrix (s.pair i) (t.pair j) (p+q) (Equivariant.gradedTensor n f g) =
      GradedBasis.gradedTensor n (leeMatrix s t p f) (leeMatrix i j q g) := by
   rw [leeMatrix, leeMatrix, leeMatrix, toOrdinary_gradedTensor]
   have e := Equivariant.tensorMap_eq_gradedTensor n (toOrdinary f) (toOrdinary g)
   change ClosedTangles.transportedTensor n (toOrdinary f) (toOrdinary g) =
     Equivariant.gradedTensor n _ _ at e
   rw [← e]
   have h :=
     ClosedTangles.TangleBasisMaps.paired_at s.realization.toBasisMaps i.realization.toBasisMaps
                    t.realization.toBasisMaps j.realization.toBasisMaps n (toOrdinary f) (toOrdinary g)
   change (s.pair i).realization.inBasis (t.pair j).realization.toBasisMaps _ = _ at h
   rw[h]
   erw [scalar_tensor]
   ext a b
   simp only [GradedBasis.gradedTensor, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
   ring

section weighted
open Lee.Complexes
variable {p q h : ℤ} {f : WordMaps s.word t.word}

lemma filtered_of_local (d : f ∈ s.word.basedComplex.complex.filteredMaps
      t.word.basedComplex.complex h p) (q) :
    X.Filtered Y (h, s.realization.shift+p-t.realization.shift)
        (leeMatrix s t q (fromOrdinary f)) := by
    rw [leeMatrix, toOrdinary_fromOrdinary]
    exact fun j i k => s.realization.weighted t.realization.toBasisMaps d j i
         (right_ne_zero_of_smul (show Gauge.scalar s.word t.word q • _ ≠ _ from k))

lemma filtered_leeMatrix_iff :
    X.Filtered Y (h, s.realization.shift+p-t.realization.shift) (leeMatrix s t q f) ↔
    toOrdinary f ∈ s.word.basedComplex.complex.filteredMaps t.word.basedComplex.complex h p := by
   refine ⟨?_, fun g => (show fromOrdinary (toOrdinary f) = f from fromOrdinary_toOrdinary f) ▸
       filtered_of_local s t g q⟩
   intro w
   rw (occs := .pos [1]) [←wordMatrix_leeMatrix s t q f]
   rw [wordMatrix, toOrdinary_fromOrdinary]
   convert s.realization.filtered_embed t.realization.toBasisMaps
     (q := s.realization.shift+p-t.realization.shift) (f := (scalar s.word t.word q)⁻¹ • leeMatrix s t q f)
     (fun j i k => (w j i (right_ne_zero_of_smul (show (Gauge.scalar s.word t.word q)⁻¹ • _ ≠ _ from k)))) using 1
   congr 1; abel

lemma filtered_leeMatrix (d : HasDegree h p f) (q) :
    X.Filtered Y (h, s.realization.shift+p-t.realization.shift) (leeMatrix s t q f) :=
   (filtered_leeMatrix_iff ..).mpr d.toOrdinary.mem_graded

end weighted

/-- Chain maps to `FilteredMap`, with bump mismatch allowed. -/
def toFilteredMap (p) (f : WordMaps s.word t.word) (d : Cycle 0 p f) : FilteredMap X Y :=
   ⟨_, leeMatrix s t p f, by
        refine ⟨filtered_leeMatrix _ _ d.degree _, ?_⟩
        rw [leeMatrix, Matrix.mul_smul, Matrix.smul_mul, (s.realization.isChainMap_inBasis _ d.toOrdinary_mem).2]⟩

lemma realizes_toFilteredMap {p} {f : WordMaps s.word t.word} {d : Cycle 0 p f}
    (e : s.realization.shift = t.realization.shift) :
    SignedMovie.Realizes s t (MovieMap.ordinary ⟨_, _, p, f, d⟩) (toFilteredMap s t p f d) := by
   have h := Realizes.realizes_conjugateMap s t p _ d.toOrdinary_mem
   convert h using 1
   · rfl
   refine FilteredMap.ext rfl ?_
   change leeMatrix _ _ _ _ = Gauge.scalar _ _ (s.realization.shift+p-t.realization.shift) • _
   rw (occs := .pos [1]) [show s.realization.shift+p-t.realization.shift =
       p by rw [e, add_sub_cancel_left]]
   rfl

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

variable {U V W X Y Z : FilteredComplex}

open Equivariant
open Lee.Khovanov.ClosedTangles (RealizedComplex)
variable (s : RealizedComplex X) (t : RealizedComplex Y) (r : RealizedComplex Z)

def shiftedDegree (p : Khovanov.Bidegree) : Bidegree :=
  (p.1, s.realization.shift+p.2-t.realization.shift)

def gradedMatrix (p : Khovanov.Bidegree) (f : WordMaps s.word t.word) : X.Matrices Y :=
    X.toGradedBasis.gradedPart Y.toGradedBasis (shiftedDegree s t p) (leeMatrix s t p.2 f)

lemma gradedMatrix_add (p) (f g : WordMaps s.word t.word) :
   gradedMatrix s t p (f+g) = gradedMatrix s t p f + gradedMatrix s t p g :=
      by simp [gradedMatrix,leeMatrix_add]

lemma gradedMatrix_sub (p) (f g : WordMaps s.word t.word) :
   gradedMatrix s t p (f-g) = gradedMatrix s t p f - gradedMatrix s t p g :=
      by simp [gradedMatrix,leeMatrix_sub]

lemma gradedMatrix_smul (p) (c : ℂ) (f : WordMaps s.word t.word) :
   gradedMatrix s t p (c • f) = c • gradedMatrix s t p f := by simp [gradedMatrix,leeMatrix_smul]

lemma gradedMatrix_of_lower {p : Khovanov.Bidegree} {f : WordMaps s.word t.word}
    (v : toOrdinary f ∈ s.word.basedComplex.complex.filteredMaps t.word.basedComplex.complex p.1
        (p.2-1)) : gradedMatrix s t p f = 0 := by
   ext j i
   rw [gradedMatrix, GradedBasis.coeff]
   split
   next h =>
      by_contra n
      have n := ((filtered_leeMatrix_iff (q := p.2) s t).mpr v _ _ n).2
      unfold shiftedDegree at h
      dsimp only at *
      omega
   rfl

lemma homogeneous_gradedMatrix {p : Khovanov.Bidegree} {f : WordMaps s.word t.word}
    (d : HasDegree p.1 p.2 f) :
   X.toGradedBasis.Homogeneous Y.toGradedBasis (shiftedDegree s t p) (gradedMatrix s t p f) :=
      (filtered_leeMatrix _ _ d _).exactly

lemma gradedMatrix_eq_zero_iff {p : Khovanov.Bidegree} {f : WordMaps s.word t.word}
    (d : HasDegree p.1 p.2 f) :
    gradedMatrix s t p f = 0 ↔ HasDegree p.1 (p.2-4) f := by
   have h := d.toOrdinary
   have e :
       gradedMatrix s t p f = 0 ↔ toOrdinary f ∈ s.word.basedComplex.complex.filteredMaps
         t.word.basedComplex.complex p.1 (p.2-1) := by
      refine ⟨?_, gradedMatrix_of_lower s t⟩
      intro y
      rw [← filtered_leeMatrix_iff (q := p.2) s t]
      intro j i n
      have k := filtered_leeMatrix s t d p.2 j i n
      refine ⟨k.1, ?_⟩
      unfold gradedMatrix at y
      replace y := congrFun (congrFun (congrArg Matrix.of.symm y) j) i
      change (X.toGradedBasis.gradedPart Y.toGradedBasis _ _) _ _ = 0 at y
      rw [GradedBasis.coeff] at y
      split at y
      next => exact (n y).elim
      next z =>
         unfold shiftedDegree at z
         dsimp only at *
         omega
   rw [e, ← hasDegree_toOrdinary, Complexes.GradedSum.mem_filteredMaps_iff]

   have z (j : (resolutionCube t.word).Vertex) (i : (resolutionCube s.word).Vertex) :
      Complexes.GradedSum.row (toOrdinary f) j i ∈
          Complexes.Matching.filteredMaps _ _ (p.2-1 + Equivariant.shift s.word i - Equivariant.shift t.word j) ↔
      Complexes.GradedSum.row (toOrdinary f) j i ∈ Foam.foamSpan _ _
         (p.2-4 + Equivariant.shift s.word i - Equivariant.shift t.word j) := by
      have k := h.row_degree (j := j) (i := i)
      rw [show p.2-1 + _ - _=p.2 + Equivariant.shift s.word i - Equivariant.shift t.word j - 1 by abel,
          show p.2-4 + _ - _=p.2 + Equivariant.shift s.word i - Equivariant.shift t.word j -4 by abel,
          Foam.mem_lower_filtration_iff k, Foam.mem_foamSpan_iff]
   exact ⟨fun k => ⟨k.1, fun j i => (z j i).mp (k.2 j i)⟩,
          fun k => ⟨k.1, fun j i => (z j i).mpr (k.2 j i)⟩⟩

lemma exists_gradedMatrix (p : Khovanov.Bidegree) {m : X.Matrices Y}
      (v : X.toGradedBasis.Homogeneous Y.toGradedBasis (shiftedDegree s t p) m) :
    ∃f : WordMaps s.word t.word, HasDegree p.1 p.2 f ∧ gradedMatrix s t p f = m := by
   let c := wordMatrix s t p.2 m
   have t' := (filtered_leeMatrix_iff s t).mp
     (((leeMatrix_wordMatrix s t p.2 m).symm ▸ v.weighted) : X.Filtered Y
        (p.1, s.realization.shift+p.2-t.realization.shift) (leeMatrix s t p.2 c))
   let a := ModFour.GradedSum.projectBlocks p.2 (toOrdinary c)
   refine ⟨fromOrdinary a, HasDegree.fromOrdinary ((hasDegree_iff ..).mpr
       ⟨ModFour.GradedSum.projectBlocks_filtered t' _, ModFour.GradedSum.homogeneous_projectBlocks t' _⟩), ?_⟩
   have h : gradedMatrix s t p c = m :=
     (congrArg _ (leeMatrix_wordMatrix s t p.2 m)).trans v.gradedPart
   rw [← h, eq_comm, ← sub_eq_zero, ← gradedMatrix_sub]
   refine gradedMatrix_of_lower s t ?_
   rw [toOrdinary_sub, toOrdinary_fromOrdinary]
   exact ModFour.GradedSum.sub_projectBlocks_filtered t'

lemma gradedMatrix_d : gradedMatrix s s δ (d _) = X.gradedDifferential := by
   rw [gradedMatrix, show shiftedDegree s s δ =
       δ by simp[shiftedDegree], show δ.2 = 0 from rfl, leeMatrix_d]
   rfl

lemma gradedMatrix_one : gradedMatrix s s 0 1 = 1 := by
   rw [gradedMatrix, show (0 : Khovanov.Bidegree).2 = 0 from rfl, leeMatrix_one,
       show shiftedDegree s s 0 = 0 by simp[shiftedDegree], GradedBasis.one_gradedPart]

lemma gradedMatrix_mul {a b : Khovanov.Bidegree} {g : WordMaps t.word r.word}
    {f : WordMaps s.word t.word}
       (d : HasDegree a.1 a.2 g) (h : HasDegree b.1 b.2 f) :
   gradedMatrix s r (a+b) (g*f) = gradedMatrix t r a g * gradedMatrix s t b f := by
   unfold gradedMatrix shiftedDegree; rw [Prod.snd_add, leeMatrix_mul, ←(filtered_leeMatrix _ _ d _).slice (filtered_leeMatrix _ _ h _)]
   congr 2
   · simp [add_comm]
   · dsimp only [Prod.snd_add]; abel

lemma gradedMatrix_tensor (i : RealizedComplex V) (j : RealizedComplex W) (n : ℤ)
        {a b : Khovanov.Bidegree} {f : WordMaps s.word t.word} {g : WordMaps i.word j.word}
        (d : HasDegree a.1 a.2 f) (h : HasDegree b.1 b.2 g) :
    gradedMatrix (s.pair i) (t.pair j) (a+b) (gradedTensor n f g) =
       GradedBasis.gradedTensor n (gradedMatrix s t a f) (gradedMatrix i j b g) := by
   unfold gradedMatrix
   rw[Prod.snd_add, leeMatrix_tensor]
   convert (filtered_leeMatrix s t d a.2).gradedTensor_gradedPart n (filtered_leeMatrix i j h b.2) using 1
   · have k :
         shiftedDegree (s.pair i) (t.pair j) (a+b) = shiftedDegree s t a + shiftedDegree i j b :=
        Prod.ext rfl (by
           change s.realization.shift+i.realization.shift+(a.2+b.2)-(t.realization.shift+j.realization.shift) =
              s.realization.shift+a.2-t.realization.shift+(i.realization.shift+b.2-j.realization.shift)
           abel)
     rw[k];rfl
   rfl

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant
open Lee.Khovanov.ClosedTangles (RealizedComplex)
open Lee.Khovanov.FilteredComplex

variable {V W X Y : FilteredComplex}

abbrev WordState (x : ClosedTangles.ClosedWord) := WordMaps ClosedTangles.emptyWord x

def framedDegree (w : ℤ) (p : Khovanov.Bidegree) := (p.1, p.2-w)

lemma framedDegree_injective (w) : Function.Injective (framedDegree w) :=
    by intro _ _; simp [framedDegree,Prod.ext_iff]

lemma framedDegree_add_shift (w) (p : Khovanov.Bidegree) :
    framedDegree w (p+Khovanov.quantumShift w) = p := by
  ext <;> simp [framedDegree, Khovanov.quantumShift]

variable (s : RealizedComplex X) (t : RealizedComplex Y)

def chainCoords (p : Khovanov.Bidegree) : WordState s.word →ₗ[ℂ] X.Chains where
   toFun f := ClosedWord.gradedMatrix RealizedComplex.vacuum s p f *ᵥ FilteredComplex.vacuum
   map_add' f g := by rw[gradedMatrix_add,Matrix.add_mulVec]
   map_smul' c f := by rw[gradedMatrix_smul,Matrix.smul_mulVec];rfl

lemma homogeneous_chainCoords {p : Khovanov.Bidegree} {f : WordState s.word}
    (d : HasDegree p.1 p.2 f) :
   X.Homogeneous (framedDegree s.realization.shift p) (chainCoords s p f) :=
     by
         have h :=
           (Homogeneous.follows unitComplex X (homogeneous_gradedMatrix RealizedComplex.vacuum s d)
               vacuum_isCycle.1)
         convert h using 1
         · rw [zero_add, shiftedDegree, show RealizedComplex.vacuum.realization.shift = (0 : ℤ) from rfl, zero_add];rfl
         rfl

lemma chainCoords_mul {a b : Khovanov.Bidegree} {k : Equivariant.WordMaps s.word t.word}
    {v : WordState s.word}
    (u : HasDegree a.1 a.2 k) (w : HasDegree b.1 b.2 v) :
    chainCoords t (a+b) (k*v) =
      ClosedWord.gradedMatrix s t a k *ᵥ chainCoords s b v := by
    change ClosedWord.gradedMatrix RealizedComplex.vacuum t _ _ *ᵥ _ =
      ClosedWord.gradedMatrix _ _ _ _ *ᵥ (ClosedWord.gradedMatrix RealizedComplex.vacuum s _ _ *ᵥ _)
    rw [gradedMatrix_mul RealizedComplex.vacuum s t u w, Matrix.mulVec_mulVec]

lemma chainCoords_d {p : Khovanov.Bidegree} {f : WordState s.word} (d : HasDegree p.1 p.2 f) :
   chainCoords s (δ+p) (Equivariant.d s.word * f) = X.differential (chainCoords s p f) := by
    rw [chainCoords_mul s s (hasDegree_d _) d, gradedMatrix_d];rfl

private lemma mulVec_vacuum {ι : Type} (m : Matrix ι Unit ℂ) (i) :
    (m *ᵥ vacuum) i = m i () := by
    rw[Matrix.mulVec, dotProduct, Fintype.sum_unique]
    exact mul_one _

lemma chainCoords_apply (p : Khovanov.Bidegree) (f : WordState s.word) (i) :
    chainCoords s p f i = ClosedWord.gradedMatrix RealizedComplex.vacuum s p f i () :=
      mulVec_vacuum ..

lemma chainCoords_eq_zero_iff {p : Khovanov.Bidegree} {f : WordState s.word}
    (h : HasDegree p.1 p.2 f) :
    chainCoords s p f = 0 ↔ HasDegree p.1 (p.2-4) f := by
   rw[← gradedMatrix_eq_zero_iff RealizedComplex.vacuum s h]
   exact ⟨fun w => Matrix.ext fun i j =>
          by cases j; rw[←chainCoords_apply,w];rfl,
          fun w => funext fun i => by rw[chainCoords_apply,w];rfl⟩

lemma exists_chainCoords (p : Khovanov.Bidegree) {x}
    (d : X.Homogeneous (framedDegree s.realization.shift p) x) :
    ∃f : WordState s.word, HasDegree p.1 p.2 f ∧ chainCoords s p f = x := by
    let m : unitComplex.Matrices X := Matrix.of fun i _ => x i
    have e :
        unitComplex.toGradedBasis.Homogeneous X.toGradedBasis
          (shiftedDegree RealizedComplex.vacuum s p) m := by
       intro j i h
       have g : X.degree j = framedDegree s.realization.shift p := not_not.mp (mt (d j) h)
       rw [g, show unitComplex.degree i = 0 from rfl, zero_add, shiftedDegree, show RealizedComplex.vacuum.realization.shift = (0 : ℤ) from rfl, zero_add];rfl
    obtain ⟨f, v, w⟩ := exists_gradedMatrix RealizedComplex.vacuum s p e
    exact ⟨_, v, funext fun i => by rw[chainCoords_apply, w];rfl⟩

private abbrev tensorVacuum := RealizedComplex.pair RealizedComplex.vacuum RealizedComplex.vacuum

private lemma gradedMatrix_tensorVacuum :
    ClosedWord.gradedMatrix RealizedComplex.vacuum tensorVacuum 0
      (1 : WordState ClosedTangles.emptyWord) ((), ()) () = 1 := by
   erw[ClosedWord.gradedMatrix, leeMatrix, toOrdinary_one, Gauge.scalar_self, one_smul,
      GradedBasis.coeff, ite_eq_left rfl, ClosedTangles.BasisMaps.inBasis]
   erw [Matrix.mul_one]
   let : Unique tensorVacuum.word.basedComplex.complex.States :=
     inferInstanceAs (Unique vacuumReference.complex.States)
   erw [Matrix.mul_apply, Fintype.sum_unique, vacuum_matrix, mul_one,
       TangleBasisMaps.inverseMatrix_tensor vacuumBasisMaps vacuumBasisMaps]
   erw [Matrix.submatrix_apply, GradedBasis.gradedTensor, Matrix.of_apply, vacuum_inverse,
       vacuum_inverse]
   rw[zero_mul, Complexes.χ_zero, mul_one, mul_one]

lemma chainCoords_tensor (n) {a b : Khovanov.Bidegree} {f : WordState s.word} {g : WordState t.word}
       (d : HasDegree a.1 a.2 f) (h : HasDegree b.1 b.2 g) :
     chainCoords (s.pair t) (a+b) (gradedTensor n f g) =
        X.pair Y (chainCoords s a f) (chainCoords t b g) := by

   have : gradedTensor n f g = gradedTensor b.1 f g := by
      ext i j
      simp only [gradedTensor, Matrix.of_apply, show ∀i, Equivariant.height ClosedTangles.emptyWord
          i = 0 from fun _ => rfl, mul_zero]
   rw[this]
   have v := d.gradedTensor h
   have e := gradedMatrix_mul RealizedComplex.vacuum tensorVacuum (s.pair t) (a := a+b) (b := 0) v
                   (HasDegree.one _)
   erw [add_zero, Matrix.mul_one, gradedMatrix_tensor RealizedComplex.vacuum s
       RealizedComplex.vacuum t b.1 d h] at e
   let : Unique (unitComplex.tensor unitComplex).Index := ⟨⟨((), ())⟩, fun ⟨(), ()⟩ => rfl⟩
   ext ⟨i, j⟩
   erw[chainCoords_apply, e, Matrix.mul_apply, Fintype.sum_unique]
   erw[gradedMatrix_tensorVacuum, mul_one, GradedBasis.gradedTensor, Matrix.of_apply]
   erw[mul_zero, Complexes.χ_zero, one_mul]
   exact congrArg₂ (· * ·) (chainCoords_apply s _ _ i).symm (chainCoords_apply t _ _ j).symm

lemma chainCoords_one : chainCoords RealizedComplex.vacuum 0 1 = vacuum := by
    ext x
    rw[chainCoords_apply, gradedMatrix_one]
    cases x
    exact Matrix.one_apply_eq _

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant
open Lee.Khovanov.ClosedTangles (RealizedComplex)
open scoped DirectSum
variable {X Y : FilteredComplex}

def IsCycleModLower (x : ClosedTangles.ClosedWord) (j : Khovanov.Bidegree) (f : WordState x) :
    Prop :=
   HasDegree (j.1+1) (j.2-4) (Equivariant.d x * f)

def IsBoundaryModLower (x : ClosedTangles.ClosedWord) (j : Khovanov.Bidegree) (f : WordState x) :
    Prop :=
   ∃k : WordState x, HasDegree (j.1-1) j.2 k ∧ HasDegree j.1 (j.2-4) (f - Equivariant.d x * k)

def cycles (x : ClosedTangles.ClosedWord) (j : Khovanov.Bidegree) : Submodule ℂ (WordState x) where
  carrier := { f | HasDegree j.1 j.2 f ∧ IsCycleModLower x j f}
  zero_mem' := ⟨HasDegree.zero .., by unfold IsCycleModLower; erw [Matrix.mul_zero]; exact HasDegree.zero ..⟩
  add_mem' w b := ⟨w.1.add b.1, by unfold IsCycleModLower;rw[Matrix.mul_add]; exact w.2.add b.2⟩
  smul_mem' c _ w := ⟨w.1.smul c, by unfold IsCycleModLower; rw[Matrix.mul_smul]; exact w.2.smul _⟩

lemma mem_cycles {x : ClosedTangles.ClosedWord} {j : Khovanov.Bidegree} {f} :
  f ∈ cycles x j ↔ HasDegree j.1 j.2 f ∧ IsCycleModLower x j f := Iff.rfl

lemma hasDegree_cycle {x : ClosedTangles.ClosedWord} {j : Khovanov.Bidegree} (u : cycles x j) :
    HasDegree j.1 j.2 u.val := u.2.1

def boundaries (x : ClosedTangles.ClosedWord) (j : Khovanov.Bidegree) :
    Submodule ℂ (cycles x j) where
  carrier := {f | IsBoundaryModLower x j f.val}
  zero_mem' := ⟨0, HasDegree.zero .., by rw[Matrix.mul_zero, sub_zero, ZeroMemClass.coe_zero]; exact HasDegree.zero ..⟩
  add_mem' {f g} u w := by
    obtain ⟨k, h, b⟩ := u
    obtain ⟨l, p, c⟩ := w
    refine ⟨k+l, h.add p, ?_⟩
    rw [Matrix.mul_add, AddMemClass.coe_add, add_sub_add_comm]
    exact b.add c
  smul_mem' c _ sw := by
    obtain ⟨k, h, b⟩ := sw
    refine ⟨c • k, h.smul _, ?_⟩
    rw [SetLike.val_smul, Matrix.mul_smul, ← smul_sub]
    exact b.smul _

abbrev HomologyPiece (x : ClosedTangles.ClosedWord) (j : Khovanov.Bidegree) :=
  cycles x j ⧸ boundaries x j

def quotientMap {x : ClosedTangles.ClosedWord} {j : Khovanov.Bidegree} :
    cycles x j→ₗ[ℂ] ClosedWord.HomologyPiece x j :=
  Submodule.mkQ _

/-- Full special-fiber homology, with grading unframed (see `HasFramedDegree` at the framed
grading). -/
abbrev Kh (x : ClosedTangles.ClosedWord) : Type := ⨁ j, ClosedWord.HomologyPiece x j

def cycleClass {x : ClosedTangles.ClosedWord} {j : Khovanov.Bidegree} (g : cycles x j) : Kh x :=
   DirectSum.lof ℂ _ _ j (quotientMap g)

def HasFramedDegree (x : ClosedTangles.ClosedWord) (w : ℤ) (j : Khovanov.Bidegree) (f : Kh x) :=
   f ∈ LinearMap.range (DirectSum.lof ℂ _ (ClosedWord.HomologyPiece x) (j+Khovanov.quantumShift w))

lemma ext_on_cycles {x : ClosedTangles.ClosedWord} {N : Type*}
    [AddCommMonoid N] [Module ℂ N]
    {f g : Kh x →ₗ[ℂ] N} (h : ∀ j (u : cycles x j), f (cycleClass u) = g (cycleClass u)) : f =
      g := by
   apply DirectSum.linearMap_ext
   intro j
   ext u
   obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ u
   exact h _ v

variable (s : RealizedComplex X)

lemma chainCoords_cycle_iff {j : Khovanov.Bidegree} {f : WordState s.word}
    (d : HasDegree j.1 j.2 f) :
   f ∈ cycles s.word j ↔ X.differential (chainCoords s j f) = 0 := by
   rw [←chainCoords_d s d, chainCoords_eq_zero_iff s ((hasDegree_d _).mul d)]
   rw [mem_cycles, and_iff_right d, IsCycleModLower]
   simp [add_comm]

lemma chainCoords_cycle {j : Khovanov.Bidegree} (f : cycles s.word j) :
   X.Cycle (framedDegree s.realization.shift j) (chainCoords s j f.val) :=
   ⟨homogeneous_chainCoords _ (hasDegree_cycle f), (chainCoords_cycle_iff _ (hasDegree_cycle f)).mp
       f.property⟩

def classInPresentation (j : Khovanov.Bidegree) :
   cycles s.word j →ₗ[ℂ] SignedMovie.HomologyPiece X (framedDegree s.realization.shift j) :=
    (X.cls.comp ((chainCoords s j).domRestrict _)).codRestrict (X.homology _) fun f =>
      X.mem_homology_iff.mpr ⟨_, chainCoords_cycle s f, rfl⟩

lemma classInPresentation_surjective (j : Khovanov.Bidegree) :
    Function.Surjective (classInPresentation s j) := by
   rintro ⟨z, u⟩
   obtain ⟨x, v, rfl⟩ := X.mem_homology_iff.mp u
   obtain ⟨f, h, k⟩ := exists_chainCoords s _ v.1
   exact ⟨⟨f, (chainCoords_cycle_iff _ h).mpr (k ▸ v.2)⟩, Subtype.ext (congrArg X.cls k)⟩

lemma ker_classInPresentation (j : Khovanov.Bidegree) :
    LinearMap.ker (classInPresentation s j) = boundaries s.word j := by
   ext ⟨f, w⟩
   change classInPresentation s j _ = 0 ↔ IsBoundaryModLower s.word j f
   have h : HasDegree j.1 j.2 f := w.1
   have k (e) (he : HasDegree (j.1-1) j.2 e) :
       HasDegree j.1 (j.2-4) (f - d _ * e) ↔ chainCoords s j f = X.differential (chainCoords s (j-δ) e) := by
      have v : HasDegree (j-δ).1 (j-δ).2 e := by simpa using he
      have z : HasDegree j.1 j.2 (d _ * e) :=
            by simpa [add_comm] using (hasDegree_d _).mul he
      rw [←chainCoords_eq_zero_iff _ (h.sub z), map_sub, sub_eq_zero]
      rw [← chainCoords_d _ v, show δ+(j-δ) = j by abel]
   constructor
   · intro y
     obtain ⟨e, t, l⟩ := X.bound (homogeneous_chainCoords _ h)
        (show X.cls (chainCoords s j f) = 0 from congrArg Subtype.val y)
     have e' : framedDegree s.realization.shift j - δ = framedDegree s.realization.shift (j-δ) := by simp[framedDegree]
     obtain ⟨m, w, v⟩ := exists_chainCoords s _ (e' ▸ t)
     have i : HasDegree (j.1-1) j.2 m := by simpa using w
     exact ⟨_, i, (k _ i).mpr (l.symm.trans (congrArg _ v.symm))⟩
   rintro ⟨e, t, v⟩
   exact Subtype.ext ((congrArg X.cls ((k e t).mp v)).trans (X.cls_D _))

def pieceEquiv (j : Khovanov.Bidegree) :
    ClosedWord.HomologyPiece s.word j ≃ₗ[ℂ] SignedMovie.HomologyPiece X
      (framedDegree s.realization.shift j) :=
   (Submodule.quotEquivOfEq _ _ (ker_classInPresentation s j).symm).trans
     ((classInPresentation s j).quotKerEquivOfSurjective (classInPresentation_surjective _ _))

def gradingEquiv (w : ℤ) : Khovanov.Bidegree ≃ Bidegree :=
   Equiv.ofBijective (framedDegree w) ⟨framedDegree_injective _,
       fun _ => ⟨_, framedDegree_add_shift w _⟩⟩

def directSumEquiv : Kh s.word ≃ₗ[ℂ] Homology X :=
  (DirectSum.congrLinearEquiv
       (P := fun j => SignedMovie.HomologyPiece X (framedDegree s.realization.shift j)) (pieceEquiv s)).trans
   (DirectSum.lequivCongrLeft ℂ (M := SignedMovie.HomologyPiece X)
       (gradingEquiv s.realization.shift).symm).symm

def homologyEquiv : Kh s.word ≃ₗ[ℂ] Homology X :=
    Classical.choose <| show ∃ r,r=directSumEquiv s from ⟨_,rfl⟩

lemma homologyEquiv_eq : homologyEquiv s = directSumEquiv s :=
    Classical.choose_spec (show ∃ r, r = directSumEquiv s from ⟨_, rfl⟩)

lemma homologyEquiv_lof (j u) :
  homologyEquiv s (DirectSum.lof ℂ _ _ j u) =
    Homology.incl _ _ (pieceEquiv s j u) := by
   erw [homologyEquiv_eq, directSumEquiv, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
       DirectSum.lmap_lof]
   exact DirectSum.lequivCongrLeft_symm_lof _

lemma homologyEquiv_class {j : Khovanov.Bidegree} (u : cycles s.word j) :
   homologyEquiv s (cycleClass u) = Homology.cycleClass _ _ (chainCoords_cycle s u) :=
      homologyEquiv_lof ..

lemma hasFramedDegree_iff {j : Khovanov.Bidegree} {f : Kh s.word} :
  HasFramedDegree s.word s.realization.shift j f ↔ Homology.Homogeneous j (homologyEquiv s f) := by
   constructor
   · rintro ⟨u, rfl⟩
     rw [homologyEquiv_lof]
     have m := Homology.homogeneous_incl (pieceEquiv s _ u)
     generalize Homology.incl _ _ _ = z at m ⊢
     rwa [framedDegree_add_shift] at m
   intro h
   have w : Homology.Homogeneous (framedDegree s.realization.shift (j+Khovanov.quantumShift s.realization.shift)) (homologyEquiv s f) := by rwa[framedDegree_add_shift]
   obtain ⟨a, g⟩ := w
   obtain ⟨b, rfl⟩ := (pieceEquiv s _).surjective a
   exact ⟨b, (homologyEquiv s).injective ((homologyEquiv_lof ..).trans g)⟩

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord

/-! ## Closed action before framing -/

namespace OAI.Geometry.Skein.TangleMovie.ClosedWord

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram
open SignedMovie
open scoped Matrix
open Classical
attribute [-simp] sign_of_ne

open Equivariant
open Lee.Khovanov.ClosedTangles (RealizedComplex)
variable {X Y Z : FilteredComplex} {x y z : ClosedTangles.ClosedWord} {i j : Khovanov.Bidegree}
  {p q r : ℤ}

section
variable {f : WordMaps x y}

def mapCycles (e : Cycle 0 q f) (u : cycles x j) : cycles y (Khovanov.quantumShift q + j) :=
   ⟨f * u.val, e.degree.mul (hasDegree_cycle u), by
     have v := u.2.2
     have h : d y * f = f * d x := sub_eq_zero.mp (by
        convert e.closed using 1; simp [diff])
     unfold IsCycleModLower
     rw [← Matrix.mul_assoc, h, Matrix.mul_assoc,
       show (Khovanov.quantumShift q + j).2-4 = q+(j.2-4) from (add_sub_assoc ..)]
     simpa using e.degree.mul v⟩

end

lemma chainCoords_mapCycles (s : RealizedComplex X) (t : RealizedComplex Y)
    {f : WordMaps s.word t.word}
   (e : Cycle 0 q f) (u : cycles s.word j) :
   chainCoords t (Khovanov.quantumShift q+j) (mapCycles e u).val =
     (toFilteredMap s t _ f e).gradedMap (chainCoords s j u.val) :=
      chainCoords_mul s t (a := Khovanov.quantumShift q) (b := j) e.degree (hasDegree_cycle u)

lemma homologyEquiv_mapCycles (s : RealizedComplex X) (t : RealizedComplex Y)
    {f : WordMaps s.word t.word}
   (e : Cycle 0 q f) (u : cycles s.word j) :
    (toFilteredMap s t q f e).homologyMap (homologyEquiv s (cycleClass u)) =
      homologyEquiv t (cycleClass (mapCycles e u)) := by
   rw [homologyEquiv_class, homologyEquiv_class, FilteredMap.homologyMap_cycleClass]
   apply Homology.toTotal_injective
   rw [Homology.toTotal_cycleClass, Homology.toTotal_cycleClass, chainCoords_mapCycles]

def inducedMapIn (s : RealizedComplex X) (t : RealizedComplex Y) {f : WordMaps s.word t.word}
    (h : Cycle 0 q f) :=
  (homologyEquiv t).symm.toLinearMap.comp <|
   ((toFilteredMap s t _ f h).homologyMap.comp (homologyEquiv s).toLinearMap)

def standardComplex (x : ClosedTangles.ClosedWord) :=
  (ClosedTangles.CircleDecompositions.arbitrary x.basedComplex.complex).complex 0

def standardRealization (x : ClosedTangles.ClosedWord) : RealizedComplex (standardComplex x) :=
  ⟨x, (ClosedTangles.CircleDecompositions.arbitrary x.basedComplex.complex).realization _⟩

/-- Action on kh. -/
def inducedMap {f : WordMaps x y} (h : Cycle 0 q f) : Kh x →ₗ[ℂ] Kh y :=
   inducedMapIn (standardRealization x) (standardRealization y) h

lemma inducedMap_class {f : WordMaps x y} (e : Cycle 0 q f) (u : cycles x j) :
   inducedMap e (cycleClass u) = cycleClass (mapCycles e u) := by
   exact ((homologyEquiv (standardRealization y)).symm_apply_eq).mpr
     (homologyEquiv_mapCycles (standardRealization x) (standardRealization y) e u)

lemma homologyEquiv_inducedMap (s : RealizedComplex X) (t : RealizedComplex Y)
    {f : WordMaps s.word t.word} (e : Cycle 0 q f) (u) :
   homologyEquiv t (inducedMap e u) = (toFilteredMap s t _ _ e).homologyMap
     (homologyEquiv s u) := by
   show ((homologyEquiv t).toLinearMap.comp (inducedMap e)) u =
         ((toFilteredMap s t _ _ e).homologyMap.comp (homologyEquiv s).toLinearMap) u
   apply LinearMap.congr_fun
   apply ext_on_cycles; intro _ _; rw[LinearMap.comp_apply, LinearMap.comp_apply, inducedMap_class]
   exact (homologyEquiv_mapCycles ..).symm

def unitCycle : cycles ClosedTangles.emptyWord 0 := ⟨1, (Cycle.one _).degree, by
   unfold IsCycleModLower; rw [d_nil, Matrix.zero_mul]; exact HasDegree.zero ..⟩

def unit : Kh ClosedTangles.emptyWord := cycleClass unitCycle

lemma homologyEquiv_unit :
    homologyEquiv RealizedComplex.vacuum ClosedWord.unit = Homology.unit := by
   rw [ClosedWord.unit]
   erw [homologyEquiv_class]
   apply Homology.toTotal_injective
   rw[Homology.toTotal_cycleClass]
   erw [chainCoords_one]
   exact (Homology.toTotal_incl 0 Homology.unitClass).symm

variable (s : RealizedComplex X) (t : RealizedComplex Y)

lemma tensor_mem_cycles (n) (u : cycles s.word i) (v : cycles t.word j) :
   gradedTensor n u.val v.val ∈ cycles (s.word.cat t.word) (i+j) := by
   have h : gradedTensor n u.val v.val = gradedTensor j.1 u.val v.val := by
       ext a b
       simp only [gradedTensor, Matrix.of_apply, show ∀i, Equivariant.height ClosedTangles.emptyWord
           i = 0 from fun _ => rfl, mul_zero]
   rw[h]
   refine (chainCoords_cycle_iff (s.pair t) ((hasDegree_cycle u).gradedTensor
         (hasDegree_cycle v))).mpr ?_
   rw[chainCoords_tensor _ _ _ (hasDegree_cycle u) (hasDegree_cycle v)]
   exact ((chainCoords_cycle s u).pair (chainCoords_cycle t v)).2

def tensorCycles (u : cycles x i) (v : cycles y j) : cycles (x.cat y) (i+j) :=
    ⟨_, tensor_mem_cycles (standardRealization x) (standardRealization y) j.1 u v⟩

def pairIn :
   Kh s.word →ₗ[ℂ] Kh t.word →ₗ[ℂ] Kh ((s.pair t).word) :=
    LinearMap.comp
       ((LinearMap.llcomp ℂ _ _
         _ ((homologyEquiv (s.pair t)).symm.toLinearMap)).comp (Homology.pair ..))
       (homologyEquiv s).toLinearMap |>.flip.comp (homologyEquiv t).toLinearMap |>.flip

lemma pairIn_class (u : cycles s.word i) (v : cycles t.word j) :
    pairIn s t (cycleClass u) (cycleClass v) = cycleClass (tensorCycles u v) := by
   refine ((homologyEquiv _).symm_apply_eq).mpr (show Homology.pair X Y
         (homologyEquiv s (cycleClass u)) (homologyEquiv t (cycleClass v)) = _ from ?_)
   rw [homologyEquiv_class, homologyEquiv_class, Homology.pair_cycleClass]
   apply Homology.toTotal_injective
   erw [homologyEquiv_class]
   rw [Homology.toTotal_cycleClass, Homology.toTotal_cycleClass]
   exact congrArg (X.tensor Y).cls (chainCoords_tensor s t _ (hasDegree_cycle u)
       (hasDegree_cycle v)).symm

def pair (x y : ClosedTangles.ClosedWord) : Kh x →ₗ[ℂ] Kh y →ₗ[ℂ] Kh (x.cat y) :=
   pairIn (standardRealization x) (standardRealization y)

lemma pair_class (u : cycles x i) (v : cycles y j) :
   ClosedWord.pair _ _ (cycleClass u) (cycleClass v) = cycleClass (tensorCycles u v) :=
    pairIn_class ..

lemma homologyEquiv_pair (u v) : homologyEquiv (s.pair t) (ClosedWord.pair s.word t.word u v) =
   Homology.pair X Y (homologyEquiv s u) (homologyEquiv t v) := by
   have h : ClosedWord.pair s.word t.word = pairIn s t :=
      ext_on_cycles fun _ f => ext_on_cycles fun _ g => (pair_class f g).trans (pairIn_class ..).symm
   rw[h]
   exact LinearEquiv.apply_symm_apply ..

end

end OAI.Geometry.Skein.TangleMovie.ClosedWord
