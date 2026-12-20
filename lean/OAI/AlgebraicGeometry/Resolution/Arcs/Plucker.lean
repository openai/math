module

public import OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Plücker coordinates for polynomial relations

Words of length `d` index monomials of degree at most `d` in the coordinates
of a vector `Y`. Contracting a tensor in any slot with this monomial vector
gives a polynomial in `Y`. The tensor records relations when all these
polynomials vanish. Additional linear forms in `Y` give the marked elements.

A unitriangular change of frame acts on these data by the dual action.
It preserves the vanishing of the relations and the values of the marks.
`Plucker.exists_integral_coordinates` constructs these data from maximal
minors of a basis of relations. The coordinates lie in a prescribed subring
in the original frame and in the unit ball in the new frame.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Plucker

open OAI.LinearAlgebra Matrix Function

universe u

variable {n d r : ℕ} {ι : Type} {R S : Type u} [CommRing R] [CommRing S]

/-- Words index monomials in `n` variables of degree ≤ `d` (with repetitions). -/
abbrev Word (n d : ℕ) := Fin d → Option (Fin n)

def letter (Y : Fin n → R) : Option (Fin n) → R
  | none => 1
  | some i => Y i

/-- Evaluate the word of length `d`, treating empty slots as factors of one. -/
def word (Y : Fin n → R) (a : Word n d) := ∏ i, letter Y (a i)

theorem map_letter (f : R →+* S) (Y : Fin n → R) (i) :
    f (letter Y i) = letter (f ∘ Y) i := by
  cases i <;> simp [letter]

theorem map_word (f : R →+* S) (Y : Fin n → R) (a : Word n d) :
    f (word Y a) = word (f ∘ Y) a := by
  simp only [word, map_prod, map_letter]

/-- Indices of the tensor of relations and the family of linear forms
representing the marked elements. -/
abbrev Coordinate (n d r : ℕ) (ι : Type) :=
  (Fin r → Word n d) ⊕ (ι × Fin n)

/-- Evaluate the linear form representing the `i`th marked element at `Y`. -/
def mark (w : Coordinate n d r ι → R) (Y : Fin n → R) (i : ι) : R :=
  ∑ j, w (.inr (i, j)) * Y j

theorem map_mark (f : R →+* S) (w : Coordinate n d r ι → R) (Y : Fin n → R) :
    f ∘ mark w Y = mark (f ∘ w) (f ∘ Y) := by
  funext i
  simp [mark]

/-- Polynomial equations encoded by the tensor. -/
def SatisfiesEquations (w : Coordinate n d r ι → R) (Y : Fin n → R) : Prop :=
  ∀ (s : Fin r → Word n d) (j : Fin r),
    ∑ a, w (.inl (update s j a)) * word Y a = 0

theorem SatisfiesEquations.map {w : Coordinate n d r ι → R} {Y : Fin n → R}
    (h : SatisfiesEquations w Y) (f : R →+* S) :
    SatisfiesEquations (f ∘ w) (f ∘ Y) := by
  intro s j
  simpa only [map_sum, map_mul, map_word, map_zero, Function.comp_apply] using congrArg f (h s j)

/-- There is a norm-one tensor coordinate such that the slices through that
coordinate reconstruct every relation on the words by Cramer's rule. -/
def SpansRelations {D : Type u} [NormedField D]
    (w : Coordinate n d r ι → D) (f : D →+* R) (Y : Fin n → R) : Prop :=
  ∃ s : Fin r → Word n d, ‖w (.inl s)‖ = 1 ∧
    ∀ ℓ : Word n d → D, ∑ a, f (ℓ a) * word Y a = 0 →
      ∀ a, w (.inl s) * ℓ a = ∑ j, ℓ (s j) * w (.inl (update s j a))

/-! ## Tensor matrices -/

section tensor
variable {I : Type}

/-- Matrix tensor power. -/
def tensor (d : ℕ) (A : Matrix I I R) :
    Matrix (Fin d → I) (Fin d → I) R :=
  of fun s t => ∏ j, A (s j) (t j)

private theorem tensor_map (d : ℕ) (f : R →+* S) (A : Matrix I I R) :
    tensor d (A.map f) = (tensor d A).map f := by
  ext
  simp [tensor]

private theorem tensor_mul [Fintype I] (d : ℕ) (A B : Matrix I I R) :
    tensor d (A * B) = tensor d A * tensor d B := by
  ext s t
  simp only [tensor, of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem tensor_one [DecidableEq I] (d : ℕ) :
    tensor d (1 : Matrix I I R) = 1 := by
  ext s t
  rcases eq_or_ne s t with rfl | h
  · simp [tensor]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, tensor, of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

private def IsRankTriangular (A : Matrix I I R) (k : I → ℕ) : Prop :=
  (∀ i, A i i = 1) ∧ ∀ i j, A i j ≠ 0 → i ≠ j → k i < k j

private theorem IsRankTriangular.tensor {A : Matrix I I R} {k : I → ℕ}
    (h : IsRankTriangular A k) (d : ℕ) :
    IsRankTriangular (Plucker.tensor d A) (fun s => ∑ j, k (s j)) := by
  refine ⟨fun s => by simp [Plucker.tensor, h.1], ?_⟩
  intro s t hn hne
  have hlt j : s j ≠ t j → k (s j) < k (t j) :=
    h.2 _ _ (fun e => hn (Finset.prod_eq_zero (Finset.mem_univ j) e))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, hlt _ hj⟩
  rcases eq_or_ne (s i) (t i) with e | e
  · rw [e]
  · exact (hlt i e).le

private theorem IsRankTriangular.vecMul [Fintype I] {A : Matrix I I R} {k : I → ℕ}
    (h : IsRankTriangular A k) (x y : I → R) (j : I)
    (he : ∀ i, k i < k j → x i = y i) :
    (x ᵥ* A) j - x j = (y ᵥ* A) j - y j := by
  classical
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i => y i * A i j) (Finset.mem_univ j)]
  simp only [h.1, mul_one, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases eq_or_ne (A i j) 0 with e | e
  · simp [e]
  · rw [he i (h.2 i j e (Finset.mem_erase.mp hi).1)]

private theorem tensor_contract [Fintype I] (A : Matrix I I R)
    (v : (Fin d → I) → R) (x : I → R) (t : Fin d → I) (j : Fin d)
    (h : ∀ s, ∑ i, v (update s j i) * (A *ᵥ x) i = 0) :
    ∑ a, (v ᵥ* tensor d A) (update t j a) * x a = 0 := by
  let e := (Equiv.piSplitAt j (fun _ => I)).symm
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm, ← e.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun b _ => ?_
  let s := e (t j, b)
  have ins (i : I) : e (i, b) = update s j i := by
    funext k
    rcases eq_or_ne k j with rfl | h <;>
      simp [e, s, Equiv.piSplitAt_symm_apply, *]
  let c := ∏ k ∈ Finset.univ.erase j, A (s k) (t k)
  rw [← zero_mul c, ← h s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ins, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : tensor d A (update s j i) (update t j a) = A i a * c := by
    rw [tensor, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        update_self, update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  rw [hz]
  ac_rfl

end tensor

/-! ## Change of frame on letters and words -/

private theorem unitriangular_rankTriangular (g : Unitriangular n R) :
    IsRankTriangular g.toMatrix Fin.val := by
  refine ⟨g.diag_one, fun i j h hne => ?_⟩
  exact hne.lt_or_gt.resolve_right fun hh => h (g.below_diag_zero hh)

/-- Change of frame on letters, leaving constant fixed. -/
def letterMatrix (g : Unitriangular n R) : Matrix (Option (Fin n)) (Option (Fin n)) R :=
  of fun
    | none, none => 1
    | some i, some j => g i j
    | _, _ => 0

private theorem letter_actVec (g : Unitriangular n R) (Y : Fin n → R) (i) :
    letter (g.actVec Y) i = ∑ j, letterMatrix g i j * letter Y j := by
  cases i <;> simp [letterMatrix, letter, Fintype.sum_option, Unitriangular.actVec_apply]

private theorem letterMatrix_mul (g h : Unitriangular n R) :
    letterMatrix (g * h) = letterMatrix g * letterMatrix h := by
  ext (_ | i) (_ | j) <;>
    simp [letterMatrix, Matrix.mul_apply, Fintype.sum_option, Unitriangular.mul_apply]

private theorem letterMatrix_one : letterMatrix (1 : Unitriangular n R) = 1 := by
  ext (_ | i) (_ | j) <;> simp [letterMatrix, Matrix.one_apply, Unitriangular.one_apply]

private theorem letterMatrix_map (f : R →+* S) (g : Unitriangular n R) :
    letterMatrix (Unitriangular.map f g) = (letterMatrix g).map f := by
  ext (_ | i) (_ | j) <;> simp [letterMatrix]

private theorem letterMatrix_triangular (g : Unitriangular n R) :
    IsRankTriangular (letterMatrix g) (fun i => i.elim 0 Fin.val) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i) <;> simp [letterMatrix]
  · rintro (_ | i) (_ | j) <;> simp [letterMatrix]
    exact (unitriangular_rankTriangular g).2 i j

/-- Change of frame on words. -/
def wordMatrix (d : ℕ) (g : Unitriangular n R) : Matrix (Word n d) (Word n d) R :=
  tensor d (letterMatrix g)

theorem word_actVec (d : ℕ) (g : Unitriangular n R) (Y : Fin n → R) :
    word (g.actVec Y) = wordMatrix d g *ᵥ word Y := by
  funext a
  simp only [word, Matrix.mulVec, dotProduct, letter_actVec, Fintype.prod_sum,
    Finset.prod_mul_distrib]
  rfl

theorem wordMatrix_mul (d : ℕ) (g h : Unitriangular n R) :
    wordMatrix d (g * h) = wordMatrix d g * wordMatrix d h := by
  simp only [wordMatrix, letterMatrix_mul, tensor_mul]

theorem wordMatrix_one (d : ℕ) : wordMatrix d (1 : Unitriangular n R) = 1 := by
  rw [wordMatrix, letterMatrix_one, tensor_one]

theorem wordMatrix_map (d : ℕ) (f : R →+* S) (g : Unitriangular n R) :
    wordMatrix d (Unitriangular.map f g) = (wordMatrix d g).map f := by
  simp only [wordMatrix, letterMatrix_map, tensor_map]

/-! ## Dual action on relations and marks -/

/-- A change of frame acts on the relation tensor by the dual of the
`r`-fold tensor action on words. On each marked linear form it acts
by the dual of the original change of frame. -/
def action (n d r : ℕ) (ι : Type) : FrameAction.{u} n (Coordinate n d r ι) where
  rank
    | .inl s => ∑ j, ∑ k, (s j k).elim 0 Fin.val
    | .inr ij => ij.2.val
  act g w := Sum.elim
    ((w ∘ Sum.inl) ᵥ* tensor r (wordMatrix d g⁻¹))
    (fun ij => ((fun k => w (.inr (ij.1, k))) ᵥ* g⁻¹.toMatrix) ij.2)
  one_act w := by
    rw [inv_one, wordMatrix_one, tensor_one, Unitriangular.toMatrix_one]
    funext i
    cases i <;> simp
  mul_act g h w := by
    rw [_root_.mul_inv_rev, wordMatrix_mul, tensor_mul, Unitriangular.toMatrix_mul]
    simp only [← vecMul_vecMul]
    rfl
  map_act f g w := by
    rw [← map_inv, wordMatrix_map, tensor_map]
    funext i
    cases i <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      RingHom.map_vecMul] <;> rfl
  triangular g w w' i h := by
    rcases i with s | ⟨i, j⟩
    · exact (((letterMatrix_triangular g⁻¹).tensor d).tensor r).vecMul _ _ s (fun t => h (.inl t))
    · exact (unitriangular_rankTriangular g⁻¹).vecMul _ _ j (fun k => h (.inr (i, k)))

theorem act_inl (g : Unitriangular n R) (w : Coordinate n d r ι → R) :
    (action n d r ι).act g w ∘ Sum.inl = (w ∘ Sum.inl) ᵥ* tensor r (wordMatrix d g⁻¹) := rfl

theorem act_inr (g : Unitriangular n R) (w : Coordinate n d r ι → R) (i : ι) (j : Fin n) :
    (action n d r ι).act g w (.inr (i, j)) =
      ((fun k => w (.inr (i, k))) ᵥ* g⁻¹.toMatrix) j := rfl

theorem mark_act (g : Unitriangular n R) (w : Coordinate n d r ι → R) (Y : Fin n → R) :
    mark ((action n d r ι).act g w) (g.actVec Y) = mark w Y := by
  funext i
  change (fun j => w (.inr (i, j))) ᵥ* g⁻¹.toMatrix ⬝ᵥ (g.toMatrix *ᵥ Y) = _
  rw [dotProduct_mulVec, vecMul_vecMul, ← Unitriangular.toMatrix_mul,
    inv_mul_cancel, Unitriangular.toMatrix_one, vecMul_one]
  rfl

theorem SatisfiesEquations.act {w : Coordinate n d r ι → R} {Y : Fin n → R}
    (h : SatisfiesEquations w Y) (g : Unitriangular n R) :
    SatisfiesEquations ((action n d r ι).act g w) (g.actVec Y) := by
  intro t j
  refine tensor_contract _ _ _ _ _ fun s => ?_
  rw [← word_actVec, ← Unitriangular.actVec_mul, inv_mul_cancel, Unitriangular.actVec_one]
  exact h s j

/-!
## Encoding relations by minors

Maximal minors of a basis matrix encode the space of relations by Cramer's rule.
The minors transform tensorially under a change of frame. If the relations are
spanned by rows over a given subring, one can first choose such rows as a basis.
After changing frames, a common scalar from the subring normalizes the minors.
-/

section Minors
variable {I J : Type}

private def minors (A : Matrix (Fin r) I R) (s : Fin r → I) :=
  det (A.submatrix id s)

private theorem minors_map (A : Matrix (Fin r) I R) (f : R →+* S) (s) :
    f (minors A s) = minors (A.map f) s :=
  f.map_det _

private theorem minors_mem (coordinateRing : Subring R) (A : Matrix (Fin r) I R)
    (h : ∀ i j, A i j ∈ coordinateRing) (s) : minors A s ∈ coordinateRing := by
  rw [minors, det_apply']
  exact sum_mem fun _ _ =>
    coordinateRing.mul_mem (intCast_mem coordinateRing _) (prod_mem fun _ _ => h _ _)

private theorem minors_mul [Fintype I] (A : Matrix (Fin r) I R)
    (B : Matrix I J R) (t : Fin r → J) :
    minors (A * B) t = ∑ s, minors A s * ∏ j, B (s j) (t j) := by
  simp only [minors, det_apply', submatrix_apply, id_eq, Matrix.mul_apply,
    Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem minors_update (A : Matrix (Fin r) I R) (s) (j) (a) :
    minors A (update s j a) = (A.submatrix id s).cramer (A.col a) j := by
  rw [minors, cramer_apply]
  congr 1
  ext i k
  rcases eq_or_ne k j with rfl | h <;>
    simp [*, Matrix.col]

private theorem minors_reconstruct (A : Matrix (Fin r) I R)
    (v : Fin r → R) (s) (a) :
    minors A s * (v ᵥ* A) a = ∑ j, (v ᵥ* A) (s j) * minors A (update s j a) := by
  let T := A.submatrix id s
  simp only [minors_update]
  change T.det * (v ⬝ᵥ A.col a) = (v ᵥ* T) ⬝ᵥ T.cramer (A.col a)
  rw [← dotProduct_mulVec, mulVec_cramer, dotProduct_smul]
  rfl

private theorem minors_contract [Fintype I] (A : Matrix (Fin r) I R)
    (x : I → R) (h : A *ᵥ x = 0) (s) (j) :
    ∑ a, minors A (update s j a) * x a = 0 := by
  simp only [minors_update, cramer_eq_adjugate_mulVec]
  let T := A.submatrix id s
  change ((T.adjugate * A) *ᵥ x) j = 0
  rw [← mulVec_mulVec, h, mulVec_zero]
  rfl

private theorem exists_minor [Fintype I] [Nontrivial R]
    (A : Matrix (Fin r) I R) (B : Matrix I (Fin r) R) (h : A * B = 1) :
    ∃ s, minors A s ≠ 0 := by
  by_contra! hz
  have he : minors (A * B) id = 0 := by simp [minors_mul, hz]
  rw [h, minors, submatrix_id_id, det_one] at he
  exact one_ne_zero he

private theorem row_basis {K : Type u} [Field K] [Fintype I] (t : Set (I → K)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) I K) (B : Matrix I (Fin r) K),
      A * B = 1 ∧ (∀ i, A.row i ∈ t) ∧
        Submodule.span K t ≤ LinearMap.range A.vecMulLinear := by
  classical
  obtain ⟨b, hs, hb, hi⟩ := exists_linearIndependent K t
  have := hi.finite
  let := Fintype.ofFinite b
  let e := (Fintype.equivFin b).symm
  let A := of (fun i => (e i).val)
  have hinj : Injective (toLin' Aᵀ) :=
    mulVec_injective_iff.mpr (hi.comp e e.injective)
  obtain ⟨g, hg⟩ := (toLin' Aᵀ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨B, rfl⟩ := toLin'.surjective g
  refine ⟨_, A, Bᵀ, ?_, fun i => hs (e i).2, ?_⟩
  · apply transpose_injective
    rw [transpose_mul, transpose_transpose, transpose_one]
    apply toLin'.injective
    rw [toLin'_mul, hg, toLin'_one]
  · rw [← hb, Submodule.span_le]
    intro x hx
    obtain ⟨i, h⟩ := e.surjective ⟨x, hx⟩
    refine ⟨Pi.single i 1, ?_⟩
    change Pi.single i 1 ᵥ* A = x
    rw [single_vecMul, one_smul]
    exact congrArg Subtype.val h

end Minors

variable {D L : Type u} [NormedField D] [NormedField L]

private theorem normalizer {I : Type} [Fintype I] (coordinateRing : Subring D)
    (hscale : ∀ x : D, ∃ a ∈ coordinateRing, ‖a‖ = ‖x‖)
    (v : I → D) (hv : ∃ s, v s ≠ 0) :
    ∃ a ∈ coordinateRing, (∀ t, ‖a * v t‖ ≤ 1) ∧ ∃ s, ‖a * v s‖ = 1 := by
  obtain ⟨s₀, hs₀⟩ := hv
  obtain ⟨s, -, hs⟩ := Finset.univ.exists_max_image
    (fun t => ‖v t‖) ⟨s₀, Finset.mem_univ _⟩
  have hpos := (norm_pos_iff.mpr hs₀).trans_le (hs s₀ (Finset.mem_univ _))
  obtain ⟨a, ha, he⟩ := hscale (v s)⁻¹
  have eqn : ‖a * v s‖ = 1 := by
    rw [norm_mul, he, norm_inv, inv_mul_cancel₀ hpos.ne']
  refine ⟨a, ha, fun t => ?_, s, eqn⟩
  rw [← eqn, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hs t (Finset.mem_univ _)) (norm_nonneg _)

/-- Encode the relations of degree at most `d` at `Y` in a normalized tensor.
Assume that the relations in the original frame `y` are spanned by relations
over `coordinateRing`, and that the integral markers are linear forms over this
ring in `y`. The encoding has coefficients in `coordinateRing` in the original
frame and is integral in the new frame. -/
theorem exists_integral_coordinates [Fintype ι] (d : ℕ) (f : D →+* L)
    (coordinateRing : Subring D)
    (hscale : ∀ x : D, ∃ a ∈ coordinateRing, ‖a‖ = ‖x‖)
    (y Y : Fin n → L) (g : Unitriangular n D) (hY : Y = (Unitriangular.map f g).actVec y)
    (hon : ∀ c : Fin n → D, ‖∑ j, f (c j) * Y j‖ ≤ 1 → ∀ j, ‖c j‖ ≤ 1)
    (hrel : ∀ ℓ : Word n d → D, ∑ a, f (ℓ a) * word y a = 0 →
      ℓ ∈ Submodule.span D {l | (∀ a, l a ∈ coordinateRing) ∧ ∑ a, f (l a) * word y a = 0})
    (μ : ι → L) (hμ : ∀ i, ‖μ i‖ ≤ 1)
    (hm : ∀ i, ∃ c : Fin n → D, (∀ j, c j ∈ coordinateRing) ∧ ∑ j, f (c j) * y j = μ i) :
    ∃ (r : ℕ) (u : Coordinate n d r ι → D),
      let w := (action n d r ι).act g u
      (∀ i, u i ∈ coordinateRing) ∧ ‖w‖ ≤ 1 ∧
        mark (f ∘ w) Y = μ ∧ SatisfiesEquations (f ∘ w) Y ∧ SpansRelations w f Y := by
  -- Basis rows change by right multiplication with the inverse word matrix.
  obtain ⟨r, A, B, hAB, hA, hspan⟩ := row_basis
    {l : Word n d → D | (∀ a, l a ∈ coordinateRing) ∧ ∑ a, f (l a) * word y a = 0}
  let A' := A * wordMatrix d g⁻¹
  have hAB' : A' * (wordMatrix d g * B) = 1 := by
    dsimp only [A']
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wordMatrix d g⁻¹),
      ← wordMatrix_mul, inv_mul_cancel, wordMatrix_one, Matrix.one_mul, hAB]
  obtain ⟨z, hz, hzle, s, hs⟩ :=
    normalizer coordinateRing hscale _ (exists_minor A' _ hAB')
  choose c hc he using hm
  let u : Coordinate n d r ι → D :=
    Sum.elim (z • minors A) (fun ij => c ij.1 ij.2)
  let w := (action n d r ι).act g u
  have hw (t) : w (.inl t) = z * minors A' t := by
    change (((action _ _ _ _).act g u) ∘ Sum.inl) t = _
    rw [act_inl]
    change ((z • minors A) ᵥ* _) t = _
    rw [smul_vecMul, minors_mul]
    rfl
  have mark₁ : mark (f ∘ w) Y = μ := by
    rw [FrameAction.map_act, hY, mark_act]
    exact funext he
  unfold w at hw
  refine ⟨r, u, ?_, ?_, mark₁, ?_, ?_⟩
  · rintro (t | ⟨i, j⟩)
    · exact coordinateRing.mul_mem hz (minors_mem coordinateRing A (fun i => (hA i).1) t)
    · exact hc i j
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro (t | ⟨i, j⟩)
    · rw [hw]
      exact hzle _
    · refine hon (fun k => w (.inr (i, k))) ?_ j
      change ‖mark (f ∘ w) Y i‖ ≤ 1
      rw [mark₁]
      exact hμ i
  · -- Use the equations in the original frame.
    rw [FrameAction.map_act, hY]
    apply SatisfiesEquations.act
    intro t j
    change ∑ a, f (z * minors A (update t j a)) * word y a = 0
    simp only [map_mul, minors_map, mul_assoc, ← Finset.mul_sum]
    rw [minors_contract, mul_zero]
    exact funext fun i => (hA i).2
  · refine ⟨s, by rw [hw]; exact hs, ?_⟩
    intro ℓ hℓ a
    -- In the original frame the relation is a linear combination of the chosen rows.
    change (f ∘ ℓ) ⬝ᵥ word Y = 0 at hℓ
    rw [hY, word_actVec, wordMatrix_map, dotProduct_mulVec] at hℓ
    have hrel₀ : ∑ a, f ((ℓ ᵥ* wordMatrix d g) a) * word y a = 0 := by
      simp only [RingHom.map_vecMul]
      exact hℓ
    obtain ⟨v, hv⟩ := hspan (hrel _ hrel₀)
    change v ᵥ* A = ℓ ᵥ* wordMatrix d g at hv
    have eq : v ᵥ* A' = ℓ := by
      rw [← vecMul_vecMul, hv, vecMul_vecMul, ← wordMatrix_mul,
        mul_inv_cancel, wordMatrix_one, vecMul_one]
    rw [← eq]
    simp only [hw]
    rw [mul_assoc, minors_reconstruct, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

end OAI.AlgebraicGeometry.Resolution.Arcs.Plucker
