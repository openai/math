import OAI.CategoryTheory.TwistedComplex.FunctorExtension
import OAI.Geometry.Skein.SignedDisk.WebSector.Coherence
import OAI.Geometry.Skein.SignedDisk.WebSector.Specialization

/-!
Dotted colorings give bases of the graded hom spaces and dual bases for the specialized trace
pairing.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

open OAI.CategoryTheory.TwistedComplex TangleMovie.Foam

namespace DottedBasis

variable {S : WebModel} {x y : S.Obj} {C : Type} [Fintype C] (b : Base)
variable (B : ((S.diagram x).pairSystem (S.diagram y)).Coordinates C)

def degree (c : Colors C) (n : ℕ) : ℤ := DiskBasis.degree B c + 4*n

lemma coeff_cell (a c : Colors C) : DiskBasis.coeff B a (DiskBasis.basisMatrix B c) =
    if a = c then 1 else 0 := by
  rw [DiskBasis.coeff_apply, DiskBasis.normalizedEntries_basisMatrix, coeff_monomial]

lemma inDegree_cell (c : Colors C) (n : ℕ) :
    IsPolynomialAt (DottedBasis.degree B c n) (DiskBasis.basisMatrix B c) := by
  refine (isPolynomialAt_iff_coeff B).2 ⟨DiskBasis.basisMatrix_mem_weighted B c, ?_⟩
  intro a ha
  rw [coeff_cell] at ha
  split_ifs at ha with h
  · exact ⟨n, by unfold DottedBasis.degree; rw [h]; omega⟩
  · exact (ha rfl).elim

def monomial (c : Colors C) (n : ℕ) : (S.category b).homComplex x y :=
  ofMatrix b (inDegree_cell B c n)

lemma loc_monomial (c : Colors C) (n : ℕ) :
    Homogeneous (qDegree (DottedBasis.degree B c n)) (DottedBasis.monomial b B c n) :=
      loc_ofMatrix _

lemma specialize_monomial (c : Colors C) (n : ℕ) :
    specialize (DottedBasis.monomial .formal B c n) = DottedBasis.monomial .special B c n :=
      specialize_ofMatrix _

lemma vanishes (c : Colors C) {n : ℕ} (hn : n ≠ 0) :
    DottedBasis.monomial .special B c n = 0 :=
  (homClass_special _).2 (by
    rw [show DottedBasis.degree B c n - 4 = DottedBasis.degree B c (n-1) by unfold DottedBasis.degree; omega]
    exact inDegree_cell ..)

private lemma coordinate (c : Colors C) (n : ℕ) (hn : b = .special → n = 0) :
    ∃ F : (S.category b).homComplex x y →ₗ[ℂ] ℂ, ∀ q (f : S.matrices x y) (hf : IsPolynomialAt q f),
      F (ofMatrix b hf) = if q = DottedBasis.degree B c n then DiskBasis.coeff B c f else 0 := by
  let t (q : ℤ) : matrixSpace S x y q →ₗ[ℂ] ℂ :=
    if q = DottedBasis.degree B c n then (DiskBasis.coeff B c).comp (matrixSpace ..).subtype else 0
  have h : ∀ q, ∀ a ∈ WebSector.relations S b x y q, t q a = 0 := by
    intro q a ha
    cases b with
    | formal =>
      rw [show a = 0 from ha, map_zero]
    | special =>
      change IsPolynomialAt (q-4) a.val at ha
      unfold t
      split_ifs with e
      · change DiskBasis.coeff B c a.val = 0
        by_contra h
        obtain ⟨m, hm⟩ := ha.2 C B c h
        rw [e, hn rfl] at hm
        unfold DottedBasis.degree at hm
        omega
      · rfl
  obtain ⟨F, hF⟩ := (gradedQuotient S b x y).descend t h
  refine ⟨F, fun q f hf => (hF q ⟨f, hf⟩).trans ?_⟩
  unfold t
  split_ifs <;> rfl

structure BasisIndex (I : Type) (C : Type) where
  dots : I → Colors C
  exponent : I → ℕ
  exponent_zero : ∀ i, b = .special → exponent i = 0
  exhaustive : ∀ c n, (b = .special → n = 0) → ∃ i, dots i = c ∧ exponent i = n
  ext : ∀ i j, dots i = dots j → exponent i = exponent j → i = j

variable {b} {I : Type} (A : BasisIndex b I C)

def basisVector (i : I) := DottedBasis.monomial b B (A.dots i) (A.exponent i)

lemma dual (i : I) :
    ∃ F : (S.category b).homComplex x y →ₗ[ℂ] ℂ, ∀ j : I,
      F (basisVector B A j) = if j = i then 1 else 0 := by
  obtain ⟨F, h⟩ := coordinate b B (A.dots i) _ (A.exponent_zero i)
  refine ⟨F, fun j => ?_⟩
  rw [basisVector, DottedBasis.monomial, h, coeff_cell]
  by_cases e : j = i
  · subst j; simp
  rw [ite_eq_right e]
  split_ifs with k w
  · unfold DottedBasis.degree at k
    rw [w] at k
    exact (e (A.ext j i w.symm (by omega))).elim
  · rfl
  · rfl

lemma independent : LinearIndependent ℂ (basisVector B A) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  obtain ⟨F, hF⟩ := DottedBasis.dual B A i
  have := congrArg F h
  simpa [map_sum, hF, hi] using this

lemma monomial_mem (c : Colors C) (n : ℕ) :
    DottedBasis.monomial b B c n ∈ Submodule.span ℂ (Set.range (basisVector B A)) := by
  by_cases hn : b = .special → n = 0
  · obtain ⟨i, rfl, rfl⟩ := A.exhaustive c n hn
    exact Submodule.subset_span ⟨i, rfl⟩
  · push Not at hn
    rcases hn with ⟨rfl, h⟩
    rw [vanishes _ _ h]
    exact Submodule.zero_mem _

lemma span : ⊤ ≤ Submodule.span ℂ (Set.range (basisVector B A)) := by
  intro u h
  clear h
  induction u using homClass_ind with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | polynomialClass q f hf =>
    let v (c : Colors C) : S.matrices x y := DiskBasis.coeff B c f • DiskBasis.basisMatrix B c
    have ov (c) : IsPolynomialAt q (v c) := by
      by_cases k : DiskBasis.coeff B c f = 0
      · simpa [v, k] using (isPolynomialAt_zero (S.diagram x) (S.diagram y) q)
      · obtain ⟨n, e⟩ := hf.2 C B c k
        have h : IsPolynomialAt q (DiskBasis.basisMatrix B c) := by
          rw [show q = DottedBasis.degree B c n by unfold DottedBasis.degree; omega]
          exact inDegree_cell ..
        exact h.smul _
    rw [← homClass_sum b v ov hf (DiskBasis.sum_coeff_smul B hf.1)]
    apply Submodule.sum_mem
    intro c _
    by_cases k : DiskBasis.coeff B c f = 0
    · rw [homClass_congr b _ (isPolynomialAt_zero _ _ q) rfl (by simp [v, k]), homClass_zero]
      exact Submodule.zero_mem _
    · obtain ⟨n, e⟩ := hf.2 C B c k
      rw [homClass_congr b _ ((inDegree_cell B c n).smul (DiskBasis.coeff B c f))
        (by unfold DottedBasis.degree; omega) rfl,homClass_smul b _ (inDegree_cell B c n)]
      exact Submodule.smul_mem _ _ (monomial_mem B A c n)

def basis : Module.Basis I ℂ ((S.category b).homComplex x y) :=
  .mk (independent B A) (span B A)

lemma basis_apply (i : I) :
    basis B A i = DottedBasis.monomial b B (A.dots i) (A.exponent i) :=
  Module.Basis.mk_apply ..

def formal (C : Type) : BasisIndex .formal (Colors C × ℕ) C where
  dots := Prod.fst
  exponent := Prod.snd
  exponent_zero _ h := by cases h
  exhaustive c n _ := ⟨(c, n), rfl, rfl⟩
  ext _ _ := Prod.ext

def special (C : Type) : BasisIndex .special (Colors C) C where
  dots := id
  exponent _ := 0
  exponent_zero _ _ := rfl
  exhaustive c _ h := ⟨c, rfl, (h rfl).symm⟩
  ext _ _ e _ := e

end DottedBasis

end

end OAI.Geometry.Skein.SignedDisk.WebSector

namespace OAI.Geometry.Skein.SignedDisk.WebSector.TracePairing

noncomputable section

open Lee Lee.Complexes Lee.Complexes.Matching
open TangleMovie TangleMovie.Foam
open scoped Matrix Classical
open OAI.CategoryTheory.TwistedComplex

section detect
variable {S : WebModel} {x y : S.Obj} {C : Type} [Fintype C]

abbrev Hom (x y : S.Obj) := (S.category .special).homComplex x y

abbrev Round (x y : S.Obj) (C : Type) := ((S.diagram x).pairSystem (S.diagram y)).Coordinates C

theorem round (x y : S.Obj) : ∃ (C : Type) (_ : Fintype C), Nonempty (Round x y C) :=
  ⟨_, inferInstance, ⟨orbitCoordinates ..⟩⟩

def topDegree (S : WebModel) : ℤ := 2 * Fintype.card S.Incoming

def rawTr : S.matrices x x →ₗ[ℂ] ℂ where
  toFun f := ∑ s, f s s / (boundaryFactor s.L)^2
  map_add' _ _ := by simp only [Matrix.add_apply,add_div,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_div_assoc]

lemma rawTr_apply (f : S.matrices x x) : rawTr f = ∑ s, f s s / (boundaryFactor s.L)^2 := rfl

lemma rawTr_transpose (f : S.matrices x x) : rawTr f.transpose = rawTr f := rfl

lemma rawTr_cyclic {f : S.matrices x y} (g : S.matrices y x)
    (h : f ∈ supportedMaps ..) :
    rawTr (f*g) = rawTr (g*f) := by
  simp only [rawTr_apply, Matrix.mul_apply, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases a : SameEnds i j
  · rw [a.1, mul_comm (f j i)]
  · rw [h i j a, MulZeroClass.zero_mul, MulZeroClass.mul_zero, zero_div, zero_div]

lemma rawTr_dual (B : Round x y C) (a : Colors C) (f : S.matrices x y) :
    rawTr ((DiskBasis.basisMatrix B (Lee.Complexes.Matching.ThroughMatching.complement a)).transpose * f) = DiskBasis.coeff B a f := by
  simp only [rawTr_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_div, DiskBasis.coeff_apply, coeff_apply]
  rw [← Fintype.sum_prod_type']
  symm
  let d : (C → Bool) ≃ (S.diagram x).CompatiblePair (S.diagram y) Bool := B.equiv Bool
  apply Fintype.sum_of_injective (fun p => ((d p).source, (d p).target))
  · intro p q h; exact d.injective (CompatiblePair.ext_of_eq (congrArg Prod.fst h) (congrArg Prod.snd h))
  · rintro ⟨i, j⟩ h
    have na : ¬SameEnds i j := by
      intro a
      obtain ⟨p, e⟩ := d.surjective ⟨i, j, a.1, a.2⟩
      exact h ⟨p, by dsimp only; rw [e]⟩
    rw [DiskBasis.basisMatrix_mem_weighted B _ i j na, MulZeroClass.zero_mul, zero_div]
  · intro p
    change monomial (Lee.Complexes.Matching.ThroughMatching.complement a) p * _ =
      DiskBasis.basisMatrix B (Lee.Complexes.Matching.ThroughMatching.complement a) (B.equiv Bool p).target (B.equiv Bool p).source *
      f (B.equiv Bool p).target (B.equiv Bool p).source / boundaryFactor (B.equiv Bool p).source.L ^ 2
    rw [← DiskBasis.boundaryFactor_mul_normalizedEntries B (DiskBasis.basisMatrix B _) p,
        ← DiskBasis.boundaryFactor_mul_normalizedEntries B f p,
        DiskBasis.normalizedEntries_basisMatrix]
    field_simp

lemma span_dual (B : Round x y C) (a : Colors C) :
    DiskBasis.degree B (Lee.Complexes.Matching.ThroughMatching.complement a) + DiskBasis.degree B a = topDegree S := by
  unfold DiskBasis.degree topDegree
  rw [Lee.Complexes.Matching.ThroughMatching.degree_complement]
  omega

lemma rawTr_low {q} {f : S.matrices x x} (h : IsPolynomialAt q f)
    (lt : q < topDegree S) : rawTr f = 0 := by
  obtain ⟨C, _, ⟨B⟩⟩ := round x x
  rw [← DiskBasis.sum_coeff_smul B h.1, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases e : DiskBasis.coeff B a f = 0
  · rw [e, MulZeroClass.zero_mul]
  have ha := (isParameterDegree_iff _).mp (h.2 C B a e)
  have k := rawTr_dual B (Lee.Complexes.Matching.ThroughMatching.complement a) 1
  have i : Lee.Complexes.Matching.ThroughMatching.complement (Lee.Complexes.Matching.ThroughMatching.complement a) = a := by funext i; exact Bool.not_not _
  rw [Matrix.mul_one, rawTr_transpose, i] at k
  rw [k, mul_eq_zero]
  right
  by_contra v
  have := (isParameterDegree_iff _).mp ((inDegree_one _).2 C B (Lee.Complexes.Matching.ThroughMatching.complement a) v)
  have := span_dual B a
  omega

private theorem exists_tr (x : S.Obj) :
    ∃ t : Hom x x →ₗ[ℂ] ℂ, ∀ q (f : S.matrices x x) (hf : IsPolynomialAt q f),
      t (ofMatrix .special hf) = if q = topDegree S then rawTr f else 0 := by
  let g (q : ℤ) : matrixSpace S x x q →ₗ[ℂ] ℂ :=
    if q = topDegree S then rawTr.comp (matrixSpace S x x q).subtype else 0
  obtain ⟨t, ht⟩ := (gradedQuotient S .special x x).descend g (by
    intro q f h
    unfold g
    split
    · exact rawTr_low (q := q-4) h (by omega)
    · rfl)
  refine ⟨t, fun q f hf => (ht q ⟨f, hf⟩).trans ?_⟩
  unfold g
  split <;> rfl

def tr : Hom x x →ₗ[ℂ] ℂ := (exists_tr x).choose

lemma tr_ofMatrix {q} {f : S.matrices x x} (h : IsPolynomialAt q f) :
    tr (ofMatrix .special h) = if q = topDegree S then rawTr f else 0 :=
  (exists_tr x).choose_spec ..

theorem cyclic (u : Hom x y) (v : Hom y x) : tr (u ⊚₀ v) = tr (v ⊚₀ u) := by
  induction u using ofMatrix_ind with
  | add => simp [*]
  | tag p f hf =>
    induction v using ofMatrix_ind with
    | add => simp [*]
    | tag q g hg =>
      rw [ofMatrix_mul, ofMatrix_mul, tr_ofMatrix, tr_ofMatrix, rawTr_cyclic g hf.1, add_comm p]

def dottedBasis (B : Round x y C) : Module.Basis (Colors C) ℂ (Hom x y) :=
  DottedBasis.basis B (DottedBasis.special C)

lemma dottedBasis_apply (B : Round x y C) (a : Colors C) :
    dottedBasis B a = ofMatrix .special (DottedBasis.inDegree_cell B a 0) :=
  DottedBasis.basis_apply B (DottedBasis.special C) a

def dual (B : Round x y C) (a : Colors C) : Hom y x :=
  ofMatrix .special (inDegree_transpose (DottedBasis.inDegree_cell B (Lee.Complexes.Matching.ThroughMatching.complement a) 0))

theorem dual_dottedBasis (B : Round x y C) (a b : Colors C) :
    tr (TracePairing.dual B a ⊚₀ dottedBasis B b) = if a = b then 1 else 0 := by
  rw [dottedBasis_apply, TracePairing.dual, ofMatrix_mul, tr_ofMatrix, rawTr_dual,
      DottedBasis.coeff_cell]
  by_cases e : a = b
  · subst b
    simp [DottedBasis.degree, span_dual]
  · simp [e]

theorem dual_tr (B : Round x y C) (a : Colors C) (u : Hom x y) :
    tr (TracePairing.dual B a ⊚₀ u) = (dottedBasis B).repr u a := by
  conv_lhs => rw [← (dottedBasis B).sum_repr u]
  rw [map_sum, map_sum]
  simp [dual_dottedBasis]

theorem tr_perfect {u : Hom x y} (h : u ≠ 0) :
    ∃ v : Hom y x, tr (v ⊚₀ u) ≠ 0 := by
  obtain ⟨C, _, ⟨B⟩⟩ := round x y
  by_contra! n
  apply h
  apply (dottedBasis B).repr.injective
  rw [map_zero]
  ext a
  rw [← dual_tr, n]
  rfl

/-- Any nonzero special arrow is detected by composing in either direction. -/
theorem detect {u : Hom x y} (h : u ≠ 0) :
    ∃ v : Hom y x, u ⊚₀ v ≠ 0 ∧ v ⊚₀ u ≠ 0 := by
  obtain ⟨v, hv⟩ := tr_perfect h
  exact ⟨v, fun e => hv (by rw [cyclic, e, map_zero]), fun e => hv (by rw [e, map_zero])⟩

theorem small (x y : S.Obj) : Module.Finite ℂ (Hom x y) := by
  obtain ⟨C, _, ⟨B⟩⟩ := round x y
  exact Module.Finite.of_basis (dottedBasis B)

theorem size (B : Round x y C) : Module.finrank ℂ (Hom x y) = 2 ^ Fintype.card C := by
  rw [Module.finrank_eq_card_basis (dottedBasis B)]
  unfold Colors Color
  simp

theorem onto {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : Round x y C) (f : V →ₗ[ℂ] Hom x y)
    (h : ∀ a, dottedBasis B a ∈ f.range) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (dottedBasis B).span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩; exact h a

end detect

variable {a b c d e f : BoundaryDegree}

abbrev Cube (x x' : Web a b) := Round (S := webModel a b) x x'

section beside
variable (l : e = a+c) (r : f = b+d)
    {x x' : Web a b} {y y' : Web c d}
    {A B : Type} (p : Cube x x' A) (q : Cube y y' B)

def spread :
    Cube (x.side y l r) (x'.side y' l r) (A ⊕ B) :=
  ((ColoringSystem.prodCoordinates p q).trans unionPairEquiv).trans
    (ColorEquiv.roundEquiv _ _ (sidePair_together l r)).symm

private lemma base_union (m : x.Matrix x') (n : y.Matrix y')
    (w : CompatiblePair (x.side y l r).diagram (x'.side y' l r).diagram Bool) :
    Matching.normalizedEntry (WebSector.tensorMatrix l r m n) w =
    Matching.normalizedEntry (Matching.tensorMatrix m n)
      ((ColorEquiv.roundEquiv _ _ (sidePair_together l r)).equiv Bool w) := by
  change _ / boundaryFactor w.source.L = _
  rw [(sidePair l r x y).energy_eq]
  rfl

private lemma base_plus (m : x.Matrix x') (n : y.Matrix y')
    (s : CompatiblePair x.diagram x'.diagram Bool) (t : CompatiblePair y.diagram y'.diagram Bool) :
    Matching.normalizedEntry (Matching.tensorMatrix m n) (unionPairEquiv.equiv Bool (s, t)) =
    Matching.normalizedEntry m s * Matching.normalizedEntry n t := by
  unfold Matching.normalizedEntry
  rw [div_mul_div_comm]
  exact congrArg₂ (· / ·) (tensor_get _ _ (s.target, t.target) (s.source, t.source))
    (Fintype.prod_sum_type _)

lemma reduced_tensorMatrix (m : x.Matrix x') (n : y.Matrix y') (z : Colors (A ⊕ B)) :
    DiskBasis.normalizedEntries (spread l r p q) (WebSector.tensorMatrix l r m n) z =
    DiskBasis.normalizedEntries p m (z ∘ Sum.inl) * DiskBasis.normalizedEntries q n
      (z ∘ Sum.inr) := by
  let k := ColorEquiv.roundEquiv (sidePair l r x y) (sidePair l r x' y') (sidePair_together l r)
  let w := unionPairEquiv.equiv Bool (p.equiv Bool (z ∘ Sum.inl), q.equiv Bool (z ∘ Sum.inr))
  have h := base_union l r m n ((k.equiv Bool).symm w)
  change _ = Matching.normalizedEntry (Matching.tensorMatrix m n) (k.equiv Bool _) at h
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (base_plus m n _ _)

variable [Fintype A] [Fintype B]

lemma tensorMatrix_cell (i : Colors (A ⊕ B)) :
    WebSector.tensorMatrix l r (DiskBasis.basisMatrix p (i ∘ Sum.inl))
      (DiskBasis.basisMatrix q (i ∘ Sum.inr)) =
    DiskBasis.basisMatrix (spread l r p q) i := by
  apply DiskBasis.ext_normalizedEntries (spread l r p q)
    (tensorMatrix_inDegree l r (DottedBasis.inDegree_cell p _ 0) (DottedBasis.inDegree_cell q _ 0)).1 (DiskBasis.basisMatrix_mem_weighted _ _)
  ext z
  rw [reduced_tensorMatrix, DiskBasis.normalizedEntries_basisMatrix,
      DiskBasis.normalizedEntries_basisMatrix, DiskBasis.normalizedEntries_basisMatrix,
    monomial_sum i]

lemma tensorMatrix_degree (i : Colors (A ⊕ B)) :
    DottedBasis.degree p (i ∘ Sum.inl) 0 + DottedBasis.degree q (i ∘ Sum.inr) 0 =
    DottedBasis.degree (spread l r p q) i 0 := by
  have h :
      Fintype.card (webModel e f).Incoming = Fintype.card (webModel a b).Incoming +
        Fintype.card (webModel c d).Incoming :=
    (sidePair l r x y).card.trans Fintype.card_sum
  have w : degree i = degree (i ∘ Sum.inl) + degree (i ∘ Sum.inr) := Fintype.sum_sum_type _
  unfold DottedBasis.degree DiskBasis.degree
  rw [w, h]; omega

lemma beside_dottedBasis (i : Colors (A ⊕ B)) :
    (beside l r).onHom
      (dottedBasis p (i ∘ Sum.inl) ⊗₀ dottedBasis q (i ∘ Sum.inr)) =
    (phaseFactor y.phaseProfile y'.phaseProfile (DottedBasis.degree q (i ∘ Sum.inr) 0) a.charge :
        ℂ) •
      dottedBasis (spread l r p q) i := by
  rw [dottedBasis_apply, dottedBasis_apply, dottedBasis_apply, BinaryOp.onHom_ofMatrix]
  refine Eq.trans ?_ (homClass_smul _ _ _)
  exact ofMatrix_congr _ _ (tensorMatrix_degree l r p q i)
    ((sideMatrix_eq ..).trans (congrArg _ (tensorMatrix_cell l r p q i)))

open scoped TensorProduct

/-- Y juxtaposition fully faithful on web arrows at the special fiber. -/
theorem beside_bijective :
    Function.Bijective ((beside l r).onHom (b := .special) (x := x) (x' := x') (y := y)
        (y' := y')) := by
  let F : (Hom (S := webModel a b) x x' ⊗[ℂ] Hom (S := webModel c d) y y') →ₗ[ℂ]
      Hom (S := webModel e f) (x.side y l r) (x'.side y' l r) :=
    (beside l r).onHom
  obtain ⟨A, _, ⟨p⟩⟩ := round (S := webModel a b) x x'
  obtain ⟨B, _, ⟨q⟩⟩ := round (S := webModel c d) y y'
  have ontoF : Function.Surjective F := by
    apply onto (spread l r p q)
    intro i
    let s :=
      phaseFactor y.phaseProfile y'.phaseProfile (DottedBasis.degree q (i ∘ Sum.inr) 0) a.charge
    refine ⟨(s : ℂ)⁻¹ • (dottedBasis p (i ∘ Sum.inl) ⊗ₜ[ℂ] dottedBasis q (i ∘ Sum.inr)), ?_⟩
    have h : F (dottedBasis p _ ⊗ₜ[ℂ] dottedBasis q _) = (s : ℂ) • _ := beside_dottedBasis l r p q i
    rw [map_smul, h, inv_smul_smul₀ s.ne_zero]
  let := Module.Finite.of_basis ((dottedBasis p).tensorProduct (dottedBasis q))
  let := small (S := webModel e f) (x.side y l r) (x'.side y' l r)
  change Function.Bijective F
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr ontoF, ontoF⟩
  rw [Module.finrank_tensorProduct, TracePairing.size p, TracePairing.size q,
      TracePairing.size (spread l r p q),
    Fintype.card_sum, pow_add]

end beside

variable {x : Web a b} {y : Web c d}

/-- For a thin web doubled with itself, circles indexed by inlets. -/
def endomorphismCircles (h : CircleFree x) : Cube x x (BoundaryEnds a b) where
  equiv X := {
    toFun := fun p => ⟨h.pairingEquiv.extend p, h.pairingEquiv.extend p, rfl, rfl⟩
    invFun := fun d => d.source.L
    left_inv := ThroughMatching.left_extend h.pairingEquiv
    right_inv := fun d => CompatiblePair.ext_of_eq
      (h.pairingEquiv.unique (ThroughMatching.left_extend ..)) (h.pairingEquiv.unique ((ThroughMatching.left_extend ..).trans d.left_eq))
  }
  natural := fun g p => by
    have z : h.pairingEquiv.extend (g ∘ p) = (h.pairingEquiv.extend p).recolor g := by
      apply h.pairingEquiv.unique
      change _ = g ∘ (h.pairingEquiv.extend p).L
      erw [ThroughMatching.left_extend, ThroughMatching.left_extend]
    exact CompatiblePair.ext_of_eq z z

lemma endomorphismCircles_cell (h : CircleFree x) (i : Colors (BoundaryEnds a b)) (s : x.BinaryColoring) :
    DiskBasis.basisMatrix (endomorphismCircles h) i s s = boundaryFactor s.L * monomial i s.L := by
  have hs : h.pairingEquiv.extend s.L = s := h.pairingEquiv.unique (ThroughMatching.left_extend ..)
  have h :=
    DiskBasis.boundaryFactor_mul_normalizedEntries (endomorphismCircles h)
      (DiskBasis.basisMatrix (endomorphismCircles h) i) s.L
  rw [DiskBasis.normalizedEntries_basisMatrix] at h
  rename_i hx
  change boundaryFactor (hx.pairingEquiv.extend s.L).L * _ = DiskBasis.basisMatrix _ _
    (hx.pairingEquiv.extend s.L) (hx.pairingEquiv.extend s.L) at h
  rw [hs] at h
  exact h.symm

lemma endomorphismCircles_degree (h : CircleFree x) (i : Colors (BoundaryEnds a b)) :
    DottedBasis.degree (endomorphismCircles h) i 0 = ∑ j, (dotDegree (i j) + 1) := by
  simp [DottedBasis.degree, DiskBasis.degree, degree, Finset.sum_add_distrib]

lemma add_space (hx : CircleFree x) (hy : CircleFree y)
    (f : BoundaryEnds a b ↪ BoundaryEnds c d) (i : Colors (BoundaryEnds a b)) :
    ∃ j : Colors (BoundaryEnds c d), DottedBasis.degree (endomorphismCircles hx) i 0 =
      DottedBasis.degree (endomorphismCircles hy) j 0 ∧
      ∀ s : x.BinaryColoring, ∀ t : y.BinaryColoring, (∀ k, s.L k = t.L (f k)) →
      DiskBasis.basisMatrix (endomorphismCircles hx) i s s = DiskBasis.basisMatrix
        (endomorphismCircles hy) j t t := by
  let j := Function.extend f i (fun _ => false)
  have lift (k) : j (f k) = i k := Function.Injective.extend_apply f.injective ..
  have off : ∀ k ∉ Set.range f, j k = false := fun k h => Function.extend_apply' _ _ _ h
  refine ⟨j, ?_, ?_⟩
  · rw [endomorphismCircles_degree, endomorphismCircles_degree]
    exact Fintype.sum_of_injective f f.injective _ _
      (fun k h => by rw [off k h]; rfl) (fun k => by rw [lift])
  · intro s t e
    rw [endomorphismCircles_cell, endomorphismCircles_cell]
    unfold boundaryFactor monomial
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Fintype.prod_of_injective f f.injective _ _
      (fun k h => by rw [off k h]; simp) (fun k => by rw [e, lift])

abbrev WebEnd (x : Web a b) := Hom (S := webModel a b) x x

lemma footDot_onto (hx : CircleFree x) (hy : CircleFree y)
    (f : BoundaryEnds a b ↪ BoundaryEnds c d) (get : x.BinaryColoring → y.BinaryColoring)
    (h : ∀ s k, s.L k = (get s).L (f k))
    (g : WebEnd y →ₗ[ℂ] WebEnd x)
    (diag : ∀ q (n : y.Matrix y) (hn : IsPolynomialAt q n),
      ∃ r, ∃ m : x.Matrix x, ∃ hm : IsPolynomialAt r m,
        g (ofMatrix .special hn) = ofMatrix .special hm ∧ r = q ∧
        ∀ s, m s s = n (get s) (get s)) :
    Function.Surjective g := by
  apply onto (endomorphismCircles hx)
  intro i
  obtain ⟨j, w, u⟩ := add_space hx hy f i
  obtain ⟨r, m, hm, e, er, v⟩ := diag _ _ (DottedBasis.inDegree_cell (endomorphismCircles hy) j 0)
  rw [dottedBasis_apply]
  refine ⟨_, e.trans (ofMatrix_congr _ _ (er.trans w.symm) ?_)⟩
  ext s t
  by_cases a : SameEnds t s
  · obtain rfl := hx a
    rw [v, u _ _ (h _)]
  · exact (hm.1 t s a).trans (DiskBasis.basisMatrix_mem_weighted _ _ t s a).symm

variable {y : Web b c}

open Lee.BasedTangle Lee.Diagram

private lemma emptyBoundary {a : BoundaryDegree} (h : a.size = 0) (i : Fin a.size) : False := by
  have := i.isLt
  omega

theorem leftColors_depth (hx : CircleFree x) (hz : CircleFree (x.stack y)) (hc : c.size = 0) :
    Function.Surjective (fun u : WebEnd x =>
      (stack a b c).onHom (u ⊗₀ CategoryTheory.TwistedComplex.unit ((webModel b c).category .special) y)) := by
  let f : BoundaryEnds a c ↪ BoundaryEnds a b :=
    ⟨Sum.elim Sum.inl (fun i => (emptyBoundary hc i.val).elim), by
      rintro (i|i)
      · rintro (j|j) h
        · exact congrArg _ (Sum.inl.inj h)
        · exact (emptyBoundary hc j.val).elim
      · exact (emptyBoundary hc i.val).elim⟩
  refine footDot_onto hz hx f WebSector.leftColors ?_
    ((stack a b c).onHom.comp
      (tensor.flip (CategoryTheory.TwistedComplex.unit ((webModel b c).category .special) y))) ?_
  · rintro s (i|i)
    · exact congrFun (boundaryColors_inj (leftBoundary_stack s)) (Sum.inl i)
    · exact (emptyBoundary hc i.val).elim
  · intro q n hn
    refine ⟨_, _, stackMatrix_inDegree hn (Web.one_inDegree y),
      (stack a b c).onHom_ofMatrix hn (Web.one_inDegree y), add_zero _, ?_⟩
    simp [stackMatrix_entry]

theorem rightColors_depth (hy : CircleFree y) (hz : CircleFree (x.stack y)) (ha : a.size = 0) :
    Function.Surjective (fun v : WebEnd y =>
      (stack a b c).onHom (CategoryTheory.TwistedComplex.unit ((webModel a b).category .special) x ⊗₀ v)) := by
  let f : BoundaryEnds a c ↪ BoundaryEnds b c :=
    ⟨Sum.elim (fun i => (emptyBoundary ha i.val).elim) Sum.inr, by
      rintro (i|i)
      · exact (emptyBoundary ha i.val).elim
      · rintro (j|j) h
        · exact (emptyBoundary ha j.val).elim
        · exact congrArg _ (Sum.inr.inj h)⟩
  refine footDot_onto hz hy f WebSector.rightColors ?_
    ((stack a b c).onHom.comp (tensor (CategoryTheory.TwistedComplex.unit ((webModel a b).category .special) x))) ?_
  · rintro s (i|i)
    · exact (emptyBoundary ha i.val).elim
    · exact congrFun (boundaryColors_inj (rightBoundary_stack s)) (Sum.inr i)
  · intro q n hn
    refine ⟨_, _, stackMatrix_inDegree (Web.one_inDegree x) hn,
      (stack a b c).onHom_ofMatrix (Web.one_inDegree x) hn, zero_add _, ?_⟩
    simp [stackMatrix_entry]

end

end OAI.Geometry.Skein.SignedDisk.WebSector.TracePairing

/-! ## Full faithfulness of y juxtaposition through the envelope -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector.Full

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.CategoryTheory.TwistedComplex SignedDisk
open Function

variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory}

def FullyFaithful (F : S ⥤₀ T) :=
  ∀ x y, Bijective (map F (x := x) (y := y))

theorem via_dense {I : Type} {r : I → S} (h : FrameDense r) (F : S ⥤₀ T)
    (hr : ∀ i j, Bijective (map F (x := r i) (y := r j))) : FullyFaithful F := by
  intro x y
  let A := (h.pick x).decomposition
  let B := (h.pick y).decomposition
  constructor
  · intro f g e
    apply A.entry_ext B
    intro j i
    apply (hr _ _).1
    rw [← A.entry_push B, ← A.entry_push B, e]
  · intro t
    choose p e using fun j i => (hr _ _).2 ((A.push F).entry (B.push F) j i t)
    refine ⟨A.matrix B p, (A.push F).entry_ext (B.push F) fun j i => ?_⟩
    rw [A.entry_push B, A.entry_matrix B]
    exact e j i

theorem via_op {A B : FullEmbedding} (full : FullyFaithful B.i) (F : ExtensionSquare A B)
    (h : FullyFaithful F.sourceFunctor) :
    FullyFaithful F.targetFunctor := by
  apply via_dense A.frameDense
  intro x y
  constructor
  · intro f g e
    obtain ⟨f, rfl⟩ := A.full x y f
    obtain ⟨g, rfl⟩ := A.full x y g
    apply congrArg
    apply (h x y).1
    apply (full _ _).1
    rw [← (F.basis y).inv_val_assoc (map B.i (map F.sourceFunctor f)),
      F.natural, e, ← F.natural, ChainIso.inv_val_assoc]
  · intro t
    obtain ⟨u, eu⟩ := (full _ _).2
      ((F.basis y).inv ⊚₀ t ⊚₀ (F.basis x).val)
    obtain ⟨f, rfl⟩ := (h x y).2 u
    refine ⟨map A.i f, ?_⟩
    rw [← right (map F.targetFunctor _), ← (F.basis x).val_inv, ← assoc,
      ← F.natural, eu, ChainIso.val_inv_assoc, assoc,
      ChainIso.val_inv, right]

lemma incl (S : CategoryTheory.BigradedDG.Morita.BundledCategory) :
    FullyFaithful (fullEmbedding S).i :=
  fun _ _ => inclusionMap_bij

theorem binaryOp (F : S.tensorProduct T ⥤₀ U) (h : FullyFaithful F) :
    FullyFaithful (extendFunctor₂ F) :=
  via_op (incl _) (.binary F) h

open OAI.CategoryTheory.BigradedDG

lemma onClasses {X Y : Cochain} (f : Hom X Y) (h : Bijective f) :
    Bijective (mapH f) := by
  constructor
  · intro x y e
    obtain ⟨x, hx, rfl⟩ := X.surj x
    obtain ⟨y, hy, rfl⟩ := X.surj y
    rw [mapH_cl, mapH_cl, Cochain.cl_eq] at e
    obtain ⟨z, ez⟩ := e
    obtain ⟨z, rfl⟩ := h.2 z
    rw [Cochain.cl_eq]
    refine ⟨z, h.1 ?_⟩
    exact (f.comm z).trans (ez.trans (map_sub f.map x y).symm)
  · intro y
    obtain ⟨y, hy, rfl⟩ := Y.surj y
    obtain ⟨x, rfl⟩ := h.2 y
    have hx : X.d x = 0 := h.1 ((f.comm x).trans (hy.trans (map_zero f.map).symm))
    exact ⟨_, mapH_cl f hx⟩

theorem FullyFaithful.classes {F : S ⥤₀ T} (h : FullyFaithful F) (x y) :
    Bijective (Morita.BundledCategory.StrictFunctor.mapCohomology F (x := x) (y := y)) :=
      onClasses _ (h x y)

variable {a b c d e f : BoundaryDegree}

theorem together (l : e = a+c) (r : f = b+d) :
    FullyFaithful ((beside l r).onComplexes .special) :=
  binaryOp _ fun _ _ => TracePairing.beside_bijective _ _

end

end OAI.Geometry.Skein.SignedDisk.WebSector.Full
