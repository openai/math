module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.FrameProof.Rise

/-!
# Exterior coordinates in rank two
Including a small determinant normalization lemma (`pin`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common P4 Hodge Module CategoryTheory
open scoped _root_.Matrix ComplexConjugate

namespace FrameProof

section

variable {ι : Type} (e : Fin 2 ≃ ι) {R : Type} [CommRing R]

def wedge (x y : ι → R) : R := x (e 0) * y (e 1) - x (e 1) * y (e 0)

lemma wedge_self (x : ι → R) : wedge e x x = 0 := by unfold wedge; ring
lemma wedge_symm (x y : ι → R) : wedge e x y = - wedge e y x := by unfold wedge; ring

variable [Fintype ι] [DecidableEq ι]

lemma wedge_det (A : Matrix ι ι R) :
    wedge e (A.col (e 0)) (A.col (e 1)) = A.det := by
  rw [←Matrix.det_submatrix_equiv_self e A, Matrix.det_fin_two, wedge, mul_comm _ (A.col (e 1) (e 0))]
  rfl

omit [DecidableEq ι] in
lemma abbrev_sum {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ i, f i = f (e 0) + f (e 1) := by
  rw [← e.sum_comp f, Fin.sum_univ_two]

lemma wedge_mul (A : Matrix ι ι R) (x y : ι → R) :
    wedge e (A *ᵥ x) (A *ᵥ y) = A.det * wedge e x y := by
  rw [←wedge_det e A]
  simp only [wedge, Matrix.mulVec, dotProduct, abbrev_sum e, Matrix.col_apply]
  ring

def eps : Matrix Unit (ι × ι) ℤ := Matrix.of fun _ i =>
  (if i = (e 0, e 1) then 1 else 0) - (if i = (e 1, e 0) then 1 else 0)

lemma eps_apply (x : ι × ι → R) :
    (eps e).castInt R *ᵥ x = fun _ => x (e 0, e 1) - x (e 1, e 0) := by
  funext i
  simp [eps, Matrix.mulVec, dotProduct, sub_mul, ite_mul, Finset.sum_sub_distrib]

lemma eps_grid (x y : ι → R) :
    (eps e).castInt R *ᵥ grid x y = fun _ => wedge e x y :=
  eps_apply ..

omit [Fintype ι] in
lemma eps_wedge (x y : ι → R) (i j : ι) :
    (eps e).castInt R () (i, j) * wedge e x y =
      x i * y j - y i * x j := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  fin_cases i <;> fin_cases j <;> simp [eps, wedge] <;> ring

omit [Fintype ι] in
lemma eps_dual (x y : ι → R) :
    (eps e)ᵀ.castInt R *ᵥ (fun _ => wedge e x y) = grid x y - grid y x := by
  funext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_unique]
  exact eps_wedge ..

lemma eps_mul (A : Matrix ι ι R) :
    (eps e).castInt R * A.kronecker A = A.det • (eps e).castInt R := by
  apply Matrix.ext_col
  rintro ⟨i, j⟩
  change (eps e).castInt R *ᵥ grid (A.col i) (A.col j) = _
  rw [eps_grid]
  funext ⟨⟩
  change wedge e (A.col i) (A.col j) = A.det * _
  rw [mul_comm, ←Matrix.det_transpose A, ←wedge_det e, eps_wedge]
  rfl

lemma mul_eps (A : Matrix ι ι R) :
    A.kronecker A * (eps e)ᵀ.castInt R = A.det • (eps e)ᵀ.castInt R := by
  have h := congrArg Matrix.transpose (eps_mul e Aᵀ)
  rw [Matrix.transpose_mul, Matrix.det_transpose] at h
  exact h
end

section

variable {ι : Type} [Fintype ι] (e : Fin 2 ≃ ι)
    {k K V : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]

omit [Fintype ι] in
lemma wedge_smul (x y : ι → K) (a : k) :
    wedge e x (a • y) = algebraMap _ _ a * wedge e x y := by
  simp only [wedge, Pi.smul_apply, Algebra.smul_def]
  ring

lemma pin_aux (b : Basis ι k V) (q : V →ₗ[k] k) (c : V →ₗ[k] (ι → K))
    (x : V) :
    ∃ y : V, q y = 0 ∧ wedge e (c x) (c y) =
      algebraMap _ _ (q x) * wedge e (c (b (e 0))) (c (b (e 1))) := by
  refine ⟨q (b (e 0)) • b (e 1) - q (b (e 1)) • b (e 0), ?_, ?_⟩
  · simp [mul_comm]
  · rw [←b.sum_repr x, abbrev_sum e]
    simp only [map_add, map_smul, map_sub, wedge, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, map_mul]
    simp only [Algebra.smul_def]
    ring

variable {U : Type} [AddCommGroup U] [Module k U]

/-- Suppose the determinant, after multiplying by the Tate period t,
descends to a non-zero scalar d ∈ k. Complete an element projecting to
a fixed point to a pair with specified determinant, by an element of the kernel. -/
lemma pin (b : Basis ι k V) (f : V →ₗ[k] U) (p : Basis Unit k U)
    (c : V →ₗ[k] (ι → K))
    (t : K) (d : k) (hd : d ≠ 0)
    (ht : wedge e (c (b (e 0))) (c (b (e 1))) * t = algebraMap k K d)
    (x : V) (hx : f x = p ()) :
    ∃ y : V, f y = 0 ∧ wedge e (c x) (c y) * t = 1 := by
  obtain ⟨y, hq, hy⟩ := pin_aux e b ((p.coord ()).comp f) c x
  have hfy : f y = 0 := p.repr.injective (Finsupp.ext fun ⟨⟩ => by rw [map_zero p.repr]; exact hq)
  refine ⟨d⁻¹ • y, by rw [map_smul, hfy, smul_zero], ?_⟩
  rw [LinearMap.comp_apply, hx, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_eq_same, map_one, one_mul] at hy
  rw [map_smul, wedge_smul, hy, mul_assoc, ht, ←map_mul, inv_mul_cancel₀ hd, map_one]

end

/-- Cyclotomic determinant. -/
def Oriented (A : Coeff) : Prop :=
  ∀ (p : Nat.Primes) (g : GalAbs ℚ), (A.act p g).det = (cyc ℚ p g).val

namespace Oriented

variable {A : Coeff} (h : Oriented A) (e : Fin 2 ≃ A.ι)

include h

lemma det_conj : (A.conj.castInt ℂ).det = -1 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h₁ : (Int.castRingHom ℤ_[p]) A.conj.det = (Int.castRingHom ℤ_[p]) (-1) := by
    rw [RingHom.map_det, map_neg, map_one]
    change (A.conj.castInt ℤ_[p]).det = _
    rw [← A.act_conj, h]
    exact Coeff.cycChar.odd p
  have h₂ : A.conj.det = -1 := (Int.cast_inj (α := ℤ_[p])).mp h₁
  calc
    _ = (Int.castRingHom ℂ) A.conj.det := ((Int.castRingHom ℂ).map_det A.conj).symm
    _ = -1 := by rw [h₂, map_neg, map_one]

def pair : A.tensor A ⟶ Coeff.tate :=
  ⟨eps e, fun p g => by
    rw [Coeff.tensor_act, Coeff.tate_act, Matrix.smul_mul, Matrix.one_mul, ← h]
    exact (eps_mul e _).symm⟩

def copair : Coeff.tate ⟶ A.tensor A :=
  ⟨(eps e)ᵀ, fun p g => by
    rw [Coeff.tensor_act, Coeff.tate_act, Matrix.mul_smul, Matrix.mul_one, ← h]
    exact mul_eps e _⟩

lemma det_at (p : Nat.Primes) (g : Gp p) :
    ((A.localRep p).act g).det = (cyc ℚ_[p] p g).val := by
  rw [Coeff.atPrime_act, h, Coeff.cyc_loc_ratPlace]

lemma descent {p : Nat.Primes} (x : A.ι → DR (base p) (A.localRep p).V) :
    ∃ d : ℚ_[p], algebraMap _ (BDR p) d =
      ((A.localRep p).columns .dr (base p) x).det * BDR.t p := by
  let M := (A.localRep p).columns .dr (base p) x
  apply BDR.invariant
  intro g
  rw [smul_mul', tato]
  change Disk.galt g M.det * _ = _
  rw [← mul_assoc, mul_comm (Disk.galt g M.det), ← h.det_at p,
    RingHom.map_det, RingHom.map_det, ←Matrix.det_mul]
  exact congrArg (fun N => N.det * BDR.t p) ((A.localRep p).columns_gal .dr (base p) x g)

end Oriented

section

variable {A : Coeff} (h : Oriented A) (e : Fin 2 ≃ A.ι) {p : Nat.Primes}
    {U : Type} [AddCommGroup U] [Module ℚ_[p] U]

include h in
lemma columns_p (hadm : (A.localRep p).IsDR)
    (f : DR (base p) (A.localRep p).V →ₗ[ℚ_[p]] U) (hf : Function.Surjective f)
    (bU : Basis Unit ℚ_[p] U) :
    ∃ x : A.ι → DR (base p) (A.localRep p).V, f (x (e 0)) = bU () ∧ f (x (e 1)) = 0 ∧
      ((A.localRep p).columns .dr (base p) x).det * BDR.t p = 1 := by
  obtain ⟨x, hx⟩ := hf (bU ())
  obtain ⟨b, _⟩ := hadm.exists_adapted
  obtain ⟨d, ht⟩ := h.descent b
  have hd : d ≠ 0 := by
    have hn : algebraMap _ (BDR p) d ≠ 0 := by
      rw [ht, ←hadm.val_lambda]
      exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp
        (hadm.lambda b).isUnit_val).ne_zero (BDR.t_ne_zero p)
    exact fun he => hn (by rw [he, map_zero])
  rw [←wedge_det e] at ht
  obtain ⟨y, hy, he⟩ := pin e b f bU (coords _) _ d hd ht.symm x hx
  let z := fun i => ![x, y] (e.symm i)
  have hz₀ : z (e 0) = x := by simp [z]
  have hz₁ : z (e 1) = y := by simp [z]
  refine ⟨z, by rw [hz₀, hx], by rw [hz₁, hy], ?_⟩
  rw [←wedge_det e, MatRep.columns_col, MatRep.columns_col, hz₀, hz₁]
  exact he

end

section

variable (A : Coeff)

def bar (x : A.ι → ℂ) : A.ι → ℂ := A.conj.castInt ℂ *ᵥ fun i => conj (x i)

def rePart (x : A.ι → ℂ) : A.ι → ℂ := (2 : ℂ)⁻¹ • (x + bar A x)

lemma bar_vec (x : A.ι → ℂ) :
    (fun i => conj (bar A x i)) = A.conj.castInt ℂ *ᵥ x := by
  funext i
  simp [bar, Matrix.mulVec, dotProduct]

lemma conj_involute (x : A.ι → ℂ) :
    A.conj.castInt ℂ *ᵥ bar A x = fun i => conj (x i) := by
  rw [bar, Matrix.mulVec_mulVec, ←Matrix.castInt_mul, A.conj_mul_conj, Matrix.castInt_one,
    Matrix.one_mulVec]

lemma rePart_bar (x : A.ι → ℂ) : bar A (rePart A x) = rePart A x := by
  have h : (fun i => conj (rePart A x i)) =
      (2 : ℂ)⁻¹ • ((fun i => conj (x i)) + (fun i => conj (bar A x i))) := by
    funext i
    simp [rePart, map_ofNat]
  rw [bar, h, bar_vec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    ←Matrix.castInt_mul, A.conj_mul_conj, Matrix.castInt_one, Matrix.one_mulVec, add_comm]
  rfl

lemma rePart_real (x : A.ι → ℂ) :
    A.conj.castInt ℂ *ᵥ rePart A x = fun i => conj (rePart A x i) := by
  simpa only [rePart_bar] using conj_involute A (rePart A x)

lemma rePart_norm {A : Coeff} (ho : Oriented A) (e : Fin 2 ≃ A.ι) (x y : A.ι → ℂ)
    (hx : bar A x = x) (hy : wedge e x y * framePeriod = 1) :
    wedge e x (rePart A y) * framePeriod = 1 := by
  have h : wedge e x (bar A y) = -conj (wedge e x y) := by
    calc
      _ = wedge e (bar A x) (bar A y) := by rw [hx]
      _ = _ := by rw [bar, bar, wedge_mul, ho.det_conj]; simp [wedge]
  have h' : wedge e x (bar A y) * framePeriod = 1 := by
    rw [h, neg_mul, ←mul_neg, ←bar_framePeriod, ←map_mul, hy, map_one]
  simp only [wedge, rePart, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy h' ⊢
  linear_combination hy/2 + h'/2

variable {U : Type} [AddCommGroup U] [Module ℂ U]

lemma rePart_image (f : (A.ι → ℂ) →ₗ[ℂ] U) (x : A.ι → ℂ)
    (h : f (bar A x) = f x) :
    f (rePart A x) = f x := by
  rw [rePart, map_smul, map_add, h, ←two_smul ℂ _, inv_smul_smul₀ (by norm_num)]

lemma columns_c (ho : Oriented A) (e : Fin 2 ≃ A.ι)
    (f : (A.ι → ℂ) →ₗ[ℂ] U) (hf : Function.Surjective f)
    (b : Basis Unit ℂ U)
    (h : ∀ x, f x = b () ∨ f x = 0 → f (bar A x) = f x) :
    ∃ Z : Matrix A.ι A.ι ℂ, f (Z.col (e 0)) = b () ∧ f (Z.col (e 1)) = 0 ∧
      (∀ i, A.conj.castInt ℂ *ᵥ Z.col i = fun j => conj (Z.col i j)) ∧
      Z.det * framePeriod = 1 := by
  obtain ⟨x, hx⟩ := hf (b ())
  have hu := (rePart_image A f x (h _ (.inl hx))).trans hx
  have ht : wedge e ((Pi.basisFun ℂ _) (e 0)) ((Pi.basisFun ℂ _) (e 1)) * framePeriod =
      algebraMap ℂ ℂ framePeriod := by simp [wedge]
  obtain ⟨y, hy, hn⟩ := pin e (Pi.basisFun ℂ _) f b LinearMap.id
    framePeriod framePeriod framePeriod_ne ht _ hu
  have hv := (rePart_image A f y (h _ (.inr hy))).trans hy
  let Z := Matrix.of fun i j => rePart A (![x, y] (e.symm j)) i
  have hz₀ : Z.col (e 0) = rePart A x := funext fun i => by simp [Z]
  have hz₁ : Z.col (e 1) = rePart A y := funext fun i => by simp [Z]
  refine ⟨Z, by rw [hz₀, hu], by rw [hz₁, hv], fun i => rePart_real A _, ?_⟩
  rw [←wedge_det e, hz₀, hz₁]
  exact rePart_norm ho e _ _ (rePart_bar ..) hn

end

section
variable (T : LocalFrame tate 0) {E : EC ℚ} (e : Fin 2 ≃ E.cof.ι)
    (X : LocalFrame (ell E) 0)

lemma cwedge :
    (fun _ => wedge e (X.bc.col (e 0)) (X.bc.col (e 1))) = T.bc.col () := by
  funext ⟨⟩
  rw [wedge_det, tate_c, ←mul_eq_one_iff_eq_inv₀ framePeriod_ne]
  have h : X.bc.det * framePeriod ^ 1 = 1 := X.bc_norm
  rwa [pow_one] at h

lemma pwedge (p : Nat.Primes) :
    (fun _ => wedge e (X.cp p (e 0)) (X.cp p (e 1))) = T.cp p () := by
  funext ⟨⟩
  rw [tate_p, ←mul_eq_one_iff_eq_inv₀ (BDR.t_ne_zero p)]
  have h := X.bp_norm p
  rw [←wedge_det e, show (ell E).w 0 = 1 from rfl, pow_one] at h
  exact h

lemma give (ho : Oriented E.cof) (b : Basis Unit ℚ E.Lie)
    (h₁ : E.per (X.bc.col (e 0)) = E.lieExtend ℂ (b ()))
    (h₂ : E.per (X.bc.col (e 1)) = 0)
    (hs : ∀ p, E.cofLieChart p (Tangent.mk _ _ (X.bp p (e 0))) =
      E.lieExtend ℚ_[p] (b ()))
    (ht : ∀ p, E.cofLieChart p (Tangent.mk _ _ (X.bp p (e 1))) = 0) :
    Nonempty (FrameEll T X) := by
  refine ⟨⟨b, e, ho.pair e, ho.copair e, h₁, h₂, hs, ht,
    (eps_grid e _ _).trans (cwedge T e X),
    (eps_grid e _ _).trans (funext fun _ => wedge_self e _),
    fun p => (eps_grid e _ _).trans (pwedge T e X p),
    fun p => (eps_grid e _ _).trans (funext fun _ => wedge_self e _), fun p => ?_⟩⟩
  rw [←pwedge T e X p]
  refine (eps_dual e _ _).trans ?_
  funext i
  change _ - _ = _ + (-(X.cp p (e 1) i.1)) * _
  rw [neg_mul]
  exact sub_eq_add_neg _ _

include e in
lemma elliptic (ho : Oriented E.cof) :
    ∃ X : LocalFrame (ell E) 0, Nonempty (FrameEll T X) := by
  let b : Basis Unit ℚ E.Lie :=
    (Module.finBasisOfFinrankEq ℚ E.Lie (E.finrank_lie.trans E.dim_eq_one)).reindex
      (Fintype.equivOfCardEq (by simp))
  choose v hx hy hn using fun p => columns_p ho e (dr (ell E) 0 p)
    ((E.cofLieChart p).toLinearMap.comp (Tangent.mk (base p) _))
    ((E.cofLieChart p).surjective.comp (Tangent.mk_surjective (base p) _))
    (E.lieBasisOver ℚ_[p] b)
  have hbar (z) (hz : E.per z = E.lieBasisOver ℂ b () ∨ E.per z = 0) :
      E.per (bar E.cof z) = E.per z := by
    have h : E.per (bar E.cof z) = (Complex.conjAe.restrictScalars ℚ) • E.per z :=
      E.emptyMotive.per_conj z
    rcases hz with hz|hz
    · rw [h, hz, GS.lieBasisOver_apply, GS.smul_lieExtend]
    · rw [h, hz, smul_zero]
  obtain ⟨Z, hx', hy', hr, hz⟩ := columns_c _ ho e _ E.per_surjective (E.lieBasisOver ℂ b) hbar
  refine (frame (Y := ell E) (n := 0) v ?_ Z hr ?_).imp ?_
  · intro p
    rw [show (ell E).w 0 = 1 from rfl, pow_one]
    exact hn p
  · rw [show (ell E).w 0 = 1 from rfl, pow_one]
    exact hz
  · rintro X ⟨hc, hp⟩
    apply give T e X ho b
    · rw [hc]
      exact hx'.trans (E.lieBasisOver_apply ..)
    · rw [hc]
      exact hy'
    · intro p
      rw [hp]
      exact (hx p).trans (E.lieBasisOver_apply ..)
    · intro p
      rw [hp]
      exact hy p

end

lemma result (h : TMinus) (card : ∀ E : EC ℚ, Fintype.card E.cof.ι = 2)
    (det : ∀ E : EC ℚ, Oriented E.cof) : Nonempty FramePack :=
  pack h card fun T E => elliptic T ((Fintype.equivFinOfCardEq (card E)).symm) (det E)

end FrameProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
