module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Stone
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Prod


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

/-! ## Monogenic duality -/

section

open Module

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- Self-dual algebra as a module. -/
def Mirror (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Prop :=
  ∃ f : A ≃ₗ[R] Dual R A, ∀ a x y, f (a * x) y = f x (a * y)

theorem monogenic {n : ℕ} (hn : 0 < n)
    (z : A) (b : Basis (Fin n) R A) (hb : ∀ i, b i = z ^ i.val) :
    Mirror R A := by
  let m : Fin n := ⟨n-1, by omega⟩
  let F := (LinearMap.mul R A).compr₂ (b.coord m)
  have e x y : F x y = b.repr (x*y) m := rfl
  have sym x y : F x y = F y x := by rw [e,e,mul_comm]
  have sur : Function.Surjective F := by
    intro ℓ
    have build (k : ℕ) (hk : k ≤ n) : ∃ x, ∀ i, i.val < k → F x (b i) = ℓ (b i) := by
      induction k with
      | zero => exact ⟨0,fun _ hi => by omega⟩
      | succ k ih =>
        obtain ⟨x,hx⟩ := ih (by omega)
        let d := b ⟨k,hk⟩
        refine ⟨x + (ℓ d - F x d) • z^(m.val-k), fun i hi => ?_⟩
        rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,e (z^_)]
        let j : Fin n := ⟨m.val-k+i.val,by omega⟩
        rw [show z^(m.val-k)*b i = b j by rw [hb,hb,← pow_add], Basis.repr_self]
        have hj : j = m ↔ i.val = k := by simp [j,m]; omega
        by_cases h : j = m
        · have hi : i = ⟨k,hk⟩ := Fin.ext (hj.mp h)
          rw [h, Finsupp.single_eq_same, hi]
          simp [d]
        · rw [Finsupp.single_eq_of_ne (Ne.symm h),smul_zero,add_zero,hx]
          have := mt hj.mpr h; omega
    obtain ⟨x,hx⟩ := build n le_rfl
    exact ⟨x,b.ext fun i => hx i i.isLt⟩
  have inj : Function.Injective F := by
    intro x y h
    apply b.repr.injective
    ext i
    obtain ⟨w,hw⟩ := sur (b.coord i)
    change b.coord i x = b.coord i y
    rw [← hw,sym,sym w y,h]
  refine ⟨LinearEquiv.ofBijective F ⟨inj,sur⟩,fun a x y => ?_⟩
  change F _ _ = F _ _
  rw [e,e,mul_assoc,mul_left_comm]

lemma Mirror.pi (T : Type) [Fintype T] (h : Mirror R A) :
    Mirror R (T → A) := by
  classical
  obtain ⟨f,hf⟩ := h
  refine ⟨(LinearEquiv.piCongrRight fun _ => f).trans (LinearMap.lsum R _ R),
    fun a x y => ?_⟩
  simp [LinearMap.lsum_apply,hf]

open Matrix

lemma Mirror.transpose {I : Type} [Fintype I] [DecidableEq I]
    (h : Mirror R A) (b : Basis I R A) :
    ∃ c : Basis I R A, ∀ x,
      Algebra.leftMulMatrix c x = (Algebra.leftMulMatrix b x)ᵀ := by
  obtain ⟨f,hf⟩ := h
  refine ⟨b.dualBasis.map f.symm,fun x => ?_⟩
  ext i j
  rw [transpose_apply,Algebra.leftMulMatrix_eq_repr_mul,Algebra.leftMulMatrix_eq_repr_mul,
    Basis.map_repr, LinearEquiv.trans_apply, Basis.dualBasis_repr, LinearEquiv.symm_symm,
    hf,Basis.map_apply,LinearEquiv.apply_symm_apply]
  simp

end

/-! ## Doubling with integral dual -/

section

open Module Matrix

variable {T G R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- Integral lattice data. -/
def Harp (R : Type) [CommRing R] [Algebra R A] (χ : G → T → A) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (b : Basis I R (T → A)) (H : Matrix I I ℤ),
    IsUnit H.det ∧ Hᵀ = H ∧
    ∀ g, ∃ M : Matrix I I ℤ,
      Algebra.leftMulMatrix b (χ g) = M.map (Int.castRingHom R) ∧
      Mᵀ * H * M = H

variable {I : Type} [Fintype I] [DecidableEq I]

theorem Mirror.double [CharZero R] (h : Mirror R (T → A))
    (b : Basis I R (T → A))
    {χ : G → T ⊕ T → A}
    (act : ∀ g, ∃ M : Matrix I I ℤ,
      Algebra.leftMulMatrix b (χ g ∘ Sum.inl) = M.map (Int.castRingHom R))
    (opp : ∀ g, ∃ g', (χ g ∘ Sum.inl) * (χ g ∘ Sum.inr) = 1 ∧
      χ g ∘ Sum.inr = χ g' ∘ Sum.inl) :
    Harp R χ := by
  obtain ⟨c,hc⟩ := h.transpose b
  let H : Matrix (I ⊕ I) (I ⊕ I) ℤ := fromBlocks 0 1 1 0
  let f := LinearEquiv.sumArrowLequivProdArrow T T R A
  refine ⟨_,inferInstance,inferInstance,(b.prod c).map f.symm,H, ?_, by simp [H, fromBlocks_transpose], ?_⟩
  · have : H.det * H.det = 1 := by
      rw [← det_mul]
      simp [H, fromBlocks_multiply]
    exact ⟨⟨_, _, this, this⟩, rfl⟩
  intro g
  obtain ⟨g',one,eq⟩ := opp g
  obtain ⟨M,hm⟩ := act g
  obtain ⟨N,hn⟩ := act g'
  rw [← eq] at hn
  have mn : N * M = 1 := by
    apply Matrix.map_injective (f := Int.castRingHom R) (Int.cast_injective)
    dsimp only
    rw [Matrix.map_mul, ← hm, ← hn, ← map_mul, mul_comm,one,map_one]
    exact (map_one ((Int.castRingHom R).mapMatrix (m := I))).symm
  have nm : Mᵀ * Nᵀ = 1 := by rw [← transpose_mul,mn,transpose_one]
  refine ⟨fromBlocks M 0 0 Nᵀ, ?_, ?_⟩
  · have mul (x y) : f (x * y) = f x * f y := rfl
    have ft : f (χ g) = (χ g ∘ Sum.inl, χ g ∘ Sum.inr) := rfl
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm,mul,ft,Basis.map_apply,f.apply_symm_apply]
    cases i <;> cases j <;>
      simp [Basis.prod_apply, ← Algebra.leftMulMatrix_eq_repr_mul, hc, hm, hn]
  · simp [H,fromBlocks_transpose,fromBlocks_multiply,mn,nm]

end

/-! ## Integral lattice -/

section

open Module Brand Matrix

variable {p : Nat.Primes} {j : ℕ} {e : ℤ}
variable {O : Type} [CommRing O] [Algebra ℤ_[p] O]

local notation "Z" => ℤ_[p]
local notation "T" => Lane p e
local notation "U" => (1 + PowerSeries.X)
local notation "n" => p.val ^ j

private lemma turn_inv (τ : Branch p) (x : Δ p) :
    turn τ x * turn (-τ) x = 1 := by
  rw [← turn_add]
  simp [turn_apply]

private lemma sign_neg (τ : Branch p) : sign (-τ) = sign τ := by
  have h := congrArg Units.val (turn_inv τ (-1))
  rw [Units.val_mul,turn_neg_val,turn_neg_val,Units.val_one] at h
  have : sign τ * sign (-τ) = 1 := by exact_mod_cast h
  rcases sign_cases τ with he | he <;> simp [he] at this ⊢ <;> omega

/-- Inverse tame branch. -/
def reverse : Equiv.Perm T :=
  (Equiv.neg (Branch p)).subtypeEquiv fun τ => (by change _ ↔ sign (-τ) = e; rw [sign_neg])

/-- The two lists of branches. -/
def bank : (T ⊕ T) → T := Sum.elim id reverse

/-- The two lists of evaluations. -/
def dip (f : Λ p →ₐ[Z] O) (σ : O ≃ₐ[Z] O) :
    (T ⊕ T) → Λ p →ₐ[Z] O :=
  Sum.elim (fun _ => f) (fun _ => σ.toAlgHom.comp f)

variable {f : Λ p →ₐ[ℤ_[p]] O} {σ : O ≃ₐ[ℤ_[p]] O}

private lemma letters (h : Stone p j f) (τ : Branch p) (u : Zˣ) :
    f (Brand.char τ u).val =
      algebraMap Z O (turn τ (reduce p u)) * f U ^ (red p j (index p u).toAdd).val := by
  rw [val_char,map_mul]
  exact congrArg₂ _ (f.commutes _) (groupLike_eval p f.toRingHom h.prim.pow_eq_one _)

private lemma opposite (h : Stone p j f) (hc : f U * σ (f U) = 1)
    (τ : Branch p) (u : Zˣ) :
    f (Brand.char τ u).val * σ (f (Brand.char (-τ) u).val) = 1 := by
  rw [letters h, letters h, map_mul, σ.commutes,map_pow,mul_mul_mul_comm, ← map_mul,
    ← Units.val_mul,turn_inv,← mul_pow,hc]
  simp

variable [IsDomain O]

omit [Algebra ℤ_[p] O] in
open Polynomial in
private lemma reduce_poly (d k : ℕ) (hn : 0 < d) :
    ∃ c : Fin (Nat.totient d) → ℤ, ∀ (x : O), IsPrimitiveRoot x d →
       x ^ k = ∑ i, c i • x ^ i.val := by
  let r := (X ^ k) %ₘ cyclotomic d ℤ
  refine ⟨fun i => r.coeff i.val, fun x hx => ?_⟩
  have deg : r.natDegree < Nat.totient d := by
    by_cases h : r = 0
    · simpa [h] using Nat.totient_pos.mpr hn
    have : r.degree < (cyclotomic d ℤ).degree :=
      degree_modByMonic_lt _ (cyclotomic.monic d ℤ)
    rw [degree_eq_natDegree h, degree_cyclotomic] at this
    exact_mod_cast this
  have zero : (aeval x) (cyclotomic d ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hx.isRoot_cyclotomic hn
  calc
    x ^ k = aeval x r := by
      rw [aeval_modByMonic_eq_self_of_root zero, map_pow, aeval_X]
    _ = _ := by
      nth_rw 1 [r.as_sum_range_C_mul_X_pow' deg]
      rw [map_sum, ← Fin.sum_univ_eq_sum_range]
      simp

local notation "I" => Fin (Nat.totient (n)) × Dent p

private lemma monomial (h : Stone p j f)
    (B : Basis (I) Z (T → O))
    (hB : ∀ i : (I), B i = f U ^ i.1.val • teeth p e O i.2.val)
    (k : ℕ) (x : Δ p) (i) :
    ∃ z : ℤ, B.repr (f U ^ k • teeth p e O x) i = z := by
  obtain ⟨d,s,hs⟩ : ∃ (d : Dent p) (s : ℤ), teeth p e O x = s • teeth p e O d.val := by
    obtain ⟨d,rfl|rfl⟩ := exists_dent p x
    · exact ⟨d,1,by simp⟩
    · exact ⟨d,e,teeth_neg ..⟩
  obtain ⟨c,hc⟩ := reduce_poly (O := O) (n) k (pow_pos p.prop.pos j)
  have m : f U ^ k • teeth p e O x = ∑ a, (s*c a) • B (a,d) := by
    rw [hs,hc _ h.prim,Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_comm _ s,hB,mul_smul,smul_assoc]
  refine ⟨∑ a, s * c a * (if i = (a,d) then 1 else 0), ?_⟩
  rw [m,map_sum]
  simp only [map_zsmul,Basis.repr_self,Finsupp.finsetSum_apply,Finsupp.smul_apply]
  simp [Finsupp.single_apply,eq_comm]

private lemma integral (h : Stone p j f)
    (B : Basis (I) Z (T → O))
    (hB : ∀ i : (I), B i = f U ^ i.1.val • teeth p e O i.2.val)
    (u : Zˣ) :
    ∃ M : Matrix (I) (I) ℤ,
      Algebra.leftMulMatrix B (fun t => f (Brand.char t.val u).val)
        = M.map (Int.castRingHom Z) := by
  let v : T → O := fun t => f (Brand.char t.val u).val
  suffices ∀ i l, ∃ z : ℤ, Algebra.leftMulMatrix B v i l = z by
    choose m hm using this
    exact ⟨Matrix.of m,Matrix.ext hm⟩
  intro i l
  have hv : v = f U ^ (red p j (index p u).toAdd).val • teeth p e O (reduce p u) := by
    ext τ
    exact (letters h τ.val u).trans (mul_comm _ _)
  rw [Algebra.leftMulMatrix_eq_repr_mul,hv,hB,smul_mul_assoc,mul_smul_comm,
    smul_smul,← pow_add, ← map_mul]
  exact monomial h B hB _ _ _

theorem Stone.lattice {G : Type} [Group G] (κ : G →* Zˣ)
    (h : Stone p j f) (he : e = 1 ∨ e = -1) (hc : f U * σ (f U) = 1) :
    Harp Z (fun g (t : T ⊕ T) => dip f σ t (Brand.char (bank t).val (κ g)).val) := by
  obtain ⟨b,hb⟩ := h.halo.basis
  have mir := monogenic (Nat.totient_pos.mpr (pow_pos p.prop.pos j)) _ b hb
  obtain ⟨c,hm⟩ := teeth_basis p e O he
  apply (mir.pi T).double (b.smulTower c)
  · intro g
    exact integral h _ (fun i => by rw [Basis.smulTower_apply,hb,hm]) (κ g)
  intro g
  refine ⟨g⁻¹,funext fun t => opposite h hc t.val (κ g), ?_⟩
  funext t
  refine left_inv_eq_right_inv (Eq.trans (mul_comm ..) (opposite h hc t.val (κ g))) ?_
  change f _ * f (Brand.char t.val (κ g⁻¹)).val = 1
  rw [← map_mul,← Units.val_mul,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,
    Units.val_one,map_one]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
