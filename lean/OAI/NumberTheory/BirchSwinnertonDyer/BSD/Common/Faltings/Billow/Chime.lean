module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Billow.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortPoly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A packet of Weil numbers, in spectral keys
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open Polynomial Function

open scoped ComplexConjugate

namespace Billow

local notation "k(" p ")" => AlgebraicClosure (ZMod (p : ℕ))

structure Chime (A : AV ℚ) (v : Nat.Primes) where
  t : Key (2 * A.dim) → ℂ
  bound : t none = v.val
  rational : ∃ P : ℚ[X], form t = P.map (algebraMap ℚ ℂ)
  norm (i : Fin (2 * A.dim)) : ‖t (some i)‖ = Real.sqrt v.val
  integral (i : Fin (2 * A.dim)) : IsIntegral ℤ (t (some i))
  reduction (p : Nat.Primes) (ne : p ≠ v) :
    ∃ (S : Subring ℂ) (f : S →+* k(p)) (w : Key (2 * A.dim) → S),
      S.subtype ∘ w = t ∧ form (f ∘ w) = A.shortPoly p (ratPlace v).arithFrob

private lemma charpoly_inverse {G V : Type} [Group G] [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (ρ : Representation ℂ G V) (g : G) :
    (ρ g).charpoly =
      C ((ρ g⁻¹).charpoly.coeff 0)⁻¹ * (ρ g⁻¹).charpoly.reverse := by
  let b := Module.finBasis ℂ V
  let M := LinearMap.toMatrix b b (ρ g⁻¹)
  let N := LinearMap.toMatrix b b (ρ g)
  have h : N * M = 1 := by simp [N, M, ← LinearMap.toMatrix_mul, ← map_mul]
  have h' : M * N = 1 := by simp [N, M, ← LinearMap.toMatrix_mul, ← map_mul]
  rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix (ρ g⁻¹) b]
  change N.charpoly = C ((M.charpoly.coeff 0)⁻¹) * _
  rw [← Matrix.inv_eq_left_inv h, Matrix.charpoly_inv _ ⟨⟨M, N, h', h⟩, rfl⟩,
    ← Matrix.reverse_charpoly, Ring.inverse_eq_inv, Matrix.det_eq_sign_charpoly_coeff,
    mul_inv, C_mul, ← mul_assoc, ← inv_pow, inv_neg_one, map_pow, map_neg, map_one,
    ← mul_pow]
  simp [M]

private lemma root_inv {G V : Type} [Group G] [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (ρ : Representation ℂ G V) (g : G) (x : ℂ)
    (h : (ρ g).charpoly.IsRoot x) : (ρ g⁻¹).charpoly.IsRoot x⁻¹ := by
  rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h ⊢
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  have he : x • ρ g⁻¹ v = v := by rw [← map_smul, ← hv.1, ← Module.End.mul_apply, ← map_mul]; simp
  have hx : x ≠ 0 := by rintro rfl; rw [zero_smul] at he; exact hv.2 he.symm
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  exact ⟨v, Module.End.mem_eigenspace_iff.mpr (by rw [eq_comm, inv_smul_eq_iff₀ hx, he]), hv.2⟩

variable (A : AV ℚ) (v : Nat.Primes) (hv : A.GoodAt (ratPlace v))


lemma conjugate_product {x : ℂ} (hn : ‖x‖ = Real.sqrt v.val) :
    x * conj x = v.val := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, hn, Real.sq_sqrt (by positivity)]
  simp

include hv in
private lemma frob_data (p : Nat.Primes) (hp : p ≠ v) [Algebra ℚ_[p] ℂ] :
    let P := (A.ρVC p (ratPlace v).arithFrob).charpoly
    let Q := A.euler (ratPlace v)
    P = C (Q.coeff 0)⁻¹ * Q.reverse ∧
    (∀ x, P.IsRoot x → ‖x‖ = Real.sqrt v.val ∧ IsIntegral ℤ x) := by
  have e : A.euler (ratPlace v) = (A.ρVC p (ratPlace v).arithFrob⁻¹).charpoly := by
    rw [A.eulerCompatible.eq_frobPoly _ p hp,
      frobPoly_unramified _ _ _ (A.unram_ρVC _ hv _ hp)]
    rfl
  constructor
  · rw [e]; exact charpoly_inverse ..
  intro x hx
  have h : x⁻¹ ∈ (A.euler (ratPlace v)).roots := by
    rw [e, mem_roots (LinearMap.charpoly_monic _).ne_zero]
    exact root_inv _ _ _ hx
  have wt := A.weight_good _ hv h
  rw [norm_inv] at wt
  have norm := inv_injective wt
  have hi : IsIntegral ℤ ((v.val:ℂ) * x⁻¹) := A.eulerCompatible.root_integral _ h
  have vp : (v.val:ℂ) ≠ 0 := by exact_mod_cast v.prop.ne_zero
  have hprod := conjugate_product v norm
  have xn := left_ne_zero_of_mul (hprod ▸ vp)
  rw [← hprod, mul_right_comm, mul_inv_cancel₀ xn, one_mul] at hi
  exact ⟨norm, by simpa using hi.map (starRingEnd ℂ).toIntAlgHom⟩

private lemma specialize {R k : Type} [CommRing R] [Field k] [IsAlgClosed k]
    (g : R →+* k)
    (i : R →+* ℂ) (hi : Injective i)
    {n : ℕ} (P : R[X]) (t : Key n → ℂ)
    (h : form t = P.map i)
    (hint : ∀ j, IsIntegral ℤ (t j)) :
    ∃ (S : Subring ℂ) (f : S →+* k) (w : Key n → S),
      S.subtype ∘ w = t ∧ form (f ∘ w) = P.map g := by
  let := i.toAlgebra
  let S := integralClosure R ℂ
  let w (j) : S := ⟨t j, (hint j).tower_top⟩
  let a := algebraMap R S
  let e := S.val.toRingHom
  obtain ⟨f, hf⟩ := extend (S := S) g (by
    intro x hx
    replace hx : x = 0 := hi (congrArg Subtype.val (show a x = a 0 by rw [map_zero]; exact hx))
    subst x
    exact Ideal.zero_mem _)
  have heq : form w = P.map a := by
    apply Polynomial.map_injective e Subtype.val_injective
    rw [Polynomial.map_map, ← form_map]
    exact h
  refine ⟨S.toSubring, f, w, rfl, ?_⟩
  change form (f ∘ w) = _
  rw [form_map, heq, Polynomial.map_map, hf]

private lemma reverse_map (P : ℚ[X]) :
    let i := algebraMap ℚ ℂ
    let Q := P.map i
    (C (P.coeff 0)⁻¹ * P.reverse).map i = C (Q.coeff 0)⁻¹ * Q.reverse := by
  dsimp only
  rw [Polynomial.map_mul, map_C, map_inv₀, coeff_map]
  congr 1
  ext n
  rw [coeff_map, coeff_reverse, coeff_reverse, coeff_map, natDegree_map]

include hv in
lemma chime_exists : Nonempty (Chime A v) := by
  obtain ⟨p, hp⟩ := exists_ne v
  let := padicComplex p
  obtain ⟨t, ht, e⟩ := exists_form (IsAlgClosed.splits _)
    (LinearMap.charpoly_monic (A.ρVC p (ratPlace v).arithFrob))
    (by rw [LinearMap.charpoly_natDegree, A.toGS.finrank_VpC]) (v.val : ℂ)
  have data := frob_data A v hv p hp
  have d (i) := data.2 _ (ht ▸ form_root t i)
  refine ⟨t, e, ?_, fun i => (d i).1, fun i => (d i).2, ?_⟩
  · obtain ⟨P, hP⟩ := A.eulerCompatible.rational (ratPlace v)
    rw [ht, data.1, hP]
    exact ⟨_, (reverse_map P).symm⟩
  · intro q hq
    let := padicComplex q
    rw [GS.shortPoly, ← A.toGS.charpoly_ρₙ, Polynomial.map_map]
    refine specialize _ (GS.toCoeff q) ?_ _ _ ?_ ?_
    · exact (algebraMap ℚ_[q] ℂ).injective.comp (IsFractionRing.injective ..)
    · rw [A.toGS.charpoly_ρVC, (frob_data A v hv q hq).1, ht, data.1]
    · rintro (_ | i)
      · rw [e]; exact isIntegral_natCast (R := ℤ) _
      · exact (d i).2

namespace Chime

variable {A : AV ℚ} {v : Nat.Primes} (c : Chime A v)

def key := scale c.t

lemma gt : 1 < Real.sqrt v.val := by
  simpa using Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num)
    (show (1:ℝ) < v.val by exact_mod_cast v.prop.one_lt)

lemma key_norm (i) : ‖c.t i‖ = Real.sqrt v.val ^ meter i := by
  cases i with
  | none => rw [c.bound]; simp [meter, Real.sq_sqrt]
  | some i => rw [c.norm]; simp [meter]

lemma key_ne (i) : c.t i ≠ 0 := by
  rw [← norm_pos_iff, c.key_norm]
  exact pow_pos (zero_lt_one.trans gt) _

lemma key_int (i) : IsIntegral ℤ (c.t i) := by
  cases i with
  | none => rw [c.bound]; exact isIntegral_natCast (R := ℤ) _
  | some i => exact c.integral _

lemma song_norm (x) : ‖play c.t x‖ = Real.sqrt v.val ^ weight x := by
  induction x using Multiset.induction with
  | empty => simp [weight]
  | cons i x ih =>
    rw [← Multiset.singleton_add, play_add, norm_mul, play_singleton, c.key_norm, ih]
    simp [weight, pow_add]

lemma balanced (x y) (h : (x, y) ∈ c.key) : weight x = weight y := by
  apply (pow_right_strictMono₀ (gt (v := v))).injective
  dsimp only
  rw [← c.song_norm, ← c.song_norm]
  exact congrArg _ h

lemma partner (i : Fin (2 * A.dim)) :
    ∃ j : Fin (2 * A.dim), c.t (some i) * c.t (some j) = c.t none := by
  obtain ⟨P, e⟩ := c.rational
  have h := form_root c.t i
  have h' : (form c.t).IsRoot (conj (c.t (some i))) := by
    rw [e, IsRoot, eval_map] at h ⊢
    let f := (starRingEnd ℂ).toRatAlgHom
    change aeval (f _) P = 0
    rw [aeval_algHom_apply, show aeval (c.t (some i)) P = 0 from h, map_zero]
  obtain ⟨j, hj⟩ := (form_root_iff ..).mp h'
  exact ⟨j, by rw [hj, conjugate_product v (c.norm _), c.bound]⟩

structure Echo (p : Nat.Primes) where
  S : Subring ℂ
  f : S →+* k(p)
  w : Key (2 * A.dim) → S
  lift : S.subtype ∘ w = c.t
  audible : form (f ∘ w) = A.shortPoly p (ratPlace v).arithFrob

lemma echo_exists {p} (ne : p ≠ v) : Nonempty (c.Echo p) := by
  obtain ⟨S, f, w, h, q⟩ := c.reduction p ne
  exact ⟨S, f, w, h, q⟩

variable {c} {p : Nat.Primes} (e : c.Echo p)

namespace Echo

def note := e.f ∘ e.w

lemma shape : form e.note = A.shortPoly p (ratPlace v).arithFrob := e.audible

lemma depth : e.note none = v.val := by
  have : e.w none = v.val := Subtype.ext (by simpa using (congrFun e.lift none).trans c.bound)
  rw [note, comp_apply, this, map_natCast]

lemma lift_play (x) : (play e.w x).val = play c.t x := by
  rw [←e.lift, play_map]
  rfl

lemma on_key : c.key ⊆ scale e.note := by
  rintro ⟨x, y⟩ h
  exact scale_map e.f _ (show play e.w x = play e.w y from Subtype.ext (by
    rw [lift_play, lift_play]
    exact h))

lemma audible_root (i : Fin (2 * A.dim)) :
    (A.shortPoly p (ratPlace v).arithFrob).IsRoot (e.note (some i)) := by
  rw [←e.shape]; exact form_root _ _

end Echo
end Chime

end Billow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
