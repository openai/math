module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Luff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof

/-!
# Integral parity vectors

The alternating pairing and the primitive Betti cycle y on each
parity. We record elementary lemmas also valid with coefficients
(except where 2-torsion is an issue).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

variable {R : Type*} [CommRing R] (E : EC ℚ) (x y z : E.cofShape → R)

/-- The alternating pairing, with coefficients. -/
def brace : R := x ⬝ᵥ ((E.luff.castInt R) *ᵥ y)

lemma brace_add_left : E.brace (x + y) z = E.brace x z + E.brace y z := by
  simp [brace]

lemma brace_add_right : E.brace x (y + z) = E.brace x y + E.brace x z := by
  simp [brace, mulVec_add]

lemma brace_smul_left (r : R) : E.brace (r • x) y = r * E.brace x y := by
  simp [brace]

lemma brace_smul_right (r : R) : E.brace x (r • y) = r * E.brace x y := by
  simp [brace, mulVec_smul]

lemma brace_int (v w : E.cofShape → ℤ) :
    E.brace v w = v ⬝ᵥ (E.luff *ᵥ w) := by
  rw [brace, show E.luff.castInt ℤ = E.luff by ext; simp]

lemma map_brace {S : Type*} [CommRing S] (f : R →+* S) :
    f (E.brace x y) = E.brace (f ∘ x) (f ∘ y) := by
  simp [brace, dotProduct, mulVec, map_sum]

lemma brace_cast (S : Type*) [CommRing S] (v w : E.cofShape → ℤ) :
    ((E.brace v w : ℤ) : S) = E.brace (fun i => (v i : S)) (fun i => (w i : S)) :=
  E.map_brace v w (Int.castRingHom S)

lemma luff_reverse_entry (i j : E.cofShape) :
    E.luff j i = - E.luff i j :=
  congrArg (fun M => M i j) E.luff_transpose

lemma luff_diag_entry (i : E.cofShape) :
    E.luff i i = 0 := by
  have := E.luff_reverse_entry i i
  omega

lemma brace_formula (f : Fin 2 ≃ E.cofShape) :
    E.brace x y = E.luff (f 0) (f 1) * (x (f 0) * y (f 1) - x (f 1) * y (f 0)) := by
  simp only [brace, dotProduct, mulVec, ← f.sum_comp, Fin.sum_univ_two]
  simp [E.luff_diag_entry, E.luff_reverse_entry (f 0) (f 1)]
  ring

lemma card_shape : Fintype.card E.cofShape = 2 := E.card_cof

@[simp] lemma brace_self : E.brace x x = 0 := by
  rw [E.brace_formula _ _ (Fintype.equivFinOfCardEq E.card_shape).symm]
  ring

lemma brace_comm : E.brace x y = -E.brace y x := by
  simp only [E.brace_formula _ _ (Fintype.equivFinOfCardEq E.card_shape).symm]
  ring

lemma brace_triangle :
    E.brace x y • z = E.brace z y • x + E.brace x z • y := by
  let f := (Fintype.equivFinOfCardEq E.card_shape).symm
  simp only [E.brace_formula _ _ f]
  funext i
  obtain ⟨i,rfl⟩ := f.surjective i
  fin_cases i <;> simp <;> ring

lemma brace_action (M : Matrix E.cofShape E.cofShape R) (c : R)
    (h : Mᵀ * E.luff.castInt R * M = c • E.luff.castInt R) :
    E.brace (M *ᵥ x) (M *ᵥ y) = c * E.brace x y := by
  rw [brace, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h,
    smul_mulVec, dotProduct_smul, smul_eq_mul, brace]

lemma brace_conj :
    E.brace (E.cof.conj.castInt R *ᵥ x) (E.cof.conj.castInt R *ᵥ y) = -E.brace x y := by
  rw [← neg_one_mul]
  apply E.brace_action
  simpa using congrArg (Matrix.castInt (R := R)) E.luff_conj

lemma brace_int_conj (v w : E.cofShape → ℤ) :
    E.brace (E.cof.conj *ᵥ v) (E.cof.conj *ᵥ w) = -E.brace v w := by
  convert E.brace_conj v w using 1
  rw [show E.cof.conj.castInt ℤ = E.cof.conj by ext; simp]

structure Vane (e : ℤ) (v : E.cofShape → ℤ) : Prop where
  sign : e = 1 ∨ e = -1
  conj : E.cof.conj *ᵥ v = e • v
  prim : ∃ w, w ⬝ᵥ v = 1

namespace Vane

variable {E} {e : ℤ} {v : E.cofShape → ℤ} (h : E.Vane e v)

include h

lemma ne_zero : v ≠ 0 := by
  intro he
  obtain ⟨_, hw⟩ := h.prim
  simp [he] at hw

lemma pair : ∃ w, E.brace v w = 1 := by
  obtain ⟨w, hw⟩ := h.prim
  refine ⟨-(E.luff *ᵥ w), ?_⟩
  rw [brace_int, mulVec_neg, mulVec_mulVec, E.luff_mul_self, neg_mulVec, one_mulVec,
    neg_neg, dotProduct_comm, hw]

lemma cast (S : Type*) [CommRing S] :
    E.cof.conj.castInt S *ᵥ (fun i => (v i : S)) = (e : S) • (fun i => (v i : S)) := by
  funext i
  simpa [mulVec, dotProduct] using
    congrArg (fun a : E.cofShape → ℤ => (a i : S)) h.conj

lemma pair_cast (S : Type*) [CommRing S] :
    ∃ t : E.cofShape → S, E.brace (fun i => (v i : S)) t = 1 := by
  obtain ⟨t, ht⟩ := h.pair
  exact ⟨fun i => (t i : S), by rw [← brace_cast, ht, Int.cast_one]⟩

lemma ker {x : E.cofShape → R} :
    E.brace (fun i => (v i : R)) x = 0 ↔ ∃ r : R, x = r • (fun i => (v i : R)) := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := h.pair_cast R
    refine ⟨E.brace x t, ?_⟩
    simpa [ht,hx] using E.brace_triangle (fun i => (v i : R)) t x
  · rintro ⟨_, rfl⟩
    rw [brace_smul_right, brace_self, mul_zero]

lemma spans (h2 : IsRegular (2 : R)) {x : E.cofShape → R}
    (hx : E.cof.conj.castInt R *ᵥ x = (e : R) • x) :
    ∃ r : R, x = r • (fun i => (v i : R)) := by
  apply h.ker.mp
  have he : (e : R) * (e : R) = 1 := by rcases h.sign with a|a <;> simp [a]
  apply h2.1
  have g := E.brace_conj (fun i => (v i : R)) x
  erw [h.cast R, hx, brace_smul_left, brace_smul_right, ← mul_assoc, he, one_mul] at g
  dsimp
  rw [two_mul, mul_zero]
  exact add_eq_zero_iff_eq_neg.mpr g

lemma injective (S : Type*) [CommRing S] :
    Function.Injective fun r : S => r • (fun i => (v i : S)) := by
  obtain ⟨t, ht⟩ := h.pair_cast S
  intro a b hab
  simpa only [brace_smul_left, ht, mul_one] using congrArg (fun x => E.brace x t) hab

lemma cast_ne_zero (S : Type*) [CommRing S] [Nontrivial S] :
    (fun i => (v i : S)) ≠ 0 :=
  fun he => zero_ne_one (α := S) (h.injective S (by simp [he]))

end Vane

private lemma exists_nonzero {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ v : E.cofShape → ℤ, v ≠ 0 ∧ E.cof.conj *ᵥ v = e • v := by
  by_contra! hh
  have sq : e * e = 1 := by rcases he with h|h <;> simp [h]
  have hall (a : E.cofShape → ℤ) : E.cof.conj *ᵥ a = (-e) • a := by
    rw [neg_smul, ← add_eq_zero_iff_eq_neg]
    by_contra ne
    apply hh _ ne
    rw [mulVec_add, mulVec_mulVec, E.cof.conj_mul_conj, one_mulVec, mulVec_smul, smul_add,
      smul_smul, sq, one_smul, add_comm]
  have hb (a b : E.cofShape → ℤ) : E.brace a b = 0 := by
    have g := E.brace_int_conj a b
    erw [hall, hall, brace_smul_left, brace_smul_right, ← mul_assoc, neg_mul_neg, sq,
      one_mul] at g
    omega
  let i := (Fintype.equivFinOfCardEq E.card_shape).symm 0
  have g := hb (Pi.single i 1) (E.luff *ᵥ Pi.single i 1)
  rw [brace_int, mulVec_mulVec, E.luff_mul_self] at g
  simp at g

open Submodule.IsPrincipal in
lemma exists_vane {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ v, E.Vane e v := by
  obtain ⟨u, hu, hc⟩ := E.exists_nonzero he
  let f : (E.cofShape → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := (· ⬝ᵥ u)
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  let g := generator (LinearMap.range f)
  obtain ⟨w, hw⟩ := generator_mem (LinearMap.range f)
  change w ⬝ᵥ u = g at hw
  have hx (i : E.cofShape) : ∃ a : ℤ, u i = a • g :=
    (mem_iff_eq_smul_generator _).mp ⟨Pi.single i 1, by simp [f]⟩
  choose v hv using hx
  have h : u = g • v := funext fun i => (hv i).trans (mul_comm _ _)
  have hg : g ≠ 0 := fun h0 => hu (by rw [h, h0, zero_smul])
  refine ⟨v, he, ?_, w, ?_⟩
  · apply smul_right_injective _ hg
    dsimp
    rw [← mulVec_smul, smul_comm g e]
    rwa [← h]
  · apply mul_left_cancel₀ hg
    rw [mul_one]
    rwa [h, dotProduct_smul] at hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
