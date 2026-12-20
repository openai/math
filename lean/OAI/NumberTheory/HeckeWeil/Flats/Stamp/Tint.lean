module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Display

/-!
# Extracting the ternary stencil of a display
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter
open scoped Classical

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

lemma tiny {n : ℕ} {x : ℚ} (h : Coeff n x) : ShortEntry n x := by
  obtain ⟨a, rfl⟩ := h.whole
  intro _
  refine ⟨isIntegral_intCast _, fun σ => ?_⟩
  rw [map_intCast, Complex.norm_intCast, Real.rpow_natCast]
  exact_mod_cast h.bound

lemma CaseOK.tint {k z : ℕ} {u : ℝ} {P : Set ℚ} [Finite P]
    {w : Pins r.width → ℚ}
    (h : CaseOK M k z u P (Raw.of r.layout w).obj) :
    ∃ T : (M.S → P) → Term M r,
      (∀ j, M.Allow k z u (T j).width) ∧
      ∀ y : Pins r.width → ℚ, (∀ j, y ⬝ᵥ (T j).core = 0) → y ⬝ᵥ w = 0 := by
  let := Fintype.ofFinite P
  obtain ⟨q, t, e, b, d⟩ := h
  rcases Raw.obj_eq.mp e.symm with iso | zz
  swap
  · exact ⟨fun _ => ⟨q, fun _ _ _ => 0, fun _ _ _ _ _ _ _ => rfl⟩, fun _ => b,
      fun y _ => by rw [show w = 0 from zz.1, dotProduct_zero]⟩
  obtain ⟨c, f, fmem, locality, E⟩ := d.iso iso
  let T (j : M.S → P) : Term M r := {
    width := q
    sign s x y := if (j s).val = f s x y then 1 else 0
    local_sign s _ _ _ _ hx hy := by rw [locality _ _ _ _ _ hx hy]
  }
  let g (j : M.S → P) := ∏ s, (j s).val
  have series (x) : w x = c * ∑ j, g j * (T j).core x := by
    refine (E x).trans (congrArg _ ?_)
    simp only [T, Term.core, Finset.mul_sum]
    change _ = ∑ j : M.S → P, ∑ i : Stock q, g j * ∏ s,
      ((if (j s).val = f s x i then 1 else 0 : SignType) : ℚ)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    let j₀ (s) : P := ⟨_, fmem s x y⟩
    rw [Fintype.sum_eq_single j₀]
    · simp [g, j₀]
    · intro j ne
      obtain ⟨s, hs⟩ := Function.ne_iff.mp ne
      rw [Finset.prod_eq_zero (Finset.mem_univ s), mul_zero]
      have : (j s).val ≠ f s x y := fun e => hs (Subtype.ext e)
      simp [this]
  refine ⟨T, fun _ => b, fun y hy => ?_⟩
  have eq : w = c • ∑ j, g j • (T j).core := by
    ext; simp [series]
  simp [eq, dotProduct_smul, dotProduct_sum, hy]

open scoped Pointwise

lemma count_palette {P : Set ℚ} (h : P.Finite) (n : ℕ) :
    (P ^ n).Finite ∧ Nat.card ↥(P ^ n) ≤ (n + 1) ^ Nat.card P := by
  let : Fintype P := h.fintype
  have all m (x : ℚ) (hx : x ∈ P ^ m) :
      ∃ f : P → ℕ, (∀ i, f i ≤ m) ∧ (∏ i : P, i.val ^ f i) = x := by
    induction m generalizing x with
    | zero =>
      rw [pow_zero] at hx
      have : x = 1 := hx
      exact ⟨0, fun _ => Nat.le_refl _, by simp [this]⟩
    | succ m ih =>
      rw [pow_succ] at hx
      obtain ⟨x, hx, y, hy, rfl⟩ := hx
      let i : P := ⟨y, hy⟩
      obtain ⟨f, b, e⟩ := ih x hx
      refine ⟨fun j => f j + if j = i then 1 else 0, fun j =>
        Nat.add_le_add (b j) (by split <;> simp), ?_⟩
      simp only [pow_add, Finset.prod_mul_distrib, e]; simp [pow_ite, i]
  choose f b e using fun x : ↥(P ^ n) => all n _ x.prop
  let g x i : Fin (n + 1) := ⟨f x i, Nat.lt_succ_of_le (b x i)⟩
  let j (c : P → Fin (n + 1)) := ∏ i : P, i.val ^ (c i).val
  have inj : Function.Injective g := fun _ _ h => Subtype.ext
    ((e _).symm.trans ((congrArg j h).trans (e _)))
  refine ⟨Finite.of_injective g inj, (Nat.card_le_card_of_injective g inj).trans ?_⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]

lemma grow (K d : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (n + 1) ^ d ≤ 2 ^ n := by
  let c : ℝ := 2 * K
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul c
  rw [mul_zero] at t
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with n h
  dsimp [c] at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ] at h
  exact_mod_cast (show (K : ℝ) * (↑(n + 1) : ℝ) ^ d ≤ 2 ^ n by linarith)

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
