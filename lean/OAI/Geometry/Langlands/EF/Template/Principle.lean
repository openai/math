module

public import OAI.Geometry.Langlands.EF.Template.Cover
public import OAI.NumberTheory.Langlands.Tensor.Modular
import OAI.Geometry.Langlands.EF.Template.Unroll
import OAI.Geometry.Langlands.EF.Template.Trim
import OAI.NumberTheory.Langlands.Tensor.Modular.Boolean

/-!
# Packet template principle

Unroll soft modular comparison for stretched cable widths, regroup by
offer choices in the power, and use the digit-packing lemma of `Trim`.
This completes the template-principle reduction.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Template

open NumberTheory.Langlands

open Unroll Filter
open Tensor (tpow)
open Tensor.Modular (SoftRank arch_rat denom_rat)

private theorem error (m : ℕ) {q : ℚ} (h : Tensor.Modular.Error q (-↑m)) :
    ∃ z : ℤ, |q - 2 ^ m * z| ≤ (2 : ℚ) ^ (-↑m : ℤ) := by
  have cast : (-↑m : ℝ) = ↑(-↑m : ℤ) := by simp
  rw [cast] at h
  obtain ⟨y, e, a⟩ := h
  rw [denom_rat, Int.floor_intCast, zpow_neg, zpow_natCast] at e
  obtain ⟨z, r⟩ := e
  refine ⟨z, ?_⟩
  rw [r, mul_inv_cancel_left₀ (by positivity)]
  rw [arch_rat, Real.rpow_intCast] at a
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_zpow, Rat.cast_ofNat]
  exact a

private theorem few {ι I : Type} [Finite ι] [Finite I] {m N K : ℕ} (hk : 0 < K)
    (hm : m = K * (1 + Nat.card I)) (h : Tensor.Modular.Fits ι ↑N) :
    Nat.card (ι × (Fin N → I)) ≤ 2 ^ (m * N / K) := by
  unfold Tensor.Modular.Fits at h
  rw [Real.rpow_natCast] at h
  have h' : Nat.card ι ≤ 2 ^ N := by exact_mod_cast h
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, hm, mul_assoc, Nat.mul_div_cancel_left _ hk,
    add_mul, one_mul, pow_add, pow_mul]
  exact Nat.mul_le_mul h' (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)

variable {V D S I : Type}
variable [Finite D] [Finite S] {p : D → Bool → V} {q : S → Bool → V}
variable {m N : ℕ} {x x' : D → ℕ} {y : I → S → ℕ}

section
variable [Fintype V] [Nonempty V] [Finite I]

private def snap (a : ℚ) : ℤ := if a = 0 then 0 else 1

private theorem cut
    (d : Pegs x' → Fin N → Pegs (stretch m x))
    (hd : ∀ v a a', Agree p v a a' →
      ((pegsFormat p (stretch m x)).pow N).eqAt v (d a) (d a'))
    (g : Tensor.Gates ((taggedFormat m y q).pow N) ((pegsFormat p (stretch m x)).pow N) ℚ)
    (hg : g.Boolean) :
    ∃ t : ∀ f : Fin N → I, Gates p q x' (width m y f),
      ∀ a, g.apply (tpow (tagged m y) N) (d a) = ∑ᶠ f, ((t f).value a : ℚ) := by
  let t (f : Fin N → I) : Gates p q x' (width m y f) :=
    { table := fun v a b => snap (g v (d a) (supply m y ⟨f, b⟩))
      bound := by intros; unfold snap; split <;> simp
      agree := fun h h' => congrArg snap (g.respects (hd _ _ _ h) (supply_eqAt m y q f h')) }
  refine ⟨t, fun a => ?_⟩
  rw [Tensor.Gates.apply, supply_sum]
  apply finsum_congr
  intro f
  let := Fintype.ofFinite (Strings (width m y f))
  rw [Gates.value, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Int.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Tensor.Gates.coeff, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Int.cast_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  dsimp only [t]
  rcases hg v (d a) (supply m y ⟨f, paired b⟩) with h|h <;> simp [h, snap]

private theorem sketch {P K : ℕ} (hk : 0 < K)
    (hm : m = K * (1 + Nat.card I))
    (hx : ∀ e, x' e ≤ m * N * x e)
    (h : SoftRank ((pegsFormat p (stretch m x)).pow N)
      (tpow (fun z => (wireId z : ℚ)) N) ((taggedFormat m y q).pow N)
      (tpow (tagged m y) N) (-↑(P * (m * N))) N) :
    Nonempty (Sketch p q x' y (m * N) P K) := by
  obtain ⟨d, dw, da⟩ := demand p hx
  obtain ⟨_, ⟨ι, _, g, z, hf, hg, rfl⟩, he⟩ := h
  choose t ht using fun i => cut d da (g i) (hg i)
  refine ⟨{
    Index := ι × (Fin N → I)
    few := few hk hm hf
    choice := fun w => repeatChoice m w.2
    coeff := fun w => z w.1
    gates := fun w => t w.1 w.2
    approx := fun a => ?_ }⟩
  specialize he (d a)
  let := Fintype.ofFinite (Fin N → I)
  rw [dw, Finset.sum_apply] at he
  simp only [Pi.smul_apply, smul_eq_mul, ht, finsum_eq_sum_of_fintype, Finset.mul_sum] at he
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  exact error _ he

end

variable {Has : (X : Type) → (X → X → ℝ) → Prop}

private theorem slength (d : V → V → ℝ) :
    length p (stretch m x) d = m * length p x d := by
  let := Fintype.ofFinite D
  simp [length, finsum_eq_sum_of_fintype, Finset.mul_sum, stretch, mul_assoc]

private theorem scale (h : LengthTest p q Has x y) (m : ℕ) :
    LengthTest p q Has (stretch m x) (fun i => stretch m (y i)) := by
  intro d hd
  obtain ⟨i, hi⟩ := h d hd
  refine ⟨i, ?_⟩
  rw [slength, slength]
  exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)

private theorem total {n : ℕ} (hx : ∀ e, x' e ≤ n * x e) :
    (∑ᶠ e, x' e) ≤ (∑ᶠ e, x e) * n := by
  let := Fintype.ofFinite D
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hx i

/-- Modular comparison over the rationals for all cable-cover tests
implies the packet principle. -/
public theorem principle
    (h : CoverPrinciple Has (fun V x y => ∀ [Finite V] [Nonempty V], Tensor.Modular x y)) :
    TemplatePrinciple Has := by
  intro V D S I _ _ _ _ _ p q L ne link x y l U u P K hp hk
  have : Nonempty V := by obtain ⟨e, _⟩ := ne; exact ⟨q e true⟩
  let := Fintype.ofFinite V
  let m := K * (1 + Nat.card I)
  have pm : 0 < m := by unfold m; positivity
  have hm : Tensor.Modular (cable p (stretch m x)) (∑ᶠ i, cable q (stretch m (y i))) :=
    h p q _ _ (scale l m)
  rw [sum_cable, cable] at hm
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Tensor.Modular.relation hm |>.soft
    (P * m) (by positivity) 1 zero_lt_one)
  refine ⟨m * (b + 2), by positivity, ?_⟩
  rintro _ hn ⟨k, rfl⟩
  rw [mul_assoc]
  let N := (b + 2) * k
  have big : b + 2 ≤ N :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hn)
  have bound : 2 ≤ m * N :=
    le_trans (by omega : 2 ≤ N) (Nat.le_mul_of_pos_left _ pm)
  specialize hb N (by omega)
  rw [one_mul, show -(P * (m : ℝ)) * N = -↑(P * (m * N)) by push_cast; ring] at hb
  intro x' hx
  obtain ⟨s⟩ := sketch hk rfl hx hb
  exact s.resolve ne link u bound hp _ (total hx)

end OAI.Geometry.Langlands.EF.Template
