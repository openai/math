module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BridgeAPI
import Mathlib.Algebra.Order.BigOperators.Expect

/-! ## Finite averages and Poincaré constants -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander
open Finset


def av {X : Type} [Finite X] (f : X → ℝ) : ℝ :=
  letI := Fintype.ofFinite X
  (∑ x, f x) / Fintype.card X

section
open scoped BigOperators

private theorem av_eq {X : Type} [Fintype X] (f : X → ℝ) :
    av f = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card, av]
  congr 1 <;> congr!

theorem sum_eq {X : Type} [Fintype X] (f : X → ℝ) :
    ∑ x, f x = Fintype.card X * av f := by
  rw [av_eq, Fintype.card_mul_expect]

variable {X Y : Type} [Finite X] [Finite Y] {f g : X → ℝ}

theorem av_mono (h : ∀ x, f x ≤ g x) : av f ≤ av g := by
  let := Fintype.ofFinite X
  rw [av_eq, av_eq]
  exact expect_le_expect fun _ _ => h _

theorem av_congr (h : ∀ x, f x = g x) : av f = av g := congrArg _ (funext h)

theorem av_eq_of_le (h : ∀ x, f x ≤ g x) (e : av g ≤ av f) (x : X) :
    f x = g x := by
  refine (h x).eq_or_lt.resolve_right fun hx => e.not_gt ?_
  let := Fintype.ofFinite X
  rw [av_eq, av_eq]
  exact expect_lt_expect (fun _ _ => h _) ⟨x, mem_univ _, hx⟩

@[simp] theorem av_const [Nonempty X] (r : ℝ) : (av fun _ : X => r) = r := by
  let := Fintype.ofFinite X
  rw [av_eq, Fintype.expect_const]

theorem av_le [Nonempty X] {r : ℝ} (h : ∀ x, f x ≤ r) :
    av f ≤ r := (av_mono h).trans_eq (av_const _)

theorem le_av [Nonempty X] {r : ℝ} (h : ∀ x, r ≤ f x) :
    r ≤ av f := (av_const _).symm.trans_le (av_mono h)

theorem av_exists [Nonempty X] (f : X → ℝ) : ∃ x, f x ≤ av f := by
  let := Fintype.ofFinite X
  rw [av_eq]
  obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty
    (le_refl (𝔼 x : X, f x))
  exact ⟨x, hx⟩

theorem av_add (f g : X → ℝ) : (av fun x => f x + g x) = av f + av g := by
  let := Fintype.ofFinite X
  rw [av_eq, av_eq, av_eq, expect_add_distrib]

theorem av_mul (r : ℝ) (f : X → ℝ) : (av fun x => r * f x) = r * av f := by
  let := Fintype.ofFinite X
  rw [av_eq, av_eq, mul_expect]

theorem av_sum {I : Type} [Fintype I] (f : X → I → ℝ) :
    (av fun x => ∑ i, f x i) = ∑ i, av fun x => f x i := by
  let := Fintype.ofFinite X
  simp only [av_eq, expect_sum_comm]

theorem av_comm (f : X → Y → ℝ) :
    (av fun x => av fun y => f x y) = av fun y => av fun x => f x y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [av_eq]
  exact expect_comm ..

theorem av_equiv (e : X ≃ Y) {g : Y → ℝ} (h : ∀ x, f x = g (e x)) :
    av f = av g := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [av_eq, av_eq]
  exact Fintype.expect_equiv e _ _ h

theorem av_map (e : X ≃ Y) (f : Y → ℝ) :
    (av fun x => f (e x)) = av f := av_equiv e fun _ => rfl

theorem av_add_left [AddGroup X] (x : X) (f : X → ℝ) :
    (av fun y => f (x + y)) = av f := av_map (Equiv.addLeft x) _

theorem av_add_right [AddGroup X] (x : X) (f : X → ℝ) :
    (av fun y => f (y + x)) = av f := av_map (Equiv.addRight x) _

theorem av_prod (f : X × Y → ℝ) :
    av f = av fun x => av fun y => f (x,y) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [av_eq]
  simpa only [univ_product_univ] using expect_product univ univ f

theorem av_eval [Nonempty Y] (i : X) (f : Y → ℝ) :
    (av fun g : X → Y => f (g i)) = av f := by
  classical
  refine (av_map (Equiv.piSplitAt i (fun _ => Y)) (fun p => f p.1)).trans ?_
  rw [av_prod]
  simp only [av_const]

theorem av_bool (f : Bool → ℝ) :
    av f = (f true + f false) / 2 := by
  rw [av_eq, Fintype.expect_eq_sum_div_card]
  simp

theorem continuous_av {M : Type} [TopologicalSpace M] {f : M → X → ℝ}
    (hf : ∀ x, Continuous fun a => f a x) : Continuous fun a => av (f a) := by
  unfold av
  exact (continuous_finsetSum _ fun x _ => hf x).div_const _

end

variable {V A : Type} [Finite V] [Finite A]

def total (d : V → V → ℝ) : ℝ := av fun x => av fun y => d x y ^ 2

def edge (g : A → Equiv.Perm V) (d : V → V → ℝ) : ℝ :=
  av fun x => av fun a => d x (g a x) ^ 2

/-- Poincaré inequality for squared distances. The graph is given by
its labelled directed moves, each label acting by a permutation. -/
def PI (g : A → Equiv.Perm V) (K : ℝ) : Prop :=
  ∀ d : V → V → ℝ, Allowed d → total d ≤ K * edge g d

theorem edge_nonneg [Nonempty V] [Nonempty A]
    (g : A → Equiv.Perm V) (d : V → V → ℝ) : 0 ≤ edge g d :=
  le_av fun _ => le_av fun _ => sq_nonneg _

variable {g : A → Equiv.Perm V} {K K' : ℝ}

theorem PI.mono [Nonempty V] [Nonempty A] (h : PI g K) (hK : K ≤ K') : PI g K' :=
  fun d hd => (h d hd).trans (mul_le_mul_of_nonneg_right hK (edge_nonneg ..))

theorem equiv_card {V W : Type} [Finite V] [Finite W] (h : Nat.card V = Nat.card W) :
    Nonempty (V ≃ W) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact ⟨Fintype.equivOfCardEq h⟩

theorem PI.repeat_degree (h : PI g K) {B : Type} [Finite B] [Nonempty B]
    (hB : Nat.card A ∣ Nat.card B) :
    ∃ g' : B → Equiv.Perm V, PI g' K := by
  obtain ⟨n, hn⟩ := hB
  obtain ⟨e⟩ : Nonempty (B ≃ A × Fin n) := equiv_card (by rw [hn, Nat.card_prod, Nat.card_fin])
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  have : Nonempty (Fin n) := ⟨(e b).2⟩
  refine ⟨fun a => g (e a).1, fun d hd => (h d hd).trans_eq ?_⟩
  refine congrArg _ (av_congr fun x => ?_)
  symm
  rw [av_map e (fun a => d x (g a.1 x) ^ 2), av_prod]
  simp only [av_const]

theorem PI.rename (h : PI g K) {W : Type} [Finite W] (hW : Nat.card V = Nat.card W) :
    ∃ g' : A → Equiv.Perm W, PI g' K := by
  obtain ⟨e⟩ := equiv_card hW
  refine ⟨fun a => e.symm.trans ((g a).trans e), fun d hd =>
    le_trans (le_of_eq ?_) ((h _ (hd.pull e)).trans_eq ?_)⟩
  · symm
    exact av_equiv e fun _ => av_equiv e fun _ => rfl
  · refine congrArg _ (av_equiv e fun x => av_congr fun a => ?_)
    simp

theorem pi_trivial [Unique V] [Nonempty A] (g : A → Equiv.Perm V) (K : ℝ) :
    PI g K := by
  intro d hd
  have h (x y : V) : d x y = 0 := by rw [Subsingleton.elim y x, hd.self]
  simp [total, edge, h]

-- Revert to sums (discarding normalization by the number of edges per vertex).
theorem PI.sums {V A : Type} [Fintype V] [Fintype A] [Nonempty V] [Nonempty A]
    {g : A → Equiv.Perm V} (h : PI g K) (hK : 0 ≤ K)
    (d : V → V → ℝ) (hd : Allowed d) :
    (∑ x, ∑ y, d x y ^ 2) ≤ K * Nat.card V * ∑ a, ∑ x, d x (g a x) ^ 2 := by
  simp_rw [sum_eq]
  rw [Nat.card_eq_fintype_card, av_mul, av_mul, av_comm (X := A)]
  have he := edge_nonneg g d
  have hA : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hp : total d ≤ Fintype.card A * (K * edge g d) :=
    (h d hd).trans (le_mul_of_one_le_left (mul_nonneg hK he) hA)
  calc
    _ ≤ Fintype.card V * (Fintype.card V * (Fintype.card A * (K * edge g d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by unfold edge; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander
