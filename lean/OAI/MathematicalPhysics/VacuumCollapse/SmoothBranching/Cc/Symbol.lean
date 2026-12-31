module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Mask

/-!
# Poles and covariance of the symbol

This file addresses general issues for the quartic
calculation of Cc4.

## Pole formula

The write calculation needs an exact formula for those terms
involving a triple denominator. Also, when approaching special
configurations we will track the leading pole, both for the
logic kernel and for a subsidiary *cubic* kernel.

For output at an arbitrary label set `S` of size at least
three, any term with a child of size `#S-1` must be binary,
with the other child a leaf. We call ensuring that child
is present **pole selection**, and call the rest of the
source the **regular part** (relative to these denominators).
We expand the selected part explicitly, using a binary
operation `binary` and output on all-but-one subsets.
Then we deduce:

* For four labels, an expansion of the write kernel itself,
  which by definition takes only terms with a triple child.
* A limit theorem, assuming convergence and nonvanishing of
  all denominators up to size `#S-2`, and known asymptotics
  of denominators of size `#S-1`.

## Slot changes

Also included: compatibility of output with changes of label
set; some lemmas on multilinearity (for identities extended
from real to complex columns).

## Covariance

We derive the transformation law for ordinary resonant
output, under an equation-level covariance hypothesis.
Then we use this and the expansion of the write kernel to
deduce a transformation law for the latter as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc

set_option autoImplicit false

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology

variable {α I : Type} {n : ℕ}

attribute [local irreducible] slotRoll parts

/-! ## Binary operation -/

abbrev JetTable (I : Type) := Table (JetIx I) I ℝ

local notation "Col" I:arg => (I → ℂ)

section
variable [Fintype I] (T : JetTable I)

/-- One ordering. -/
def halfBin (ζ ξ : V 4) : Col I →ₗ[ℂ] Col I →ₗ[ℂ] Col I := by
  refine LinearMap.mk₂ ℂ (fun x y j =>
    ∑ i, tick T 2 i j * (fourier ζ x (i 0) * fourier ξ y (i 1))) ?_ ?_ ?_ ?_
  · intro x x' y; funext j
    simp only [Pi.add_apply, fourier, mul_add, add_mul, sum_add_distrib]
  · intro c x y; funext j
    simp only [Pi.smul_apply, fourier, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  · intro x y y'; funext j
    simp only [Pi.add_apply, fourier, mul_add, sum_add_distrib]
  · intro c x y; funext j
    simp only [Pi.smul_apply, fourier, mul_smul_comm, ← Finset.smul_sum]

/-- Sum of both orderings of the binary interaction. -/
def binary (ζ ξ : V 4) : Col I →ₗ[ℂ] Col I →ₗ[ℂ] Col I :=
  halfBin T ζ ξ + (halfBin T ξ ζ).flip

theorem binary_def (ζ ξ : V 4) (x y : Col I) :
    binary T ζ ξ x y = halfBin T ζ ξ x y + halfBin T ξ ζ y x := rfl

theorem binary_comm (ζ ξ : V 4) (x y : Col I) :
    binary T ζ ξ x y = binary T ξ ζ y x := add_comm _ _

end

/-! ## Combinatorics of the pole terms -/

variable {S : Finset α} {a : α}

section
variable [DecidableEq α]

/-- A child occupies the set complementary to a leaf. -/
def Tip (S : Finset α) (a : α) (p : Fin n → Finset α) : Prop :=
  ∃ l, p l = S \ {a}

theorem comp_card (ha : a ∈ S) : (S \ {a}).card + 1 = S.card :=
  (card_singleton a) ▸ card_sdiff_add_card_eq_card (singleton_subset_iff.mpr ha)

theorem Tip.two {p : Fin n → Finset α} (h : Tip S a p) (hp : IsPart S p)
    (ha : a ∈ S) (hn : 2 ≤ n) : n = 2 := by
  obtain ⟨l, e⟩ := h
  have := hp.card_add_le l
  rw [e] at this
  have := comp_card ha
  omega

theorem Tip.binary {p : Fin 2 → Finset α} (h : Tip S a p) (hp : IsPart S p)
    (ha : a ∈ S) :
    p = ![{a}, S \ {a}] ∨ p = ![S \ {a}, {a}] := by
  have ht := hp.total
  rw [Fin.sum_univ_two, ← val_sdiff_add (singleton_subset_iff.mpr ha)] at ht
  obtain ⟨l, e⟩ := h
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
  · rw [e] at ht
    have h1 := Finset.val_injective (add_left_cancel ht)
    right; funext j; fin_cases j
    · exact e
    · exact h1
  · rw [e, add_comm] at ht
    have h0 := Finset.val_injective (add_left_cancel ht)
    left; funext j; fin_cases j
    · exact h0
    · exact e

theorem Tip.unique {b : α} {p : Fin n → Finset α} (h : Tip S a p)
    (h' : Tip S b p) (hp : IsPart S p)
    (ha : a ∈ S) (hb : b ∈ S) (hS : 3 ≤ S.card) (hn : 2 ≤ n) :
    a = b := by
  obtain rfl := h.two hp ha hn
  obtain ⟨l, e⟩ := h'
  have ene : ({a} : Finset α) ≠ S \ {b} := by
    intro e
    have := comp_card hb
    rw [← e, card_singleton] at this
    omega
  have he : S \ {a} = S \ {b} := by
    rcases h.binary hp ha with rfl | rfl
    · fin_cases l
      · exact (ene e).elim
      · exact e
    · fin_cases l
      · exact e
      · exact (ene e).elim
  by_contra hne
  have : a ∈ S \ {b} := mem_sdiff.mpr ⟨ha, mt mem_singleton.mp hne⟩
  rw [← he] at this
  simp at this

/-- On a pair every partition of length at least two has
a child on the complementary singleton. -/
theorem IsPart.tip_pair {p : Fin n → Finset α} (hp : IsPart S p)
    (ha : a ∈ S) (hS : S.card = 2) (hn : 2 ≤ n) :
    Tip S a p := by
  have hc : (S \ {a}).card = 1 := by have := comp_card ha; omega
  obtain ⟨b, eb⟩ := card_eq_one.mp hc
  have hb := sdiff_subset (t := ({a} : Finset α)) (s := S)
  rw [eb] at hb
  obtain ⟨l, hl, _⟩ := hp.existsUnique (singleton_subset_iff.mp hb)
  refine ⟨l, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact eb.symm ▸ singleton_subset_iff.mpr hl
  · have := card_lt_card (hp.ssubset hn l)
    omega

omit [DecidableEq α] in
def Large (S : Finset α) (p : Fin n → Finset α) : Prop :=
  ∃ l, (p l).card + 1 = S.card

theorem large_iff {p : Fin n → Finset α} (hp : IsPart S p) :
    Large S p ↔ ∃ a ∈ S, Tip S a p := by
  constructor
  · rintro ⟨l, hl⟩
    have hc : (S \ p l).card = 1 := by
      have := card_sdiff_add_card_eq_card (hp.subset l)
      omega
    obtain ⟨a, e⟩ := card_eq_one.mp hc
    have hsub : {a} ⊆ S := e ▸ sdiff_subset
    refine ⟨a, singleton_subset_iff.mp hsub, l, ?_⟩
    rw [← e, Finset.sdiff_sdiff_eq_self (hp.subset _)]
  · rintro ⟨a, ha, l, e⟩
    exact ⟨l, e.symm ▸ comp_card ha⟩

open Classical

theorem tip_parts [Fintype α] (ha : a ∈ S) (hS : 2 ≤ S.card) :
    (parts S 2).filter (Tip S a) = {![{a}, S \ {a}], ![S \ {a}, {a}]} := by
  ext p
  rw [mem_filter, mem_parts, mem_insert, mem_singleton]
  refine ⟨fun ⟨hp, ht⟩ => ht.binary hp ha, ?_⟩
  have he := val_sdiff_add (singleton_subset_iff.mpr ha)
  have hc : (S \ {a}).Nonempty := card_pos.mp (by have := comp_card ha; omega)
  rintro (rfl | rfl)
  · refine ⟨⟨?_, ?_⟩, 1, rfl⟩
    · rw [Fin.sum_univ_two, add_comm]; exact he
    · intro l; fin_cases l
      · exact singleton_nonempty _
      · exact hc
  · refine ⟨⟨?_, ?_⟩, 0, rfl⟩
    · rw [Fin.sum_univ_two]; exact he
    · intro l; fin_cases l
      · exact hc
      · exact singleton_nonempty _

/-! ## Pole selection -/

def tipW (S : Finset α) (a : α) : Weight α ℂ :=
  fun _ p => if Tip S a p then 1 else 0

def poleW (S : Finset α) : Weight α ℂ :=
  fun _ p => if Large S p then 1 else 0

def regW (S : Finset α) : Weight α ℂ :=
  fun _ p => if Large S p then 0 else 1

theorem poleW_sum {p : Fin n → Finset α} (hp : IsPart S p)
    (hS : 3 ≤ S.card) (hn : 2 ≤ n) :
    poleW S n p = ∑ a ∈ S, tipW S a n p := by
  unfold poleW tipW
  by_cases h : Large S p
  · obtain ⟨a, ha, ht⟩ := (large_iff hp).mp h
    rw [ite_eq_left h, sum_eq_single_of_mem a ha, ite_eq_left ht]
    exact fun b hb hne => ite_eq_right (fun ht' => hne (ht'.unique ht hp hb ha hS hn))
  · rw [ite_eq_right h, sum_eq_zero]
    exact fun a ha => ite_eq_right (fun ht => h ((large_iff hp).mpr ⟨a, ha, ht⟩))

omit [DecidableEq α] in
theorem cut_true (hS : S.card = 4) : cut true = poleW S := by
  funext n p
  have : hasTriple p ↔ Large S p := by
    refine exists_congr fun l => ?_
    omega
  simp [cut, poleW, this]

variable [Fintype α] [Fintype I] (T : JetTable I) (k : α → V 4)
    (u : Finset α → Col I)

omit [DecidableEq α] in
theorem src_split :
    src T k u S 1 = src T k u S (regW S) + src T k u S (poleW S) := by
  funext j
  simp only [src, mix, Pi.one_apply, Pi.add_apply, ← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun n _ => sum_congr rfl fun p _ => ?_
  have : regW S n p + poleW S n p = 1 := by
    unfold regW poleW
    split <;> simp
  rw [this]

theorem src_pole (hS : 3 ≤ S.card) :
    src T k u S (poleW S) = ∑ a ∈ S, src T k u S (tipW S a) := by
  funext j
  simp only [src, mix, Finset.sum_apply]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm, poleW_sum (mem_parts.mp hp) hS (mem_Icc.mp hn).1]
  simp only [Finset.sum_mul]

theorem src_tip (ha : a ∈ S) (hS : 2 ≤ S.card) :
    src T k u S (tipW S a) =
      binary T (k a) (freq k (S \ {a})) (u {a}) (u (S \ {a})) := by
  have hne : ![{a}, S \ {a}] ≠ ![S \ {a}, {a}] := by
    intro e
    have e₀ : ({a} : Finset α) = S \ {a} := congrFun e 0
    have hm := mem_singleton_self a
    rw [e₀] at hm
    simp at hm
  funext j
  simp only [src, mix, tipW, ite_mul, one_mul, zero_mul, ← ite_sum_zero,
    ← sum_filter]
  rw [sum_eq_single_of_mem 2 (mem_Icc.mpr ⟨le_rfl, hS⟩)]
  · rw [tip_parts ha hS, sum_pair hne]
    have hf : freq k {a} = k a := sum_singleton ..
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hf]
    rfl
  · intro n hn hne
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hp, ht⟩ := mem_filter.mp hp
    exact (hne (ht.two (mem_parts.mp hp) ha (mem_Icc.mp hn).1)).elim

theorem src_two {b : α} (hab : a ≠ b) :
    src T k u {a,b} 1 = binary T (k a) (k b) (u {a}) (u {b}) := by
  have ha := mem_insert_self a ({b} : Finset α)
  have ht : src T k u {a,b} 1 = src T k u {a,b} (tipW {a,b} a) := by
    refine mix_congr (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ hn _ hp => ?_
    exact (ite_eq_left ((mem_parts.mp hp).tip_pair ha (card_pair hab) (mem_Icc.mp hn).1)).symm
  have he : ({a,b} : Finset α) \ {a} = {b} := by rw [pair_comm]; simp [hab.symm]
  rw [ht, src_tip _ _ _ ha (card_pair hab).ge, he, freq, sum_singleton]

variable (d : Finset α → ℝ) (h : α → Col I)

theorem output_two {b : α} (hab : a ≠ b) :
    output T k d {a,b} h = binary T (k a) (k b) (h a) (h b) := by
  rw [output, src_two _ _ _ hab, amp_singleton, amp_singleton]

/-- On real columns, the binary operation at a pure table is
the direct quadratic interaction. -/
theorem binary_real {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {W : WJ.Form P I} {v : I → ℝ} {Q : (I → ℝ) → Quadratic I}
    (hw : QuadShape W v Q) (ζ ξ : V 4) (x y : I → ℝ) :
    binary (topTable W v) ζ ξ (cc x) (cc y) =
      cc (interaction (fun u => W.a (0,u)) v (Q v) ζ ξ x y) := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have ho := output_two_real hw ![ζ,ξ] 0 ![x,y] hne
  rw [output_two _ _ _ _ hne] at ho
  exact ho

omit [DecidableEq α] in
theorem amp_eq (hS : 2 ≤ S.card) :
    amp T k d h S = (d S)⁻¹ • output T k d S h :=
  amp_step _ _ _ _ hS

theorem src_pole_sum (hS : 3 ≤ S.card) :
    src T k (amp T k d h) S (poleW S) =
      ∑ a ∈ S, (d (S \ {a}))⁻¹ •
        binary T (k a) (freq k (S \ {a})) (h a) (output T k d (S \ {a}) h) := by
  rw [src_pole _ _ _ hS]
  refine sum_congr rfl fun a ha => ?_
  have hc : 2 ≤ (S \ {a}).card := by have := comp_card ha; omega
  rw [src_tip _ _ _ ha (by omega), amp_singleton, amp_eq _ _ _ _ hc,
    LinearMap.map_smul_of_tower]

/-- Root output as regular part plus pole terms. -/
theorem output_split (hS : 3 ≤ S.card) :
    output T k d S h =
      src T k (amp T k d h) S (regW S) +
      ∑ a ∈ S, (d (S \ {a}))⁻¹ •
        binary T (k a) (freq k (S \ {a})) (h a) (output T k d (S \ {a}) h) := by
  rw [output, src_split, src_pole_sum _ _ _ _ hS]

end

/-! ## Change of slot set

Restricting to the slots of interest and/or relabeling them
leaves the calculation unchanged when the data correspond.
-/

section
variable {β : Type} (e : α ↪ β)

theorem part_map {p : Fin n → Finset α} :
    IsPart (S.map e) (fun l => (p l).map e) ↔ IsPart S p := by
  let m := Multiset.mapAddMonoidHom e
  have hi : Function.Injective m := Multiset.map_injective e.injective
  constructor
  · intro hp
    refine ⟨hi ?_, fun l => ?_⟩
    · rw [map_sum]; exact hp.total
    · simpa using hp.nonempty l
  · intro hp
    constructor
    · change ∑ l, m (p l).val = m S.val
      rw [← map_sum, hp.total]
    · intro l
      simpa using hp.nonempty l

variable [Fintype α] [Fintype β]

theorem sum_parts_map {M : Type} [AddCommMonoid M] (g : (Fin n → Finset β) → M) :
    ∑ q ∈ parts (S.map e) n, g q =
      ∑ p ∈ parts S n, g (fun l => (p l).map e) := by
  symm
  refine sum_bij (fun p _ l => (p l).map e) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hp => mem_parts.mpr ((part_map _).mpr (mem_parts.mp hp))
  · exact fun _ _ _ _ he => funext fun l => map_injective e (congrFun he l)
  · intro q hq
    replace hq := mem_parts.mp hq
    choose p _ he using fun l => subset_map_iff.mp (hq.subset l)
    have eh := funext he
    exact ⟨p, mem_parts.mpr ((part_map _).mp (eh ▸ hq)), eh.symm⟩

variable [Fintype I] (T : JetTable I) {k : α → V 4} {k' : β → V 4}

omit [Fintype α] [Fintype β] in
theorem freq_map (hk : ∀ a, k' (e a) = k a) :
    freq k' (S.map e) = freq k S := by simp [freq, hk]

theorem src_map {u : Finset α → Col I} {v : Finset β → Col I}
    (hk : ∀ a, k' (e a) = k a)
    (hu : ∀ A, A.Nonempty → A ⊂ S → v (A.map e) = u A) :
    src T k' v (S.map e) 1 = src T k u S 1 := by
  funext j
  simp only [src, mix, card_map, sum_parts_map, Pi.one_apply, freq_map e hk]
  refine sum_congr rfl fun n hn => sum_congr rfl fun p hp => ?_
  replace hp := mem_parts.mp hp
  simp only [hu _ (hp.nonempty _) (hp.ssubset (mem_Icc.mp hn).1 _)]

theorem output_map {d : Finset α → ℝ} {d' : Finset β → ℝ}
    {h : α → Col I} {h' : β → Col I}
    (hk : ∀ a, k' (e a) = k a)
    (hd : ∀ A, 2 ≤ A.card → A ⊂ S → d' (A.map e) = d A)
    (hh : ∀ a, h' (e a) = h a) :
    output T k' d' (S.map e) h' = output T k d S h := by
  unfold output
  apply src_map _ _ hk
  intro A ha hsub
  induction A, ha using slotInduction with
  | leaf a => rw [map_singleton, amp_singleton, amp_singleton, hh]
  | step A hc ih =>
    have hic : 2 ≤ (A.map e).card := by rwa [card_map]
    rw [amp_step _ _ _ _ hic, amp_step _ _ _ _ hc, hd _ hc hsub]
    exact congrArg _ (src_map _ _ hk fun B hb hs => ih B hb hs (hs.trans hsub))

theorem output_den_congr {d d' : Finset α → ℝ} (h : α → Col I)
    (hd : ∀ A, 2 ≤ A.card → A ⊂ S → d' A = d A) :
    output T k d' S h = output T k d S h := by
  have ho : output T k d' (S.map (.refl _)) h = output T k d S h :=
    output_map _ _ (fun _ => rfl) (fun _ hc hs => by rw [map_refl]; exact hd _ hc hs)
      (fun _ => rfl)
  rwa [map_refl] at ho

end

/-! ## Application to the write kernel -/

section
variable [Fintype α] [Fintype I] (T : JetTable I) (A : Mat 4 4)
  (k : α → V 4) (l : V 4) (h : α → Col I)

omit [Fintype α] in
theorem denom_false : denom A k false l = charDen A k := by
  funext S
  rw [denom, ite_eq_right (by simp)]
  rfl

theorem kernel_logic :
    kernel T k (denom A k false l) false h = output T k (charDen A k) univ h := by
  rw [denom_false]
  rfl

theorem kernel_write [DecidableEq α] (hn : Fintype.card α = 4) :
    kernel T k (denom A k true l) true h =
      ∑ a, (2 * bil A (freq k (univ \ {a})) l)⁻¹ •
        binary T (k a) (freq k (univ \ {a})) (h a)
          (output T k (charDen A k) (univ \ {a}) h) := by
  have hc : (univ : Finset α).card = 4 := card_univ.trans hn
  rw [kernel, cut_true hc, src_pole_sum _ _ _ _ (by omega)]
  refine sum_congr rfl fun a ha => ?_
  have ht : (univ \ {a}).card = 3 := by have := comp_card ha; omega
  rw [output_den_congr (d := charDen A k), denom, ite_eq_left ⟨rfl, ht⟩]
  intro B _ hs
  rw [denom, ite_eq_right (by have := card_lt_card hs; omega)]
  rfl

theorem kernel_write_smul (hn : Fintype.card α = 4) (c : ℝ) :
    kernel T k (denom A k true (c • l)) true h =
      c⁻¹ • kernel T k (denom A k true l) true h := by
  classical
  have hb (x : V 4) :
      (2 * bil A x (c • l))⁻¹ = c⁻¹ * (2 * bil A x l)⁻¹ := by
    rw [bil, bil, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm,
      mul_inv]
  rw [kernel_write _ _ _ _ _ hn, kernel_write _ _ _ _ _ hn, Finset.smul_sum]
  simp only [hb, mul_smul]

end

/-! ## Pole limit

All limits below are along an arbitrary filter. The table
is fixed but frequencies and leaf amplitudes may vary.
-/

section
variable {B : Type} {l : Filter B} {k : B → α → V 4} {k₀ : α → V 4}
    {ζ ξ : B → V 4} {ζ₀ ξ₀ : V 4}

theorem freq_limit (hk : Tendsto k l (𝓝 k₀)) :
    Tendsto (fun t => freq (k t) S) l (𝓝 (freq k₀ S)) :=
  tendsto_finsetSum _ fun a _ => tendsto_pi_nhds.mp hk a

theorem bil_limit (A : Mat 4 4) (hζ : Tendsto ζ l (𝓝 ζ₀)) (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    Tendsto (fun t => bil A (ζ t) (ξ t)) l (𝓝 (bil A ζ₀ ξ₀)) :=
  tendsto_finsetSum univ fun i _ => (tendsto_pi_nhds.mp hζ i).mul
    (tendsto_finsetSum univ fun j _ =>
      (tendsto_const_nhds (x := A i j)).mul (tendsto_pi_nhds.mp hξ j))

theorem charDen_limit (A : Mat 4 4) (hk : Tendsto k l (𝓝 k₀)) :
    Tendsto (fun t => charDen A (k t) S) l (𝓝 (charDen A k₀ S)) :=
  bil_limit A (freq_limit hk) (freq_limit hk)

variable {x y : B → Col I} {x₀ y₀ : Col I}

theorem fourier_limit (hζ : Tendsto ζ l (𝓝 ζ₀)) (hx : Tendsto x l (𝓝 x₀))
    (i : JetIx I) :
    Tendsto (fun t => fourier (ζ t) (x t) i) l (𝓝 (fourier ζ₀ x₀ i)) := by
  refine Tendsto.mul ?_ (tendsto_pi_nhds.mp hx i.2)
  have hc (j) : Tendsto (fun t => (ζ t j : ℂ)) l (𝓝 (ζ₀ j : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_pi_nhds.mp hζ j)
  cases i.1 with
  | val => exact tendsto_const_nhds
  | d j => exact tendsto_const_nhds.mul (hc j)
  | dd j k => exact (hc j).neg.mul (hc k)

variable [Fintype I] (T : JetTable I)

theorem halfBin_limit (hζ : Tendsto ζ l (𝓝 ζ₀)) (hξ : Tendsto ξ l (𝓝 ξ₀))
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun t => halfBin T (ζ t) (ξ t) (x t) (y t)) l
      (𝓝 (halfBin T ζ₀ ξ₀ x₀ y₀)) :=
  tendsto_pi_nhds.mpr fun j => tendsto_finsetSum univ fun i _ =>
    (tendsto_const_nhds (x := tick T 2 i j)).mul
      ((fourier_limit hζ hx (i 0)).mul (fourier_limit hξ hy (i 1)))

theorem binary_limit (hζ : Tendsto ζ l (𝓝 ζ₀)) (hξ : Tendsto ξ l (𝓝 ξ₀))
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun t => binary T (ζ t) (ξ t) (x t) (y t)) l
      (𝓝 (binary T ζ₀ ξ₀ x₀ y₀)) := by
  simp only [binary_def]
  exact (halfBin_limit T hζ hξ hx hy).add (halfBin_limit T hξ hζ hy hx)

variable [Fintype α]

/-- Continuity of the source, requiring convergence of
amplitudes only in terms with nonzero weight. -/
theorem src_limit {u : B → Finset α → Col I} {u₀ : Finset α → Col I}
    (w : Weight α ℂ) (hk : Tendsto k l (𝓝 k₀))
    (hu : ∀ n, 2 ≤ n → ∀ p, IsPart S p → w n p ≠ 0 → ∀ j,
      Tendsto (fun t => u t (p j)) l (𝓝 (u₀ (p j)))) :
    Tendsto (fun t => src T (k t) (u t) S w) l (𝓝 (src T k₀ u₀ S w)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  unfold src mix
  refine tendsto_finsetSum _ fun n hn => tendsto_finsetSum _ fun p hp =>
    tendsto_finsetSum _ fun i _ => ?_
  by_cases hw : w n p = 0
  · simp only [hw, zero_mul]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun m _ => ?_)
    exact fourier_limit (freq_limit hk)
      (hu n (mem_Icc.mp hn).1 p (mem_parts.mp hp) hw m) _

variable {h : B → α → Col I} {h₀ : α → Col I}
    (A : Mat 4 4) (hk : Tendsto k l (𝓝 k₀)) (hh : Tendsto h l (𝓝 h₀))
include hk hh

theorem amp_limit (hs : S.Nonempty)
    (hd : ∀ U, 2 ≤ U.card → U.card ≤ S.card → charDen A k₀ U ≠ 0) :
    Tendsto (fun t => amp T (k t) (charDen A (k t)) (h t) S) l
      (𝓝 (amp T k₀ (charDen A k₀) h₀ S)) := by
  induction S, hs using slotInduction with
  | leaf a =>
    simp only [amp_singleton]
    exact tendsto_pi_nhds.mp hh a
  | step S hc ih =>
    simp only [amp_step _ _ _ _ hc]
    refine ((charDen_limit A hk).inv₀ (hd S hc le_rfl)).smul ?_
    refine src_limit T _ hk fun _ hn _ hp _ j => ?_
    have hs := hp.ssubset hn j
    exact ih _ (hp.nonempty _) hs fun U hu hc => hd U hu (hc.trans (card_lt_card hs).le)

theorem output_limit (hd : ∀ U, 2 ≤ U.card → U.card < S.card → charDen A k₀ U ≠ 0) :
    Tendsto (fun t => output T (k t) (charDen A (k t)) S (h t)) l
      (𝓝 (output T k₀ (charDen A k₀) S h₀)) := by
  unfold output
  refine src_limit T _ hk fun _ hn _ hp _ j => ?_
  have hs := hp.ssubset hn j
  exact amp_limit T A hk hh (hp.nonempty _)
    (fun U hu hc => hd U hu (hc.trans_lt (card_lt_card hs)))

theorem regular_limit (hd : ∀ U, 2 ≤ U.card → U.card + 1 < S.card → charDen A k₀ U ≠ 0) :
    Tendsto (fun t => src T (k t) (amp T (k t) (charDen A (k t)) (h t)) S (regW S)) l
      (𝓝 (src T k₀ (amp T k₀ (charDen A k₀) h₀) S (regW S))) := by
  refine src_limit T _ hk fun _ hn p hp hw j => ?_
  have hne : (p j).card + 1 ≠ S.card := fun e =>
    hw (ite_eq_left (show Large S p from ⟨j, e⟩))
  have := card_lt_card (hp.ssubset hn j)
  exact amp_limit T A hk hh (hp.nonempty _) fun U hu hc => hd U hu (by omega)

/-- Scaled output limit. The small parameter `r` suppresses
the regular part; each pole denominator contributes according
to the limiting ratio `r / denominator`. -/
theorem pole_limit [DecidableEq α] {r : B → ℝ} {c : α → ℝ}
    (hs : 3 ≤ S.card) (hr : Tendsto r l (𝓝 0))
    (hd : ∀ U, 2 ≤ U.card → U.card + 1 < S.card → charDen A k₀ U ≠ 0)
    (hc : ∀ a ∈ S, Tendsto (fun t => r t / charDen A (k t) (S \ {a})) l (𝓝 (c a))) :
    Tendsto (fun t => r t • output T (k t) (charDen A (k t)) S (h t)) l
      (𝓝 (∑ a ∈ S, c a • binary T (k₀ a) (freq k₀ (S \ {a})) (h₀ a)
        (output T k₀ (charDen A k₀) (S \ {a}) h₀))) := by
  have hz := hr.smul (regular_limit T A hk hh hd)
  rw [zero_smul] at hz
  simp only [output_split _ _ _ _ hs, smul_add, Finset.smul_sum, ← mul_smul, ← div_eq_mul_inv]
  rw [← zero_add (∑ a ∈ S, c a • _)]
  refine hz.add (tendsto_finsetSum _ fun a ha => (hc a ha).smul ?_)
  refine binary_limit T (tendsto_pi_nhds.mp hk a) (freq_limit hk)
    (tendsto_pi_nhds.mp hh a) (output_limit T A hk hh ?_)
  exact fun U hu hc => hd U hu (by have := comp_card ha; omega)

/-- Quartic case targeted to a limit from a logic configuration
to a write configuration. -/
theorem write_limit [DecidableEq α] (hn : Fintype.card α = 4)
    {r : B → ℝ} (hr : Tendsto r l (𝓝 0)) (w : V 4)
    (hp : ∀ U, U.card = 2 → charDen A k₀ U ≠ 0)
    (hrat : ∀ a, Tendsto (fun t => r t / charDen A (k t) (univ \ {a})) l
      (𝓝 ((2 * bil A (freq k₀ (univ \ {a})) w)⁻¹))) :
    Tendsto (fun t => r t • output T (k t) (charDen A (k t)) univ (h t)) l
      (𝓝 (kernel T k₀ (denom A k₀ true w) true h₀)) := by
  have hc : (univ : Finset α).card = 4 := card_univ.trans hn
  rw [kernel_write _ _ _ _ _ hn]
  exact pole_limit T A hk hh (by omega) hr
    (fun U _ _ => hp U (by omega)) (fun a _ => hrat a)

/-- Cubic case when just one pair has a pole. -/
theorem cubic_limit [DecidableEq α] (hs : S.card = 3) (ha : a ∈ S)
    (hp : ∀ b ∈ S, charDen A k₀ (S \ {b}) = 0 ↔ b = a)
    (hne : ∀ᶠ t in l, charDen A (k t) (S \ {a}) ≠ 0) :
    Tendsto (fun t => charDen A (k t) (S \ {a}) • output T (k t) (charDen A (k t)) S (h t))
      l (𝓝 (binary T (k₀ a) (freq k₀ (S \ {a})) (h₀ a)
        (output T k₀ (charDen A k₀) (S \ {a}) h₀))) := by
  have hr := charDen_limit (S := S \ {a}) A hk
  rw [(hp a ha).mpr rfl] at hr
  have hc (b) (hb : b ∈ S) : Tendsto (fun t =>
      charDen A (k t) (S \ {a}) / charDen A (k t) (S \ {b}))
      l (𝓝 (if b = a then 1 else 0)) := by
    by_cases h : b = a
    · rw [ite_eq_left h, h]
      exact tendsto_const_nhds.congr' (hne.mono fun _ ht => (div_self ht).symm)
    · have hd := hr.div (charDen_limit A hk) (mt (hp _ hb).mp h)
      rw [zero_div] at hd
      rwa [ite_eq_right h]
  have hm := pole_limit T A hk hh hs.ge hr (fun _ _ _ => by omega) hc
  simpa [ite_smul, ha] using hm

end

/-! ## Multilinearity helpers -/

namespace SlotLinear

open Function

variable {X Y Z : Type} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y]
    [AddCommMonoid Z] [Module ℂ Z]
    {f g : (α → X) → Y}

theorem zero : SlotLinear ℂ S (fun _ : α → X => (0 : Y)) :=
  fun _ _ _ _ _ => Blend.rel_zero

theorem post (hf : SlotLinear ℂ S f) (L : Y →ₗ[ℂ] Z) :
    SlotLinear ℂ S (fun x => L (f x)) :=
  fun m x y z h => (hf m x y z h).linear L

theorem pre (hf : SlotLinear ℂ S f) (L : α → Z →ₗ[ℂ] X) :
    SlotLinear ℂ S (fun x => f (fun a => L a (x a))) :=
  fun m _ _ _ h => hf m _ _ _ fun a => (h a).linear (L a)

theorem smul [Module ℝ Y] [SMulCommClass ℝ ℂ Y]
    (hf : SlotLinear ℂ S f) (c : ℝ) :
    SlotLinear ℂ S (fun x => c • f x) :=
  fun m x y z h => (hf m x y z h).smul _

variable [Fintype α]

/-- Pairing a leaf with a multilinear quantity on the
complement. This is used for crossing. -/
theorem paired [DecidableEq α] (hf : SlotLinear ℂ (univ \ {a}) f)
    (L : X →ₗ[ℂ] Y →ₗ[ℂ] Z) :
    SlotLinear ℂ univ (fun x => L (x a) (f x)) := by
  intro m x y z h
  dsimp only
  have h₁ := h a
  have h₂ := hf m x y z h
  rw [Blend.rel_of_mem (mem_univ _)]
  by_cases ha : m.slot = a
  · rw [Blend.rel_of_mem (mem_singleton.mpr ha)] at h₁
    obtain ⟨hx, hy⟩ := (Blend.rel_of_notMem (by simp [ha])).mp h₂
    rw [hx, hy, h₁, map_add, LinearMap.add_apply, LinearMap.map_smul₂, LinearMap.map_smul₂]
  · obtain ⟨hx, hy⟩ := (Blend.rel_of_notMem (by simpa)).mp h₁
    rw [Blend.rel_of_mem (by simpa)] at h₂
    rw [hx, hy, h₂, map_add, map_smul, map_smul]

/-- A slot-multilinear identity on real columns satisfying `P`
extends when each column is `x + I y` with both satisfying `P`.
This allows identities in which the slots used form a proper
subset. -/
theorem extend_real {f g : (α → Col I) → Y}
    (hf : SlotLinear ℂ S f) (hg : SlotLinear ℂ S g)
    (P : α → (I → ℝ) → Prop)
    (base : ∀ r : α → I → ℝ, (∀ a, P a (r a)) → f (fun a => cc (r a)) = g (fun a => cc (r a)))
    (z : α → Col I)
    (hz : ∀ a, ∃ x y, P a x ∧ P a y ∧ z a = cc x + Complex.I • cc y) :
    f z = g z := by
  classical
  choose x y hx hy he using hz
  let p := fun U (w : α → Col I) => ∀ a,
    if a ∈ (U : Finset α) then w a = z a else ∃ r, P a r ∧ w a = cc r
  suffices H : ∀ U w, p U w → f w = g w from H univ z (fun _ => by simp)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro w hw
    simp only [p, notMem_empty, ↓reduceIte] at hw
    choose r hr hwr using hw
    rw [funext hwr]
    exact base r hr
  | @insert a U ha ih =>
    intro w hw
    have H (r) (hr : P a r) : f (update w a (cc r)) = g (update w a (cc r)) := by
      refine ih _ fun b => ?_
      by_cases hb : b = a
      · subst b; rw [ite_eq_right ha, update_self]; exact ⟨r, hr, rfl⟩
      · simpa [hb] using hw b
    by_cases hs : a ∈ S
    · have hw' := hw a
      rw [ite_eq_left (mem_insert_self ..)] at hw'
      have e : w = update w a ((1:ℂ) • cc (x a) + Complex.I • cc (y a)) := by
        rw [one_smul, ← he, ← hw', update_eq_self]
      rw [e, hf.update_mix hs, hg.update_mix hs, H _ (hx a), H _ (hy a)]
    · have he := H _ (hx a)
      rwa [hf.update_of_notMem hs, hg.update_of_notMem hs] at he

theorem eq_of_real {f g : (α → Col I) → Y}
    (hf : SlotLinear ℂ S f) (hg : SlotLinear ℂ S g)
    (base : ∀ r : α → I → ℝ, f (fun a => cc (r a)) = g (fun a => cc (r a)))
    (z : α → Col I) :
    f z = g z := by
  refine hf.extend_real hg (fun _ _ => True) (fun r _ => base r) z fun a =>
    ⟨fun i => (z a i).re, fun i => (z a i).im, trivial, trivial, ?_⟩
  funext i
  simp [cc, mul_comm Complex.I]

end SlotLinear

/-- Change one slot at a time to descend a quantity (in the
application: crossing implies dependence only on the list of
TT inputs). -/
theorem descend [Fintype α] [DecidableEq α] {X Y : Type} (f : (α → X) → Y)
    (P : α → X → Prop) (R : α → X → X → Prop)
    (step : ∀ (w : α → X), (∀ a, P a (w a)) →
      ∀ a z, P a z → R a (w a) z → f w = f (Function.update w a z))
    {x y : α → X} (hx : ∀ a, P a (x a)) (hy : ∀ a, P a (y a))
    (h : ∀ a, R a (x a) (y a)) :
    f x = f y := by
  have H (U : Finset α) : f x = f (U.piecewise y x) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      rw [piecewise_insert]
      refine ih.trans (step _ (fun b => ?_) _ _ (hy a) ?_)
      · by_cases hb : b ∈ U <;> simp [hb, hx, hy]
      · simpa [ha] using h a
  simpa using H univ

/-! ## Covariance of the write expansion

Here we isolate the algebraic requirements for transforming
kernels (application: from a physical to a Minkowski frame).
We take a linear transformation `H` on covectors, scaling
the principal form by a nonzero `s`, and a complex linear
transformation `M` on amplitudes. Suppose they intertwine
ordinary resonant outputs, with an extra `s` at the output.
Then they also intertwine write kernels.

The key is to expand the latter with `kernel_write`. This
uses intertwining for ordinary outputs on all-but-one
subsets; we also need intertwining of `binary` on pairs of
null covectors with null sum. But this is itself just ordinary resonant
output (at two labels). Thus no separate argument for that
is needed.
-/

section
variable [Fintype I]

structure Scales (A A' : Mat 4 4) (s : ℝ) (H : V 4 →ₗ[ℝ] V 4) : Prop where
  ne : s ≠ 0
  bil_eq (x y) : bil A' (H x) (H y) = s * bil A x y

structure Intertwines (T : JetTable I) (A : Mat 4 4) (T' : JetTable I) (A' : Mat 4 4)
    (s : ℝ) (H : V 4 →ₗ[ℝ] V 4) (M : Col I →ₗ[ℂ] Col I) : Prop
    extends Scales A A' s H where
  ordinary {α : Type} [Fintype α] {k k' : α → V 4} {m : ℕ}
    (hk : ∀ a, k' a = H (k a)) (hr : Resonance A k m)
    {S : Finset α} (hS : S.card = m) (h : α → Col I) :
    output T' k' (charDen A' k') S (fun a => M (h a)) =
      s • M (output T k (charDen A k) S h)

variable {A A' : Mat 4 4} {s : ℝ} {H : V 4 →ₗ[ℝ] V 4}
    {k k' : α → V 4}

theorem freq_linear (hk : ∀ a, k' a = H (k a)) :
    freq k' S = H (freq k S) := by simp [freq, hk]

theorem Scales.charDen_eq (hs : Scales A A' s H) (hk : ∀ a, k' a = H (k a)) :
    charDen A' k' S = s * charDen A k S := by
  rw [charDen, freq_linear hk, hs.bil_eq]; rfl

theorem Scales.denom_eq (hs : Scales A A' s H) (hk : ∀ a, k' a = H (k a))
    (write : Bool) {l l' : V 4} (hl : l' = H l) :
    denom A' k' write l' S = s * denom A k write l S := by
  simp only [denom, freq_linear hk, hl, hs.bil_eq]
  split
  · rw [mul_left_comm]
  · rfl

theorem Scales.resonance (hs : Scales A A' s H) (hk : ∀ a, k' a = H (k a)) {m : ℕ} :
    Resonance A' k' m ↔ Resonance A k m := by
  have e (U) : charDen A' k' U = 0 ↔ charDen A k U = 0 := by
    rw [hs.charDen_eq hk, mul_eq_zero, or_iff_right hs.ne]
  exact ⟨fun h => ⟨h.two, fun a => (e _).mp (h.one a),
      fun U h₁ h₂ => mt (e _).mpr (h.off U h₁ h₂),
      fun U hU => (e _).mp (h.root U hU)⟩,
    fun h => ⟨h.two, fun a => (e _).mpr (h.one a),
      fun U h₁ h₂ => mt (e _).mp (h.off U h₁ h₂),
      fun U hU => (e _).mpr (h.root U hU)⟩⟩

theorem freq_single (k : α → V 4) (a : α) : freq k {a} = k a := sum_singleton ..

theorem Resonance.null_leaf {m : ℕ} (hr : Resonance A k m) (a : α) :
    bil A (k a) (k a) = 0 := by simpa [charDen, freq_single] using hr.one a

theorem resonance_pair {ζ ξ : V 4} (hζ : bil A ζ ζ = 0) (hξ : bil A ξ ξ = 0)
    (h : bil A (ζ + ξ) (ζ + ξ) = 0) : Resonance A ![ζ,ξ] 2 where
  two := le_rfl
  one a := by
    rw [charDen, freq_single]
    fin_cases a
    · exact hζ
    · exact hξ
  off _ _ _ := by omega
  root S hS := by
    rw [eq_univ_of_card S (by simpa), charDen, freq, Fin.sum_univ_two]
    exact h

theorem freq_leaf_add [DecidableEq α] (k : α → V 4) (ha : a ∈ S) :
    k a + freq k (S \ {a}) = freq k S := by
  rw [add_comm, ← freq_single k a]
  exact sum_sdiff (singleton_subset_iff.mpr ha)

variable {M : (I → ℂ) →ₗ[ℂ] I → ℂ} {T T' : JetTable I}

theorem Intertwines.bin (hw : Intertwines T A T' A' s H M)
    {ζ ξ : V 4} (hζ : bil A ζ ζ = 0) (hξ : bil A ξ ξ = 0)
    (h : bil A (ζ + ξ) (ζ + ξ) = 0) (x y : Col I) :
    binary T' (H ζ) (H ξ) (M x) (M y) = s • M (binary T ζ ξ x y) := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have he := hw.ordinary (k' := ![H ζ,H ξ]) (by intro a; fin_cases a <;> rfl)
    (resonance_pair hζ hξ h) (card_pair hne) ![x,y]
  rw [output_two _ _ _ _ hne, output_two _ _ _ _ hne] at he
  exact he

variable [Fintype α]

theorem Intertwines.logic (hw : Intertwines T A T' A' s H M)
    (hk : ∀ a, k' a = H (k a)) (hr : Resonance A k (Fintype.card α))
    (l l' : V 4) (h : α → Col I) :
    kernel T' k' (denom A' k' false l') false (fun a => M (h a)) =
      s • M (kernel T k (denom A k false l) false h) := by
  rw [kernel_logic, kernel_logic]
  exact hw.ordinary hk hr card_univ h

theorem Intertwines.write (hw : Intertwines T A T' A' s H M)
    (hn : Fintype.card α = 4) (hk : ∀ a, k' a = H (k a)) (hr : Resonance A k 3)
    (hroot : charDen A k univ = 0)
    {l l' : V 4} (hl : l' = H l) (h : α → Col I) :
    kernel T' k' (denom A' k' true l') true (fun a => M (h a)) =
      s • M (kernel T k (denom A k true l) true h) := by
  classical
  rw [kernel_write _ _ _ _ _ hn, kernel_write _ _ _ _ _ hn, map_sum, Finset.smul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hc : (univ \ {a}).card = 3 := by
    have := comp_card ha
    rw [card_univ] at this
    omega
  have hl₁ := hr.null_leaf a
  have hl₂ := hr.root _ hc
  rw [charDen] at hl₂
  rw [charDen, ← freq_leaf_add _ ha] at hroot
  rw [hw.ordinary hk hr hc, hk, freq_linear hk, hl, hw.bil_eq,
    LinearMap.map_smul_of_tower, hw.bin hl₁ hl₂ hroot, M.map_smul_of_tower]
  rw [mul_left_comm, mul_inv, mul_comm s⁻¹, mul_smul, inv_smul_smul₀ hw.ne, smul_comm]

end

/-! ## Covariance from naturality

We give the sufficient condition for `Intertwines` used
in Cc4. Suppose we have a transformation of fields

`u'(x) = Φ(u(F x))`

changing the homogeneous equation by smooth multipliers.
Here `Φ` is smooth near background `b` with transformed
background `b'`. The multipliers must be compatible with
the amplitude map `M` and principal scaling `s` at
background; `M` itself corresponds to the derivative of
`Φ`. The argument uses mask solutions:

* Change variables in a solution to the squarefree problem.
  It still has exponential form, with pulled-back frequencies.
* The mixed residual coefficients transform as desired.
  Inductively, as all lower ones vanish, the multipliers
  act simply by their value at background.
* Thus we again have a solution to the squarefree problem
  below resonant order, and at resonant order the identified
  outputs intertwine.

The argument on mask solutions works with real amplitudes.
Finally we extend to complex amplitudes by multilinearity.
-/

section
open WJ
open scoped ContDiff FastInstances

variable {E Y P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} {k k' : α → V 4}

section
variable [Fintype α]

theorem Mode.pull {u : Masks α → V 4 → E} (hu : Mode k u)
    {F : V 4 → V 4} (hF : F 0 = 0) (he : ∀ a x, k a ⬝ᵥ F x = k' a ⬝ᵥ x) :
    Mode k' (fun t x => u t (F x)) where
  reg := by simpa only [hF] using hu.reg
  eq t x := by
    have eo : orbit k t (F x) = orbit k' t x := by funext a; rw [orbit, orbit, he]
    rw [hu.eq t (F x), eo, hF]

/-- Transport mixed coefficients through smooth multipliers. -/
theorem mx_transfer [DecidableEq α] {f f' : Masks α → Y} (hf : Reg f) (hf' : Reg f')
    {L L' : Masks α → Y →L[ℝ] E} (hL : Reg L) (hL' : Reg L')
    (he : (fun t => L' t (f' t)) =ᶠ[𝓝 0] fun t => L t (f t))
    (hi : Function.Injective (L' 0)) (N : Y →L[ℝ] Y)
    (hn : ∀ y, L 0 y = L' 0 (N y))
    (hzero : ∀ A, A.card < m → mx f A = 0) (hs : S.card ≤ m) :
    mx f' S = N (mx f S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hz' (A) (ha : A ⊂ S) : mx f' A = 0 := by
      have hc := (card_lt_card ha).trans_le hs
      rw [ih A ha hc.le, hzero A hc, map_zero]
    apply hi
    rw [← mx_clm_top hL' hf' hz', mx_congr he, mx_clm_top hL hf, hn]
    exact fun A ha => hzero A ((card_lt_card ha).trans_le hs)

end

variable [Fintype I] {W : Form P I} {b b' : I → ℝ}

theorem Mode.reg_resid [Fintype α] {u : Masks α → V 4 → I → ℝ} (hu : Mode k u)
    (hw : Shape W b) (hb : u 0 0 = b) :
    Reg (fun t => W.resid (0, j2 (u t) 0)) := by
  have hf : ContDiffAt ℝ ∞ W.resid (0, j2 (u 0) 0) := by
    rw [hu.base_j2, hb]
    apply Form.smoothAt.resid
    exact hw.smooth 0
  exact hf.comp (f := fun t => (0, j2 (u t) 0)) _ (contDiffAt_const.prodMk hu.two.reg)

local notation "RCol" I:arg => (I → ℝ)

theorem intertwines_of_natural [FiniteDimensional ℝ P] {d : ℕ}
    (hw : Shape W b) (hw' : Shape W b')
    {H : V 4 →ₗ[ℝ] V 4} {M : Col I →ₗ[ℂ] Col I} {s : ℝ}
    (hs : Scales (W.a (0,b)) (W.a (0,b')) s H)
    {F : V 4 → V 4} (hF : F 0 = 0) (hF' : ∀ ζ x, ζ ⬝ᵥ F x = H ζ ⬝ᵥ x)
    {Φ : RCol I → RCol I} (hΦ : ContDiffAt ℝ ∞ Φ b) (hbase : Φ b = b')
    (hM : ∀ y, M (cc y) = cc (fderiv ℝ Φ b y))
    {L L' : RCol I → RCol I →L[ℝ] E}
    (hL : ContDiffAt ℝ ∞ L b) (hL' : ContDiffAt ℝ ∞ L' b)
    (hi : Function.Injective (L' b))
    (hchange : ∀ y, L b y = L' b (s • fderiv ℝ Φ b y))
    (hnat : ∀ᶠ y in 𝓝 b, ∀ v : V 4 → RCol I, v 0 = y → ContDiffAt ℝ d v 0 →
      L' y (W.resid (0, j2 (fun x => Φ (v (F x))) 0)) =
        L y (W.resid (0, j2 v 0))) :
    Intertwines (topTable W b) (W.a (0,b)) (topTable W b') (W.a (0,b')) s H M := by
  classical
  refine ⟨hs, ?_⟩
  intro α _ k k' m hk hr S hS
  refine SlotLinear.eq_of_real ((output_slotLinear _ _ _).pre (fun _ => M))
    (((output_slotLinear _ _ _).post M).smul s) ?_
  intro r
  obtain ⟨u, hu⟩ := exists_solves hw hr r
  have hr' := (hs.resonance hk).mpr hr

  let u' := fun t x => Φ (u t (F x))
  have hcd : ContDiffAt ℝ ∞ Φ (u 0 0) := by rwa [hu.base]
  have hu' : Mode k' u' :=
    (hu.mode.map hcd).pull hF (fun a x => by rw [hk, hF'])
  have hb' : u' 0 0 = b' := by simp only [u', hF, hu.base, hbase]

  have he (A) (ha : A.card ≤ m) :
      mx (fun t => W.resid (0, j2 (u' t) 0)) A =
        s • fderiv ℝ Φ b (mx (fun t => W.resid (0, j2 (u t) 0)) A) := by
    have hc (l : RCol I → RCol I →L[ℝ] E) (hl : ContDiffAt ℝ ∞ l b) :
        Reg (fun t => l (u t 0)) :=
      ContDiffAt.comp _ (by rwa [hu.base]) hu.mode.reg
    refine mx_transfer (hu.mode.reg_resid hw hu.base) (hu'.reg_resid hw' hb')
      (hc _ hL) (hc _ hL') ?_ (by rwa [hu.base]) (s • fderiv ℝ Φ b)
      (by rw [hu.base]; exact hchange) hu.zero ha
    have ht : Tendsto (fun t => u t 0) (𝓝 0) (𝓝 b) := by
      rw [← hu.base]
      exact hu.mode.reg.continuousAt
    filter_upwards [ht.eventually hnat, hu.mode.smooth d] with t ht hd
    exact ht (u t) rfl hd

  have hsol : Solves W b' k' m (fun a => fderiv ℝ Φ b (r a)) u' := by
    refine ⟨hu', hb', ?_, ?_⟩
    · intro a
      simp only [u', hF]
      rw [mx_singleton_comp a hu.mode.reg hcd, hu.leaf, hu.base]
    · intro A ha
      rw [he A ha.le, hu.zero A ha, map_zero, smul_zero]
  simp only [hM]
  rw [hu.output_eq hw hr hS, hsol.output_eq hw' hr' hS, he S hS.le, hM, cc_smul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc
