module
public import OAI.NumberTheory.HeckeWeil.T.Bridge.Array
public import OAI.NumberTheory.HeckeWeil.T.Volume.Frame

/-!
# Bridge inequality for rectangular views
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

/-- Log-cardinality. -/
def capacity (R : Type) := Real.log (Nat.card R)

variable {R C : Type} [Finite R] [Finite C] [Nonempty R] [Nonempty C]

lemma cap_nn (R : Type) [Finite R] [Nonempty R] : 0 ≤ capacity R :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := R))

lemma cap_pow (R : Type) [Finite R] (n : ℕ) :
    capacity (Fin n → R) = n * capacity R := by
  simp [capacity, Nat.card_fun, Real.log_pow]

lemma bool_embed {n : ℕ} (h : capacity R ≤ n * Real.log 2) : Nonempty (R ↪ (Fin n → Bool)) := by
  have bnd : (Nat.card R : ℝ) ≤ 2 ^ n := by
    simpa [capacity,
      Real.exp_log (by exact_mod_cast (Nat.card_pos (α := R)) : (0 : ℝ) < Nat.card R),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr h
  let := Fintype.ofFinite R
  apply Function.Embedding.nonempty_of_card_le
  simpa [Nat.card_eq_fintype_card] using (show Nat.card R ≤ 2 ^ n by exact_mod_cast bnd)

namespace Mosaic.Rect

variable {S S' : Type} {V : View S C}

lemma log_add (hr : Rect V) {s : Finset S} (hs : V.supp ⊆ s) :
    capacity C = ∑ i : s, capacity (Digit V i) := by
  have ne (i) : Nonempty (Digit V i) := ⟨digit V i Classical.ofNonempty⟩
  rw [capacity, Nat.card_congr (hr.chart hs), Nat.card_pi, Nat.cast_prod,
    Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

lemma uniform_freight (hr : Rect V) (f g : S → Site) {d : ℝ} (h : ∀ x, dist (f x) (g x) = d) :
    freight V f g = d * capacity C := by
  rw [hr.log_add (s := V.fin.toFinset) (fun _ h => V.fin.mem_toFinset.mpr h),
    Finset.mul_sum, freight, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; rfl

omit [Finite C] [Nonempty C] in
lemma push (hr : Rect V) (f : S → S') : Rect (V.map f) where
  sep := hr.sep.map _
  mix x := by
    obtain ⟨y, h⟩ := hr.mix (x ∘ f)
    exact ⟨y, by rintro a b rfl; exact h b⟩

omit [Finite C] [Nonempty C] in
lemma power (hr : Rect V) (n : ℕ) : Rect (V.pow n) where
  sep := hr.sep.pow n
  mix x := by
    choose y h using fun i => hr.mix (fun a => x a i)
    exact ⟨y, fun a i => h i a⟩

lemma encode [Nonempty S] (hr : Rect V) {s : Finset S} (hs : V.supp ⊆ s) {n : ℕ}
    (h : capacity C + s.card * Real.log 2 ≤ n * Real.log 2) :
    ∃ (b : Fin n → S) (g : Fin n → C → Bool),
      ∀ z x y, V.rel z x y ↔ ∀ i, z = b i → g i x = g i y := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let len (i : s) := ⌈capacity (Digit V i) / Real.log 2⌉₊
  have ne (i) : Nonempty (Digit V i) := ⟨digit V i Classical.ofNonempty⟩
  let code (i : s) : Digit V i ↪ (Fin (len i) → Bool) :=
    (bool_embed ((div_le_iff₀ p).mp (Nat.le_ceil _))).some
  have l : ∑ i : s, len i ≤ n := by
    have : ∑ i : s, len i * Real.log 2 ≤ ∑ i : s, (capacity (Digit V i) + Real.log 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := Nat.ceil_lt_add_one (div_nonneg (cap_nn (Digit V i)) p.le)
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ p] at hi
      unfold len; linarith
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← hr.log_add hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at this
    exact_mod_cast (le_of_mul_le_mul_right (this.trans h) p)
  let e : (Σ i : s, Fin (len i)) ↪ Fin n :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma] using l)).some
  refine ⟨Function.extend e (fun p => p.1.val) (fun _ => Classical.ofNonempty),
    Function.extend e (fun p x => code p.1 (digit V p.1 x) p.2) (fun _ _ => false),
    fun z x y => ?_⟩
  rw [rel_iff hs]
  constructor
  · intro q k eq
    by_cases hk : ∃ p, e p = k
    · obtain ⟨p, rfl⟩ := hk
      rw [e.injective.extend_apply] at eq ⊢
      rw [q p.1 eq]
    · simp [Function.extend, hk]
  · intro q i eq
    refine (code i).injective (funext fun j => ?_)
    simpa [e.injective.extend_apply, eq] using q (e ⟨i, j⟩)

end Mosaic.Rect

variable {K : Type} [Field K] [NumberField K]
variable {H : ExactPrice Site K} {t : ℝ} {ht : 0 < t}

open Gen

namespace Shuttle

variable {S : Finset (Place K)} {d : ℝ}

/-- View with a moving hub for `R` and fixed sites `V` for `C`. -/
def front (R : Type) (a : Site) (V : View Site C) := (View.atom a R).prod V

omit [Finite C] [Nonempty C] in
lemma sep_front (R : Type) (a : Site) {V : View Site C} (hv : V.Separates) :
    (front R a V).Separates := (View.separates_atom ..).prod hv

variable {V : View Site C} {δ : Site} {T : R × C → K}
open Mosaic

omit [Nonempty R] [NumberField K] in
lemma cap_gain (H : ExactPrice Site K) (hr : Rect V) (hT : T ≠ 0) (a b : Site) :
    H.law.cash (front R b V) T ≤ H.law.cash (front R a V) T + dist a b * capacity C := by
  rw [← H.cash_translation (sep_front R b hr.sep) T (a - b)]
  refine H.law.cash_mono ((sep_front R b hr.sep).map _) (sep_front R a hr.sep) hT hT ?_
  intro P _
  have p := P.flux_map V id (· + (a - b))
  rw [hr.uniform_freight _ _ (d := dist a b) (by simp [← dist_eq_norm]), View.map_id] at p
  rw [front, View.map_prod, View.map_atom, add_sub_cancel]
  exact (p.prod_left _).bound T

lemma rectangle (τ : Thermal H big ht) (hS : Admissible S) (h : Sound S T) (hd : 0 < d)
    (hδ : ‖δ‖ = d) (hr : Rect V) (a : Site) :
    τ.debt S (front R a V) (front R (a + δ + δ) V) T ≤
      fare S d t * max (capacity R) (capacity C) := by
  let s := V.fin.toFinset
  have hs : V.supp ⊆ s := fun _ h => V.fin.mem_toFinset.mpr h
  let m := max (capacity R) (capacity C) / Real.log 2
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have eq : m * Real.log 2 = max (capacity R) (capacity C) := div_mul_cancel₀ _ p.ne'
  have lim : Tendsto (fun n : ℕ => (⌈m * n⌉₊ + s.card : ℝ) / n) atTop (𝓝 m) := by
    have pm : 0 ≤ m := div_nonneg ((cap_nn R).trans (le_max_left ..)) p.le
    simpa [Function.comp_def, add_div] using
      ((tendsto_nat_ceil_mul_div_atTop pm).comp tendsto_natCast_atTop_atTop).add
        (tendsto_const_div_atTop_nhds_zero_nat (s.card : ℝ))
  rw [← eq]
  refine ge_of_tendsto ((lim.mul_const _).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀' (by positivity)]
  let k := ⌈m * n⌉₊ + s.card
  have len {x : ℝ} (hx : x ≤ max (capacity R) (capacity C)) :
      n * x + s.card * Real.log 2 ≤ k * Real.log 2 := by
    rw [← eq] at hx
    unfold k
    rw [Nat.cast_add, add_mul]
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm _ m]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) p.le
  obtain ⟨b, g, hg⟩ := (hr.power n).encode ((V.supp_pow n).trans hs)
    (n := k) (by rw [cap_pow]; exact len (le_max_right ..))
  obtain ⟨f⟩ := bool_embed (R := Fin n → R) (n := k)
    (by
      rw [cap_pow]
      exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) p.le)).trans
        (len (le_max_left ..)))
  have bits' (o) : Bits (fun i x => f (fun j => (x j).1) i)
      (fun i x => g i (fun j => (x j).2)) (fun _ => o) b ((front R o V).pow n) := by
    intro z x y
    change (∀ j, (z = o → (x j).1 = (y j).1) ∧ V.rel z (x j).2 (y j).2) ↔ _
    rw [forall_and, ← hg]
    refine and_congr ?_ Iff.rfl
    rw [forall_comm, @forall_comm (Fin k), ← funext_iff]
    simp only [← funext_iff, f.injective.eq_iff]
  have hv (o) := sep_front R o hr.sep
  have d' := bits τ hS (h.pi (Fin n)) hd hδ ((hv _).pow _) ((hv _).pow _) (bits' a) (bits' _)
  unfold View.pow at d'
  rw [τ.debt_pi (fun _ => hv _) (fun _ => hv _) h.nz] at d'
  simpa [k] using d'

end Shuttle

end OAI.NumberTheory.HeckeWeil.T
