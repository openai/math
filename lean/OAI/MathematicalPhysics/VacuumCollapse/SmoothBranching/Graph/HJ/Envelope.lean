module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow

/-!
# Envelope for jet induction in the block iteration

We need invariant bounds on all derivatives near the source. In the highest
derivative the recurrence has contraction factor `1/2`; the remaining
error is polynomial in lower derivatives and in flow coefficients. Flow
coefficients may grow towards the past, but slower than every exponential.
Thus backwards-indexed (increasing towards past) envelope bounds on jets
can be built inductively, propagating the same growth class.

At low orders we can use uniform bounds, independent of high-order inputs.
The order of choices here matters for the smallness hypotheses in the
iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter

/-- `j`: derivative order; `k`: block index (increases towards past);
`d`: polynomial loss; `J`: top low order; `b`: baseline low bound;
`C`: high-order flow bounds; `K`: output slab bound; `A`: envelope. -/
structure Envelope (d : ℕ → ℕ) (J : ℕ) (b : ℝ)
    (C : ℕ → ℕ → ℝ) (K : ℝ) (A : ℕ → ℕ → ℝ) : Prop where
  lo (j k : ℕ) : b ≤ A j k
  step (j k : ℕ) (hj : 2 ≤ j) (D : ℝ) (hD : 0 ≤ D)
    (hlo : j ≤ J → D ≤ b) (hhi : J < j → D ≤ C j (k + 1)) :
    A j (k + 1) / 2 + (2 + b + D + D + A (j - 1) (k + 1)) ^ (d j) ≤ A j k
  slab (k : ℕ) : (2 + b + b + b + A J k) ^ (d J) ≤ K

namespace Envelope

local notation "SlowSeq" => Slow atTop Nat.cast

/-! ### Least majorant with bounded forward ratio -/

private def Major (f g : ℕ → ℝ) : Prop :=
  (∀ k, f k ≤ g k) ∧ (∀ k, g (k + 1) ≤ g k * (3 / 2))

private def temper (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  sInf {y | ∃ g, Major f g ∧ y = g k}

private lemma temper_le {f g : ℕ → ℝ} (h : Major f g) (k : ℕ) :
    temper f k ≤ g k := by
  refine csInf_le ⟨f k, ?_⟩ ⟨g, h, rfl⟩
  rintro _ ⟨_, hm, rfl⟩
  exact hm.1 k

private lemma major_temper {f : ℕ → ℝ} (h : ∃ g, Major f g) : Major f (temper f) := by
  obtain ⟨g, hg⟩ := h
  constructor
  · intro k
    refine le_csInf ⟨g k, g, hg, rfl⟩ ?_
    rintro _ ⟨_, hm, rfl⟩
    exact hm.1 k
  · intro k
    rw [← div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)]
    refine le_csInf ⟨g k, g, hg, rfl⟩ ?_
    rintro _ ⟨_, hm, rfl⟩
    exact (div_le_iff₀ (by norm_num)).mpr ((temper_le hm _).trans (hm.2 k))

open Asymptotics in
private lemma temper_slow {f : ℕ → ℝ} (hf : SlowSeq f) (h0 : ∀ k, 0 ≤ f k) :
    Major f (temper f) ∧ SlowSeq (temper f) := by
  -- For each rate q > 1 there is an exponential majorant costing at most O(q ^ k).
  have geom (r : ℝ) (hr : 1 < r) :
      ∃ g, Major f g ∧ ∃ c : ℝ, ∀ k, g k ≤ c * r ^ k := by
    let q := min r (3 / 2)
    have hq : 1 < q := lt_min hr (by norm_num)
    have qp := zero_lt_one.trans hq
    have big : f =O[atTop] (fun k => q ^ k) :=
      (slow_nat_iff (n := id)).mp hf q hq
    obtain ⟨c, bd⟩ := (isBigO_nat_atTop_iff
      (g := fun k => q ^ k) (fun k h => ((pow_pos qp k).ne' h).elim)).mp big
    have hc : 0 ≤ c := by
      have h := (norm_nonneg _).trans (bd 0)
      rwa [pow_zero, norm_one, mul_one] at h
    refine ⟨fun k => c * q ^ k, ⟨?_, ?_⟩, c, ?_⟩
    · intro k
      have h := (le_abs_self (f k)).trans (bd k)
      rwa [Real.norm_of_nonneg (pow_nonneg qp.le _)] at h
    · intro k
      dsimp only
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (min_le_right ..) (mul_nonneg hc (pow_nonneg qp.le _))
    · exact fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ qp.le (min_le_left ..) _) hc
  have m : Major f (temper f) := by
    obtain ⟨g, hg, -⟩ := geom 2 (by norm_num)
    exact major_temper ⟨g, hg⟩
  refine ⟨m, (slow_nat_iff (n := id)).mpr (fun r hr => ?_)⟩
  change temper f =O[atTop] (fun k => r ^ k)
  obtain ⟨g, hg, c, bd⟩ := geom r hr
  refine isBigO_iff.mpr ⟨c, Eventually.of_forall fun k => ?_⟩
  rw [Real.norm_of_nonneg ((h0 k).trans (m.1 k)),
    Real.norm_of_nonneg (pow_nonneg (zero_lt_one.trans hr).le _)]
  exact (temper_le hg k).trans (bd k)

/-! ### Construction -/

private def poly (b : ℝ) (p : ℕ) (c x : ℝ) :=
  (2 + b + c + c + x) ^ p

private def force (b : ℝ) (p : ℕ) (c x : ℝ) :=
  b + 6 * poly b p c x

private def coeff (J : ℕ) (b : ℝ) (C : ℕ → ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  if j ≤ J then (fun _ => b) else (fun k => |C j k|)

private def tower (d : ℕ → ℕ) (b : ℝ) (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => b
  | j + 1 => temper (fun k => force b (d (j + 1)) (c (j + 1) k) (tower d b c j k))

private def bound (d : ℕ → ℕ) (b : ℝ) : ℕ → ℝ
  | 0 => b
  | j + 1 => force b (d (j + 1)) b (bound d b j)

variable {b c x c' x' : ℝ} {p : ℕ}

private lemma force_ge (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    b ≤ force b p c x := by
  unfold force poly
  exact le_add_of_nonneg_right (by positivity)

private lemma poly_mono (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (cc : c ≤ c') (xx : x ≤ x') : poly b p c x ≤ poly b p c' x' :=
  pow_le_pow_left₀ (by positivity)
    (add_le_add (add_le_add (add_le_add le_rfl cc) cc) xx) p

private lemma temper_force_spec {c f : ℕ → ℝ} (hb : 0 ≤ b) (p : ℕ)
    (sc : SlowSeq c) (hc : ∀ k, 0 ≤ c k)
    (sf : SlowSeq f) (hf : ∀ k, 0 ≤ f k) :
    let g := fun k => force b p (c k) (f k)
    Major g (temper g) ∧ SlowSeq (temper g) :=
  temper_slow
    ((slow_const b).add ((slow_const 6).mul
      (((((slow_const (2 + b)).add sc).add sc).add sf).pow p)))
    (fun k => hb.trans (force_ge hb (hc k) (hf k)))

private lemma tower_good (d : ℕ → ℕ) {c : ℕ → ℕ → ℝ} (hb : 0 ≤ b)
    (sc : ∀ j, SlowSeq (c j)) (hc : ∀ j k, 0 ≤ c j k) (j : ℕ) :
    SlowSeq (tower d b c j) ∧ ∀ k, b ≤ tower d b c j k := by
  induction j with
  | zero =>
    rw [tower]
    exact ⟨slow_const b, fun _ => le_rfl⟩
  | succ j ih =>
    have nn k := hb.trans (ih.2 k)
    obtain ⟨m, s⟩ := temper_force_spec hb (d (j + 1)) (sc (j + 1)) (hc (j + 1)) ih.1 nn
    rw [tower]
    exact ⟨s, fun k => (force_ge hb (hc _ k) (nn k)).trans (m.1 k)⟩

private lemma absorb {e z z' : ℝ} (hb : 0 ≤ b)
    (big : b + 6 * e ≤ z') (ratio : z' ≤ z * (3 / 2)) :
    z' / 2 + e ≤ z := by
  linarith only [hb, big, ratio]

private lemma tower_step (d : ℕ → ℕ) {c : ℕ → ℕ → ℝ} (hb : 0 ≤ b)
    (sc : ∀ j, SlowSeq (c j)) (hc : ∀ j k, 0 ≤ c j k) (j k : ℕ)
    (D : ℝ) (hD : 0 ≤ D) (le : D ≤ c (j + 1) (k + 1)) :
    tower d b c (j + 1) (k + 1) / 2 + poly b (d (j + 1)) D (tower d b c j (k + 1)) ≤
      tower d b c (j + 1) k := by
  obtain ⟨s, lo⟩ := tower_good d hb sc hc j
  have nn k := hb.trans (lo k)
  have m := (temper_force_spec hb (d (j + 1)) (sc (j + 1)) (hc (j + 1)) s nn).1
  rw [tower]
  exact (add_le_add le_rfl (poly_mono hb hD (nn _) le le_rfl)).trans
    (absorb hb (m.1 _) (m.2 _))

private lemma tower_bound (d : ℕ → ℕ) {c : ℕ → ℕ → ℝ} (hb : 0 ≤ b)
    (nn : ∀ j k, 0 ≤ tower d b c j k) (J : ℕ) (low : ∀ j ≤ J, ∀ k, c j k = b)
    (j : ℕ) (hj : j ≤ J) : ∀ k, tower d b c j k ≤ bound d b j := by
  induction j with
  | zero =>
    rw [tower, bound]
    exact fun _ => le_rfl
  | succ j ih =>
    specialize ih (Nat.le_of_succ_le hj)
    rw [tower, bound]
    intro k
    refine temper_le (g := fun _ => force b (d (j + 1)) b (bound d b j)) ⟨?_, ?_⟩ k
    · intro n
      rw [low _ hj n]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (poly_mono hb hb (nn j n) le_rfl (ih n)) (by norm_num))
    · exact fun _ => le_mul_of_one_le_right
        (hb.trans (force_ge hb hb ((nn j k).trans (ih k)))) (by norm_num)

end Envelope

open Envelope in
/-- Build an envelope; the low bound is chosen before seeing the high bounds. -/
theorem exists_envelope (d : ℕ → ℕ) (J : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    ∃ K ≥ b, ∀ C : ℕ → ℕ → ℝ, (∀ j, Slow atTop Nat.cast (C j)) →
      ∃ A, Envelope d J b C K A := by
  have hb0 := zero_le_one.trans hb
  refine ⟨max b (poly b (d J) b (bound d b J)), le_max_left .., ?_⟩
  intro C sc
  let c := coeff J b C
  have sc' (j : ℕ) : Slow atTop Nat.cast (c j) := by
    unfold c coeff
    split
    · exact slow_const b
    · exact (sc j).norm
  have hc (j k : ℕ) : 0 ≤ c j k := by
    unfold c coeff
    split
    · exact hb0
    · exact abs_nonneg _
  have lo j := (tower_good d hb0 sc' hc j).2
  have nn j k := hb0.trans (lo j k)
  refine ⟨tower d b c, lo, ?_, ?_⟩
  · rintro (_ | j) k hj D hD hlo hhi
    · exact absurd hj (by decide)
    · apply tower_step d hb0 sc' hc j k D hD
      unfold c coeff
      split
      · exact hlo ‹_›
      · exact (hhi (lt_of_not_ge ‹_›)).trans (le_abs_self _)
  · have low : ∀ j ≤ J, ∀ k, c j k = b := by
      intro j hj k
      unfold c coeff
      rw [ite_eq_left hj]
    exact fun k => le_max_of_le_right (poly_mono hb0 hb0 (nn J k) le_rfl
      (tower_bound d hb0 nn J low J le_rfl k))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
