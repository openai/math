module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular.RouteCost

/-!
# Arithmetic of discounted caps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount

open ED Cap

variable {R : Type} [CommRing R] [Algebra K0 R]
variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] {B : Budget R U}
variable [Quartic] [Package] {M : ℕ}

variable {T : Shape B ℝ} {d d' L a : U} {f g : ℝ} {x y : Pulse B (J M)}
  {c e : Line B.Trunc}

lemma mono (h : T.Discount d L a f x c) (hr : T.Regular)
    (hL : 0 ≤ L) (hd : d ≤ d') (hg : f ≤ g) :
    T.Discount d' L a g x c := by
  obtain ⟨t, ht, ℓ, hℓ, u⟩ := h
  exact ⟨t, ht, ℓ, hℓ, u.mono (hr.route_mono (by gcongr) (by gcongr) hg)⟩

lemma baseline (h : T.Discount d L a f x c) (hr : T.Regular)
    (ha : 0 ≤ a) (s : ℝ) (hs : 0 ≤ s) (hd : d ≤ d' + s • a) :
    T.Discount d' L a f x c := by
  obtain ⟨t, ht, ℓ, hℓ, u⟩ := h
  refine ⟨s + t, add_nonneg hs ht, ℓ, hℓ,
    u.mono (hr.route_mono ?_ ?_ le_rfl)⟩
  · rw [add_smul, ← add_assoc, add_right_comm d' L]
    gcongr
  · gcongr
    exact le_add_of_nonneg_left hs

omit [Algebra K0 R] [Quartic] [Package] in
private lemma blank_route (hr : T.Regular) (v b : U) (r : ℝ) :
    (sharp B).route v b r ≤ T.route v b r := by
  intro z hz
  rw [mem_route] at *
  refine ⟨hz.1, fun J hJ p s hp hs => ?_⟩
  obtain ⟨hs', eq⟩ := mem_sharp_level.mp (hz.2 J hJ p s hp hs)
  rcases le_or_gt s 0 with h | h
  · rwa [hr.nonpos h]
  · rw [eq h]; exact zero_mem _

/-- A blank passive estimate can treat its fee as purely active. -/
lemma of_blank (h : (sharp B).Discount d a 0 f x c) (hr : T.Regular)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hf : 0 ≤ f) :
    T.Discount d L a f x c := by
  obtain ⟨t, -, ℓ, hℓ, u⟩ := h
  simp only [smul_zero, add_zero] at u
  refine ⟨max 1 f, hf.trans (le_max_right ..), ℓ, hℓ,
    (u.mono (blank_route hr _ _ _)).mono (hr.route_mono ?_ ?_ le_rfl)⟩
  · apply add_le_add (le_add_of_nonneg_right hL)
    exact le_smul_of_one_le_left ha (le_max_left ..)
  · exact le_add_of_nonneg_of_le (smul_nonneg hf hL)
      (smul_le_smul_of_nonneg_right (le_max_right ..) ha)

variable (hr : T.Regular) (ha : 0 ≤ a) (hL : 0 ≤ L) (hf : 0 ≤ f)
include hr ha

private def route (T : Shape B ℝ) (d L a : U) (f t k : ℝ) :=
  T.route (d + L + t • a) (k • (f • L + t • a)) (k * f)

private lemma plain {z : Line B.Trunc} {s t : ℝ} (hle : s ≤ t)
    (hz : Under (T.route (d + L + s • a) (f • L + s • a) f) z) :
    Under (route T d L a f t 1) z := by
  rw [route, one_smul, one_mul]
  exact hz.mono (hr.route_mono (by gcongr) (by gcongr) le_rfl)

omit [Algebra K0 R] [Quartic] [Package] in
private lemma step {t k : ℝ} (ht : 0 ≤ t) (hk : 1 ≤ k) :
    route T d L a f t k ≤ T.route (d + L + (k * t) • a) ((k * f) • L + (k * t) • a) (k * f) := by
  refine hr.route_mono ?_ ?_ le_rfl
  · exact add_le_add le_rfl (smul_le_smul_of_nonneg_right
      (le_mul_of_one_le_left ht hk) ha)
  · rw [smul_add, mul_smul, mul_smul]

variable [B.Scalar]
include hL hf

omit [Quartic] [Package] in
private lemma cost (d : U) {t : ℝ} (ht : 0 ≤ t) : Cost (route T d L a f t) :=
  hr.cost_route _ (add_nonneg (smul_nonneg hf hL) (smul_nonneg ht ha)) hf

lemma zero : T.Discount d L a f (0 : Pulse B (J M)) 0 := by
  refine ⟨0, le_rfl, 0, map_zero _, ?_⟩
  simpa only [map_zero, sub_zero, route, one_smul, one_mul] using
    Under.zero (cost hr ha hL hf d le_rfl) zero_le_one

lemma add (h : T.Discount d L a f x c) (k : T.Discount d L a f y e) :
    T.Discount d L a (10 * f) (x + y) (c + e) := by
  obtain ⟨s, hs, ℓ, rfl, u⟩ := h
  obtain ⟨t, -, ℓ', rfl, v⟩ := k
  have ht := hs.trans (le_max_left s t)
  refine ⟨10 * max s t, by positivity, ℓ + ℓ', map_add .., ?_⟩
  rw [map_add, add_sub_add_comm]
  have h := (plain hr ha (le_max_left ..) u).add (plain hr ha (le_max_right ..) v)
    (cost hr ha hL hf d ht) zero_le_one
  rw [mul_one] at h
  exact h.mono (step hr ha ht (by norm_num))

lemma zsmul (h : T.Discount d L a f x c) (n : ℤ) :
    T.Discount d L a ((2 * (n : ℝ) ^ 2 + 1) * f) (n • x) (n • c) := by
  obtain ⟨t, ht, ℓ, rfl, u⟩ := h
  refine ⟨(2 * (n : ℝ) ^ 2 + 1) * t, by positivity, n • ℓ, map_zsmul .., ?_⟩
  rw [map_zsmul, ← smul_sub]
  have h := (plain hr ha le_rfl u).zsmul (cost hr ha hL hf d ht) zero_le_one n
  rw [mul_one] at h
  exact h.mono (step hr ha ht (by nlinarith))

lemma nsmul (h : T.Discount d L a f x c) (n : ℕ) :
    T.Discount d L a ((2 * (n : ℝ) ^ 2 + 1) * f) (n • x) (n • c) := by
  simpa using h.zsmul hr ha hL hf n

lemma neg (h : T.Discount d L a f x c) :
    T.Discount d L a (3 * f) (-x) (-c) := by
  convert h.zsmul hr ha hL hf (-1) using 1 <;> norm_num

lemma sub (h : T.Discount d L a f x c) (k : T.Discount d L a f y e) :
    T.Discount d L a (30 * f) (x - y) (c - e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, show 30 * f = 10 * (3 * f) by ring]
  exact (h.mono hr hL le_rfl (by linarith)).add hr ha hL (by positivity) (k.neg hr ha hL hf)

lemma sum {ι : Type*} {x : ι → Pulse B (J M)} {c : ι → Line B.Trunc} {s : Finset ι}
    (h : ∀ i ∈ s, T.Discount d L a f (x i) (c i)) :
    T.Discount d L a (10 ^ s.card * f) (∑ i ∈ s, x i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (M := M) (d := d) hr ha hL hf
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc, Finset.sum_insert hi,
      Finset.sum_insert hi]
    apply add hr ha hL (by positivity)
    · exact (h _ (Finset.mem_insert_self ..)).mono hr hL le_rfl
        (le_mul_of_one_le_left hf (one_le_pow₀ (by norm_num)))
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Recover the estimate for a prescribed label. -/
lemma label [NeZero M] (h : T.Discount d L a f x c) (ℓ : Label B.Trunc (J M))
    (hℓ : Color.of B.quiet ℓ = x) :
    ∃ t : ℝ, 0 ≤ t ∧
      Under (T.route (d + L + t • a) ((10 * f) • L + t • a) (10 * f)) (c - J.tor M _ ℓ) := by
  obtain ⟨t, ht, ℓ', hℓ', u⟩ := h
  have hz : Under (route T d L a f t 1) (J.tor M _ (ℓ' - ℓ)) := by
    rw [route, one_smul, one_mul]
    refine ⟨_, J.caps_reference _, (hr.reference_route hf ?_).mono
      (hr.route_mono le_rfl ?_ le_rfl)⟩
    · rw [map_sub, hℓ', hℓ, sub_self]
      exact zero_mem _
    · exact add_nonneg (smul_nonneg hf hL) (smul_nonneg ht ha)
  have g := (plain hr ha le_rfl u).add hz (cost hr ha hL hf d ht) zero_le_one
  rw [mul_one, map_sub, ← add_sub_assoc, sub_add_cancel] at g
  exact ⟨10 * t, by positivity, g.mono (step hr ha ht (by norm_num))⟩

omit ha in
lemma of_pulse [NeZero M] (hx : x ∈ T.pulse (J M) d (1 - f)) :
    T.Discount d L a f x 0 := by
  obtain ⟨ℓ, hℓ⟩ := Color.of_surjective B.quiet (-x)
  refine ⟨0, le_rfl, -ℓ, by rw [map_neg, hℓ, neg_neg], ?_⟩
  rw [map_neg, zero_sub, neg_neg, zero_smul, add_zero, add_zero]
  refine ⟨_, J.caps_reference _, (hr.reference_route hf ?_).mono
    (hr.route_mono (le_add_of_nonneg_right hL) (smul_nonneg hf hL) le_rfl)⟩
  rw [hℓ]
  exact neg_mem hx

omit ha hf [B.Scalar] in
lemma of_gauge {r : ℝ} [NeZero M] (hr' : 0 < r) (hx : B.Gauge d r x) :
    T.Discount d L a ((r / M) ^ 2) (-x) 0 := by
  obtain ⟨ℓ, hℓ, u⟩ := hx.2.2
  refine ⟨0, le_rfl, -ℓ, by rw [map_neg, hℓ], ?_⟩
  rw [map_neg, zero_sub, neg_neg, zero_smul, add_zero, add_zero]
  refine u.mono ?_
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  exact (hr.low_le_route (by positivity)).trans
    (hr.route_mono (le_add_of_nonneg_right hL) (smul_nonneg (by positivity) hL) le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount
