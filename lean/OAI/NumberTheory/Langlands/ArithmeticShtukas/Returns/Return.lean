module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Returns.Recurrence
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Choosing lags for recurrence, detection and trace displacement

We never need to vary the index of lags. Use a common-time rounding
construction, which ensures

* separation **in order** and stability;
* primary-primary comparison: the clocks match in the limit and the
  motions match in the limit (their ratio tends to the identity);
* primary-helper comparison: the clocks match in the limit.

We need a variant to read the trace displacement formula: the primary
turns are modified by large positive buffers (spaced and multiples),
so subtracting any displacement on a prescribed list keeps parking.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Returns

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N}

variable (g s)

/-- Relative speed. -/
def speed {m : ℕ} (i : Fin m) : ℤ := i.val + 1

/-- Turns on a ray, plus offsets. -/
def land (d : Donor K) (c : s.Packet → ℤ) : Lander g K s I :=
  ⟨d, fun i j => laps d.P i * speed j + c j⟩

variable (d : Donor K) (c : s.Packet → ℤ)

private lemma high_aux (b : ℤ) {v : ℤ} (hv : 1 ≤ v) :
    Tendsto (fun i => laps d.P i * v + b) frame.f atTop := by
  have h := tendsto_laps d.P_pos
  refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_mono' _ ?_ h)
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with _ hi
  exact le_mul_of_one_le_right hi hv

lemma high (j) : Tendsto (fun i => (land g s d c).k i j) frame.f atTop :=
  high_aux d _ (by simp [speed])

lemma sep {a b : s.Packet} (h : a < b) :
    Tendsto (fun i => (land g s d c).k i b - (land g s d c).k i a) frame.f atTop := by
  have hv : 1 ≤ speed b - speed a := by unfold speed; have : a.val < b.val := h; omega
  simpa only [mul_sub, land, add_sub_add_comm] using high_aux d (c b - c a) hv

lemma escapes : Lags.Escapes frame (land g s d c).k :=
  Lags.escapes_of_lt (high g s d c) (fun _ _ h => sep g s d c h)

lemma mono : ∀ᶠ i in frame.f, StrictMono ((land g s d c).k i) := by
  simp only [StrictMono, eventually_all]
  intro a b h
  filter_upwards [(sep g s d c h).eventually (eventually_gt_atTop 0)] with _ hi
  exact sub_pos.mp hi

lemma frob : ∀ᶠ i in frame.f, ∀ j,
    g.frob ((land g s d c).motion i j) = g.frob (d.frobs c j) := by
  have h : ∀ᶠ z in 𝓝 (1 : Gal(g.E/ℚ)), z = 1 := by simp [nhds_discrete]
  filter_upwards [(tendsto_pow (g.frob d.F) d.P).eventually h] with i hi
  intro j
  change g.frob (d.F ^ (_ * speed j + c j)) = g.frob (d.F ^ c j)
  rw [map_zpow, map_zpow, zpow_add, zpow_mul, hi, one_zpow, one_mul]

lemma ok (hd : d.p ∉ g.S₀) (hc : g.Fixes (d.frobs c ∘ s.pack)) :
    (land g s d c).OK frame := by
  refine ⟨⟨hd, fun j => high g s d c (s.pack j), ?_, ?_⟩, escapes ..⟩
  · filter_upwards [mono g s d c] with i hi
    exact hi.monotone.comp s.pack_mono
  · filter_upwards [frob g s d c] with i hi
    change g.Fixes ((land g s d c).motion i ∘ s.pack)
    simpa only [Config.Fixes, Function.comp_apply, g.perm_apply, hi] using hc

lemma ok_zero (hd : d.p ∉ g.S₀) : (land g s d 0).OK frame := by
  apply ok _ _ _ _ hd
  rw [Donor.frobs_zero]
  exact Config.Fixes.one

/-- Limit lags bump by the prescribed offset. -/
lemma delay (j : s.Packet) :
    Tendsto (fun i => ((land g s d c).k i j : ℝ) * d.P - time i * speed j)
      frame.f (𝓝 (c j * d.P)) := by
  have h := ((tendsto_laps_mul_sub d.P_pos).mul_const (speed j : ℝ)).add_const (c j * d.P)
  rw [zero_mul, zero_add] at h
  convert h using 1
  ext i
  simp only [land, Int.cast_add, Int.cast_mul]
  ring

variable (e : Donor K)

lemma delay_sub (j : s.Packet) :
    Tendsto (fun i => (land g s d c).k i j * d.P - (land g s e 0).k i j * e.P)
      frame.f (𝓝 (c j * d.P)) := by
  simpa only [sub_sub_sub_cancel_right, Pi.zero_apply, Int.cast_zero, zero_mul, sub_zero]
    using (delay g s d c j).sub (delay g s e 0 j)

lemma offset : Tendsto ((land g s d c).lag - (land g s e 0).lag)
    frame.f (𝓝 (g.d.highOnly (fun j => c (s.pack j) * d.P))) := by
  apply tendsto_pi_nhds.mpr
  simp only [Pi.sub_apply, Lander.lag]
  rintro (j | j)
  · simp only [Lists.highOnly_inl, Lists.highLag_inl, sub_zero]; exact tendsto_const_nhds
  · simp only [Lists.highOnly_inr, Lists.highLag_inr]
    exact delay_sub g s d c e (s.pack j)

lemma motion_fst (i j) : ((land g s d c).motion i j).1.toAdd =
    (land g s d c).k i j * d.P := by
  change (d.F.1 ^ _).toAdd = _
  rw [toAdd_zpow, zsmul_eq_mul, d.time]
  rfl

lemma motion_snd (j) : Tendsto (fun i => ((land g s d 0).motion i j).2)
    frame.f (𝓝 1) := by
  change Tendsto (fun i => d.F.2 ^ (_ * _ + (0:ℤ))) _ _
  simpa only [add_zero, zpow_mul, one_zpow] using (tendsto_pow d.F.2 d.P).zpow (speed j)

/-- The two landers return to each other on motions. -/
lemma close : Tendsto (fun i => (land g s d 0).motion i * ((land g s e 0).motion i)⁻¹)
    frame.f (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro j
  rw [Prod.tendsto_iff]
  constructor
  · change Tendsto (fun i =>
      ((land g s d 0).motion i j).1.toAdd + -((land g s e 0).motion i j).1.toAdd) _ (𝓝 0)
    simpa only [motion_fst, ← sub_eq_add_neg, Pi.zero_apply, Int.cast_zero, zero_mul] using
      delay_sub g s d 0 e j
  · have h := (motion_snd g s d j).mul (motion_snd g s e j).inv
    rw [mul_inv_cancel] at h
    exact h

variable {d e}

/-- Standard meetup. -/
lemma meets (hd : d.p ∉ g.S₀) (he : e.p ∉ g.S₀) (he' : g.SplitAt e) (ne : d.p ≠ e.p) :
    (land g s d 0).Meets (land g s e 0) frame := by
  refine ⟨ok_zero _ _ _ hd, ok_zero _ _ _ he, he', ne, fun _ => 0, fun _ => le_rfl,
    monotone_const, fun _ => ?_, ?_⟩
  · rw [add_zero]
    exact Lists.half_le_log e.p.property.one_lt
  · simpa only [Pi.zero_apply, Int.cast_zero, zero_mul] using offset g s d 0 e

section Buffer

lemma land_minus (d : Donor K) (r) : (land g s d c).minus r = land g s d (c - r) := by
  apply Lander.ext
  · rfl
  ext i j
  exact add_sub_assoc ..

variable {g s}

/-- Common offsets for trace comparison. -/
private lemma buffer (g : Config F) (s : Stage g.d.N) (d : Donor K)
    (D : Finset (s.Packet → ℤ)) :
    ∃ c : s.Packet → ℤ, (∀ j, g.frob (d.frobs c j) = 1) ∧
      ∀ r ∈ D, 0 ≤ c - r ∧ Monotone (c - r) := by
  let N := Nat.card (Gal(g.E/ℚ))
  let f (q : (s.Packet → ℤ) × s.Packet) := |q.1 q.2|
  obtain ⟨b, hb⟩ := ((D ×ˢ Finset.univ).finite_toSet.image f).bddAbove
  let M := max 0 (b + b) * (N : ℤ)
  have hM : max 0 (b + b) ≤ M :=
    le_mul_of_one_le_right (le_max_left ..) (by have : 0 < N := Nat.card_pos; omega)
  have hM₀ : 0 ≤ M := (le_max_left ..).trans hM
  refine ⟨fun j => M * speed j, ?_, ?_⟩
  · intro j
    change g.frob (d.F ^ (M * speed j)) = 1
    dsimp only [M]
    rw [map_zpow, zpow_mul, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  intro r hr
  have bound (j) : |r j| ≤ b :=
    hb ⟨(r, j), Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩
  constructor
  · intro j
    change 0 ≤ M * speed j - r j
    have : M ≤ M * speed j := le_mul_of_one_le_right hM₀ (by simp [speed])
    have := abs_le.mp (bound j)
    omega
  · intro a b' le
    rcases le.eq_or_lt with rfl | h
    · exact le_rfl
    have : M * speed a + M ≤ M * speed b' := by
      rw [← mul_add_one]
      apply mul_le_mul_of_nonneg_left _ hM₀
      have : a.val < b'.val := h
      unfold speed; omega
    have := abs_le.mp (bound a)
    have := abs_le.mp (bound b')
    change M * speed a - r a ≤ M * speed b' - r b'
    omega

variable (g s) [HasDonors g K]

/-- Parking after simultaneous offsets. -/
lemma exists_buffer (hd : d.p ∉ g.S₀) (D : Finset (s.Packet → ℤ))
    (hD : ∀ r ∈ D, g.Fixes (d.frobs r ∘ s.pack))
    (S : Finset Nat.Primes) :
    ∃ c : s.Packet → ℤ, ∃ e : Donor K, e.p ∉ S ∧
      ∀ r ∈ D, ((land g s d c).minus r).Meets (land g s e 0) frame := by
  obtain ⟨c, hf, hc⟩ := buffer g s d D
  let δ (q : (s.Packet → ℤ) × s.Packet) := ((c - q.1) q.2 : ℤ) * d.P
  obtain ⟨b, hb⟩ := ((D ×ˢ Finset.univ).finite_toSet.image δ).bddAbove
  obtain ⟨e, he, hP, hsplit⟩ :=
    HasDonors.exists g K 1 (insert d.p (S ∪ g.S₀)) (1/2 + b)
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at he
  refine ⟨c, e, he.2.1, ?_⟩
  intro r hr
  rw [land_minus]
  refine ⟨ok _ _ _ _ hd ?_, ok_zero _ _ _ he.2.2, hsplit, Ne.symm he.1,
    fun j => δ (r, s.pack j), ?_, ?_, ?_, offset ..⟩
  · have h : g.Fixes (d.frobs c ∘ s.pack) := by
      intro j
      rw [g.perm_apply, Function.comp_apply, hf, map_one]
      rfl
    rw [sub_eq_add_neg, Donor.frobs_add, Donor.frobs_neg]
    exact h.mul (hD r hr).inv
  · intro j
    exact mul_nonneg (Int.cast_nonneg ((hc r hr).1 _)) d.P_pos.le
  · intro _ _ h
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr ((hc r hr).2 (s.pack_mono h))) d.P_pos.le
  · intro j
    have : δ (r, s.pack j) ≤ b :=
      hb ⟨_, Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩
    exact (by gcongr : 1/2 + δ (r, s.pack j) ≤ 1/2 + b).trans hP.le

end Buffer
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Returns
