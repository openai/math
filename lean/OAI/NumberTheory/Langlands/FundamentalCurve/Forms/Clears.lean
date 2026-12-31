module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.MaskBaire

/-!
# Clearing in rank

Technicalities about sequences in B=A[1/w], which we want to approximate (after
a common clearing factor) by elements of A[1/g], for g already a unit in B.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

variable {A B : Type} [CommRing A] [CommRing B]

namespace Gauge

def close (r : Gauge A) (S : Subring A) : Subring A where
  carrier := {x | ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, r (x-y) ≤ ε}
  zero_mem' _ h := ⟨0, S.zero_mem, by rw [sub_zero, r.zero]; exact h.le⟩
  one_mem' _ h := ⟨1, S.one_mem, by rw [sub_self, r.zero]; exact h.le⟩
  neg_mem' := by
    intro x hx ε hε
    obtain ⟨y, hy, he⟩ := hx ε hε
    exact ⟨-y, S.neg_mem hy, by rwa [← neg_sub', r.neg]⟩
  add_mem' := by
    intro x y hx hy ε hε
    obtain ⟨a, ha, hx⟩ := hx _ (half_pos hε)
    obtain ⟨b, hb, hy⟩ := hy _ (half_pos hε)
    exact ⟨a+b, S.add_mem ha hb, by
      rw [add_sub_add_comm]
      exact (r.add ..).trans ((add_le_add hx hy).trans (add_halves ε).le)⟩
  mul_mem' := by
    intro x y hx hy ε hε
    obtain ⟨a, ha, hx⟩ := hx _ (half_pos hε)
    obtain ⟨b, hb, hy⟩ := hy _ (half_pos hε)
    exact ⟨a*b, S.mul_mem ha hb, by
      rw [show x*y-a*b = y*(x-a)+a*(y-b) by ring]
      exact (r.add ..).trans ((add_le_add ((r.mul ..).trans hx)
        ((r.mul ..).trans hy)).trans (add_halves ε).le)⟩

lemma le_close (r : Gauge A) (S : Subring A) : S ≤ r.close S :=
  fun x hx _ h => ⟨x, hx, by rw [sub_self, r.zero]; exact h.le⟩

lemma close_anti {r r' : Gauge A} (h : ∀ x, r' x ≤ r x) (S : Subring A) :
    r.close S ≤ r'.close S := by
  intro x hx ε hε
  obtain ⟨a, ha, he⟩ := hx ε hε
  exact ⟨a, ha, (h _).trans he⟩

end Gauge

namespace Mask

/-- Absolute continuity. -/
def AC (m : Mask A) (r : Gauge A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s, mass s ≤ δ → r (m s) ≤ ε

lemma AC.closed {m : Mask A} {r : Gauge A} (h : m.AC r)
    (S : Subring A) (w : A) : m.Closed {x | w*x ∈ r.close S} := by
  intro a ha
  change ¬ ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, _ at ha
  push Not at ha
  obtain ⟨ε, hε, ha⟩ := ha
  obtain ⟨δ, hδ, hm⟩ := h _ (half_pos hε)
  refine ⟨δ, hδ, fun s hs x hx hbad => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hbad _ (half_pos hε)
  have dvd : m s ∣ w*(a-x) := by
    have h0 : m sᶜ * (a-x) = 0 := by rw [mul_sub, hx, sub_self]
    rw [m.compl, sub_mul, one_mul, sub_eq_zero] at h0
    rw [h0]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  apply (ha y hy).not_ge
  rw [show w*a-y = w*(a-x)+(w*x-y) by ring]
  exact (r.add ..).trans ((add_le_add ((r.of_dvd dvd).trans (hm _ hs)) hxy).trans
    (add_halves ε).le)

end Mask

/-- Sequences cleared by a common power. -/
def Clears (S : Subring A) (w : A) (x : ℕ → A) : Prop :=
  ∃ k : ℕ, ∀ n, w^k*x n ∈ S

namespace Clears

variable {S T : Subring A} {w : A} {x y : ℕ → A}

lemma mono (h : Clears S w x) (hst : S ≤ T) : Clears T w x :=
  ⟨_, fun n => hst (h.choose_spec n)⟩

lemma comp (h : Clears S w x) (f : ℕ → ℕ) : Clears S w (fun n => x (f n)) :=
  ⟨_, fun n => h.choose_spec (f n)⟩

lemma of_mem (h : ∀ n, x n ∈ S) : Clears S w x :=
  ⟨0, fun n => by simpa using h n⟩

lemma mul (hx : Clears S w x) (hy : Clears S w y) : Clears S w (fun n => x n*y n) := by
  obtain ⟨k, hx⟩ := hx
  obtain ⟨l, hy⟩ := hy
  refine ⟨k+l, fun n => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact S.mul_mem (hx _) (hy _)

lemma packable {m : Mask A} {r : Gauge A} (h : m.AC r)
    (hall : ∀ a : A, ∃ k : ℕ, w^k*a ∈ S) (hp : m.Packable x) :
    Clears (r.close S) w x := by
  obtain ⟨k, _, _, hk⟩ := hp.choose_spec.baire (fun k => {x | w^k*x ∈ r.close S})
    (fun x => (hall x).imp fun _ hx => r.le_close _ hx)
    (fun _ => h.closed _ _)
  refine ⟨k, fun j => ?_⟩
  obtain ⟨n, a, b, _, hw, he⟩ := hk j
  rw [he, Finset.mul_sum]
  apply Subring.sum_mem
  intro i _
  rw [mul_sub]
  exact (r.close S).sub_mem (hw i).1 (hw i).2

/-- Uniformly clearing inverses modulo a fixed power. -/
lemma inverse_mod (y : A) (hy : ∃ k : ℕ, w^k*y ∈ S) (hw : w ∈ S)
    (l : ℕ) : ∃ b : ℕ → A, Clears S w b ∧
      ∀ n, y^l ∣ 1 - (1-y)^n * b n := by
  induction l with
  | zero => exact ⟨fun _ => 1, of_mem (fun _ => S.one_mem), fun n => by simp⟩
  | succ l ih =>
    obtain ⟨b, hb, he⟩ := ih
    let c : ℕ → A := Nat.rec 1 fun n z => z + y*b (n+1)
    refine ⟨c, ?_, ?_⟩
    · have hmul := mul (show Clears S w (fun _ => y) from ⟨_, fun _ => hy.choose_spec⟩) hb
      obtain ⟨k, hk⟩ := hmul
      refine ⟨k, fun n => ?_⟩
      induction n with
      | zero => simpa [c] using S.pow_mem hw k
      | succ n ihn =>
        rw [show c (n+1) = _ + _ from rfl, mul_add]
        exact S.add_mem ihn (hk _)
    · intro n
      induction n with
      | zero => simp [c]
      | succ n ihn =>
        rw [show 1 - (1-y)^(n+1)*c (n+1) =
          (1-y)*(1-(1-y)^n*c n) + y*(1-(1-y)^(n+1)*b (n+1)) by
          rw [show c (n+1) = _ + _ from rfl, pow_succ]
          ring]
        apply dvd_add (dvd_mul_of_dvd_right ihn _)
        rw [pow_succ']
        exact mul_dvd_mul (dvd_refl _) (he _)

end Clears

namespace Mask
open MeasureTheory

lemma thin_of_not_ac {m : Mask A} {r : Gauge A} (h : ¬ m.AC r) :
    ∃ (s : ℕ → Event), Thin s ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ n, ε ≤ r (m (s n)) := by
  unfold AC at h
  push Not at h
  obtain ⟨ε, hε, hx⟩ := h
  choose t ht hx using fun n : ℕ => hx ((1/2)^(n+2)) (by positivity)
  let s (n : ℕ) : Event := ⟨⋃ k, (t (k+n)).val, .iUnion fun _ => (t _).2⟩
  refine ⟨s, ⟨antitone_nat_of_succ_le ?_, ?_⟩, ε, hε, fun n => (hx n).le.trans (r.of_dvd ?_)⟩
  · intro n
    refine Set.iUnion_subset fun k => ?_
    rw [show k+n.succ = k.succ+n by omega]
    exact Set.subset_iUnion (fun i => (t (i+n)).val) k.succ
  · intro n
    let f (k : ℕ) := (1/2:ℝ)^k * (1/2)^(n+2)
    have hs := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    have hf : ∑' k, f k = (1/2)^(n+1) := by
      unfold f
      rw [hs.tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [← hf, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hs.mul_right _)]
    unfold mass
    rw [ofReal_measureReal]
    apply (measure_iUnion_le _).trans
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    rw [← pow_add, ← add_assoc]
    exact ht _
  · have hts : t n ≤ s n := by
      have := Set.subset_iUnion (fun k => (t (k+n)).val) 0
      rw [zero_add] at this
      exact this
    exact dvd_of_mul_left_eq _ (m.restrict hts)

end Mask

variable [Algebra A B] {U S : Submonoid A} [IsLocalization U B]

lemma Gauge.localize_mul (r : Gauge A) (hU : U ≤ S) (x : B) {z} (hz : z ∈ S) :
    r.localize B U S hU (algebraMap A B z * x) = r.localize B U S hU x := by
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj U x
  rw [r.localize_spec _ _ _ _ (hU b.prop) hx,
    r.localize_spec _ _ _ _ (a := z*a) (hU b.prop), r.region_mul hz]
  rw [mul_assoc, hx, map_mul]

namespace Mask

/-- Failure of continuity persists on a smaller positive region where
a thin sequence of idempotents is full. -/
lemma bad_region {m : Mask B} {r : Gauge A} (hU : U ≤ S)
    (h : ¬ m.AC (r.localize B U S hU)) :
    ∃ (T : Submonoid A) (hT : S ≤ T), 0 < r.region T 1 ∧
      ∃ s, Thin s ∧ ∀ n,
        r.localize B U T (hU.trans hT) (1 - m (s n)) = 0 := by
  obtain ⟨s, hs, ε, hε, hm⟩ := thin_of_not_ac h
  let e n := m (s n)
  let f := algebraMap A B
  let T : Submonoid A := {
    carrier := {x | ∃ y ∈ S, ∃ n, e n * f x = e n * f y}
    one_mem' := ⟨_, S.one_mem, 0, rfl⟩
    mul_mem' := by
      rintro a b ⟨y, hy, n, ha⟩ ⟨z, hz, k, hb⟩
      exact ⟨_, S.mul_mem hy hz, max n k, by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc]
        unfold e
        rw [m.restrict_eq (hs.1 (le_max_left ..)) ha, mul_right_comm _ (f y) (f b),
          m.restrict_eq (hs.1 (le_max_right ..)) hb, mul_right_comm]⟩ }
  have hT : S ≤ T := fun _ hx => ⟨_, hx, 0, rfl⟩
  refine ⟨T, hT, hε.trans_le (r.le_region _ ?_), s, hs, ?_⟩
  · rintro x ⟨y, hy, n, hn⟩
    have hle := (r.localize B U S hU).mul (e n) (f x)
    rw [hn, mul_comm] at hle
    unfold f at hle
    rw [r.localize_algebraMap B U S hU, r.localize_mul hU (e n) hy] at hle
    rw [mul_one]
    exact (hm _).trans (hle.trans (r.region_le ..))
  · intro n
    obtain ⟨⟨a, b⟩, ha⟩ := IsLocalization.surj U (e n)
    change e n * f b = f a at ha
    have ha' : a ∈ T := ⟨_, hU b.prop, n, by
      rw [← ha, ← mul_assoc, show e n * e n = _ from m.idempotent _]⟩
    have hz : algebraMap A B a * (1 - e n) = 0 := by
      change f a * _ = _
      rw [← ha, mul_right_comm, mul_sub, mul_one,
        show e n * e n = _ from m.idempotent _, sub_self, zero_mul]
    rw [← r.localize_mul (hU.trans hT) (1 - e n) ha', hz, Gauge.zero]
