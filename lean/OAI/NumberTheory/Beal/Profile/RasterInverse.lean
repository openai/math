module
public import OAI.NumberTheory.Beal.Profile.RasterExpression

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "Q" => q L I S
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

lemma bend_line :
    bend b k (line a h s) = line b a k ⊔ line b h (s + k) := by
  funext r
  rw [Pi.sup_apply]
  dsimp only [line, bend]
  rw [← max_sub_sub_right, sub_sub, add_div]
  ac_rfl

lemma eventual_cost_bend (μ : Measure ℝ) [Spectrum μ]
    (hf : Radial a f) (hg : Radial a g) (hk : 0 ≤ k) :
    ∀ᶠ b in atBot, cost μ (bend b k f) (bend b k g) = cost μ f g := by
  obtain ⟨l, hl, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  filter_upwards [eventually_le_atBot (a - k / l)] with b hb
  refine cost_congr _ fun r hr => ?_
  dsimp only [bend]
  rcases lt_or_ge r l with h | h
  · obtain ⟨hf', hg'⟩ := he ⟨hr, h⟩
    rw [hf', hg', sub_self, sub_self]
  · have hd : k / r ≤ k / l := div_le_div_of_nonneg_left hk hl h
    rw [max_eq_right (hb.trans (sub_le_sub (hf.le hr) hd)),
      max_eq_right (hb.trans (sub_le_sub (hg.le hr) hd)), sub_sub_sub_cancel_right]

/-- Any radial profile fits under a line of any given slope. -/
lemma exists_majorant (hf : Radial a f) (hs : 0 ≤ s) :
    ∃ h, ∀ r, 0 < r → f r ≤ line a h s r := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨l, hl, he⟩ := hf.lower
  refine ⟨M + s / l, fun r hr => ?_⟩
  rcases lt_or_ge r l with h | h
  · rw [he r hr h]
    exact le_max_left ..
  · exact le_max_of_le_right <| le_sub_iff_add_le.mpr
      (add_le_add (hM r hr) (div_le_div_of_nonneg_left hs hl h))

/-- Test representing profile `f` by probe `P`. The parameters are the
bounding line, the scalar and its score, and the auxiliary floor. -/
def Test (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S)
    (h s : ℝ) (c : B) (k b : ℝ) : Prop :=
  ∃ X,
    Q b a 0 ≤ X ∧
    X ≤ Q b a 0 ⊔ Q b h s ∧
    X ⊔ Probe.tap (up a) = P ∧
    Rep b (bend b k f) (X.pull (up b) (sc L S c))

/-- The inverse certificate says that for some parameters the test
passes at all sufficiently low auxiliary floors. -/
structure Cert (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  test : ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
    ∀ᶠ b in atBot, Test a f P h s c k b

variable [Bose]

/-- At the low floor, the zero-score query has the same effect
on the interval length as the tap at `a`. Approximate the former
from below by small positive scores. -/
lemma gap (hb : b ≤ a) (hs : 0 < s) :
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len = (Q a h s).cap (up a) := by
  rw [sup_comm, ← Probe.defect, ← q_floor hs.le hb, Probe.cap, ← Probe.defect]
  apply le_antisymm _ (Probe.defect_mono le_rfl (q_le_tap le_rfl hb le_rfl))
  rw [defect_q_tap hs hb]
  have ht : Tendsto (fun t => cost ν (line b h s) (line b a t)) (𝓝[>] (0 : ℝ))
      (𝓝 (cost ν (line b h s) (fun _ => a))) := by
    apply tendsto_cost _ (radial_line hs)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨(radial_line ht).measurable, fun _ _ => le_max_left ..⟩
    · intro r _
      apply Tendsto.max _ tendsto_const_nhds
      apply Tendsto.const_sub
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa [line, bend, hb] using
        tendsto_const_nhds (x := b) |>.max (((@tendsto_id ℝ (𝓝 0)).div_const r).const_sub a)
  apply le_const_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  exact le_trans (Probe.defect_mono le_rfl (q_mono le_rfl le_rfl ht.le))
    ((Rep.atom hs).defect (Rep.atom ht)).le

/-! ### The two intervals -/

lemma gap_raise (hb : b ≤ a) (hs : 0 < s) :
    ((Q b a 0 ⊔ Q b h s).pull (up a) (sc L S 1)).len -
      ((Q b a 0).pull (up a) (sc L S 1)).len =
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len := by
  rw [gap hb hs, Probe.pull_sup, pull_one, pull_one, q_floor le_rfl hb, q_floor hs.le hb,
    q_eq_tap le_rfl le_rfl, sup_eq_right.mpr (tap_le_q hs.le), Probe.cap]

lemma lower_pull (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (fun _ => a)) ((Q b a 0).pull (up b) (sc L S c)) := by
  rw [pull_q hc le_rfl, zero_add]
  exact .atom hk

lemma upper_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (line a h s)) ((Q b a 0 ⊔ Q b h s).pull (up b) (sc L S c)) := by
  rw [Probe.pull_sup, pull_q hc hs.le, bend_line]
  exact (lower_pull hc hk).sup (.atom (add_pos hs hk))

lemma eventual_gap_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot,
    ((Q b a 0 ⊔ Q b h s).pull (up b) (sc L S c)).len -
      ((Q b a 0).pull (up b) (sc L S c)).len =
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len := by
  filter_upwards [eventually_le_atBot a,
    eventual_cost_bend ν (radial_line (a := a) (b := h) hs) (.const _) hk.le] with b hb he
  rw [← Probe.defect_of_ge (Probe.pull_mono _ le_sup_left),
    (upper_pull hs hc hk).defect (lower_pull hc hk), he, gap hb hs, cap_q hs]

/-- Compare tests with the same parameters by exactness on both intervals. -/
lemma eventual_test_defect (hf : Radial a f) (hg : Radial a g)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot, ∀ {P R : L.Screen I S},
      Test a f P h s c k b → Test a g R h s c k b → P.defect R = C (cost ν f g) := by
  filter_upwards [eventually_le_atBot a,
    eventual_gap_pull (I := I) (S := S) (a := a) (h := h) hs hc hk,
    eventual_cost_bend ν hf hg hk.le] with b hb he he'
  rintro P R ⟨X, xl, xu, rfl, xp⟩ ⟨Y, yl, yu, rfl, yp⟩
  rw [← pull_one, ← pull_one, Probe.defect_pull_interval _ _ _ (gap_raise hb hs) xl xu yl yu,
    ← Probe.defect_pull_interval _ _ _ he xl xu yl yu, xp.defect yp, he']

lemma Test.expand (hf : Test a f P h s c k b) (hc : Score L c k)
    {d : B} {j t h' : ℝ} (hd : Score L d j) (hh : h ≤ h') (ht : 0 < t) (hs : t ≤ s) :
    Test a f P h' t (c * d) (k + j) b := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X, xl, xu.trans (sup_le_sup le_rfl (q_mono hh ht.le hs)), xa, ?_⟩
  rw [← pull_sc_mul hc hd]
  exact (xp.pull le_rfl hd).congr fun _ => bend_bend le_rfl hd.nonneg

lemma Cert.common (hf : Cert a f P) (hg : Cert a g R) :
    ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
      ∀ᶠ b in atBot, Test a f P h s c k b ∧ Test a g R h s c k b := by
  obtain ⟨h, s, c, k, hs, hc, hk, hf⟩ := hf.test
  obtain ⟨h', t, d, j, ht, hd, hj, hg⟩ := hg.test
  refine ⟨max h h', _, _, _, lt_min hs ht, hc.mul hd, add_pos hk hj, ?_⟩
  filter_upwards [hf, hg] with b hf hg
  refine ⟨hf.expand hc hd (le_max_left ..) (lt_min hs ht) (min_le_left ..), ?_⟩
  rw [mul_comm, add_comm]
  exact hg.expand hd hc (le_max_right ..) (lt_min hs ht) (min_le_right ..)

lemma Cert.defect (hf : Cert a f P) (hg : Cert a g R) :
    P.defect R = C (cost ν f g) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.common hg
  obtain ⟨b, ⟨hx, hy⟩, hd⟩ := (he.and
    (eventual_test_defect (h := h) (I := I) (S := S) hf.radial hg.radial hs hc hk)).exists
  exact hd hx hy

lemma Cert.sup (hf : Cert a f P) (hg : Cert a g R) : Cert a (f ⊔ g) (P ⊔ R) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.common hg
  refine ⟨hf.radial.sup hg.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  rintro b ⟨⟨X, xl, xu, xa, xp⟩, ⟨Y, _, yu, ya, yp⟩⟩
  refine ⟨X ⊔ Y, xl.trans le_sup_left, sup_le xu yu, ?_, ?_⟩
  · rw [← xa, ← ya]
    ac_rfl
  · rw [Probe.pull_sup, bend_sup]
    exact xp.sup yp

/-! ### Producing certificates by inverting pull -/

lemma exists_test (hf : Radial a f) (hh : ∀ r, 0 < r → f r ≤ line a h s r)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k)
    (hrep : ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Test a f P h s c k b := by
  obtain ⟨Y, hy⟩ := hrep
  obtain ⟨X, xl, xu, xp⟩ := Probe.exists_pull_interval (sc L S c)
    (Q b a 0) (Q b a 0 ⊔ Q b h s) le_sup_left
    ((lower_pull hc hk).le hy (fun _ hr =>
      max_le_max_left _ (sub_le_sub_right (hf.le hr) _)))
    (hy.le (upper_pull hs hc hk) (fun r hr =>
      max_le_max_left _ (sub_le_sub_right (hh r hr) _)))
  exact ⟨_, X, xl, xu, rfl, xp.symm ▸ hy⟩

lemma Test.raise (hf : Test a f P h s c k b) (hs : 0 < s)
    {b' : ℝ} (hb : b ≤ b') (ha : b' ≤ a) :
    Test a f P h s c k b' := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X ⊔ Probe.tap (up b'), ?_, ?_, ?_, ?_⟩
  · rw [← q_floor le_rfl hb]
    exact sup_le_sup xl le_rfl
  · rw [← q_floor le_rfl hb, ← q_floor hs.le hb]
    exact sup_le
      (xu.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_right)
  · rw [sup_assoc, sup_eq_right.mpr (Probe.tap_mono (up_le ha)), xa]
  · rw [pull_sc_sup_tap le_rfl, pull_sc_raise hb]
    refine (xp.raise hb).congr fun r _ => ?_
    simp only [bend]
    rw [← max_assoc, max_eq_left hb]

/-- To represent a (possibly nonmonotone) profile, it's enough that
it is representable by expressions after bending. -/
lemma exists_cert (hf : Radial a f) (hk : 0 < k)
    (hrep : ∀ b, ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Cert a f P := by
  obtain ⟨c, hc⟩ := exists_score L hk
  obtain ⟨h, hh⟩ := exists_majorant hf zero_le_one
  -- A successful test at one sufficiently low floor ...
  obtain ⟨b, hb, huniq⟩ := ((eventually_le_atBot a).and
    (eventual_test_defect (h := h) (I := I) (S := S) hf hf one_pos hc hk)).exists
  obtain ⟨P, hp⟩ := exists_test hf hh one_pos hc hk (hrep b)
  refine ⟨P, hf, h, 1, c, k, one_pos, hc, hk, ?_⟩
  -- ... gives success at all lower floors by uniqueness.
  filter_upwards [eventually_le_atBot b] with b' hb'
  obtain ⟨R, hr⟩ := exists_test hf hh one_pos hc hk (hrep b')
  have hr' := hr.raise one_pos hb' hb
  have : P = R := le_antisymm (by simpa using huniq hp hr') (by simpa using huniq hr' hp)
  rwa [this]

lemma Cert.line (hs : 0 < s) : Cert a (G.line a h s) (Q a h s) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨radial_line hs, h, s, c, 1, hs, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  refine ⟨_, le_sup_left, le_rfl, ?_, upper_pull hs hc one_pos⟩
  rw [sup_comm (Q b a 0), sup_assoc,
    sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl), q_floor hs.le hb]

lemma Cert.const : Cert a (fun _ => a) (Probe.tap (up a) : L.Screen I S) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨.const _, a, 1, c, 1, one_pos, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  exact ⟨_, le_rfl, le_sup_left, sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
    lower_pull hc one_pos⟩

/-! ### Stability -/

lemma Cert.res (hf : Cert a f P) (hj : J ≤ I) : Cert a f (P.res J) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨hf.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  rintro b ⟨X, xl, xu, xa, xp⟩
  refine ⟨X.res J, ?_, ?_, ?_, ?_⟩
  · rw [← res_q le_rfl hj]
    exact Probe.res_mono hj xl
  · rw [← res_q le_rfl hj, ← res_q hs.le hj, ← Probe.res_sup _ _ hj]
    exact Probe.res_mono hj xu
  · rw [← xa, Probe.res_sup _ _ hj, Probe.res_tap _ hj]
  · rw [← Probe.res_pull _ _ _ hj]
    exact xp.res hj

lemma Test.shift (hf : Test a f P h s c k b) (hs : 0 < s) (t : ℝ) :
    Test (a + t) (fun r => f r + t) (P.shift (up t)) (h + t) s c k (b + t) := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X.shift (up t), ?_, ?_, ?_, ?_⟩
  · rwa [← shift_q le_rfl, Probe.shift_le_shift_iff]
  · rwa [← shift_q le_rfl, ← shift_q hs.le, ← Probe.shift_sup, Probe.shift_le_shift_iff]
  · rw [← xa, up_add, Probe.shift_sup, Probe.shift_tap]
  · rw [up_add, ← Probe.shift_pull, bend_shift]
    exact xp.shift t

lemma Cert.shift (hf : Cert a f P) (t : ℝ) :
    Cert (a + t) (fun r => f r + t) (P.shift (up t)) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨hf.radial.shift t, h + t, s, c, k, hs, hc, hk, ?_⟩
  have ht : Tendsto (fun b => b - t) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually he] with b hb
  simpa only [sub_add_cancel] using hb.shift hs t

lemma Cert.pull (hf : Cert a f P)
    {a' : ℝ} (ha : a ≤ a') {d : B} (hd : Score L d t) :
    Cert a' (bend a' t f) (P.pull (up a') (sc L S d)) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨radial_bend hf.radial ha hd.nonneg, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he, eventually_le_atBot a']
  rintro b ⟨X, _, xu, xa, xp⟩ hb
  refine ⟨Q b a' 0 ⊔ X.pull (up b) (sc L S d), le_sup_left, ?_, ?_, ?_⟩
  · apply sup_le le_sup_left
    apply (Probe.pull_mono _ xu).trans
    rw [Probe.pull_sup, pull_q hd le_rfl, pull_q hd hs.le]
    exact sup_le_sup
      (q_mono ha le_rfl (le_add_of_nonneg_right hd.nonneg))
      (q_mono le_rfl hs.le (le_add_of_nonneg_right hd.nonneg))
  · rw [sup_comm (Q b a' 0), sup_assoc,
      sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
      ← xa, pull_sc_sup_tap ha, ← pull_sc_raise hb]
  · rw [Probe.pull_sup, pull_sc_mul hd hc, mul_comm d c, ← pull_sc_mul hc hd]
    refine ((lower_pull hc hk).sup (xp.pull le_rfl hd)).congr fun r hr => ?_
    rw [Pi.sup_apply, bend_bend le_rfl hd.nonneg hr, add_comm k t]
    simp only [bend, add_div]
    rw [← max_sub_sub_right, sub_sub]
    ac_rfl

end OAI.NumberTheory.Beal.LocalModel.G
