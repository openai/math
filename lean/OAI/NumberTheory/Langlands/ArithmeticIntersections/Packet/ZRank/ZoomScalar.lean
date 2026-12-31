module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRing
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Scale calculations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology

namespace ZRank

open Analysis.Langlands

variable {k l : ℕ} {x y : ZIdx → ℝ} {a b : ℝ}

@[simp] lemma std_le_std : std k a ≤ std k b ↔ a ≤ b := strictMono_std.le_iff_le

@[simp] lemma std_lt_std : std k a < std k b ↔ a < b := strictMono_std.lt_iff_lt

@[simp] lemma std_inj : std k a = std k b ↔ a = b := strictMono_std.injective.eq_iff

@[simp] lemma std_nonneg : 0 ≤ std k a ↔ 0 ≤ a := by rw [← map_zero (std k), std_le_std]

@[simp] lemma lead_le_lead : lead k a ≤ lead k b ↔ a ≤ b := strictMono_lead.le_iff_le

@[simp] lemma lead_lt_lead : lead k a < lead k b ↔ a < b := strictMono_lead.lt_iff_lt

@[simp] lemma lead_inj : lead k a = lead k b ↔ a = b := strictMono_lead.injective.eq_iff

@[simp] lemma lead_nonneg : 0 ≤ lead k a ↔ 0 ≤ a := by rw [← map_zero (lead k), lead_le_lead]

@[simp] lemma lead_pos : 0 < lead k a ↔ 0 < a := by rw [← map_zero (lead k), lead_lt_lead]

@[simp] lemma lead_eq_zero : lead k a = 0 ↔ a = 0 := by rw [← map_zero (lead k), lead_inj]

lemma lead_mul_std (a b : ℝ) : lead k a * std k b = lead k (a * b) := by
  rw [mul_comm, std_mul_lead, mul_comm]

lemma surj_mk : Function.Surjective (mk k) := Ideal.Quotient.mk_surjective

lemma bdd_const (a : ℝ) : Bdd fun _ => a := std_limited _

lemma bdd_zMass : Bdd zMass := m'_limited

lemma Bdd.congr (hx : Bdd x) (h : x =ᶠ[thinU.f] y) : Bdd y :=
  show Limited (thinU.cls y) from (thinU.cls_eq.mpr h : thinU.cls x = thinU.cls y) ▸ hx

lemma Bdd.add (hx : Bdd x) (hy : Bdd y) : Bdd fun i => x i + y i := Limited.add hx hy
lemma Bdd.sub (hx : Bdd x) (hy : Bdd y) : Bdd fun i => x i - y i := Limited.sub hx hy
lemma Bdd.mul (hx : Bdd x) (hy : Bdd y) : Bdd fun i => x i * y i := Limited.mul hx hy
lemma Bdd.pow (hx : Bdd x) (n : ℕ) : Bdd fun i => x i ^ n := Limited.pow hx n

lemma Bdd.of_bounds (hy : Bdd y) (hx : ∀ᶠ i in thinU.f, 0 ≤ x i)
    (h : ∀ᶠ i in thinU.f, x i ≤ y i) : Bdd x :=
  Limited.of_le hy ((thinU.cls_le _ _).mpr hx) ((thinU.cls_le _ _).mpr h)

lemma bdd_of_bounds (ha : ∀ᶠ i in thinU.f, a ≤ x i) (hb : ∀ᶠ i in thinU.f, x i ≤ b) : Bdd x :=
  limited_of_le_of_le (bdd_const a) (bdd_const b)
    ((thinU.cls_le _ _).mpr ha) ((thinU.cls_le _ _).mpr hb)

lemma bdd_of_tendsto (h : Tendsto x thinU.f (𝓝 a)) : Bdd x := by
  obtain ⟨_, hl⟩ := exists_lt a
  obtain ⟨_, hr⟩ := exists_gt a
  exact bdd_of_bounds (h.eventually (le_mem_nhds hl)) (h.eventually (ge_mem_nhds hr))

@[simp] lemma cls_const (a : ℝ) : cls k (fun _ => a) = std k a := cls_def (bdd_const a)

lemma cls_zMass : cls k zMass = m k := cls_def bdd_zMass

lemma cls_add (hx : Bdd x) (hy : Bdd y) :
    cls k (fun i => x i + y i) = cls k x + cls k y := by
  rw [cls_def (hx.add hy), cls_def hx, cls_def hy, ← map_add]; rfl

lemma cls_sub (hx : Bdd x) (hy : Bdd y) :
    cls k (fun i => x i - y i) = cls k x - cls k y := by
  rw [cls_def (hx.sub hy), cls_def hx, cls_def hy, ← map_sub]; rfl

lemma cls_mul (hx : Bdd x) (hy : Bdd y) :
    cls k (fun i => x i * y i) = cls k x * cls k y := by
  rw [cls_def (hx.mul hy), cls_def hx, cls_def hy, ← map_mul]; rfl

lemma cls_pow (hx : Bdd x) (n : ℕ) : cls k (fun i => x i ^ n) = cls k x ^ n := by
  rw [cls_def (hx.pow n), cls_def hx, ← map_pow]; rfl

lemma cls_le (hx : Bdd x) (hy : Bdd y) (h : x ≤ᶠ[thinU.f] y) :
    cls k x ≤ cls k y := by
  rw [cls_def hx, cls_def hy]
  exact monotone_mk ((thinU.cls_le _ _).mpr h)

lemma cls_congr (h : x =ᶠ[thinU.f] y) : cls k x = cls k y := by
  by_cases hx : Bdd x
  · have hy := hx.congr h
    exact le_antisymm (cls_le hx hy h.le) (cls_le hy hx h.ge)
  · have hy : ¬ Bdd y := fun g => hx (g.congr h.symm)
    simp [cls, hx, hy]

lemma exists_cls (z : ZRank k) : ∃ x, Bdd x ∧ cls k x = z := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := surj_mk z
  obtain ⟨x, rfl⟩ := thinU.cls_surjective x
  exact ⟨x, hx, cls_def hx⟩

@[simp] lemma lower_std (h : l ≤ k) (x : ℝ) : lower h (std k x) = std l x := rfl

@[simp] lemma lower_m (h : l ≤ k) : lower h (m k) = m l := rfl

@[simp] lemma lower_cls (h : l ≤ k) (x : ZIdx → ℝ) : lower h (cls k x) = cls l x := by
  by_cases hx : Bdd x
  · rw [cls_def hx, cls_def hx, lower_mk]
  · simp [cls, hx]

lemma lower_mono (h : l ≤ k) : Monotone (lower h) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := surj_mk a
  obtain ⟨y, rfl⟩ := surj_mk b
  rcases hab.eq_or_lt with he | hlt
  · exact (congrArg _ he).le
  · rw [lower_mk, lower_mk]
    exact monotone_mk (monotone_mk.reflect_lt hlt).le

private lemma inf_iff : Infinitesimal (thinU.cls x) ↔ Tendsto x thinU.f (𝓝 0) := by
  rw [infinitesimal_iff]
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hi : ∀ᶠ i in thinU.f, (n : ℝ) * |x i| < 1 :=
      (thinU.cls_lt _ _).mp (h n)
    filter_upwards [hi] with i hi'
    rw [Real.dist_eq, sub_zero]
    exact lt_of_mul_lt_mul_left (hi'.trans ((div_lt_iff₀ hε).mp hn)) (Nat.cast_nonneg _)
  · intro h n
    have : Tendsto (fun i => n * |x i|) thinU.f (𝓝 0) := by
      simpa using tendsto_const_nhds (x := (n : ℝ)) |>.mul h.abs
    exact (thinU.cls_lt _ _).mpr (this.eventually (gt_mem_nhds zero_lt_one))

lemma cls_eq_zero_iff (hx : Bdd x) :
    cls k x = 0 ↔ Tendsto (fun i => x i / zMass i ^ k) thinU.f (𝓝 0) := by
  rw [cls_def hx, mk_eq_zero, ← infinitesimal_div (pow_ne_zero _ m'_pos.ne')]
  exact inf_iff

lemma cls_eq_lead_iff (hx : Bdd x) :
    cls k x = lead k a ↔ Tendsto (fun i => x i / zMass i ^ k) thinU.f (𝓝 a) := by
  have ha := bdd_const a
  have hp := bdd_zMass.pow k
  rw [lead_apply, ← cls_const, ← cls_zMass, ← cls_pow bdd_zMass, ← cls_mul ha hp,
    ← sub_eq_zero, ← cls_sub hx (ha.mul hp), cls_eq_zero_iff (hx.sub (ha.mul hp))]
  have e (i : ZIdx) : (x i - a * zMass i ^ k) / zMass i ^ k = x i / zMass i ^ k - a := by
    rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (zMass_pos i).ne')]
  simpa only [e] using tendsto_sub_nhds_zero_iff

lemma cls₀_eq_std_iff (hx : Bdd x) : cls 0 x = std 0 a ↔ Tendsto x thinU.f (𝓝 a) := by
  simpa [lead_apply] using (cls_eq_lead_iff (k := 0) (a := a) hx)

lemma mul_lead {z w : ZRank k} {p q : ℕ} (h : p + q = k)
    (hz : lower (show p ≤ k by omega) z = lead p a)
    (hw : lower (show q ≤ k by omega) w = lead q b) :
    z * w = lead k (a * b) := by
  subst k
  obtain ⟨x, hx, rfl⟩ := exists_cls z
  obtain ⟨y, hy, rfl⟩ := exists_cls w
  rw [lower_cls, cls_eq_lead_iff hx] at hz
  rw [lower_cls, cls_eq_lead_iff hy] at hw
  rw [← cls_mul hx hy, cls_eq_lead_iff (hx.mul hy)]
  simpa only [pow_add, mul_div_mul_comm] using hz.mul hw

lemma eventually_lt (hx : Bdd x) (hy : Bdd y) (h : cls k x < cls k y) :
    ∀ᶠ i in thinU.f, x i < y i := by
  rw [cls_def hx, cls_def hy] at h
  exact (thinU.cls_lt _ _).mp (monotone_mk.reflect_lt h)

lemma cls_lead (a : ℝ) : cls k (fun i => a * zMass i ^ k) = lead k a := by
  rw [cls_mul (bdd_const _) (bdd_zMass.pow _), cls_const, cls_pow bdd_zMass, cls_zMass,
    lead_apply]

lemma exists_lead {z : ZRank k} (ha : lead k a ≤ z) (hb : z ≤ lead k b) :
    ∃ r, z = lead k r := by
  obtain ⟨x, hx, rfl⟩ := exists_cls z
  obtain ⟨l, hl⟩ := exists_lt a
  obtain ⟨r, hr⟩ := exists_gt b
  have bd : ∀ᶠ i in thinU.f, x i / zMass i ^ k ∈ Set.Icc l r := by
    have hl' := (strictMono_lead hl).trans_le ha
    have hr' := hb.trans_lt (strictMono_lead hr)
    rw [← cls_lead] at hl' hr'
    filter_upwards [eventually_lt ((bdd_const _).mul (bdd_zMass.pow _)) hx hl',
      eventually_lt hx ((bdd_const _).mul (bdd_zMass.pow _)) hr'] with i hli hri
    have hp := pow_pos (zMass_pos i) k
    exact ⟨(le_div_iff₀ hp).mpr hli.le, (div_le_iff₀ hp).mpr hri.le⟩
  obtain ⟨c, _, hc⟩ := (isCompact_Icc (a := l) (b := r)).ultrafilter_le_nhds
    (thinU.ultra.map (fun i => x i / zMass i ^ k)) (le_principal_iff.mpr bd)
  exact ⟨c, (cls_eq_lead_iff hx).mpr hc⟩

lemma exists_pos_lead_lt {z : ZRank k} (hz : 0 < z) : ∃ r, 0 < r ∧ lead k r < z := by
  rcases lt_or_ge (lead k 1) z with h | h
  · exact ⟨1, zero_lt_one, h⟩
  · obtain ⟨a, rfl⟩ := exists_lead (a := 0) (by simpa using hz.le) h
    obtain ⟨r, hr, hr'⟩ := exists_between (lead_pos.mp hz)
    exact ⟨r, hr, strictMono_lead hr'⟩

lemma pow_m_succ : m k ^ (k + 1) = 0 := by
  rw [← cls_zMass, ← cls_pow bdd_zMass, cls_eq_zero_iff (bdd_zMass.pow _)]
  have eqn (i : ZIdx) : zMass i ^ (k + 1) / zMass i ^ k = zMass i := by
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_pos (zMass_pos i) k).ne']
  simpa only [eqn] using tendsto_zMass

lemma lower_lead (h : l < k) (a : ℝ) : lower h.le (lead k a) = 0 := by
  rw [lead_apply, map_mul, map_pow, lower_m, pow_eq_zero_of_le h pow_m_succ, mul_zero]

@[simp] lemma lead_zero (a : ℝ) : lead 0 a = std 0 a := by simp [lead_apply]

end ZRank

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
