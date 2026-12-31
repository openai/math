module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Small
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics

public import OAI.MathematicalPhysics.NewtonianGravity.OutgoingSpec

/-!
# States on the way out

Paper I, outgoing bootstrap as in §2.6.

The bootstrap variable is `slow`, comprising the site velocities and the binary Kepler
invariants energy, angular momentum, eccentricity. If its change from launch stays within
`δ h` for `δ` suitably small:

* the binary stays in a compact set with no collisions,
* site trajectories stay close enough to free trajectories for all cross-site distances to
  remain ≳ `h (L+t)`,
* hence forces give an inverse-square-decaying derivative bound for `slow`, so changes are
  actually O(`1/(L h²)`), strictly improving the bootstrap.

This persists to the end of ordinary flow. In particular the minimum distance is bounded
below, which already implies normal motion.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Topology

variable {ι : Type} {d : ℕ} {m : Mass ι} {i j : ι}

/-! ## Background -/

public lemma BinarySite.cover [DecidableEq ι] (i j k : ι) :
    ∃ a, BinarySite i j a ∧ k ∈ a := by
  by_cases h : k ∈ ({i, j} : Finset ι)
  · exact ⟨_, .inl rfl, h⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨_, .inr ⟨k, h.1, h.2, rfl⟩, Finset.mem_singleton_self k⟩

namespace BinarySite

variable [DecidableEq ι] {a : Finset ι} {k l : ι}

public lemma nonempty (ha : BinarySite i j a) : a.Nonempty := by
  rcases ha with rfl | ⟨_, -, -, rfl⟩ <;> simp

public lemma distance (ha : BinarySite i j a) (hk : k ∈ a) (hl : l ∈ a) (h : k ≠ l)
    (q : Config ι d) :
    ‖q k - q l‖ = ‖q j - q i‖ := by
  rcases ha with rfl | ⟨_, -, -, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · contradiction
    · exact norm_sub_rev ..
    · rfl
    · contradiction
  · exact (h ((Finset.mem_singleton.mp hk).trans (Finset.mem_singleton.mp hl).symm)).elim

public lemma radius (ha : BinarySite i j a) (hm : m.Pos) (hk : k ∈ a) (q : Config ι d) :
    ‖q k - m.center a q‖ ≤ ‖q j - q i‖ := by
  apply hm.norm_sub_center_le ha.nonempty
  intro l hl
  rcases eq_or_ne k l with rfl | h
  · rw [sub_self, norm_zero]; exact norm_nonneg _
  · exact (ha.distance hk hl h q).le

end BinarySite

namespace Mass

public lemma Pos.normal_of_minSep [Fintype ι] [Nontrivial ι] (hm : m.Pos) {z : Phase ι d}
    (hz : z ∈ ordinary) {s : Side} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in (m.vf d).endFilter s z, c ≤ minSep ((m.vf d).flow (s.time t) z).1) :
    m.Normal s z := by
  have ha (h' : m.Anomalous s z) := hc.not_ge
    (ge_of_tendsto (h'.tendsto_minSep hm) h)
  rcases hm.alternatives hz s with hn | hs | he | ⟨-, -, q, hq, hv⟩
  · exact hn
  · exact (ha (.inl hs)).elim
  · exact (ha (.inr he)).elim
  · exact (hq (minSep_pos_iff.mp (hc.trans_le
      (ge_of_tendsto ((continuous_minSep.tendsto q).comp hv) h)))).elim

/-! ## Kepler invariants -/

namespace Outgoing

open scoped FastNormed FastBox

private def invts (μ : ℝ) (p : V d × V d) :=
  (Kepler.energy μ p.1 p.2, wedge p.1 p.2, Kepler.ecc μ p.1 p.2)

private lemma invts_cd {μ : ℝ} (hμ : 0 < μ) {p : V d × V d} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ 1 (invts μ) p :=
  (Kepler.analyticAt_energy analyticAt_const analyticAt_fst analyticAt_snd hp).contDiffAt.prodMk
    (wedge.isBoundedBilinearMap.contDiff.contDiffAt.prodMk
      (Kepler.analyticAt_ecc analyticAt_const analyticAt_fst analyticAt_snd hμ.ne' hp).contDiffAt)

private lemma invts_vec {μ : ℝ} (hμ : 0 < μ) {p : V d × V d} (hp : p.1 ≠ 0) :
    fderiv ℝ (invts μ) p (Kepler.vec μ p) = 0 := by
  have hd := ((invts_cd hμ hp).differentiableAt one_ne_zero).hasFDerivAt
  apply Prod.ext
  · exact (congrArg (· (Kepler.vec μ p)) hd.fst.fderiv.symm).trans
      (Kepler.fderiv_energy_vec μ hp)
  apply Prod.ext
  · exact (congrArg (· (Kepler.vec μ p)) hd.snd.fst.fderiv.symm).trans
      (Kepler.fderiv_wedge_vec μ p)
  · exact (congrArg (· (Kepler.vec μ p)) hd.snd.snd.fderiv.symm).trans
      (Kepler.fderiv_ecc_vec μ hp)

private def conf (i j : ι) (z : Phase ι d) :=
  (z.1 j - z.1 i, z.2 j - z.2 i)

private structure ConfBounds (μ K : ℝ) (p : V d × V d) : Prop where
  vel : ‖p.2‖ ≤ K
  pos : ‖p.1‖ ≤ K
  lower : K⁻¹ ≤ ‖p.1‖
  der : ‖fderiv ℝ (invts μ) p‖ ≤ K

private def ConfControl (d : ℕ) (μ c K : ℝ) : Prop :=
  ∀ p : V d × V d, Kepler.energy μ p.1 p.2 ≤ -(c / 2) →
    c / 2 ≤ ‖wedge p.1 p.2‖ → ConfBounds μ K p

private lemma exists_control (d : ℕ) {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) :
    ∃ K, 1 ≤ K ∧ ConfControl d μ c K := by
  let f (p : V d × V d) :=
    max (max ‖p.2‖ ‖p.1‖) (max ‖p.1‖⁻¹ ‖fderiv ℝ (invts μ) p‖)
  have hp {p : V d × V d} (he : Kepler.energy μ p.1 p.2 ≤ -(c / 2)) : p.1 ≠ 0 :=
    Kepler.ne_zero_of_energy_neg (he.trans_lt (neg_lt_zero.mpr (half_pos hc)))
  obtain ⟨K, hK⟩ := (Kepler.isCompact_ellipses d hμ (half_pos hc) (half_pos hc)).bddAbove_image
    (f := f) (by
      intro p h
      apply ContinuousAt.continuousWithinAt
      exact ((continuousAt_snd.norm.max continuousAt_fst.norm).max
        ((continuousAt_fst.norm.inv₀ (norm_ne_zero_iff.mpr (hp h.1))).max
          ((invts_cd hμ (hp h.1)).continuousAt_fderiv one_ne_zero).norm)))
  refine ⟨_, le_max_left _ K, fun p he hj => ?_⟩
  have h : f p ≤ max 1 K := (hK ⟨_, ⟨he, hj⟩, rfl⟩).trans (le_max_right ..)
  simp only [f, max_le_iff] at h
  exact ⟨h.1.1, h.1.2, inv_le_of_inv_le₀ (norm_pos_iff.mpr (hp he)) h.2.1, h.2.2⟩

/-! ## The slow variables -/

variable [Fintype ι] [DecidableEq ι]

open scoped Classical

private def loc (i j : ι) (m : Mass ι) :=
  m.sites (d := d) (Subtype.val : {a // BinarySite i j a} → Finset ι)

private def slow (m : Mass ι) (i j : ι) (x : Phase ι d) :=
  (invts (m i + m j) (conf i j x), loc i j m x.2)

private def slowDer (m : Mass ι) (i j : ι) (x : Phase ι d) :=
  (fderiv ℝ (invts (m i + m j)) (conf i j x)
    (0, m.extAccel {i, j} x.1 j - m.extAccel {i, j} x.1 i),
    loc i j m (m.accel x.1))

variable {z x : Phase ι d} {t : ℝ}

local notation "X " t:max => VF.flow (m.vf d) t z
local notation "μ" => m i + m j

private lemma slow_deriv (hm : m.Pos) (hij : i ≠ j) (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => slow m i j (X t)) (slowDer m i j (X t)) t := by
  refine HasDerivAt.prodMk ?_ ((loc i j m).hasFDerivAt.comp_hasDerivAt t
    (m.hasDerivAt_flow_snd ht))
  have hp : (conf i j (X t)).1 ≠ 0 :=
    sub_ne_zero.mpr fun h => hij.symm ((m.vf d).flow_mem ht h)
  let w := m.extAccel {i, j} (X t).1
  have hc : HasDerivAt (fun u => conf i j (X u))
      (Kepler.vec μ (conf i j (X t)) + (0, w j - w i)) t := by
    rw [Kepler.vec, Prod.mk_add_mk, add_zero]
    have h := (m.hasDerivAt_flow_vel ht j).sub (m.hasDerivAt_flow_vel ht i)
    rw [m.accel_sub_pair hij, grav, smul_smul, ← div_eq_mul_inv] at h
    exact ((m.hasDerivAt_flow_pos ht j).sub (m.hasDerivAt_flow_pos ht i)).prodMk h
  have hμ := add_pos (hm i) (hm j)
  have h := ((invts_cd hμ hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hc
  rw [map_add, invts_vec hμ hp, zero_add] at h
  exact h

variable {K r : ℝ}

private def Cross (i j : ι) (x : Phase ι d) (r : ℝ) : Prop :=
  ∀ a, BinarySite i j a → ∀ k ∈ a, ∀ l ∉ a, r ≤ ‖x.1 k - x.1 l‖

private lemma slow_bound (hm : m.Pos) (hK : 1 ≤ K) (hr : 0 < r) (hc : Cross i j x r)
    (hb : ConfBounds μ K (conf i j x)) :
    ‖slowDer m i j x‖ ≤ K * (2 * (m.total / r ^ 2)) := by
  have h0 : 0 ≤ m.total / r ^ 2 := div_nonneg (hm.weight_nonneg _) (sq_nonneg _)
  apply max_le
  · refine (ContinuousLinearMap.le_of_opNorm_le _ hb.der _).trans
      (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hK))
    apply max_le
    · exact norm_zero.trans_le (by est [h0])
    · have he := hc _ (.inl rfl)
      rw [two_mul]
      exact (norm_sub_le ..).trans (add_le_add (hm.norm_extAccel_le hr (he j (by simp)))
        (hm.norm_extAccel_le hr (he i (by simp))))
  · suffices ‖loc i j m (m.accel x.1)‖ ≤ m.total / r ^ 2 from this.trans (by est [hK, h0])
    exact (pi_norm_le_iff_of_nonneg h0).mpr fun a =>
      hm.norm_center_accel_le hr (hc a.val a.property)

private lemma unpack (h : ‖slow m i j x - slow m i j z‖ ≤ r) :
    |m.pairEnergy i j x - m.pairEnergy i j z| ≤ r ∧
    ‖pairSpin i j x - pairSpin i j z‖ ≤ r ∧
    ‖m.pairEcc i j x - m.pairEcc i j z‖ ≤ r ∧
    ∀ a, BinarySite i j a → ‖m.center a x.2 - m.center a z.2‖ ≤ r := by
  have hr := (norm_nonneg _).trans h
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
  obtain ⟨he, h₁⟩ := max_le_iff.mp h₁
  obtain ⟨hs, hc⟩ := max_le_iff.mp h₁
  exact ⟨he, hs, hc, fun a ha => (pi_norm_le_iff_of_nonneg hr).mp h₂ ⟨a, ha⟩⟩

private lemma dev (ht : 0 ≤ t) (htm : Icc 0 t ⊆ (m.vf d).times z)
    (h : ∀ u ∈ Icc 0 t, ‖slow m i j (X u) - slow m i j z‖ ≤ r)
    (a : Finset ι) (ha : BinarySite i j a) :
    ‖m.center a (X t).1 - m.free a z t‖ ≤ t * r := by
  let f (u) := m.center a (X u).1 - m.free a z u
  have df (u) (hu : u ∈ Icc 0 t) : HasDerivAt f
      (m.center a (X u).2 - m.center a z.2) u := by
    have hfree : HasDerivAt (m.free a z) (m.center a z.2) u := by
      have h := (hasDerivAt_id' u).smul_const (m.center a z.2)
      rw [one_smul] at h
      exact h.const_add _
    exact ((m.center a).hasFDerivAt.comp_hasDerivAt u
      (m.hasDerivAt_flow_fst (htm hu))).sub hfree
  have h0 : f 0 = 0 := by simp [f, free]
  have he := change_bound ht df (fun u hu => (unpack (h u hu)).2.2.2 a ha)
  rw [h0, sub_zero, sub_zero, mul_comm] at he
  exact he

/-! ## Bootstrap -/

-- K controls the binary in the compact regime. δ h is the bootstrap
-- threshold. B is the integrated force constant. C is the large
-- constant in the final statement.
private structure Setup (m : Mass ι) (i j : ι) (z : Phase ι d) (c h L K δ B C : ℝ) : Prop where
  pos : m.Pos
  ne : i ≠ j
  launch : m.Outgoing i j c h L z
  hpos : 0 < h
  hle : h ≤ 1
  k : 1 ≤ K
  ctrl : ConfControl d (m i + m j) c K
  dpos : 0 < δ
  dle : δ ≤ 1 / 4
  dc : δ ≤ c / 2
  b : B = K * 2 * m.total * 16
  big : 8 * K ≤ C
  big' : B < δ * C
  hyp : C ≤ L * h ^ 3

namespace Setup

variable {c h L δ B C : ℝ} (H : Setup m i j z c h L K δ B C)
include H

private lemma Lpos : 0 < L := by
  est [H.hyp, H.big, H.k, H.hpos]

private lemma far (ht : 0 ≤ t) : 8 * K ≤ h * (L + t) := by
  est [H.Lpos, H.hyp, H.big, H.hpos, H.hle, ht]

private lemma Bpos : 0 < B := by
  have : Nonempty ι := ⟨i⟩
  est [H.b, H.k, H.pos.total_pos]

private lemma tight : B / (L * h ^ 2) < δ * h := by
  est [H.big', H.hyp, H.Lpos, H.dpos, H.hpos]

private lemma Bor : B / (L * h ^ 2) ≤ C / (L * h ^ 2) := by
  have hb : B ≤ C := by est [H.big', H.big, H.k, H.dle]
  exact div_le_div_of_nonneg_right hb (mul_nonneg H.Lpos.le (sq_nonneg _))

private lemma confined (hs : ‖slow m i j x - slow m i j z‖ ≤ δ * h) :
    ConfBounds μ K (conf i j x) := by
  obtain ⟨he, hj, _⟩ := unpack hs
  apply H.ctrl
  · change m.pairEnergy i j x ≤ _
    est [he, H.launch.energy, H.hle, H.dpos, H.dc]
  · change _ ≤ ‖pairSpin i j x‖
    est [hj, H.launch.spin, H.hle, H.dpos, H.dc]

omit H in
private lemma sep_transfer {a b a' b' : V d} {r A : ℝ}
    (h0 : r ≤ ‖a - b‖) (ha : ‖a' - a‖ ≤ A) (hb : ‖b' - b‖ ≤ A) :
    r - 2 * A ≤ ‖a' - b'‖ := by
  rw [← dist_eq_norm] at *
  linarith only [h0, ha, hb, dist_triangle4 a a' b' b, dist_comm a a']

variable (ht : 0 ≤ t) (htm : Icc 0 t ⊆ (m.vf d).times z)

-- No local notation in variable binder; use explicitly.
variable (hs : ∀ u ∈ Icc 0 t,
    ‖slow m i j ((m.vf d).flow u z) - slow m i j z‖ ≤ δ * h)

include ht htm hs

private lemma site_sep (a b : Finset ι) (ha : BinarySite i j a) (hb : BinarySite i j b)
    (hne : a ≠ b) :
    h / 2 * (L + t) ≤ ‖m.center a (X t).1 - m.center b (X t).1‖ := by
  refine le_trans ?_ (sep_transfer (H.launch.sep t ht a b ha hb hne)
    (dev ht htm hs a ha) (dev ht htm hs b hb))
  est [ht, H.hpos, H.Lpos, H.dle]

private lemma cross : Cross i j (X t) (h * (L + t) / 4) := by
  have hr := (H.confined (hs t (right_mem_Icc.mpr ht))).pos
  intro a ha k hk l hl
  obtain ⟨b, hb, hl'⟩ := BinarySite.cover i j l
  have hne : a ≠ b := by rintro rfl; exact hl hl'
  refine le_trans ?_ (sep_transfer (H.site_sep ht htm hs a b ha hb hne)
    ((ha.radius H.pos hk _).trans hr) ((hb.radius H.pos hl' _).trans hr))
  est [H.far ht]

private lemma deriv_bound : ‖slowDer m i j (X t)‖ ≤ (B / h ^ 2) / (L + t) ^ 2 := by
  have hc := H.confined (hs t (right_mem_Icc.mpr ht))
  have hr : 0 < h * (L + t) / 4 := by est [H.hpos, H.Lpos, ht]
  refine (slow_bound H.pos H.k hr (H.cross ht htm hs) hc).trans ?_
  rw [H.b]
  est

private lemma improved :
    ‖slow m i j (X t) - slow m i j z‖ ≤ B / (L * h ^ 2) := by
  have he := impulse_bound ht
    (fun u hu => slow_deriv H.pos H.ne (htm hu))
    (by rw [add_zero]; exact H.Lpos)
    (div_nonneg H.Bpos.le (sq_nonneg _))
    (fun u hu =>
      let hsub : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hu.2
      H.deriv_bound hu.1 (hsub.trans htm) (fun v hv => hs v (hsub hv)))
  simp only [VF.flow_zero, add_zero] at he
  exact he.trans (by est)

omit ht hs

private lemma bootstrap :
    ∀ u ∈ Icc 0 t, ‖slow m i j (X u) - slow m i j z‖ ≤ δ * h := by
  let f u := ‖slow m i j (X u) - slow m i j z‖
  let S := f ⁻¹' Iic (δ * h)
  have hf (u) (hu : u ∈ Icc 0 t) : ContinuousAt f u :=
    ((slow_deriv H.pos H.ne (htm hu)).continuousAt.sub continuousAt_const).norm
  have hc : IsClosed (S ∩ Icc 0 t) := by
    rw [inter_comm]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      (fun u hu => (hf u hu).continuousWithinAt) isClosed_Icc isClosed_Iic
  suffices Icc 0 t ⊆ S from fun u hu => this hu
  apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
  · change f 0 ≤ _
    simpa [f] using mul_nonneg H.dpos.le H.hpos.le
  intro u hu hs
  have hsub : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hu.2.le
  have hr : f u < δ * h :=
    (H.improved hu.1 (hsub.trans htm) (fun _ hv => hs hv)).trans_lt H.tight
  exact mem_nhdsWithin_of_mem_nhds ((hf u (Ico_subset_Icc_self hu))
    (Iic_mem_nhds hr))

include ht

private lemma slow_final :
    ‖slow m i j (X t) - slow m i j z‖ ≤ C / (L * h ^ 2) :=
  (H.improved ht htm (H.bootstrap htm)).trans H.Bor

private lemma bounds : m.OutgoingBounds i j h L C z t (X t) := by
  have hs := H.bootstrap htm
  have hc := H.confined (hs t (right_mem_Icc.mpr ht))
  obtain ⟨he, hj, hecc, hv⟩ := unpack (H.slow_final ht htm)
  have hpos := dev ht htm (fun u hu =>
    H.slow_final hu.1 (fun _ hw => htm (Icc_subset_Icc_right hu.2 hw)))
  have hK : K ≤ C := by est [H.big, H.k]
  exact ⟨H.site_sep ht htm hs, hv, hpos, hc.vel.trans hK, hc.pos.trans hK,
    (inv_anti₀ (zero_lt_one.trans_le H.k) hK).trans hc.lower, he, hj, hecc⟩

private lemma separated [Nontrivial ι] : K⁻¹ ≤ minSep (X t).1 := by
  have hs := H.bootstrap htm
  obtain ⟨k, l, hkl, he⟩ := exists_minSep (X t).1
  rw [he]
  obtain ⟨a, ha, hk⟩ := BinarySite.cover i j k
  by_cases hl : l ∈ a
  · rw [ha.distance hk hl hkl]
    exact (H.confined (hs t (right_mem_Icc.mpr ht))).lower
  refine le_trans ?_ (H.cross ht htm hs a ha k hk l hl)
  est [H.far ht, H.k]

omit ht htm

private lemma finish :
    m.Normal .future z ∧ ∀ t, 0 ≤ t → m.OutgoingBounds i j h L C z t (X t) := by
  have : Nontrivial ι := ⟨i, j, H.ne⟩
  have seg {t} (ht : t ∈ (m.vf d).times z) : Icc 0 t ⊆ (m.vf d).times z :=
    ((m.vf d).ordConnected_times z).out ((m.vf d).zero_mem_times.mpr H.launch.mem) ht
  have hn : m.Normal .future z := by
    refine H.pos.normal_of_minSep H.launch.mem
      (inv_pos.mpr (zero_lt_one.trans_le H.k)) ?_
    filter_upwards [(m.vf d).eventually_time_mem_times .future H.launch.mem] with t ht
    exact H.separated ht.1.le (seg ht.2)
  exact ⟨hn, fun t ht => H.bounds ht (seg ((m.vf d).life_top_iff.mp hn.2.1 t ht))⟩

end Setup

end Outgoing
end Mass

open Mass.Outgoing

public theorem outgoingCriterion : OutgoingCriterion := by
  intro ι _ _ d m i j c hm hij hc
  obtain ⟨K, hK, hctrl⟩ := exists_control d (add_pos (hm i) (hm j)) hc
  let δ := min (1 / 4) (c / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hc)
  let B := K * 2 * m.total * 16
  obtain ⟨C, hC⟩ := exists_gt (max (8 * K) (B / δ))
  obtain ⟨hC, hC'⟩ := max_lt_iff.mp hC
  refine ⟨C, by est [hK, hC], ?_⟩
  intro h L z hh hle hyp ho
  have H : Setup m i j z c h L K δ B C :=
    ⟨hm, hij, ho, hh, hle, hK, hctrl, hδ, min_le_left .., min_le_right .., rfl,
      hC.le, (div_lt_iff₀' hδ).mp hC', hyp⟩
  exact H.finish

/-! ## Escape for a whole neighborhood -/

namespace Mass

variable [Fintype ι] [DecidableEq ι] {c c' h h' L : ℝ} {z : Phase ι d}

public lemma Outgoing.eventually (ho : m.Outgoing i j c h L z)
    (hm : m.Pos) (hij : i ≠ j) (hc : c' < c) (hh : h' < h) (hL : 0 < L) :
    ∀ᶠ x in 𝓝 z, m.Outgoing i j c' h' L x := by
  have hp : (conf i j z).1 ≠ 0 := sub_ne_zero.mpr fun he => hij.symm (ho.mem he)
  have hv := (invts_cd (add_pos (hm i) (hm j)) hp).continuousAt.comp
    (show ContinuousAt (conf i j) z from by unfold conf; fun_prop)
  have he : ContinuousAt (m.pairEnergy i j) z := hv.fst
  have hs : ContinuousAt (fun x => ‖pairSpin i j x‖) z := hv.snd.fst.norm
  let δ := (h - h') / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hh)
  have hf : ∀ᶠ x in 𝓝 z, ∀ a t, 0 ≤ t →
      ‖m.free a x t - m.free a z t‖ ≤ δ * (L + t) := by
    rw [eventually_all]
    intro a
    filter_upwards [((m.center a).continuous.continuousAt.comp (x := z) continuousAt_fst)
        (Metric.ball_mem_nhds _ (mul_pos hδ hL)),
      ((m.center a).continuous.continuousAt.comp (x := z) continuousAt_snd)
        (Metric.ball_mem_nhds _ hδ)] with x hu hv t ht
    replace hu : dist (m.center a x.1) (m.center a z.1) < δ * L := hu
    replace hv : dist (m.center a x.2) (m.center a z.2) < δ := hv
    rw [free, free, add_sub_add_comm, ← smul_sub]
    est [hu, hv, ht]
  filter_upwards [isOpen_ordinary.mem_nhds ho.mem,
    he (Iic_mem_nhds (ho.energy.trans_lt (neg_lt_neg hc))),
    hs (Ici_mem_nhds (hc.trans_le ho.spin)), hf] with x hx hxE hxS hxF
  refine ⟨hx, hxE, hxS, fun t ht a b ha hb hn => ?_⟩
  refine le_trans ?_ (Setup.sep_transfer (ho.sep t ht a b ha hb hn)
    (hxF a t ht) (hxF b t ht))
  dsimp [δ]
  est

public lemma Pos.outgoing_escape (hm : m.Pos) (hn : 3 ≤ Fintype.card ι) (hij : i ≠ j)
    (hc : 0 < c) (hh : 0 < h) (hle : h ≤ 1) :
    ∀ᶠ L in atTop, ∀ z : Phase ι d, m.Outgoing i j c h L z →
      ∀ᶠ x in 𝓝 z, m.Normal .future x ∧
        ∀ t, 0 ≤ t → h / 4 * (L + t) ≤ diameter ((m.vf d).flow t x).1 := by
  obtain ⟨C, -, hC⟩ := outgoingCriterion d hm hij (half_pos hc)
  let a : Finset ι := {i, j}
  have ha : BinarySite i j a := .inl rfl
  obtain ⟨k, hk⟩ : ∃ k, k ∉ a := by
    by_contra! he
    have hall : a = Finset.univ := Finset.eq_univ_of_forall he
    have : Fintype.card ι = 2 := by
      rw [← Finset.card_univ, ← hall]; exact Finset.card_pair hij
    omega
  obtain ⟨b, hb, hk'⟩ := BinarySite.cover i j k
  have hne : a ≠ b := by rintro rfl; exact hk hk'
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (C / (h / 2) ^ 3)] with L hL hL' z ho
  filter_upwards [ho.eventually hm hij (half_lt_self hc) (half_lt_self hh) hL] with x hx
  obtain ⟨hn, hbds⟩ := hC (half_pos hh) ((half_lt_self hh).le.trans hle)
    ((div_le_iff₀ (pow_pos (half_pos hh) _)).mp hL') hx
  refine ⟨hn, fun t ht => ?_⟩
  rw [show h / 4 = h / 2 / 2 by est]
  exact ((hbds t ht).sep a b ha hb hne).trans
    (hm.norm_center_sub_center_le ha.nonempty hb.nonempty
      (fun k _ l _ => le_diameter _ k l))

end Mass

end OAI.MathematicalPhysics.NewtonianGravity
