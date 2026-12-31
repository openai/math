module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Fired
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.Words
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.MomentCalc
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Histogram
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Measures
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Probe
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Intrinsic

/-!
# One-sided moments and leastness

For any proposed step `r` to `s` (retaining length `w=1/p`),
`s` achieves both root limits. From type comparison, it is
the least candidate, also among cheap prices. Naturality from
the limits; continuity via finite meshes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Trim.Step

open Entropy Entropy.Moment
open Real Filter Topology
open scoped Ac

variable {C : Ac} [Tensor C] {r s : Rank C}
variable {w : ℝ} (h : Step w r s) {X Y : C} (f : Mor X Y)

include h

lemma exp : 1 ≤ w⁻¹ := (one_le_inv₀ h.pos).mpr h.le_one

lemma scalar (a : Mor (tUnit C) (tUnit C)) : r.val a = s.val a ^ w := by
  apply le_antisymm
  · have x := h.covers a
    rwa [show r.dim _ = 1 from r.unit, NNReal.one_rpow, one_mul] at x
  · let c : unitInterval := ⟨_, scalar_interval r a⟩
    have k := law_scalar r (aid (tUnit C)) a c rfl
    rw [law_id, show r.dim _ = 1 from r.unit, NNReal.coe_one, ENNReal.ofReal_one, one_smul,
      MeasureTheory.Measure.map_dirac, mul_one, scalar_id, tScalar_unit] at k
    have b := h.moment a
    rw [M, k, MeasureTheory.integral_dirac] at b
    rw [← NNReal.coe_le_coe, NNReal.coe_rpow]
    exact (Real.rpow_le_rpow (by positivity) b h.pos.le).trans_eq (by
      rw [← Real.rpow_mul c.2.1, inv_mul_cancel₀ h.pos.ne', Real.rpow_one]; rfl)

lemma tests : Tests r f w⁻¹ (s.val f) :=
  cheap_tests r f h.exp (e := s.quoted) (by rw [← h.dim]; exact .soft (soft_rank s))
    (by rw [inv_inv]; exact h.covers)

lemma N_le : w⁻¹ * m r w⁻¹ f ≤ (s.val f : ℝ) :=
  comparison r f h.exp (by positivity) (h.tests f)

lemma roots :
    Roots w⁻¹ (r.val f) (s.val f)
      (fun n => M r w⁻¹ (powArr f n)) (fun n => m r w⁻¹ (powArr f n)) :=
  roots_of_bounds r f h.exp s h.N_le h.moment

lemma test_bound {b : ℝ} (hb : 0 ≤ b)
    (test : ∀ j, 0 < j → ∃ c, 0 ≤ c ∧ c ≤ b ^ j ∧ Tests r (powArr f j) w⁻¹ c) :
    (s.val f : ℝ) ≤ b := by
  apply (h.roots f).supremum.2
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨c, hc, cb, T⟩ := test j hj
  refine le_trans (rt_le (m_nn _ _ h.exp) ?_) (rt_pow hb hj).le
  exact (le_mul_of_one_le_left (m_nn _ _ h.exp) h.exp).trans
    ((comparison _ _ h.exp hc T).trans cb)

lemma le : s.val f ≤ r.val f :=
  NNReal.coe_le_coe.mp ((h.moment f).trans (M_le _ _ h.exp))

lemma criterion {e : Quote C} (hc : Cheap r.dim e) :
    Covers r w e ↔ ∀ {X Y} (g : Mor X Y), s.val g ≤ e.val g := by
  constructor
  · intro he X Y g
    rw [← NNReal.coe_le_coe]
    refine h.test_bound g (by positivity) (fun j _ => ?_)
    refine ⟨_, by positivity, ?_, cheap_tests r _ h.exp hc (by rwa [inv_inv])⟩
    exact_mod_cast cheap_power r g hc j
  · intro he X Y g
    exact (h.covers g).trans (mul_le_mul_right (NNReal.rpow_le_rpow (he g) h.pos.le) _)

lemma natural {D : Ac} [Tensor D] {q t : Rank D} (k : Step w q t)
    {F : TFun C D} (hr : r.Keeps q F) : s.Keeps t F := by
  intro X Y g
  apply NNReal.eq
  apply tendsto_nhds_unique _ (h.roots g).lim_low
  refine (roots_of_bounds r g h.exp (t.pull F) ?_ ?_).lim_low
  · intro U V f
    have e := k.N_le (F.map f)
    simp only [m, tail_natural hr f] at e
    exact e
  · intro U V f
    have e := k.moment (F.map f)
    rw [M, law_natural r f hr] at e
    exact e

omit h

/-! ## Positive mesh computes m (also at p=1) -/

def mesh (r : Rank C) (f : Mor X Y) (p : ℝ) (n : ℕ) :=
  (Finset.Icc 1 (n + 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
    (fun j => ((j : ℝ) / (n + 1)) ^ (p - 1) * tail r f (j / (n + 1 : ℝ)))

open Set in
lemma mesh_bounds {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    mesh r f p n ≤ m r p f ∧ m r p f ≤ mesh r f p n + r.dim X / (n + 1 : ℝ) := by
  have den : 0 < (n : ℝ) + 1 := by positivity
  constructor
  · apply Finset.sup'_le
    intro j hj
    exact le_m _ _ hp ⟨by positivity, (div_le_one den).mpr
      (by exact_mod_cast (Finset.mem_Icc.mp hj).2)⟩
  · apply csSup_le ((nonempty_Ioc.mpr zero_lt_one).image ..)
    rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
    let j := ⌈a * (n + 1)⌉₊
    have hj : j ∈ Finset.Icc 1 (n + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.ceil_pos.mpr (by positivity),
        Nat.ceil_le.mpr (by push_cast; exact mul_le_of_le_one_left den.le ha')⟩
    let b := (j : ℝ) / (n + 1)
    have ab : a ≤ b := (le_div_iff₀ den).mpr (Nat.le_ceil _)
    have step : b ≤ a + 1 / (n + 1) := by
      rw [show a + 1 / (n + 1) = (a * (n + 1) + 1) / (n + 1) by field_simp]
      exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le den.le
    have diff : tail r f a ≤ tail r f b + r.dim X / (n + 1 : ℝ) := by
      unfold tail
      have mono := entropy_mono r (probe f) (duo_le ab (le_refl 1))
      have st := mul_le_mul_of_nonneg_right step (show 0 ≤ (r.dim X : ℝ) by positivity)
      rw [add_mul, div_mul_eq_mul_div (1 : ℝ), one_mul] at st
      linarith only [mono, st]
    have p1 := sub_nonneg.mpr hp
    refine (mul_le_mul_of_nonneg_left diff (rpow_nonneg ha.le (p - 1))).trans ?_
    rw [mul_add]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_right (rpow_le_rpow ha.le ab p1)
        (tail_nn r f (ha.le.trans ab))).trans ?_
      exact Finset.le_sup' (f := fun j : ℕ => ((j : ℝ) / (n + 1)) ^ (p - 1) * tail r f (j / (n + 1 : ℝ))) hj
    · exact mul_le_of_le_one_left (by positivity) (rpow_le_one ha.le ha' p1)

variable {ι : Type} {l : Filter ι}

/-- Sandwiches on converging data imply convergence of answers if
their limiting widths can be made arbitrarily small. -/
private lemma approximate {x : ℝ} {y : ι → ℝ} {err : ℕ → ℝ}
    (hz : Tendsto err atTop (𝓝 0))
    (test : ∀ n, 0 < n → ∃ a L U,
      Tendsto L l (𝓝 a) ∧ Tendsto U l (𝓝 (a + err n)) ∧
      (a ≤ x ∧ x ≤ a + err n) ∧
      ∀ᶠ i in l, L i ≤ y i ∧ y i ≤ U i) :
    Tendsto y l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n, hn, en⟩ := ((eventually_gt_atTop 0).and (hz.eventually (gt_mem_nhds he))).exists
  obtain ⟨a, L, U, hL, hU, ⟨al, au⟩, ev⟩ := test n hn
  change err n < ε at en
  have lt : x - ε < a := by linarith
  have gt : a + err n < x + ε := by linarith
  filter_upwards [hL.eventually (lt_mem_nhds lt), hU.eventually (gt_mem_nhds gt), ev] with i t u b
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith only [t, u, b.1, b.2]

def Converges (l : Filter ι) (r' : ι → Rank C) (r : Rank C) : Prop :=
  ∀ {X Y} (f : Mor X Y), Tendsto (fun i => (r' i).val f) l (𝓝 (r.val f))

variable {r' s' : ι → Rank C} (hr : Converges l r' r)
include hr

private lemma tail_limit (a : ℝ) :
    Tendsto (fun i => tail (r' i) f a) l (𝓝 (tail r f a)) := by
  let read (r : Rank C) (X Y : C) (f : Mor X Y) := r.val f
  let := TopologicalSpace.induced read inferInstance
  have k := IsInducing.induced read
  have t : Tendsto r' l (𝓝 r) :=
    k.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun _ =>
      tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun g => hr g)
  have ct := entropy_joint_cts (probe f) id
    (fun {X Y} g => continuous_pi_iff.mp (continuous_pi_iff.mp
      (continuous_pi_iff.mp k.continuous X) Y) g) (fun _ => duo a 1) continuous_const
  exact ((ct.tendsto r).comp t).sub
    ((NNReal.tendsto_coe.mpr (hr (aid X))).const_mul a)

private lemma m_limit {p : ℝ} {q : ι → ℝ}
    (hp : 1 ≤ p) (hq : ∀ᶠ i in l, 1 ≤ q i) (lim : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => m (r' i) (q i) f) l (𝓝 (m r p f)) := by
  have small : Tendsto (fun n : ℕ => (r.dim X : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine approximate small ?_
  intro n _
  have t : Tendsto (fun i => mesh (r' i) f (q i) n) l (𝓝 (mesh r f p n)) := by
    apply Tendsto.finset_sup'_nhds_apply
    intro j hj
    have : 0 < j := (Finset.mem_Icc.mp hj).1
    exact (tendsto_const_nhds.rpow (lim.sub_const _)
      (.inl (by positivity))).mul (tail_limit f hr _)
  exact ⟨_, _, _, t, t.add ((NNReal.tendsto_coe.mpr (hr (aid X))).div_const _),
    mesh_bounds f hp _, hq.mono fun _ h => mesh_bounds f h _⟩

include h

lemma continuous {w' : ι → ℝ} (hw : Tendsto w' l (𝓝 w))
    (hs : ∀ᶠ i in l, Step (w' i) (r' i) (s' i)) : Converges l s' s := by
  intro X Y f
  apply NNReal.tendsto_coe.mp
  have small := error_zero.const_mul (r.val f : ℝ)
  rw [mul_zero] at small
  apply approximate small
  intro n hn
  have t := hw.inv₀ h.pos.ne'
  have lo := (t.mul (m_limit (powArr f n) hr h.exp (hs.mono fun _ k => k.exp) t)).rpow
    (tendsto_const_nhds (x := (n : ℝ)⁻¹)) (.inr (by positivity))
  have both {p A z U v} (k : Roots p A z U v) :
      rt n (p * v n) ≤ z ∧ z ≤ rt n (p * v n) + A * error n :=
    ⟨(k.bracket n hn).1, by linarith only [(k.bracket n hn).2, k.rate n hn]⟩

  exact ⟨_, _, _, lo, lo.add ((NNReal.tendsto_coe.mpr (hr f)).mul_const _),
    both (h.roots f), hs.mono fun _ k => both (k.roots f)⟩

end Trim.Step

end OAI.NumberTheory.Langlands.BlochKato.Price
