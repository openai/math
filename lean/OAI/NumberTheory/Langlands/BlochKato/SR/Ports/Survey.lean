module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Menu
public import OAI.NumberTheory.Langlands.BlochKato.SR.Average

/-!
# Surveying mean value, fee and energy

Paper 9 SR §§51–52. Fix an orientation and a campaign.
We sample at diagonal log precisions, translated by `2*L`.
At given B, common time t, translation parameter L and
ground state x, record:

* `mean`: mean horizontal + vertical value.
* `fee`: drop from left endpoint to tip per unit mass;
  the trace equals twice the fee.
* `energy`: mean surplus.

The means in this file are **averages**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Ports

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : Ground}
variable (p : Ports ι G)

def total (t L : ℝ) (x : G.X) (s : ℝ) : ℝ :=
  p.H x t (s + 2*L) + p.V x t (s + 2*L)

def mean (B t L : ℝ) (x : G.X) : ℝ :=
  avg B (p.total t L x)

def fee (B t L : ℝ) (x : G.X) : ℝ :=
  dropAt B (p.total t L x) / thetaMass B

def charge (B t L : ℝ) (x : G.X) (b r : ℝ) : ℝ :=
  avg B (fun s ↦ p.S x t b (s + 2*L) r)

def energy (B t L : ℝ) (x : G.X) : ℝ :=
  avg B (fun r ↦ p.charge B t L x t (r + 2*L))

variable {B t b : ℝ}

theorem total_anti (ht : 0 < t) (L : ℝ) (x : G.X) : Antitone (p.total t L x) :=
  fun _ _ h => add_le_add (p.H_anti ht x (by gcongr)) (p.V_anti ht x (by gcongr))

variable [Nonempty ι]

section
variable {A : Type*} [TopologicalSpace A]
variable {x : A → G.X} {s r L : A → ℝ}

theorem continuous_H (ht : 0 < t) (hx : Continuous x) (hs : Continuous s) :
    Continuous (fun i ↦ p.H (x i) t (s i)) :=
  continuous_iff_continuousAt.mpr fun i => p.tendsto_H ht (hx.tendsto i) (hs.tendsto i)

theorem continuous_V (ht : 0 < t) (hx : Continuous x) (hr : Continuous r) :
    Continuous (fun i ↦ p.V (x i) t (r i)) :=
  continuous_iff_continuousAt.mpr fun i => p.tendsto_V ht (hx.tendsto i) (hr.tendsto i)

theorem continuous_S (ht : 0 < t) (hb : 0 < b)
    (hx : Continuous x) (hs : Continuous s) (hr : Continuous r) :
    Continuous (fun i ↦ p.S (x i) t b (s i) (r i)) :=
  continuous_iff_continuousAt.mpr fun i =>
    p.tendsto_S ht hb (hx.tendsto i) (hs.tendsto i) (hr.tendsto i)

theorem continuous_total (ht : 0 < t) (hL : Continuous L) (hx : Continuous x) (hs : Continuous s) :
    Continuous (fun i ↦ p.total t (L i) (x i) (s i)) :=
  (p.continuous_H ht hx (hs.add (hL.const_mul _))).add
    (p.continuous_V ht hx (hs.add (hL.const_mul _)))

theorem continuous_mean (ht : 0 < t) (hL : Continuous L) (hx : Continuous x) :
    Continuous (fun i ↦ p.mean B t (L i) (x i)) :=
  continuous_avg (p.continuous_total ht (hL.comp continuous_fst)
    (hx.comp continuous_fst) continuous_snd)

theorem continuous_charge (ht : 0 < t) (hb : 0 < b)
    (hL : Continuous L) (hx : Continuous x) (hr : Continuous r) :
    Continuous (fun i ↦ p.charge B t (L i) (x i) b (r i)) :=
  continuous_avg (p.continuous_S ht hb (hx.comp continuous_fst)
    (continuous_snd.add ((hL.comp continuous_fst).const_mul _)) (hr.comp continuous_fst))

theorem continuous_energy (ht : 0 < t) (hL : Continuous L) (hx : Continuous x) :
    Continuous (fun i ↦ p.energy B t (L i) (x i)) :=
  continuous_avg (p.continuous_charge ht ht (hL.comp continuous_fst) (hx.comp continuous_fst)
    (continuous_snd.add ((hL.comp continuous_fst).const_mul _)))

end

theorem total_cont (ht : 0 < t) (L : ℝ) (x : G.X) : Continuous (p.total t L x) :=
  p.continuous_total ht continuous_const continuous_const continuous_id

theorem mean_mono (hB : 1 ≤ B) (ht : 0 < t) {u} (h : t ≤ u) (L : ℝ) (x : G.X) :
    p.mean B t L x ≤ p.mean B u L x :=
  avg_le hB (p.total_cont ht _ _) (p.total_cont (ht.trans_le h) _ _)
    fun _ _ => add_le_add (p.H_mono ht h ..) (p.V_mono ht h ..)

theorem le_mean (hB : 1 ≤ B) (ht : 0 < t) (L : ℝ) (x : G.X) :
    p.H x t (2*L) + p.V x t (2*L) ≤ p.mean B t L x := by
  suffices p.total t L x 0 ≤ p.mean B t L x by simpa only [total, zero_add] using this
  exact le_avg hB (p.total_cont ht _ _) fun _ h => p.total_anti ht _ _ h.2

theorem mean_le (hB : 1 ≤ B) (ht : 0 < t) (L : ℝ) (x : G.X) :
    p.mean B t L x ≤ p.H x t (-B+2*L) + p.V x t (-B+2*L) :=
  avg_le_const hB (p.total_cont ht _ _) fun _ h => p.total_anti ht _ _ h.1

theorem fee_nonneg (hB : 1 ≤ B) (ht : 0 < t) (L : ℝ) (x : G.X) : 0 ≤ p.fee B t L x :=
  div_nonneg (dropAt_nonneg hB (p.total_cont ht _ _) (p.total_anti ht ..)) (thetaMass_pos hB).le

theorem energy_nonneg (hB : 1 ≤ B) (ht : 0 < t) (L : ℝ) (x : G.X) :
    0 ≤ p.energy B t L x :=
  le_avg hB (p.continuous_charge ht ht continuous_const continuous_const
      (continuous_id.add continuous_const))
    fun _ _ => le_avg hB (p.continuous_S ht ht continuous_const
      (continuous_id.add continuous_const) continuous_const) fun _ _ => p.S_nonneg ht ht ..

/-- Moving L costs the fee, with its tip taken at the new location. -/
theorem moving_fee (hB : 1 ≤ B) (ht : 0 < t) (L : ℝ) :
    ∃ c : G.X × ℝ → ℝ, Continuous c ∧ (∀ x, c (x,0) = p.fee B t L x) ∧
    ∀ x d, p.mean B t L x - d * c (x,d) ≤ p.mean B t (L+d/2) x := by
  let c (z : G.X × ℝ) :=
    (p.total t L z.1 (-B) - tip (p.total t (L+z.2/2) z.1)) / thetaMass B
  refine ⟨c, ?_, fun x => ?_, fun x d => ?_⟩
  · apply Continuous.div_const
    refine (p.continuous_total ht continuous_const continuous_fst continuous_const).sub ?_
    apply continuous_tip
    apply p.continuous_total ht <;> fun_prop
  · simp [c, fee, dropAt]
  · have eq : (fun s ↦ p.total t L x (s+d)) = p.total t (L+d/2) x := by
      ext s
      simp only [total, show s+d+2*L=s+2*(L+d/2) by ring]
    have h := avg_shift hB (p.total_cont ht L x) (p.total_anti ht L x) d
    rw [eq] at h
    exact h

theorem survey_menu (hB : 1 ≤ B) (ht : 0 < t) (L : ℝ) :
    p.Menu (fun x ↦ avg B (fun s ↦ p.H x t (s+2*L))) (p.charge B t L) := by
  have con (x) : Continuous (fun s ↦ p.H x t (s+2*L)) :=
    p.continuous_H ht continuous_const (continuous_id.add continuous_const)
  constructor
  · exact continuous_avg (p.continuous_H ht continuous_fst
      (continuous_snd.add continuous_const))
  · intro x y d h h'
    rw [← avg_mul, ← avg_mul, ← avg_add ((con x).const_mul _) ((con y).const_mul _)]
    apply avg_le hB (((con x).const_mul _).add ((con y).const_mul _)) (con _)
    intro s _
    have e := p.H_interp ht x y (s+2*L) (s+2*L) h h'
    rwa [← add_mul, sub_add_cancel, one_mul] at e
  · refine ⟨t⁻¹, ?_⟩
    intro x y b hb r u d h
    have cs : Continuous (fun s ↦ p.S x t b (s+2*L) r) :=
      p.continuous_S ht hb continuous_const (continuous_id.add continuous_const) continuous_const
    rw [charge, ← avg_mul, ← avg_sub (con y) (con x), ← div_eq_mul_inv, ← avg_const hB (d/t),
      ← avg_sub (cs.const_mul _) continuous_const]
    exact avg_le hB ((cs.const_mul _).sub continuous_const) ((con y).sub (con x))
      (fun _ _ => h t ht _)

theorem survey_step (hp : p.Projection) (hB : 1 ≤ B) (ht : 0 < t) (L : ℝ) (x : G.X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : G.X,
      dist y x ^ 2 / δ + δ * p.energy B t L y ≤ p.mean B t L y - p.mean B t L x := by
  have m := p.survey_menu hB ht L
  obtain ⟨y, hy⟩ := m.exists_prox hδ x
  have cv (z) : Continuous (fun r ↦ p.V z t (r+2*L)) :=
    p.continuous_V ht continuous_const (continuous_id.add continuous_const)
  have eq (z) :
      p.mean B t L z = avg B (fun s ↦ p.H z t (s+2*L)) + avg B (fun r ↦ p.V z t (r+2*L)) :=
    avg_add (p.continuous_H ht continuous_const (continuous_id.add continuous_const)) (cv z)
  refine ⟨y, ?_⟩
  rw [eq y, eq x, add_sub_add_comm]
  apply add_le_add ((div_le_iff₀' hδ).mpr hy.rise)
  rw [energy, ← avg_mul, ← avg_sub (cv y) (cv x)]
  exact avg_le hB ((p.continuous_charge ht ht continuous_const continuous_const
      (continuous_id.add continuous_const)).const_mul _) ((cv y).sub (cv x))
    fun _ _ => m.gain hp hδ hy ht _

/-! ## Variations near an optimum -/

open Filter
open scoped Topology

/-- A crude bound varying L downwards at fixed ground state suffices
to keep the fee bounded (uniformly in B and t). -/
theorem fee_bound (hB : 1 ≤ B) (ht : 0 < t) {L K : ℝ} (hL : 0 < L) (x : G.X)
    (opt : ∀ d, 0 ≤ d → d ≤ L →
      p.mean B t (L-d) x ≤ p.mean B t L x + K * d) :
    2 * p.fee B t L x ≤ K := by
  obtain ⟨c, hc, hc0, move⟩ := p.moving_fee hB ht L
  have h : Continuous (fun u : ℝ ↦ 2 * c (x,-(2*u))) :=
    (hc.comp (by fun_prop)).const_mul _
  have e : Tendsto (fun u : ℝ ↦ 2 * c (x,-(2*u))) (𝓝[>] 0) (𝓝 (2 * p.fee B t L x)) := by
    simpa only [mul_zero, neg_zero, hc0] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto e
  filter_upwards [Ioc_mem_nhdsGT hL] with u hu
  have m := move x (-(2*u))
  rw [show L + -(2*u)/2 = L-u by ring] at m
  apply le_of_mul_le_mul_left _ hu.1
  linear_combination m + opt u hu.1.le hu.2

/-- The sharp bound: one-sided variation (all ground states,
increasing L). We can afford a small penalty ε per unit moved.
Compare SR lemma 52 (variations).
-/
theorem energy_bound (hp : p.Projection) (hB : 1 ≤ B) (ht : 0 < t)
    {K π L ε : ℝ} (hK : 0 ≤ K) (P : p.Pressure K π)
    (hL : 0 ≤ L) (he : 0 ≤ ε) (x : G.X)
    (opt : ∀ y d, 0 ≤ d →
      p.mean B t (L+d) y + P.corr y (L+d) ≤
        p.mean B t L x + P.corr x L + ε * (dist y x + d)) :
    p.energy B t L x + π / 4 ≤ p.fee B t L x + ε * (K + ε + 1/2) := by
  obtain ⟨c, hc, hc0, move⟩ := p.moving_fee hB ht L
  have step (δ : ℝ) : ∃ y, 0 < δ →
      dist y x ≤ (K + ε) * δ ∧
      p.energy B t L y + π / 4 ≤ c (y,δ) + ε * (K + ε + 1/2) := by
    by_cases hδ : 0 < δ
    swap
    · exact ⟨x, fun h => False.elim (hδ h)⟩
    obtain ⟨y, pay⟩ := p.survey_step hp hB ht L x hδ
    have near : dist y x ≤ (K + ε) * δ := by
      have o := opt y 0 le_rfl
      rw [add_zero, add_zero] at o
      have w := (abs_le.mp (P.lip x y hL hL)).1
      rw [sub_self, abs_zero, add_zero] at w
      rcases lt_or_ge 0 (dist y x) with h | h
      · apply le_of_mul_le_mul_left _ (div_pos h hδ)
        rw [div_mul_eq_mul_div, ← sq, mul_comm (K + ε),
          ← mul_assoc, div_mul_cancel₀ _ hδ.ne']
        linear_combination o + w + pay + δ * p.energy_nonneg hB ht L y
      · exact h.trans (by positivity)
    refine ⟨y, fun _ => ⟨near, ?_⟩⟩
    apply le_of_mul_le_mul_left _ hδ
    linear_combination pay + move y δ + opt y (δ/2) (by positivity)
      + P.credit x y hL hδ + ε * near
  choose y hy using step
  have idt : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hy0 : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h := idt.const_mul (K + ε)
    rw [mul_zero] at h
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (mem_of_superset self_mem_nhdsWithin fun i hi => (hy i hi).1) h
  have cont : Continuous (p.energy B t L) := p.continuous_energy ht continuous_const continuous_id
  rw [← hc0 x]
  apply le_of_tendsto_of_tendsto
    (((cont.tendsto x).comp hy0).add_const _)
    (((hc.tendsto (x,0)).comp (hy0.prodMk_nhds idt)).add_const _)
  exact mem_of_superset self_mem_nhdsWithin fun i hi => (hy i hi).2

/-- Witness condition at parameter k for optimization.
Allows a cost linear in n (the variation in log time will have
room of order kn). -/
def Witness (k C : ℝ) : Prop :=
  ∃ᶠ n : ℝ in atTop,
    ∃ x : G.X, dist x G.o ≤ C*n ∧
      - (C*n) ≤ p.H x (Real.exp (-(k*n/2))) (2*n) + p.V x (Real.exp (-(k*n/2))) (2*n)

end OAI.NumberTheory.Langlands.BlochKato.SR.Ports
