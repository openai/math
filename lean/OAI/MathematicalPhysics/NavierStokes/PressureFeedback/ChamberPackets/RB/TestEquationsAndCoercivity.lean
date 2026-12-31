module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RB.ExactProjection


open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology
open scoped Analysis.NormEstimates.FastNormed FastVector PressureFeedback.ChamberPackets.FastPacket

namespace PressureFeedback.ChamberPackets.RB

open Cargo

variable {p : CostBounds}

namespace Desk

variable (d : Desk p)

/-- Angular restriction for tests, weaker than zoning. -/
def Calm (F : Field) : Prop :=
  ∀ t z, z.1 ∉ d.c.A 1000 → ∀ s, F t (probeShift s z) = F t z

/-- Unweighted test. -/
def part (n : ℕ) (f : World → R3) := if n = 0 then f else mode n f

def test (n : ℕ) (F : Field) : Field :=
  fun t z => d.w t (z.1 2) n • part n (F t) z

theorem test_zero (F) : d.test 0 F = F := by
  funext t z
  simp [test, part, d.law.zero]

variable {F G : Field} {n : ℕ}

/-! ### Linearity -/

theorem test_add (h : Good F) (g : Good G) (n) :
    d.test n (F + G) = d.test n F + d.test n G := by
  by_cases hn : n = 0
  · simp [hn, test_zero]
  funext t z
  simp only [test, part, hn, ite_false, Pi.add_apply]
  change _ • mode n (fun x => F t x + G t x) z = _
  rw [mode_add n (h.smooth t).continuous (g.smooth t).continuous, smul_add]

theorem test_sub (h : Good F) (g : Good G) (n) :
    d.test n (F - G) = d.test n F - d.test n G :=
  eq_sub_of_add_eq (by rw [← d.test_add (h.sub g) g, sub_add_cancel])

theorem test_map (h : Good F) (n) (L : ℝ → World → Mat 3 3)
    (hl : ∀ t s z, L t (probeShift s z) = L t z) :
    d.test n (fun t z => L t z (F t z)) = fun t z => L t z (d.test n F t z) := by
  by_cases hn : n = 0
  · simp [hn, test_zero]
  funext t z
  simp only [test, part, hn, ite_false, map_smul]
  rw [← show mode n (fun y => L t z (F t y)) z = _ from
    congrFun (mode_map _ _ (h.smooth t).continuous) z]
  simp only [mode, hl]

theorem test_mom (h : Good F) (n) :
    d.test n (d.mom F) = d.mom (d.test n F) :=
  d.test_map h n _ (fun t s z => congrArg transp (d.O_pack.quiet t s z))

/-! ### Strip rule -/

variable {d}

theorem Tight.test (h : d.Tight F) (n) : d.Tight (d.test n F) := by
  by_cases hn : n = 0
  · simpa [hn, test_zero]
  constructor
  · intro t x hx i
    simp only [Desk.test, part, hn, ite_false, (h.lives t).mode n x hx, smul_zero]
  · intro t x hx i j
    simp only [Desk.test, part, hn, ite_false, (h.zoned t).mode n x hx i j]

theorem calm_of (h : ∀ t, Zoned (F t) (d.c.A 150)) : d.Calm F :=
  fun t _ hx _ => (h t).mono (d.ok.A.mono (by norm_num)) _ hx _ _

theorem Wide.calm (h : d.Wide F) : d.Calm F := calm_of h.outer

theorem Tight.calm (h : d.Tight F) : d.Calm F := h.wide.calm

theorem Calm.freeze (h : d.Calm F) (n t) {z : ℝ} {y : World}
    (hy : |y.1 2 - z| ≤ (p.a 811.99)⁻¹) :
    d.test n F t y = d.w t z n • part n (F t) y := by
  rw [test]
  by_cases hx : y.1 ∈ d.c.A 1000
  · rw [abs_sub_comm] at hy
    unfold w
    rw [d.ok.weights.active hx hy]
  by_cases hn : n = 0
  · rw [hn, d.law.zero, d.law.zero]
  simp only [part, mode_of_const n (h t y hx), hn, ite_false, smul_zero]

theorem good_part (h : Good F) (n) : Good (fun t => part n (F t)) := by
  unfold part
  split
  · exact h
  · exact h.mode n

private theorem scalar_good {w : ℝ → ℝ} (hc : Continuous w)
    (hf : ∀ t, w (clip d.f.a d.f.b t) = w t) :
    Good (fun t (_ : World) => w t) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc d.f.a d.f.b) hc.continuousOn
  exact .param (continuousOnR_of_continuousOn hc.continuousOn) fun t => by
    rw [← hf t]; exact hM _ (clip_mem d.h.woven.duration.le t)

theorem w_cont (d : Desk p) (z n) : Continuous (fun t => d.w t z n) :=
  d.h.toll.continuous _ _ _

theorem w_clip (d : Desk p) (t) : d.w (clip d.f.a d.f.b t) = d.w t :=
  d.h.toll.clamp _ _

theorem w_pos (d : Desk p) (t z n) : 0 < d.w t z n :=
  zero_lt_one.trans_le (d.law.one_le ..)

variable [p.Ready]

theorem band {x : R3} {z} (hx : x ∈ strip p z) :
    ∀ᶠ y : R3 in 𝓝 x, |y 2 - z| ≤ (p.a 811.99)⁻¹ := by
  have hc : Continuous (fun y : R3 => |y 2 - z|) := by fun_prop
  exact hc.continuousAt.eventually (ge_mem_nhds (hx.trans_lt (by spend [])))

theorem Calm.strip_eq (h : d.Calm F) (n t i) {x z} (hx : x ∈ strip p z) :
    slice (d.test n F t) i =ᶠ[𝓝 x] d.w t z n • slice (part n (F t)) i :=
  (band hx).mono fun _ hy => h.freeze n t hy

theorem Calm.good_test (h : d.Calm F) (hg : Good F) (n) : Good (d.test n F) := by
  apply Good.spatial
  intro y
  have hw := scalar_good (d := d) (d.w_cont (y.1 2) n) (by intro t; dsimp; rw [d.w_clip])
  exact ⟨_, hw.smul (good_part hg n),
    (continuousAt_fst.eventually (band (mem_strip_center p.V_pos y.1))).mono
      fun _ hx t => h.freeze n t hx⟩

/-! ### Prices -/

variable {m : ℕ} {b q : ℝ}

theorem Pack.test_E (h : d.Pack m F b q) (hc : d.Calm F)
    (hm : m ≤ 1000 * p.M) (n t i) :
    d.E (slice (d.test n F t) i) (p.a 701 * b) := by
  by_cases hn : n = 0
  · rw [hn, d.test_zero]
    exact h.section_cost hm t i
  refine (sharp_of_strips (A := b) p.V_pos ?_).weaken (by spend [h.nonneg])
  intro z
  have hp : EOn p d.k (slice (part n (F t)) i) (strip p z) (b / d.w t z n) := by
    rw [part, ite_eq_right hn]
    exact h.priced t z n i
  exact (((hp.const_smul (d.w t z n)).weaken (by spend [h.nonneg, d.w_pos t z n])).congr
    fun _ hx => hc.strip_eq n t i hx)

omit [p.Ready] in
theorem w_high (d : Desk p) {n} (hn : n ≤ 1000 * p.M) (t z) :
    d.w t z n ≤ p.x 1.16 :=
  d.ok.weights.upper _ _ _ hn

theorem Calm.raw_test (hc : d.Calm F) (hg : Good F) (hn : n ≤ 1000 * p.M)
    {t} (he : ∀ i, d.E (slice (F t) i) b) (i) :
    d.E (slice (d.test n F t) i) (2 * (p.x 1.16 * (2 * b))) := by
  have hb := nn (he i)
  have hp : d.E (slice (part n (F t)) i) (2 * b) := by
    unfold part
    split
    · exact (he i).weaken (by spend [hb])
    · exact eOn_mode (hg.smooth t) he n i
  refine sharp_of_strips p.V_pos fun z => ?_
  have h := (hp.subset (subset_univ (strip p z))).const_smul (d.w t z n)
  exact (h.congr (fun _ hx => hc.strip_eq n t i hx)).weaken
    (by spend [d.w_high hn t z, d.w_pos t z n, hb])

/-- To read the packet price, it suffices to pass all tests
at half that budget. -/
theorem Pack.pass (h : d.Pack m F b q) (hc : d.Calm F) {r} (hr : 0 ≤ r)
    (tests : ∀ n ≤ m, ∀ t i, d.E (slice (d.test n F t) i) (r / 2)) :
    d.Pack m F r q := by
  refine h.reprice hr fun t => priced_range d.law hr (h.cont t) (h.cyclic t) (h.through t) ?_
  intro z n hn i
  have hw := d.w_pos t z n
  by_cases hn' : n = 0
  · subst n
    rw [d.law.zero, div_one]
    have ht := tests 0 hn t
    rw [test_zero] at ht
    exact ((eOn_mode (h.smooth t) ht 0 i).subset (subset_univ _)).weaken (by spend [hr])
  have ht := ((tests n hn t i).subset (subset_univ (strip p z))).const_smul (d.w t z n)⁻¹
  refine (ht.weaken (by spend [hr, hw])).congr ?_
  intro x hx
  filter_upwards [hc.strip_eq n t i hx] with y hy
  rw [hy, Pi.smul_apply, inv_smul_smul₀ hw.ne', part, ite_eq_right hn']

/-! ### Packet properties of positive tests -/

omit [p.Ready] in
theorem Pack.test_cyclic (h : d.Pack m F b q) (n t) :
    Cyclic (d.test n F t) := by
  by_cases hn : n = 0
  · rw [hn, d.test_zero]
    exact h.cyclic t
  intro x i j he
  simp only [test, part, hn, ite_false, (h.cyclic t).mode n x i j he]

omit [p.Ready] in
theorem Pack.test_wave (h : d.Pack m F b q) (hn : n ≠ 0) (t) :
    Waveform n (d.test n F t) := by
  unfold test
  rw [part, ite_eq_right hn]
  exact (waveform_mode n (h.cont t) (h.cyclic t)).mask (fun x => d.w t (x 2) n)

theorem Pack.test_pure (h : d.Pack m F b q) (hc : d.Calm F) (hn : n ≠ 0) (t) :
    mode n (d.test n F t) = d.test n F t :=
  (mode_self_iff _ ((hc.good_test h.good n).smooth t).continuous
    (h.test_cyclic n t)).mpr (h.test_wave hn t)

theorem Pack.test_ultra (h : d.Pack m F b q) (hc : d.Calm F)
    (hn : n ≤ 1000 * p.M) (t) :
    Ultra d.c d.k (d.test n F t) (p.x 2 * q) := by
  by_cases hn' : n = 0
  · rw [hn', d.test_zero]
    exact (h.ultra t).weaken (by spend [h.qc_nonneg])
  intro z
  have hu : Ultra d.c d.k (part n (F t)) (2 * q) := by
    rw [part, ite_eq_right hn']
    exact (h.ultra t).mode n
  refine (((hu z).const_smul (d.w t z n)).congr
    ((hc.good_test h.good n).smooth t) ?_).weaken
      (by spend [h.qc_nonneg, d.w_high hn t z, d.w_pos t z n])
  intro x hx i _
  exact (continuousAt_fst.eventually (band hx)).mono fun _ hy => hc.freeze n t hy

theorem Pack.plain_test (h : d.Pack m F b q) (hc : d.Calm F)
    (hm : m ≤ 1000 * p.M) (hn : n ≤ 1000 * p.M) (hne : n ≠ 0) :
    Packet d.c d.k 1 n (d.test n F) (p.a 701 * b) (p.x 2 * q) := by
  refine Packet.of_waveform subrate_one (by spend [h.nonneg]) le_rfl (hc.good_test h.good n)
    (h.test_cyclic n) (h.test_wave hne) ?_ (h.test_ultra hc hn)
  intro t z i
  simp only [Pi.one_apply, div_one]
  exact (h.test_E hc hm n t i).subset (subset_univ _)

/-! ### Discounted equation for the tests -/

variable (d)

def rebate (n : ℕ) (t s z : ℝ) : ℝ :=
  d.w (clip d.a d.f.b t) z n / d.w s z n

/-- Primitive equation for K, with tested source Q.
Spatially locally, one weight discount works for the integrand.
-/
structure Schedule (n : ℕ) (H K Q : Field) : Prop where
  source : Good Q
  eqn (t y) {z} (hy : |y.1 2 - z| ≤ (p.a 811.99)⁻¹) :
    K t y = H t y + ∫ s in d.a..clip d.a d.f.b t, d.rebate n t s z • Q s y

section
omit [p.Ready]

theorem good_discount (hg : Good F) (n t z) :
    Good (fun s y => d.rebate n t s z • F s y) :=
  (scalar_good (d := d)
    (continuous_const.div (d.w_cont z n) (fun _ => (d.w_pos ..).ne'))
    (fun s => by dsimp; rw [d.w_clip])).smul hg

theorem rebate_le (n z) {t s} (hs : s ≤ clip d.a d.f.b t) :
    |d.rebate n t s z| ≤ 1 := by
  unfold rebate
  rw [abs_of_pos (div_pos (d.w_pos ..) (d.w_pos ..))]
  exact div_le_one_of_le₀ (d.law.time hs z n) (d.w_pos ..).le

variable {d}

theorem Calm.prim (hc : d.Calm F) : d.Calm (prim d.a d.f.b F) :=
  fun _ _ hy r => intervalIntegral.integral_congr (fun s _ => hc s _ hy r)

theorem Calm.test_prim (hc : d.Calm F) (hg : Good F) (n t y) {z}
    (hy : |y.1 2 - z| ≤ (p.a 811.99)⁻¹) :
    d.test n (ChamberPackets.prim d.a d.f.b F) t y =
      ∫ s in d.a..clip d.a d.f.b t, d.rebate n t s z • d.test n F s y := by
  have he : part n (ChamberPackets.prim d.a d.f.b F t) =
      ChamberPackets.prim d.a d.f.b (fun s => part n (F s)) t := by
    unfold part
    split
    · rfl
    · exact mode_prim hg ..
  rw [hc.prim.freeze n t hy, he, ChamberPackets.prim]
  rcases le_total t d.a with ht|ht
  · rw [clip, max_eq_left ((min_le_left ..).trans ht)]
    simp
  · have hw : d.w (clip d.a d.f.b t) = d.w t := by
      have ha := le_min ht d.ha.2
      have h := d.w_clip t
      rw [clip, max_eq_right (d.ha.1.trans ha)] at h
      rw [clip, max_eq_right ha, h]
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hc.freeze n s hy, smul_smul, rebate, div_mul_cancel₀ _ (d.w_pos ..).ne', hw]

end

variable {d} {K Z : Field}

theorem Dynamic.schedule (h : d.Dynamic F K Z)
    (hf : Good F) (hz : Good Z) (hw : d.Wide Z) (n) :
    d.Schedule n (d.test n F) (d.test n K) (d.test n (d.kick Z)) := by
  have hg := d.good_kick hz
  have hc := hw.kick.calm
  refine ⟨hc.good_test hg n, ?_⟩
  intro t y z hy
  rw [h, d.test_add hf (hg.prim ..), Pi.add_apply, Pi.add_apply, hc.test_prim hg n t y hy]

namespace Schedule

variable (h : d.Schedule n F K G)
include h

theorem point (t y) :
    K t y = F t y + ∫ s in d.a..clip d.a d.f.b t, d.rebate n t s (y.1 2) • G s y :=
  h.eqn t y (by rw [sub_self, abs_zero]; spend [])

theorem frozen (t y) :
    K t y = F t y + (K (clip d.a d.f.b t) y - F (clip d.a d.f.b t) y) := by
  rw [h.point t y, h.point _ y, add_sub_cancel_left]
  simp only [rebate, clip_eq (clip_mem d.ha.2 t)]

theorem static (ha : d.a = d.f.b) : K = F := by
  funext t y
  rw [h.point t y]
  simp [ha, clip]

omit [p.Ready] in
theorem map (L : Mat 3 3) : d.Schedule n
    (fun t y => L (F t y)) (fun t y => L (K t y)) (fun t y => L (G t y)) := by
  refine ⟨h.source.map L, ?_⟩
  intro t y z hy
  rw [h.eqn t y hy, map_add, ← L.intervalIntegral_comp_comm
    ((d.good_discount h.source n t z).intervalIntegrable y _ _)]
  simp only [map_smul]

theorem cost {t i}
    (hf : d.E (slice (F t) i) b) (hg : ∀ s, d.E (slice (G s) i) q) :
    d.E (slice (K t) i) (2 * (b + 2 * q)) := by
  have hq := nn (hg t)
  have hc := clip_mem d.ha.2 t
  refine sharp_of_strips p.V_pos fun z => ?_
  have hp s (hs : s ≤ clip d.a d.f.b t) :
      d.E (d.rebate n t s z • slice (G s) i) q :=
    ((hg s).const_smul (d.rebate n t s z)).weaken (mul_le_of_le_one_left hq (d.rebate_le n z hs))
  have hj := (eOn_integral_const ((d.good_discount h.source n t z).slice i)
    hc.1 (fun s hs => hp s hs.2)).weaken (mul_le_mul_of_nonneg_right
      ((sub_le_sub_right hc.2 d.a).trans d.short) hq)
  exact ((hf.add hj).subset (subset_univ _)).congr fun _ hx =>
    (band hx).mono fun y hy => h.eqn t (y, i) hy

end Schedule
end Desk

/-!
## Normalized bootstrap: derive simpler test equations

In a normalized trial the projected solve already has bounded
packet prices. The goal (later) is to improve both sharp prices.
Each test of the pair of unknowns gives a separate, approximate
projection / discounted momentum system in probe-free geometry.
Its errors are small **through the full working section norm**,
which is useful for the derivative bootstrap.

The nonlocal ingredient here is the refined mode localization
of the projector mimic. It identifies the spatial projection
for the tested input even though different regions may see
very different probe weights.
-/

namespace Desk

variable (d : Desk p)

structure Trial (g K Z : Field) (m : ℕ) (q : ℝ) : Prop
    extends d.Reply g K Z m 1 q (p.x 1.17)⁻¹ where
  size : m ≤ 5 * p.M
  bound : q ≤ p.x 30
  term : d.Pack m g (p.a 904)⁻¹ q
  source : d.Tight g
  license : d.a = d.f.b ∨ (d.l = 100 ∧ m ≤ 4 * p.M ∧ q ≤ p.x 21 ∧ Coerces d.c d.f)

/-- Direct slope on probe-free geometry. -/
def kickM (Y : Field) : Field := fun t z => cross (d.r.O t z (Y t z)) (d.f.o.η z)

/-- System for one test: free term H, momentum L, velocity Y, slope Q. -/
structure Reading (n : ℕ) (H L Y Q : Field) : Prop where
  schedule : d.Schedule n H L Q
  tight : d.Tight L
  good : Good L
  mom (t i) : d.E (slice (L t) i) (p.a 701)
  vel (t i) : d.E (slice (Y t) i) (p.a 701)
  start (t i) : d.E (slice (H t) i) (p.a 903)⁻¹
  projection (t i) : d.E
    (slice (Y t) i - d.P t i (slice (d.mom L t) i)) (p.G ^ (-0.0045 : ℝ))
  slope (t i) : d.E
    (slice (Q t - d.kickM Y t) i) (p.G ^ (-0.0045 : ℝ))
  input (t) : Ultra d.c d.k (d.mom L t) (p.x 40)
  output (t) : Ultra d.c d.k (Y t) (p.x 40)

/-! ### Projection localization -/

variable {d} [p.Ready]

section

variable {m : ℕ} {M V : Field}

/-- Normalization of the mimic budgets (very crude unweighted-section
accuracy suffices here). -/
private abbrev Model (d : Desk p) (m : ℕ) (M V : Field) :=
  Mimic d.c d.f.o.Y d.k d.w m d.l M V (p.x 32) (p.x 32)

/-- The mimic output tests are close to exact projections of
the input tests, despite variation of test weight in height. -/
private theorem model_test (hm : d.Pack m M (p.x 32) (p.x 32))
    (ht : d.Tight M) (hv : d.Model m M V) {n} (hn : n ≤ 1000 * p.M) (t i) :
    d.E (slice (d.test n V t) i - d.P t i (slice (d.test n M t) i)) (p.x 40)⁻¹ := by
  by_cases h0 : n = 0
  · rw [h0, d.test_zero, d.test_zero]
    exact (hv.error t i).weaken (by spend [])
  have hc := ht.test n
  have hw : d.Wide V := hv.zoned
  refine (sharp_of_strips (A := (p.x 41)⁻¹) p.V_pos ?_).weaken (by spend [])
  intro z
  have h : ∀ y : R3, |y 2 - z| ≤ (p.a 814)⁻¹ →
      ∀ b, d.test n M t (y, b) = d.w t z n • mode n (M t) (y, b) := by
    intro y hy b
    rw [ht.calm.freeze n t (hy.trans (by spend [])), part, ite_eq_right h0]
  have j := hv.near (Nat.pos_of_ne_zero h0) t (hm.test_cyclic n t)
    (hm.test_ultra ht.calm hn t) (hc.core t) (hc.wide.outer t)
    (hm.test_pure ht.calm h0 t) (d.w t z n) h i
  refine (j.neg.weaken (by spend [d.w_high hn t z, d.w_pos t z n])).congr ?_
  intro x hx
  filter_upwards [hw.calm.strip_eq n t i hx] with y hy
  rw [Pi.sub_apply, hy, part, ite_eq_right h0, Pi.sub_apply, neg_sub]
  rfl

private theorem projected_test [KernelLaw p] {U : Field}
    (hm : d.Pack m M (p.x 32) (p.x 32))
    (ht : d.Tight M) (hu : Good U) (hw : d.Wide U) (hs : m ≤ 1000 * p.M)
    (he : ∀ t i, d.E (slice (U t) i - d.P t i (slice (M t) i)) (p.x 1.17)⁻¹)
    {n} (hn : n ≤ 1000 * p.M) (t i) :
    d.E (slice (d.test n U t) i - d.P t i (slice (d.test n M t) i)) (p.x 1.16)⁻¹ := by
  obtain ⟨V, hv⟩ := hm.mimic ht hs
  have hc : d.Wide (U - V) := fun s => (hw s).sub (hv.zoned s)
  have h j : d.E (slice ((U - V) t) j) (p.x 1.169)⁻¹ :=
    via ((he t j).sub (hv.error t j)) (by spend [])
      (fun _ => (sub_sub_sub_cancel_right _ _ _).symm)
  have hr := hc.calm.raw_test (hu.sub hv.packet.good) hn h i
  rw [d.test_sub hu hv.packet.good] at hr
  exact via (hr.add (model_test hm ht hv hn t i)) (by spend [])
    (fun _ => (sub_add_sub_cancel _ _ _).symm)

end

/-! ### Slope localization -/

variable {g K Z : Field} {m n : ℕ} {q : ℝ}

omit [p.Ready] in
theorem test_kickM (hg : Good Z) (n) :
    d.test n (d.kickM Z) = d.kickM (d.test n Z) := by
  refine d.test_map hg n
    (fun t y => ((crossCLM ℝ).flip (d.f.o.η y)).comp (d.r.O t y)) ?_
  intro t s y
  have he : d.f.o.η (probeShift s y) = d.f.o.η y := d.ηo_pack.quiet t s y
  rw [d.O_pack.quiet, he]

omit [p.Ready] in
private theorem calm_kick (hw : d.Wide Z) :
    d.Calm (d.kick Z - d.kickM Z) := by
  intro t y hy s
  have he : d.f.o.η (probeShift s y) = d.f.o.η y := d.ηo_pack.quiet t s y
  simp only [Pi.sub_apply, hw.kick.calm t y hy, kickM, d.O_pack.quiet,
    hw.calm t y hy, he]

namespace Trial

variable (h : d.Trial g K Z m q)
include h

omit [p.Ready] in
theorem small : m ≤ 1000 * p.M := le_trans h.size (by omega)

/-- The commutation defect is small because only the variable
part of the vorticity contributes. -/
theorem slope (n t i) :
    d.E (slice (d.test n (d.kick Z) t - d.kickM (d.test n Z) t) i)
      (p.G ^ (-0.0045 : ℝ)) := by
  have hs := h.size
  have := toe_le p
  have hp := (h.velocity.labels h.small).bilin_one _ d.δη_pack d.law h.small
    (by omega) norm_crossCLM_le
  have hm : Good (d.kickM Z) :=
    ((d.O_pack.good.clm h.velocity.good).bilin d.ηo_pack.good (crossCLM ℝ))
  have he : ∀ t y, (d.kick Z - d.kickM Z) t y =
      cross (d.r.O t y (Z t y)) ((d.f.η - d.f.o.η) y) := by
    intros
    exact (cross_sub_right ..).symm
  have hq := Pack.test_E (hp.congr he) (calm_kick h.wide) (by omega) n t i
  rw [d.test_sub (d.good_kick h.velocity.good) hm, test_kickM h.velocity.good] at hq
  exact hq.weaken (by spend [])

/-! ### Projection for a trial -/

variable [KernelTheory] [KernelLaw p]

theorem projection (hn : n ≤ 1000 * p.M) (t i) :
    d.E (slice (d.test n Z t) i - d.P t i (slice (d.mom (d.test n K) t) i))
      (p.G ^ (-0.0045 : ℝ)) := by
  have hm : m + 3 * toe p ≤ 1000 * p.M := by
    have := h.size; have := toe_le p; omega
  have pM := h.momentum.N h.velocity h.small
  have pU := h.velocity.U h.small
  have hd := h.velocity.drag h.small
  have hs := h.velocity.slip h.small
  have hK := h.tight.test n
  have he := projected_test (pM.relax (by spend [])
      (by spend [h.bound, h.momentum.qc_nonneg]))
    (h.tight.N Z) pU.good h.wide.U hm h.fits hn t i
  rw [d.N_eq, d.U_eq, d.test_sub h.velocity.good hs.good,
    d.test_sub (d.good_mom h.momentum.good) hd.good, d.test_mom h.momentum.good] at he
  change d.E (slice (d.test n Z t) i - slice (d.test n (d.slip Z) t) i -
    d.P t i (slice (d.mom (d.test n K) t) i - slice (d.test n (d.drag Z) t) i)) _ at he
  have cc := (d.tight_drag Z).calm
  have sk := hK.mom.seed (d.good_mom (h.tight.calm.good_test h.momentum.good n)) t i
  have sd := ((d.tight_drag Z).test n).seed (cc.good_test hd.good n) t i
  rw [P_sub sk sd] at he
  have ds := d.P_sharp sd.smooth sd.supp (hd.test_E cc hm n t i) t i
  refine via ((he.add (hs.test_E (d.tight_slip Z).calm hm n t i)).sub ds.2) (by spend []) ?_
  intro x
  simp only [Pi.sub_apply]
  abel

theorem read (hn : n ≤ m) :
    d.Reading n (d.test n g) (d.test n K) (d.test n Z) (d.test n (d.kick Z)) := by
  have hn' := hn.trans h.small
  have ck := h.tight.calm
  have cy := h.wide.calm
  have hq := h.bound
  have h₀ := h.momentum.qc_nonneg
  refine {
    schedule := h.dynamic.schedule h.term.good h.velocity.good h.wide n
    tight := h.tight.test n
    good := ck.good_test h.momentum.good n
    mom := fun t i => (h.momentum.test_E ck h.small n t i).weaken (by spend [])
    vel := fun t i => (h.velocity.test_E cy h.small n t i).weaken (by spend [])
    start := fun t i => (h.term.test_E h.source.calm h.small n t i).weaken (by spend [])
    projection := h.projection hn'
    slope := h.slope n
    input := ?_
    output := fun t => (h.velocity.test_ultra cy hn' t).weaken (by spend [hq, h₀]) }
  rw [← d.test_mom h.momentum.good]
  exact fun t => ((h.momentum.mom h.small).test_ultra h.tight.mom.calm hn' t).weaken
    (by spend [hq, h₀])

end Trial

/-! ### Momentum values by packet coercivity

For static projection, the momentum is just the free term.
Otherwise we have the coercivity assertion. The identity test has
to make much stronger use of it: use actual geometry velocity
there, then use the resulting values also for mode one. Higher
tests can use the simplified test equations.
-/

variable {H L Y Q : Field}

abbrev ticket (d : Desk p) (n : ℕ) : Ticket := ⟨d.tier, n⟩

section
omit [p.Ready]

private theorem gated {c : Camera p} {r : Ticket} {l b q}
    (h : Parcel c r l K b q) (hw : Subrate (r.weight c)) (s) :
    Parcel c r l (gate s K) b q where
  toPacket := h.toPacket.gate hw s
  lives t := by
    unfold gate; split
    · exact h.lives t
    · exact fun _ _ _ => rfl
  zoned t := by
    unfold gate; split
    · exact h.zoned t
    · exact fun _ _ _ _ => rfl
  pure hn t := by
    unfold gate; split
    · exact h.pure hn t
    · exact mode_zero_fun _

private theorem kick_gate (c : Camera p) (v) (L) (a s) (z) :
    Cargo.kick c v (gate a L) s z =
      if a ≤ s then Cargo.kick c v L s z else 0 := by
  by_cases h : a ≤ s
  · simp [h, gate, Cargo.kick, velocity]
  · have he : c.push (0 : R3 → R3) = 0 := by funext x; simp [Camera.push]
    simp [h, gate, Cargo.kick, velocity]
    change cross ((v.F s z).inverse (project _ (c.push 0) _)) _ = _
    rw [he, project_zero, Pi.zero_apply, map_zero, cross_zero_left]

private theorem gate_integral {a b t} (ha : a ≤ b) (ht : b ≤ t) (hq : Good Q) (y) :
    (∫ s in a..t, gate b Q s y) = ∫ s in b..t, Q s y := by
  have he := (hq.gate b).intervalIntegrable y
  rw [← intervalIntegral.integral_add_adjacent_intervals (he a b) (he b t)]
  have hz : (∫ s in a..b, gate b Q s y) = ∫ _s in a..b, (0 : R3) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le ha]
    intro s hs
    simp [gate, not_le.mpr hs.2]
  rw [hz, intervalIntegral.integral_zero, zero_add]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  simp [gate, hs.1]

private theorem discount (n) {t} (ht : t ∈ Icc d.a d.f.b) (s x) :
    (d.ticket n).discount d.c t s x = d.rebate n t s (x 2) := by
  rw [Ticket.discount, rebate, clip_eq ht]
  by_cases hn : n = 0
  · rw [hn, ite_eq_left (by rfl), d.law.zero, d.law.zero, div_one]
  · rw [ite_eq_right hn]

end

namespace Reading

variable (h : d.Reading n H L Y Q)
include h

omit [p.Ready] in
private theorem initial (t y) : ‖H t y‖ ≤ (p.a 903)⁻¹ :=
  value (h.start t y.2) y.1

/-- Activate coercivity. To allow arbitrary starting time,
gate momentum at that time (inclusive). -/
private theorem bound
    (hc : Coerces d.c d.f) (hv : (d.ticket n).Valid p)
    (hp : Parcel d.c (d.ticket n) 100 L (p.a 899) (p.x 25))
    (hq : ∀ s, ∀ x ∈ cabins d.c 100,
      ‖Q s (x, 0) - Cargo.kick d.c ((d.ticket n).view d.f) L s (x, 0)‖ ≤
        (d.ticket n).error p) (u y) :
    ‖L u y‖ ≤ 4 * (d.ticket n).tariff p := by
  have hw : Subrate ((d.ticket n).weight d.c) := by
    rw [Ticket.weight]
    split
    · exact d.law
    · exact subrate_one
  have he : (p.a 903)⁻¹ ≤ (d.ticket n).error p := by
    unfold Ticket.error; split <;> spend []
  have hn : 0 ≤ (d.ticket n).error p := le_trans (by spend []) he
  have hj := clip_mem d.ha.2 u
  have aim : ‖gate d.a L (clip d.a d.f.b u) y‖ ≤ (d.ticket n).tariff p := by
    refine hc _ hv _ (gated hp hw d.a) ?_ _ ⟨d.ha.1.trans hj.1, hj.2⟩ y
    intro t ht x hx
    by_cases ha : d.a ≤ t
    · have ht' : t ∈ Icc d.a d.f.b := ⟨ha, ht.2⟩
      have hg := d.good_discount h.schedule.source n t (x 2)
      refine ⟨_, (hg.gate d.a).intervalIntegrable (x, 0) .., ?_, ?_⟩
      · intro s hs
        dsimp only
        rw [kick_gate, gate, discount n ht']
        split
        · rw [← smul_sub, norm_smul]
          refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (d.rebate_le n _ ?_))
            (hq s x hx)
          rw [clip_eq ht']; exact hs.2
        · simpa using hn
      · rw [gate_integral d.ha.1 ha hg, gate, ite_eq_left ha,
          h.schedule.point t (x, 0), clip_eq ht', add_sub_cancel_right]
        exact (h.initial ..).trans he
    · refine ⟨fun _ => 0, intervalIntegrable_const, ?_, ?_⟩
      · intro s hs
        have hs' : ¬ d.a ≤ s := fun e => ha (e.trans hs.2)
        simpa [kick_gate, hs'] using hn
      · simpa [gate, ha] using hn
  rw [gate, ite_eq_left hj.1] at aim
  rw [h.schedule.frozen u y]
  have hb : (p.a 903)⁻¹ ≤ (d.ticket n).tariff p := by
    unfold Ticket.tariff; split <;> spend []
  apply le_trans (norm_add_le ..)
  spend [hb, aim, h.initial u y, h.initial (clip d.a d.f.b u) y,
    norm_sub_le (L (clip d.a d.f.b u) y) (H (clip d.a d.f.b u) y)]

private theorem muted (t) {x} (hx : x ∈ cabins d.c 100) (i) :
    ‖Q t (x, i) - Cargo.kick d.c d.f.o L t (x, i)‖ ≤ p.G ^ (-0.002 : ℝ) := by
  have hv := cross_E ((d.O_E t i).clm_apply (h.projection t i)) (d.ηo_E i)
  have he := value ((h.slope t i).add hv) x
  simp only [slice, Pi.sub_apply, kickM, map_sub, cross_sub_left,
    sub_add_sub_cancel] at he
  rw [h.tight.kick_muted t i (d.ok.cabins_mono (by norm_num) hx)]
  exact he.trans (by spend [])

end Reading

namespace Trial

variable [KernelTheory] [KernelLaw p]
variable (h : d.Trial g K Z m q)
include h

private theorem low (hc : Coerces d.c d.f) (hl : d.l = 100) (hm : m ≤ 4 * p.M)
    (hq : q ≤ p.x 21) (u y) :
    ‖K u y‖ ≤ 4 * (p.a 901)⁻¹ := by
  have hr := h.read (Nat.zero_le _)
  rw [test_zero, test_zero, test_zero, test_zero] at hr
  refine hr.bound hc (.inl rfl) ?_ ?_ u y
  · exact {
      toPacket := (h.momentum.grow hm (by spend []) (by spend [hq])).order d.hk.1
      lives := hl ▸ h.tight.lives
      zoned := hl ▸ h.tight.zoned
      pure := fun hf => (hf rfl).elim }
  · intro s x _
    exact (value (h.toReply.kick_error s 0) x).trans (show _ ≤ (p.a 902)⁻¹ by spend [])

theorem values (hn : n ≤ m) (u y) : ‖d.test n K u y‖ ≤ 4 * p.G ^ (-0.001 : ℝ) := by
  have hr := h.read hn
  rcases h.license with ha | ⟨hl, hm, hq, hc⟩
  · rw [hr.schedule.static ha]
    exact (hr.initial ..).trans (by spend [])
  by_cases hn' : 2 ≤ n
  · have hne : (d.ticket n).n ≠ 0 := show n ≠ 0 by omega
    have ht : (d.ticket n).tariff p = _ := ite_eq_right hne
    rw [← ht]
    refine hr.bound hc (.inr ⟨hn', hn.trans hm⟩) ?_ ?_ u y
    · refine {
        toPacket := ?_
        lives := hl ▸ hr.tight.lives
        zoned := hl ▸ hr.tight.zoned
        pure := fun _ => h.momentum.test_pure h.tight.calm hne }
      rw [Ticket.weight, ite_eq_right hne]
      have hp := h.momentum.plain_test h.tight.calm h.small (hn.trans h.small) hne
      exact ((hp.raise (hn.trans hm)).order d.hk.1).weaken subrate_one (by spend [])
        (by spend [hq, h.momentum.qc_nonneg])
    · intro s x hx
      rw [Ticket.view, ite_eq_right hne, Ticket.error, ite_eq_right hne]
      exact hr.muted s hx 0
  · have lo := h.low hc hl hm hq u
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · rw [test_zero]
      exact (lo y).trans (by spend [])
    · rw [test, part, ite_eq_right (by decide), norm_smul, Real.norm_of_nonneg (d.w_pos ..).le]
      have ha : ‖mode 1 (K u) y‖ ≤ 2 * (4 * (p.a 901)⁻¹) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := 2 * (4 * (p.a 901)⁻¹)) ?_).trans (by simp)
        intro s _
        rw [norm_smul]
        exact mul_le_mul (kernel_abs_le ..) (lo _) (norm_nonneg _) zero_le_two
      have hw : d.w u (y.1 2) 1 ≤ _ := d.h.toll.first ..
      spend [ha, hw, d.w_pos u (y.1 2) 1]

end Trial
end Desk
end PressureFeedback.ChamberPackets.RB

end

end OAI.MathematicalPhysics.NavierStokes
