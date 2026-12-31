module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice

/-!
# Choosing the aperture and slow growth budget

Two classical estimates. `Roomy` for the aperture is just a geometry
condition on metric values; `Mild` for the slow growth budget moves
the gas driver bounds to a small ball around the metric. We obtain
uniform constants in suitable compact or modeled families.

`FairAPI` is the interface to the dynamical proof: given the driver
bounds and local regularity, concludes the canonical flow bounds in
the chart. This yields calibration for our two estimates; neither the
aperture parameter nor the slow budget has to be fixed exactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open Damping EAlg
open Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Classical driver estimates with parameters `k` and error constant at most `C`. -/
structure Tranquil (k : ℕ) (C : ℝ) (g : Tensor) : Prop where
  ready : driver.Ready g
  control : ∃ c, 0 < c ∧ c ≤ C ∧ driver.Control g c
  slow : ∃ c, 0 < c ∧ c ≤ C ∧ driver.Slow g k c

/-- Uniform driver estimates on a ball. -/
def Mild (k : ℕ) (δ C : ℝ) (g : Tensor) : Prop :=
  ∀ g', Cyl.cdGauge 2 (g' - g) δ → Tranquil k C g'

private theorem Tranquil.mono {k : ℕ} {C C' : ℝ} {g : Tensor} (h : Tranquil k C g)
    (hC : C ≤ C') : Tranquil k C' g :=
  ⟨h.ready,
    h.control.imp fun _ ⟨hp, hc, h⟩ => ⟨hp, hc.trans hC, h⟩,
    h.slow.imp fun _ ⟨hp, hc, h⟩ => ⟨hp, hc.trans hC, h⟩⟩

section Mild

variable [GasAPI] {k : ℕ}

theorem tranquil_of_modeled {g : Hy Tensor} (h : Modeled (Gentle k) g) :
    ∃ C > 0, Ev (Tranquil k C g) := by
  have hb := h.mono fun _ h => h.base
  obtain ⟨C, hC, hc⟩ := driver_sound.control hb
  obtain ⟨D, hD, hs⟩ := driver_sound.slow h
  refine ⟨max C D, hC.trans_le (le_max_left ..), ?_⟩
  filter_upwards [driver_sound.ready hb, hc, hs] with _ hr hc hs
  exact ⟨hr, ⟨_, hC, le_max_left .., hc⟩, ⟨_, hD, le_max_right .., hs⟩⟩

theorem mild_uniform_of_modeled {G : Hy (Set Tensor)}
    (h : ∀ g : Hy Tensor, Ev (g ∈ G) → Modeled (Gentle k) g) :
    ∃ δ > 0, ∃ C > 0, Ev (∀ g ∈ G, Mild k δ C g) := by
  by_contra hn
  obtain ⟨n, hn, he⟩ := overspill (fun n => ¬∀ g ∈ G, Mild k ((n : ℝ)+1)⁻¹ (n+1) g)
    fun n => ev_not.mpr fun hh => hn ⟨_, by positivity, _, by positivity, hh⟩
  unfold Mild at he
  push Not at he
  obtain ⟨g, he⟩ := ev_exists.mp he
  obtain ⟨hg, he⟩ := ev_and.mp he
  obtain ⟨g', he⟩ := ev_exists.mp he
  obtain ⟨hgg, he⟩ := ev_and.mp he
  have ht : Ultra.Near atTop ((n : ℝ)+1) :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hn.tendsto)
  have hm : Modeled (Gentle k) g' :=
    Gas.modeled_of_close (h g hg) ⟨_, hgg,
      Budget.little_base.mpr (little_iff_isLittleO.mpr
        ((Asymptotics.isLittleO_one_iff ℝ).mpr (ht.map tendsto_inv_atTop_zero)))⟩
  obtain ⟨C, -, hc⟩ := tranquil_of_modeled hm
  apply ev_not.mp he
  filter_upwards [hc, near_atTop.mp ht C] with _ hc hc' using hc.mono hc'

theorem mild_of_modeled {g : Hy Tensor} (h : Modeled (Gentle k) g) :
    ∃ δ > 0, ∃ C > 0, Ev (Mild k δ C g) := by
  suffices hh : ∀ g' : Hy Tensor, Ev (g' ∈ ({g} : Set Tensor)) → Modeled (Gentle k) g' by
    simpa only [mem_singleton_iff, forall_eq] using mild_uniform_of_modeled hh
  intro g' he
  refine Gas.modeled_of_close h ⟨0, he.mono (fun he => ?_), .inl (.of_forall rfl)⟩
  dsimp only
  rw [mem_singleton_iff.mp he, sub_self]
  exact (Cyl.cdGauge_valid 2).zero

theorem mild_of_compact [TransferAPI] {G : Set Tensor}
    (hk : (Cyl.cdGauge 2).Compact G)
    (h : ∀ g ∈ G, Gentle k g ∧ ∃ p, 0 < p ∧ Cyl.Echo p g) :
    ∃ δ > 0, ∃ C > 0, ∀ g ∈ G, Mild k δ C g := by
  have hh (g : Hy Tensor) (hg : Ev (g ∈ G)) : Modeled (Gentle k) g := by
    obtain ⟨g₀, hg₀, ht⟩ := hk.lim hg
    obtain ⟨h, p, hp, he⟩ := h g₀ hg₀
    obtain ⟨_, hb⟩ := hk.mem hg₀
    exact Modeled.of_cdGauge stableGentle h hp he hb.1 ht
  obtain ⟨δ, hδ, C, hC, h⟩ := mild_uniform_of_modeled hh
  exact ⟨_, hδ, _, hC, ev_const.mp h⟩

end Mild

/-- Classical aperture condition, on a metric *value*. Includes
persistence on a neighborhood; monotone. -/
def Roomy (B : ℝ) (a : Ten ℝ) : Prop :=
  10^6 ≤ B ∧ ∀ a' : Ten ℝ, dist a' a ≤ B⁻¹ →
    Sliced (mat a') ∧
      ∀ p : V 3, p ≠ 0 → rad (Bichar.vel (mat a') p) ≤ B / 100000

theorem Roomy.mono {B B' : ℝ} {a : Ten ℝ} (h : Roomy B a) (hb : B ≤ B') :
    Roomy B' a := by
  refine ⟨h.1.trans hb, fun a' ha => ?_⟩
  obtain ⟨hs, hv⟩ := h.2 a' <| ha.trans (inv_anti₀
    ((by norm_num : (0 : ℝ)<10^6).trans_le h.1) hb)
  exact ⟨hs, fun p hp => (hv p hp).trans
    (div_le_div_of_nonneg_right hb (by norm_num))⟩

private theorem sliced_open : IsOpen {a | Sliced (mat a)} := by
  simpa [preimage, isSymm_mat] using isOpen_sliced.preimage mat.continuous

theorem exists_roomy {K : Set (Ten ℝ)} (hk : IsCompact K) (hs : K ⊆ {a | Sliced (mat a)}) :
    ∃ B : ℝ, 10^6 ≤ B ∧ ∀ a ∈ K, Roomy B a := by
  obtain ⟨δ, hδ, hd⟩ := hk.exists_cthickening_subset_open sliced_open hs
  have ct : ContinuousOn (fun ap => rad (Bichar.vel (mat ap.1) ap.2))
      (Metric.cthickening δ K ×ˢ {p | rad p = 1}) := fun ap hap =>
    have hp : ap.2 ≠ 0 := rad_pos_iff.mp ((show (0 : ℝ) < 1 from one_pos).trans_eq hap.2.symm)
    (continuous_rad.continuousAt.comp
      ((Bichar.cd_vel (n := 1) (hd hap.1) hp).continuousAt.comp
      (f := fun x : Ten ℝ × V 3 => (mat x.1, x.2)) (x := ap)
      ((mat.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt)).continuousWithinAt
  obtain ⟨C, hc⟩ := ((hk.cthickening.prod (isCompact_rad_eq 1)).image_of_continuousOn ct).bddAbove
  refine ⟨max (10^6) (max δ⁻¹ (C * 100000)), le_max_left ..,
    fun a ha => ⟨le_max_left .., fun a' ha' => ?_⟩⟩
  have h := Metric.mem_cthickening_of_dist_le a' a δ K ha (ha'.trans ?_)
  · refine ⟨hd h, fun p hp => le_trans ?_ ((le_div_iff₀ (by norm_num)).mpr
      ((le_max_right ..).trans (le_max_right ..) : C * 100000 ≤ _))⟩
    rw [← Bichar.vel_dir]
    exact hc ⟨(a', dir p), ⟨h, rad_dir hp⟩, rfl⟩
  · simpa using inv_anti₀ (inv_pos.mpr hδ) (by simp)

theorem roomy_uniform_of_halo {k : ℕ} {G : Hy (Set Tensor)}
    (h : ∀ g : Hy Tensor, Ev (g ∈ G) → ∀ x : Hy (V 4), Ev (x ≠ 0) →
      Halo k {a | Sliced (mat a)} (g x)) :
    ∃ B : Hy ℝ, Std k B ∧ Ev (10^6 ≤ B) ∧
      Ev (∀ g ∈ G, ∀ x, x ≠ 0 → Roomy B (g x)) := by
  have hroom (z : Hy (Tensor × V 4)) (hg : Ev (z.1 ∈ G)) (hx : Ev (z.2 ≠ 0)) :
      ∃ n : Hy ℕ, Std k n ∧ Ev (Roomy (n : ℝ) (z.1 z.2)) := by
    obtain ⟨a, ha, hm, hn⟩ := h z.1 hg z.2 hx
    obtain ⟨K, hK, hc⟩ := (ha.map fun a K =>
      IsCompact K ∧ {a} ⊆ interior K ∧ K ⊆ {a | Sliced (mat a)}).ev_exists.mp
        (hm.mono fun hm => exists_compact_between isCompact_singleton sliced_open
          (singleton_subset_iff.mpr hm))
    obtain ⟨B, hB, hb⟩ := (hK.map fun K B =>
      10^6 ≤ B ∧ ∀ a ∈ K, Roomy B a).ev_exists.mp
        (hc.mono fun hc => exists_roomy hc.1 hc.2.2)
    refine ⟨_, hB.map (⌈·⌉₊), ?_⟩
    filter_upwards [hb, hn K hK (hc.mono fun hc => mem_interior_iff_mem_nhds.mp
      (singleton_subset_iff.mp hc.2.1))] with _ hb hk
    exact (hb.2 _ hk).mono (Nat.le_ceil _)
  obtain ⟨n, hn, hc⟩ := std_uniformize (k := k) (fun n (z : Tensor × V 4) =>
    z.1 ∈ G ∧ z.2 ≠ 0 → Roomy n (z.1 z.2))
    (.of_forall fun _ _ _ h ha hx => (ha hx).mono (Nat.cast_le.mpr h)) (fun z => by
      by_cases h : Ev (z.1 ∈ G ∧ z.2 ≠ 0)
      · obtain ⟨hg, hx⟩ := ev_and.mp h
        obtain ⟨_, hn, hr⟩ := hroom z hg hx
        exact ⟨_, hn, ev_imp.mpr fun _ => hr⟩
      · exact ⟨_, .const 0, ev_imp.mpr fun hz => (h hz).elim⟩)
  refine ⟨_, hn.map (fun n => max (10^6) (n : ℝ)), .of_forall (le_max_left ..), ?_⟩
  filter_upwards [hc] with _ hc
  exact fun g hg x hx => (hc (g, x) ⟨hg, hx⟩).mono (le_max_right ..)

/-- Inputs for the long-chart canonical estimates. -/
structure Fair [Freq] (c : Hy Chart) (g : Hy Tensor) : Prop where
  valid : Valid c
  nice : CNice sharp 1 1 g
  metric ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) → Halo 2 {a | Sliced (mat a)} (g x)
  speed : Ev (∀ x, x ≠ 0 → ∀ p, p ≠ 0 → rad (Bichar.vel (mat (g x)) p) ≤ c.B / 100000)
  tranquil : ∃ k : Hy ℕ, Ev (c.m ≤ k) ∧
    ∃ C : Hy ℝ, Std 2 C ∧ Ev (Tranquil k C g)

private theorem margin {B : Hy ℝ} (hb : B ≲[sharp] 1) (hp : Ev (0 < B)) {d : Hy ℝ}
    (hd : d ≺[sharp] 1) : Ev (d ≤ B⁻¹) := by
  obtain ⟨C, hC, hc⟩ := (Budget.bound_one _).mp hb
  have hCpos : Ev (0 < C) := (hp.and hc).mono fun h =>
    h.1.trans_le ((le_abs_self _).trans h.2)
  filter_upwards [hc, hp, Budget.infinitesimal_level_iff.mp hd _ (hC.map Inv.inv)
    (hCpos.mono fun h => inv_pos.mpr h)] with _ hc hp hd
  exact (le_abs_self d).trans (hd.le.trans (inv_anti₀ hp ((le_abs_self _).trans hc)))

class FairAPI : Prop where
  pilot [Freq] [Later] {c : Hy Chart} {g : Hy Tensor} (h : Fair c g) : Pilot c g

section

variable [Freq] {c : Hy Chart} {g : Hy Tensor} {k : Hy ℕ} {δ C : Hy ℝ}

private theorem halo_roomy (hc : Valid c) {a : Hy (Ten ℝ)} (hr : Ev (Roomy c.B a))
    (ha : ‖a‖ ≲[sharp] 1) : Halo 2 {a | Sliced (mat a)} a := by
  obtain ⟨z, hz, -, hn⟩ := Halo.univ_of_norm ha
  refine ⟨z, hz, ?_, hn⟩
  filter_upwards [hr, margin hc.bBound hc.bPos ((nearAt_nhds_iff hz).mp hn)] with _ hr hd
  exact (hr.2 z ((dist_comm ..).trans_le hd)).1

/-- Calibrate with prescribed aperture `c.B` (large enough) and
prescribed growth budget `c.m` (small enough). -/
theorem calibrated_of_mild [Later] [FairAPI] (hc : Valid c) (hn : CNice sharp 1 1 g)
    (hr : Ev (∀ x, x ≠ 0 → Roomy c.B (g x))) (hk : Ev (c.m ≤ k))
    (hδ : Std 2 δ) (hp : Ev (0 < δ)) (hC : Std 2 C) (hm : Ev (Mild k δ C g)) :
    Calibrated c g := by
  have vary {g' : Hy Tensor} (hn' : CNice sharp 1 1 g')
      (he : ∀ x : Hy (V 4), ‖g' x - g x‖ ≺[sharp] 1) : Pilot c g' := by
    refine FairAPI.pilot ⟨hc, hn', ?_, ?_, k, hk, C, hC, ?_⟩
    · intro x hx
      exact (halo_roomy hc ((hr.and hx).mono fun h => h.1 _ h.2)
        (hn.val x)).perturb_norm (he x)
    · refine ev_forall.mpr fun x => ?_
      filter_upwards [hr, margin hc.bBound hc.bPos (he x)] with _ hr hd
      rw [← dist_eq_norm] at hd
      exact fun hx => ((hr _ hx).2 _ hd).2
    · obtain ⟨r, hb, hs⟩ := (hn'.sub hn).cdGauge_small he 2
      filter_upwards [hm, hb, Budget.infinitesimal_level_iff.mp hs _ hδ hp] with _ hm hb hr
      exact hm _ (Cyl.CdBall.mono hb ((le_abs_self r).trans hr.le))
  exact ⟨vary hn (by simp [Budget.infinitesimal_level_iff]), vary⟩

end

theorem calibrate_impl [GasAPI] [TransferAPI] [FairAPI] : CalibrateAPI := by
  refine ⟨?_⟩
  intro _ _ G m hG hm hhuge hk hgentle hn hh
  obtain ⟨B, hB, hb, hr⟩ := roomy_uniform_of_halo hh
  let c : Hy Chart := ⟨B, Real.log Freq.N * Real.sqrt m, m⟩
  have hc : Valid c :=
    ⟨hb, (hB.mono (by decide)).level_bound, hhuge,
      (hm.map (fun n => (n : ℝ))).level_bound, .of_forall rfl⟩
  obtain ⟨p, hs, hp⟩ := (hG.map₂ hm fun G m (p : ℝ × ℝ) =>
    0 < p.1 ∧ ∀ g ∈ G, Mild m p.1 p.2 g).ev_exists.mp
      ((hk.and hgentle).mono fun h =>
        let ⟨δ, hδ, C, _, hc⟩ := mild_of_compact h.1 h.2
        ⟨(δ, C), hδ, hc⟩)
  exact ⟨c, hc, hB, fun g hg => calibrated_of_mild hc (hn g hg)
    ((hr.and hg).mono fun h => h.1 _ h.2) (k := m) (.of_forall le_rfl)
    (hs.map Prod.fst) (hp.mono fun h => h.1) (hs.map Prod.snd)
    ((hp.and hg).mono fun h => h.1.2 _ h.2)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Chart.calibrate_impl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart
