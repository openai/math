module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MassAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Stability step for the spectrum

Given a physical spectrum, suppose its brightness has the right trace
and a negligible transport defect. We want brightness comparison,
including through jets, and second-order stress approximation under smooth
variation of the input fields.

Also here: exploring rapid spectra through plots; brightness regularity
from rapid spectrum; and reduction of brightness Liouville defect to
Liouville defect of physical phase density.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass

set_option autoImplicit false

noncomputable section

open scoped Ultra.Grow

open Ultra Render
open Render.Gas Filter Set MeasureTheory
open scoped FastInstances FastInstances.Normed

local notation "N" => Freq.N

/-! ## Applying the weather condition -/

section

variable [Freq] [Later] {d : Hy Core} {w : Hy Tensor} {H : Hy Launch}

/-- Smooth increment of metric and raw launch amplitude. -/
public structure Drift (w : Hy Tensor) (H : Hy Launch) : Prop where
  field : CNice subpow 1 N⁻¹ w
  launch : LightCost subpow H N⁻¹

namespace Drift

omit [Later] in
theorem source (h : Drift w H) (k : ℕ) :
    (w,H) ≲g[subpow,srcG 1 k] N⁻¹ :=
  ((Cyl.cdGauge_valid k).evValid.prod_iff phaseGauge_valid.evValid).mpr
    ⟨h.field.cdGauge k, h.launch k⟩

private theorem sharpen {a : Hy ℝ} (h : a ≲ₛ N⁻¹) : a ≺[sharp] 1 := by
  fgrow [h, sharp_le, freq_hints]

theorem nice (h : Drift w H) : CNice sharp 1 1 w := by
  refine .of_cdGauge fun k => ?_
  obtain ⟨a, hw, ha⟩ := h.field.cdGauge k
  exact ⟨a, hw, (sharpen ha).bound⟩

public theorem light (h : Drift w H) (hb : Background d) :
    LightCost sharp (d.launch + H) 1 := by
  refine hb.launch.add fun k => ?_
  obtain ⟨a, hw, ha⟩ := h.launch k
  exact ⟨a, hw, (sharpen ha).bound⟩

public theorem pilot {c : Hy Chart} (h : Drift w H) (hd : Day c d) :
    Chart.Pilot c (d.g + w) :=
  hd.calibrated.vary (hd.background.g.add h.nice) fun x => by
    simpa only [Pi.add_apply, add_sub_cancel_left] using sharpen (h.field.val x)

omit [Later] in
public theorem zero : Drift 0 0 :=
  ⟨⟨.of_forall rfl, fun _ _ => .zero⟩, LightCost.zero⟩

theorem bounds (h : Drift w H) (hw : Weather d) (j : ℕ) :
    ∃ C : Hy ℝ, C ≲[sharp] 1 ∧ Ev (Bounds 1 j (d.1 + (w,H)) C ∧
      LipBounds 1 j d.1 (d.1 + (w,H)) C) := by
  obtain ⟨K,p,hp,hK⟩ := hw j
  obtain ⟨hd, hu⟩ := ev_and.mp hK
  obtain ⟨a, ha, hlow⟩ := h.source (j+8)
  have ht := Budget.infinitesimal_level_iff.mp (sharpen hlow)
    p.1 (hp.map Prod.fst) (hu.mono And.left)
  refine ⟨p.2, (hp.map Prod.snd).level_bound, ?_⟩
  filter_upwards [hd, hu, ha, ht] with _ hd hu ha ht
  have he := add_mem_tube hd (srcG_valid.mono ha ((le_abs_self _).trans ht.le))
  exact ⟨hu.2.single he, hu.2.pair (subset_tube hu.1.le hd) he⟩

theorem stress (h : Drift w H) (hw : Weather d) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    ‖stressSeed (d.1 + (w,H)) x - mist d w H x‖ ≲ₛ N ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hc⟩ := h.bounds hw 0
  obtain ⟨a, ha, ha'⟩ := h.source (0+3)
  have hg : C * a ^ 2 ≲ₛ N ^ (-2 : ℝ) := by fgrow [hC, sharp_le, ha', freq_hints]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hg
  filter_upwards [hc, ha, hx] with _ hc ha hx
  have hq := hc.2.quad
  rw [add_sub_cancel_left] at hq
  rw [mist, Pi.add_apply, ← sub_sub]
  have hh := (hq ha).2.bound hx
  rw [Cyl.cnorm_zero] at hh
  exact hh

end Drift
end

/-! ## Probe jets and recentering -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {A M : Hy ℝ} {s : Hy Light}
  {x : Hy (E → V 4)} {p : Hy (E → V 3)} {z : Hy E}

theorem probe_plot (k : ℕ)
    (hs : AllJetAt b A (probe s (x z) (p z)) 0)
    (hn : Ev (x z ≠ 0))
    (hx : AllJetAt b (rad (x z)) x z)
    (hm : 1 ≲[b] M)
    (hp : AllJetAt b M (fun v => p v - p z) z) :
    JetAt b k (A * M^k) (fun v => s (x v) (p v)) z := by
  let F : Hy (E → V 4 × V 3) :=
    fun v => ((rad (x z))⁻¹ • (x v - x z), p v - p z)
  have hr := hn.mono rad_pos_iff.mpr
  have hf : AllJetAt b M F z :=
    ((((hx.sub (.const hx.val)).const_smul (.refl _)).mono (by ugrow [hr, hm]))).prodMk hp
  have hg := (hs k).congr_point (show Ev (0 = F z) from .of_forall (by intro; simp [F]; rfl))
  have hj : JetAt b k (A * M^k) (probe s (x z) (p z) ∘ F) z := by
    refine .of_bound ((Budget.Bound.mul_left (.const (k.factorial : ℝ)) hg.bound).mul
      ((hm.max (hf k).bound).pow k)) ?_
    filter_upwards [hg.cd, (hf k).cd] with _ hg hf
    exact ⟨hg.comp z hf, jnorm_comp hg hf⟩
  refine hj.congr (hr.mono fun hr => .of_forall fun v => ?_)
  simp [probe, F, smul_inv_smul₀ hr.ne']

public theorem probe_plot_one
    (hs : AllJetAt b A (probe s (x z) (p z)) 0)
    (hn : Ev (x z ≠ 0))
    (hx : AllJetAt b (rad (x z)) x z)
    (hp : AllJetAt b 1 (fun v => p v - p z) z) :
    AllJetAt b A (fun v => s (x v) (p v)) z :=
  fun k => by simpa only [one_pow, mul_one] using probe_plot k hs hn hx (.refl _) hp

public theorem Rapid.plot [Freq] (hs : Rapid s) (hb : sharp ≤ b)
    (hn : Ev (x z ≠ 0))
    (hx : AllJetAt b (rad (x z)) x z)
    (hp : AllJetAt b (tail (p z))⁻¹ (fun v => p v - p z) z) (n : ℕ) :
    AllJetAt b (tail (p z) ^ n) (fun v => s (x v) (p v)) z := by
  have he : 1 ≲[b] (tail (p z))⁻¹ := by
    unfold tail
    simp only [inv_inv]
    ugrow []
  intro k
  have ht := (hs.jets (p z) hn (n+k)).mono_budget hb
  refine (probe_plot k ht hn hx he hp).mono ?_
  simp only [pow_add, inv_pow]
  ugrow [he]

end

@[expose] public def Lit (b : Budget) (s : Hy Light) : Prop :=
  ∀ ⦃x : Hy (V 4)⦄ (p : Hy (V 3)), Ev (x ≠ 0) →
    AllJetAt b 1 (probe s x p) 0

variable {s : Hy Light}

public theorem Rapid.lit [Freq] (hs : Rapid s) : Lit sharp s :=
  fun {_} p hx => by simpa only [pow_zero] using hs.jets p hx 0

namespace Lit

variable {b : Budget}

public theorem mono {b' : Budget} (hs : Lit b s) (hb : b ≤ b') : Lit b' s :=
  fun {_} p hx => (hs p hx).mono_budget hb

theorem val (hs : Lit b s) {x : Hy (V 4)} (p : Hy (V 3)) (hx : Ev (x ≠ 0)) :
    s x p ≲[b] 1 := by
  have h := (hs p hx).val
  simp only [probe, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] at h
  ugrow [h]

public theorem cd (hs : Lit b s) (k : ℕ) :
    Ev (∀ x, x ≠ 0 → ∀ p, ContDiffAt ℝ k (Function.uncurry s) (x,p)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun p => ?_
  filter_upwards [hx, (hs p hx k).cd] with _ hx hs
  let f (z : V 4 × V 3) := ((rad x)⁻¹ • (z.1 - x), z.2 - p)
  rw [show Function.uncurry s = probe s x p ∘ f from funext fun z => by
    simp [probe, f, smul_inv_smul₀ (rad_pos_iff.mpr hx).ne']; rfl]
  rw [show (0 : V 4 × V 3) = f (x,p) by simp [f]; rfl] at hs
  exact hs.comp _ (((contDiffAt_fst.sub contDiffAt_const).const_smul _).prodMk
    (contDiffAt_snd.sub contDiffAt_const))

theorem offset {x : Hy (V 4)} (hx : Ev (x ≠ 0)) {z : Hy (V 4 × V 3)} (hz : ‖z‖ ≺[b] 1) :
    rad (x + rad x • z.1) ≐[b] rad x := by
  refine Pay.rad_same_of_near ?_
  have h : ‖z.1‖ ≲[b] ‖z‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le _))
  simp only [add_sub_cancel_left, norm_smul]
  ugrow [h, hz, hx.mono rad_pos_iff.mpr]

theorem nearby {x : Hy (V 4)} (hx : Ev (x ≠ 0)) {z : Hy (V 4 × V 3)} (hz : ‖z‖ ≺[b] 1) :
    Ev (x + rad x • z.1 ≠ 0) := by
  have h : Ev (rad (x + rad x • z.1) ≠ 0) := by ugrow [offset hx hz, hx.mono rad_pos_iff.mpr]
  exact h.mono fun h he => h (by rw [he, rad_zero])

theorem nearby_jet (hs : Lit b s) {x : Hy (V 4)} (hx : Ev (x ≠ 0))
    (p : Hy (V 3)) {z : Hy (V 4 × V 3)} (hz : ‖z‖ ≺[b] 1) :
    AllJetAt b 1 (probe s x p) z := by
  have hn := nearby hx hz
  have hi : AllJetAt b 1 (fun v => v) z := AllJetAt.id hz.bound
  refine probe_plot_one (z := z) (x := fun v => x + rad x • v.1)
    (p := fun v => p + v.2) (hs _ hn) hn ?_ ?_
  · refine AllJetAt.mono (A := rad x) ?_ (offset hx hz).2
    exact .add (.const (Pay.rad_same x).2)
      ((hi.fst.const_smul (.refl _)).mono (by ugrow []))
  · simp only [add_sub_add_left_eq_sub]
    exact hi.snd.sub (.const hi.snd.val)

theorem interp (hs : Lit b s)
    (hv : ∀ ⦃x : Hy (V 4)⦄ (p : Hy (V 3)), Ev (x ≠ 0) → ‖s x p‖ ≺[b] 1)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (p : Hy (V 3)) (k : ℕ) :
    jnorm k (probe s x p) 0 ≺[b] 1 := by
  obtain ⟨a, ha, hp, hu⟩ := b.uniform_little (fun z : V 4 × V 3 => z.1 ≠ 0)
    (fun z => ‖s z.1 z.2‖) (fun _ => 1) (fun _ h => (hv _ h).little)
  simp only [abs_norm, abs_one, mul_one] at hu
  have hi (k : ℕ) : ‖iteratedFDeriv ℝ k (probe s x p) 0‖ ≺[b] 1 := by
    refine iter_small_halo ha hp ?_ ?_ k
    · simp only [sub_zero]
      exact fun _ hz => hs.nearby_jet hx p hz
    · simp only [sub_zero]
      intro z hz
      refine .of_le (.of_forall (norm_nonneg _)) ?_
      filter_upwards [hu, nearby hx hz] with _ hu hn
      exact hu (_, _) hn
  induction k with
  | zero => simpa only [jnorm_zero, norm_iteratedFDeriv_zero] using hi 0
  | succ k ih =>
    simp only [jnorm_succ]
    suffices ∀ {u v : Hy ℝ}, u ≺[b] 1 → v ≺[b] 1 → max u v ≺[b] 1 from this ih (hi (k+1))
    intro u v hu hv
    rcases ev_or.mp (show Ev (max u v = u ∨ max u v = v) from .of_forall (max_choice ..))
      with e | e <;> ugrow [hu, hv, e]

public theorem lightNear [Freq] (hs : Lit subpow s) {t : Hy Light} (ht : Lit subpow t)
    (he : ∀ ⦃x : Hy (V 4)⦄ (p : Hy (V 3)), Ev (x ≠ 0) → Tiny ‖s x p - t x p‖) :
    LightNear s t := by
  have hd : Lit subpow (s - t) := fun {_} p hx => (hs p hx).sub (ht p hx)
  intro x p hx A ha k
  have hv := (hd.mono subpow_le_poly).interp (fun {_} p hx => he p hx) hx p k
  exact ⟨(hd p hx k).cd, by ugrow [Tiny.rel hv ha, subpow_le_poly]⟩

end Lit

/-! ## From a rapid spectrum to brightness jets -/

namespace Rapid

variable [Freq]

/-- Common radial cap on the support. -/
public theorem cap (hs : Rapid s) :
    ∃ R : Hy ℝ, R ≲ₛ 1 ∧ Ev (0 < R) ∧
      Ev (∀ x, x ≠ 0 → ∀ ξ, (x,ξ) ∈ tsupport (Function.uncurry s) → rad ξ ≤ R) := by
  obtain ⟨R, hr, hp, hu⟩ := subpow.uniform
    (fun z => z.1 ≠ 0 ∧ z ∈ tsupport (Function.uncurry s))
    (fun z => rad z.2) (fun _ => 1) (fun z hz =>
      (Pay.rad_same z.2).1.trans ((hs.supp (ev_and.mp hz).1 (ev_and.mp hz).2).1))
  simp only [abs_one, mul_one] at hu
  exact ⟨R, subpow.bound_one.mpr hr, hp, hu.mono fun h x hx ξ hξ =>
    (le_abs_self _).trans (h (x,ξ) ⟨hx, hξ⟩)⟩

private def band : Set (V 3) := {p | rad p ∈ Icc (3/4) (5/4)}

omit [Freq] in
private theorem band_compact : IsCompact band :=
  (isCompact_closedBall (0 : V 3) (5/4)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad)
    (fun p hp => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_rad _).trans hp.2)

private def integrand (s : Light) (x : V 4) (p : V 3) (r : ℝ) : ℝ :=
  chi (rad p) ^ 2 * (r ^ 3 * s x (r • dir p))

omit [Freq] in
private theorem bright_integral {s : Light} {x : V 4} {R : ℝ} (hr : 0 < R)
    (h : ∀ ξ, (x,ξ) ∈ tsupport (Function.uncurry s) → rad ξ ≤ R) (p : V 3) :
    bright s x p = ∫ r in Icc 0 R, integrand s x p r := by
  by_cases hp : p = 0
  · simp [bright, integrand, hp]
  rw [bright, radialize_eq_interval (R := R)]
  · rw [← integral_const_mul]
    rfl
  · intro r hr'
    by_contra hn
    have he := h (r • dir p) (subset_tsupport _ hn)
    rw [rad_smul, rad_dir hp, abs_of_pos (hr.trans hr'), mul_one] at he
    exact hr'.not_ge he

private theorem jet_integrand (hs : Lit subpow s)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) {p : Hy (V 3)} (hp : Ev (p ∈ band))
    {r : Hy ℝ} (hr : r ≲ₛ 1) :
    AllJetAt subpow 1
      (fun z : (V 4 × V 3) × ℝ => integrand s (x + rad x • z.1.1) (p + z.1.2) z.2)
      (0, r) := by
  have hi : AllJetAt subpow 1 (fun z : (V 4 × V 3) × ℝ => z) (0, r) :=
    (.id (by simp; ugrow [hr]))

  have hb : Ev (p + 0 ∈ band) := by simpa only [add_zero]
  have hd := AllJetAt.comp_add_left (x := 0) p (AllJetAt.of_compact (b := subpow)
    band_compact (fun p hp => contDiffAt_dir
      (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp.1))) hb)
  have hc := AllJetAt.comp_add_left (x := 0) p (AllJetAt.of_compact (b := subpow)
    band_compact (fun _ _ => contDiff_chi_rad.contDiffAt.pow 2) hb)
  have ht := hi.snd.smul (hi.fst.snd.comp_left hd)
  simp only [mul_one] at ht
  have hh : AllJetAt subpow 1
      (fun z : (V 4 × V 3) × ℝ => s (x + rad x • z.1.1) (z.2 • dir (p + z.1.2)))
        (0, r) := by
    have hn : Ev (x + rad x • 0 ≠ 0) := by simpa
    refine probe_plot_one (hs _ hn) hn ?_ (ht.sub (.const ht.val))
    simp only [Prod.fst_zero, smul_zero, add_zero]
    exact (.add (.const (Pay.rad_same x).2)
      ((hi.fst.fst.const_smul (.refl _)).mono (by ugrow [])))
  simpa only [integrand, pow_succ, pow_zero, one_mul] using (hi.fst.snd.comp_left hc).mul
    (((hi.snd.mul hi.snd).mul hi.snd).mul hh)

public theorem bright_lit [Later] (hs : Rapid s) : Lit subpow (bright s) := by
  intro x p hx
  by_cases hp : Ev (p ∈ band)
  · obtain ⟨R, hR, hpos, hu⟩ := hs.cap
    have hi : AllJetAt subpow 1
        (fun z : V 4 × V 3 =>
          ∫ r in Icc 0 R, integrand s (x + rad x • z.1) (p + z.2) r) 0 := by
      refine (AllJetAt.setIntegral_compact
        (f := fun z : V 4 × V 3 => integrand s (x + rad x • z.1) (p + z.2))
        (K := Icc 0 R) (.of_forall (by intro; exact isCompact_Icc))
        (fun r hr => jet_integrand (hs.lit.mono sharp_le) hx hp
          (.trans (.of_le (hr.mono And.left) (hr.mono And.right)) hR))).mono ?_
      have he := hpos.mono fun h => Real.volume_real_Icc_of_le h.le
      ugrow [he, hR]
    refine hi.congr ?_
    filter_upwards [hpos, hu, hx] with _ hr hu hx
    filter_upwards [(continuous_const.add
      (continuous_fst (Y := V 3) |>.const_smul (rad x))).continuousAt.eventually
      (isOpen_ne_fun continuous_id' continuous_const |>.mem_nhds
        (show x + rad x • 0 ≠ 0 by simpa))] with z hz
    exact bright_integral hr (hu _ hz) _
  · refine AllJetAt.zero.congr ((ev_not.mpr hp).mono fun hp => ?_)
    filter_upwards [((continuous_const.add continuous_snd).continuousAt).eventually
      (band_compact.isClosed.isOpen_compl.mem_nhds
        (show p + 0 ∉ band by simpa))] with z hz
    exact not_not.mp fun hn => hz (Ioo_subset_Icc_self ((profile_bright _ _).support
      (by decide) hn))

end Rapid

/-! ## Applying brightness stability -/

variable [Freq]

/-- Conditions for recovering brightness. -/
public structure Recovery (d : Hy Seed) (s : Hy Light) : Prop where
  rapid : Rapid s
  trace : Ev (∀ y, y ≠ 0 → bright s (tx 0 y) = (d.2^2) y)
  transport {x : Hy (V 4)} {p : Hy (V 3)} : Ev (x ≠ 0) → Ev (rad p = 1) →
    Tiny (transport (Cyl.met d.1) (bright s) x p)

variable [Later]

theorem Recovery.approx {d : Hy Seed} (h : Recovery d s) :
    ∃ ε : Hy ℝ, Tiny ε ∧ Ev (Approx d.1 (d.2 ^ 2) (bright s) ε) := by
  obtain ⟨ε, he, hp, hu⟩ := poly.uniform_little
    (fun z : V 4 × V 3 => z.1 ≠ 0 ∧ rad z.2 = 1)
    (fun z => Gas.transport (Cyl.met d.1) (bright s) z.1 z.2)
    (fun _ => 1)
    (fun _ hz => (h.transport (hz.mono And.left) (hz.mono And.right)).little)
  obtain ⟨C, -, -, hb⟩ := subpow.uniform (fun z : V 4 × V 3 => z.1 ≠ 0)
    (fun z => bright s z.1 z.2) (fun _ => 1)
    (fun _ hz => h.rapid.bright_lit.val _ hz)
  simp only [abs_one, mul_one] at hu hb
  refine ⟨ε, he, ?_⟩
  filter_upwards [hp, hu, hb, h.trace, h.rapid.bright_lit.cd 1] with _ hp hu hb ht hc
  exact
    { nonneg := hp.le
      profile := fun _ _ => profile_bright _ _
      diff := fun _ _ hx _ => (hc _ hx _).differentiableAt (by norm_num)
      bounded := ⟨C, fun x hx p _ => hb (x,p) hx⟩
      trace := fun y p hy _ => by rw [ht y hy, sub_self, abs_zero]; exact hp.le
      transport := fun x p hx hp => hu (x,p) ⟨hx,hp⟩ }

section
variable {d : Hy Core} {w : Hy Tensor} {H : Hy Launch}

theorem Drift.lit (h : Drift w H) (hw : Weather d) :
    Lit sharp (output 1 (d.1 + (w,H))).1 := by
  intro x p hx k
  let f : Hy Light := (output 1 (d.1 + (w,H))).1
  obtain ⟨C, hC, hb⟩ := h.bounds hw k
  have hj : JetAt sharp k 1 (Function.uncurry (dilate (rad x) f)) (dir x, p) := by
    refine .of_bound hC ?_
    filter_upwards [hb, hx] with _ hb hx
    exact ⟨hb.1.bound.1.isPhase.at_dir hx, hb.1.bound.1.bound hx⟩
  refine (JetAt.comp_add_left (dir x,p)
    (hj.congr_point (.of_forall (add_zero _).symm))).congr ?_
  refine .of_forall (.of_forall fun z => ?_)
  change f _ _ = f (rad x • (dir x + z.1)) _
  rw [smul_add, rad_smul_dir]
  rfl

public theorem Recovery.lightNear (hd : Recovery (d.1 + (w,H)) s)
    (h : Drift w H) (hw : Weather d) :
    LightNear (bright s) (light (d.g + w) ((d.launch + H)^2)) := by
  refine hd.rapid.bright_lit.lightNear ((h.lit hw).mono sharp_le) ?_
  obtain ⟨ε, he, hu⟩ := hd.approx
  obtain ⟨C, hC, hc⟩ := h.bounds hw 0
  intro x p hx
  have hb : ‖bright s x p - light (d.g + w) ((d.launch + H)^2) x p‖ ≲[poly] C * ε := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hu, hc, hx] with _ hu hc hx
    exact (hc.1.stable hu x hx).1 p
  fgrow [hb, hC, he, sharp_le, subpow_le_poly]

public theorem Recovery.stress (hd : Recovery (d.1 + (w,H)) s)
    (h : Drift w H) (hw : Weather d) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    ‖stressTen ((d.g + w) x) (bright s x) - mist d w H x‖ ≲ₛ N ^ (-2 : ℝ) := by
  refine .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))) (Budget.Bound.add ?_ (h.stress hw hx))
  obtain ⟨ε, he, hu⟩ := hd.approx
  obtain ⟨C, hC, hc⟩ := h.bounds hw 0
  have hg : C * ε ≲ₛ N ^ (-2 : ℝ) := by
    fgrow [hC, sharp_le, subpow_le_poly, Tiny.rel he (freq_tame (-2))]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hg
  filter_upwards [hu, hc, hx] with _ hu hc hx
  rw [← stressOf_apply _ _ hx]
  exact (hc.1.stable hu x hx).2

end
/-! ## Radialization of a transport defect

In physical variables. The phase density has the right transport law
for `liouville`; this holds while using the *unscaled* physical
frequency. It is important during this argument not to differentiate
at fixed scaled frequency.
-/

section

omit [Freq] [Later]

open scoped Topology

private theorem phaseDensity_cd {s : Light} {x : V 4} (hx : x ≠ 0)
    (h : ∀ p, ContDiffAt ℝ 1 (Function.uncurry s) (x,p)) (p : V 3) :
    ContDiffAt ℝ 1 (Function.uncurry (phaseDensity s)) (x,p) := by
  have hr := (contDiffAt_rad (k := 1) hx).comp (x,p) contDiffAt_fst
  exact (hr.pow 2).mul ((h _).comp (g := Function.uncurry s) (x,p)
    (contDiffAt_fst.prodMk (hr.smul contDiffAt_snd)))

private theorem phaseDensity_supp {s : Light} {R : ℝ}
    (h : ∀ x, x ≠ 0 → ∀ ξ, (x, ξ) ∈ tsupport (Function.uncurry s) → rad ξ ≤ R)
    (x : V 4) (hx : x ≠ 0) (q : V 3) (hq : R / rad x < rad q) : phaseDensity s x q = 0 := by
  have hr := rad_pos_iff.mpr hx
  by_contra hn
  have hm := h x hx (rad x • q) (subset_tsupport _
    (fun he => hn (by rw [phaseDensity, show s x _ = 0 from he, mul_zero])))
  rw [rad_smul, abs_of_pos hr] at hm
  exact ((div_lt_iff₀' hr).mp hq).not_ge hm

private theorem liouville_bound {s : Light} {g : Bichar.Met} {x : V 4} {p : V 3} {R C : ℝ}
    (hx : x ≠ 0) (hp : rad p = 1) (hpR : 0 < R) (hpC : 0 < C)
    (ht : ∀ r : ℝ, 0 < r → Bichar.tang (g x) (r • p) = Bichar.tang (g x) p)
    (hv : ∀ r : ℝ, 0 < r → Bichar.force g x (r • p) = r • Bichar.force g x p)
    (hs : ∀ p, ContDiffAt ℝ 1 (Function.uncurry s) (x,p))
    (hsupp : ∀ x, x ≠ 0 → ∀ ξ, (x, ξ) ∈ tsupport (Function.uncurry s) → rad ξ ≤ R)
    (hC : ∀ q, q ≠ 0 → |liouville g (phaseDensity s) x q| ≤ C * rad x) :
    |rad x ^ 3 * liouville g (phys (bright s)) x p| ≤ C * R ^ 4 := by
  have hn : p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
  have hr := rad_pos_iff.mpr hx
  let B := R / rad x
  have hpB : 0 < B := div_pos hpR hr
  have he : liouville g (phys (bright s)) x p =
      liouville g (fun y => radialize (phaseDensity s y)) x p := by
    rw [liouville, liouville]
    congr 1
    apply EventuallyEq.fderiv_eq
    filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds hx),
      continuousAt_snd.eventually (eventually_ne_nhds hn)] with y hy hn
    exact phys_bright s hy hn
  have hcont : ContinuousAt (fun y => R / rad y) x :=
    continuousAt_const.div continuous_rad.continuousAt hr.ne'
  have ho : ∀ᶠ y in 𝓝 x, ∀ q : V 3, B + 1 < ‖q‖ → phaseDensity s y q = 0 := by
    filter_upwards [hcont.eventually (gt_mem_nhds (lt_add_one B)),
      eventually_ne_nhds hx] with y hy hn
    exact fun q hq => phaseDensity_supp hsupp y hn q ((hy.trans hq).trans_le (norm_le_rad _))
  have hz (r : ℝ) (hr : B < r) : liouville g (phaseDensity s) x (r • p) = 0 := by
    have hq : B < rad (r • p) := by
      rwa [rad_smul, hp, mul_one, abs_of_pos (hpB.trans hr)]
    have hloc : Function.uncurry (phaseDensity s) =ᶠ[𝓝 (x,r • p)] 0 := by
      filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds hx),
        (hcont.comp (g := fun y => R / rad y) continuousAt_fst).eventually_lt
          (continuous_rad.continuousAt.comp continuousAt_snd) hq] with z hn hz
      exact phaseDensity_supp hsupp _ hn _ hz
    rw [liouville, hloc.fderiv_eq]
    simp
  rw [he, liouville_radialize hn ht hv (phaseDensity_cd hx hs) ho,
    radialize_eq_interval hz, abs_mul, abs_of_pos (pow_pos hr _)]
  have hi : |∫ r in Icc (0:ℝ) B, r ^ 3 * liouville g (phaseDensity s) x (r • p)|
      ≤ B ^ 3 * (C * rad x) * volume.real (Icc 0 B) := by
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun r h => ?_
    rcases h.1.eq_or_lt with hr | hr'
    · rw [← hr, zero_pow (by decide), zero_mul, norm_zero]
      positivity
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr' _)]
      exact mul_le_mul (pow_le_pow_left₀ hr'.le h.2 _)
        (hC _ (smul_ne_zero hr'.ne' hn)) (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans (le_of_eq ?_)
  rw [Real.volume_real_Icc_of_le hpB.le, sub_zero]
  unfold B
  field_simp

end

omit [Later] in
public theorem Rapid.liouville_tiny {g : Hy Bichar.Met} (hs : Rapid s)
    {x : Hy (V 4)} {p : Hy (V 3)} (hx : Ev (x ≠ 0)) (hp : Ev (rad p = 1))
    (ht : Ev (∀ r : ℝ, 0 < r → Bichar.tang (g x) (r • p) = Bichar.tang (g x) p))
    (hv : Ev (∀ r : ℝ, 0 < r → Bichar.force g x (r • p) = r • Bichar.force g x p))
    (hd : ∀ q : Hy (V 3), Ev (q ≠ 0) →
      liouville g (phaseDensity s) x q ≺[poly] rad x) :
    Tiny (rad x ^ 3 * liouville g (phys (bright s)) x p) := by
  obtain ⟨C, hc, hcp, hu⟩ := poly.uniform_little (· ≠ 0)
    (liouville g (phaseDensity s) x) (fun _ => rad x) (fun q hq => (hd q hq).little)
  obtain ⟨R, hR, hRp, hsupp⟩ := hs.cap
  have hb : Ev (|rad x ^ 3 * liouville g (phys (bright s)) x p| ≤ C * R ^ 4) := by
    filter_upwards [hx, hp, hRp, hcp, ht, hv, hs.lit.cd 1, hsupp, hu] with
      _ hx hp hRp hcp ht hv hs hsupp hu
    rw [abs_of_pos (rad_pos_iff.mpr hx)] at hu
    exact liouville_bound hx hp hRp hcp ht hv (hs _ hx) hsupp hu
  fgrow [hb, hR, hc, subpow_le_poly]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass
