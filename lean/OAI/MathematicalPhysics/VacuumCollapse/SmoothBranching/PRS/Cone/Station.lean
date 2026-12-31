module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationPlot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Finalize

/-!
# Solvers at uncapped stations

Provider of `Station.API`. Application of the rendering machinery, including
range over all twists, to the whole-cylinder singular solutions. Two extra
estimates:

* The correction of a gas CSS seed is bounded by its residual, using the fake
  residual construction.
* Over all twists the vacuum range test can be answered with locally uniform
  bounds, going up enough orders for a compact-family argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Station

set_option autoImplicit false

open scoped VacuumCollapse.Extensions.Matrix

open Render Cyl Damping Set Render.Finalize Ultra Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache

local notation "cv" => vacMode 2
local notation "cg" => gasMode 2

variable {M k p : ℕ} {g : Tensor} {y : Seed}

lemma vac_iff : Vac 2 g ↔ grav g = 0 :=
  ⟨fun hv => Cap.eq_zero_two hv (grav_at_zero _), fun hv => by rw [Vac, hv]; exact .zero⟩

lemma exact_iff : ExactSeed 2 y ↔ stressOp y = 0 :=
  ⟨fun hv => Cap.eq_zero_two hv (by simp [stressOp]), fun hv => by rw [ExactSeed, hv]; exact .zero⟩

lemma vac_good (h : Plot cv p (g, 0)) (hd : Damped M g) (hk : (cdGauge k).mem g) :
    VacGood M k p g :=
  ⟨h.hp, h.echo, vac_iff.mp (exactSeed_vac.mp h.exactSeed),
    (intrinsicSeed_vac h.hp).mp h.intrinsic, hd, hk⟩

lemma gas_good (h : Plot cg p y) : GasGood p y :=
  ⟨h.hp, h.loops, exact_iff.mp h.exactSeed, h.intrinsic, h.gentle rfl, h.mem⟩

/-! ## Gas correction estimate -/

section
variable {P : Seed → Seed} {F : Seed × Tensor → Seed}

lemma fixed (h : Works cg p 1 k k P F y) (he : stressOp y = 0) : P y = y := by
  rw [h.fake_eq .zero (by rw [he, sub_self]; exact .zero), h.fake_zero, add_zero]

lemma correction (h : Works cg p 1 k k P F y) (he : stressOp y = 0) :
    ∃ C > (0 : ℝ), ∀ᶠ z in (seedC cg k).around y, Works cg p 1 k k P F z →
      ∀ d, cdGauge (k - 2) (stressOp z) d →
        seedC cg (k - loss 1) (P z - z) (C * d) := by
  obtain ⟨δ, hδ, C, hC, hF⟩ := h.fake_smooth.lip le_rfl
  have hP := h.smooth.around le_rfl
  rw [fixed h he] at hP
  have hd := seedC_drop (c := cg) (Nat.sub_le k (loss 1))
  have hb := hd.tgt.around_ball (x := y) (half_pos (mul_pos hC hδ))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hd.src.around_ball hδ, hP.eventually hb, hb.filter_mono hd.around]
    with z hz hp hz' hw d hr
  rcases le_total δ d with hle|hle
  · apply hd.tgt.mono _ (mul_le_mul_of_nonneg_left hle hC.le)
    simpa only [sub_sub_sub_cancel_right, add_halves] using hd.tgt.sub hp hz'
  · rw [hw.fake_eq (hr.isCd.of_le (by simp)) (by rw [sub_self]; exact .zero),
      add_sub_cancel_left]
    rw [← sub_zero (F _), ← hw.fake_zero]
    apply hF
    · rw [Prod.mk_sub_mk, sub_self]
      exact ⟨hz, (cdGauge_valid _).zero_of_nonneg hδ.le⟩
    · rw [Prod.mk_sub_mk, sub_zero]
      exact ⟨hz, (cdGauge_valid _).mono hr hle⟩
    · rw [Prod.mk_sub_mk, sub_self, sub_zero]
      exact ⟨hd.src.zero_of_nonneg hr.nonneg, hr⟩

end

/-! ## Locally uniform twist estimate -/

/-- Compact bounds imply local bounds. -/
lemma of_compact {E : Type*} [AddCommGroup E] [Module ℝ E] {q : Gauge E} (hq : q.Valid)
    {S : E → Prop} (hm : ∀ x, S x → q.mem x)
    {B : E → ℝ → Prop} (hmono : ∀ x, Monotone (B x))
    (hb : ∀ K, q.Compact K → (∀ x ∈ K, S x) → ∃ C : ℝ, ∀ x ∈ K, B x C)
    {x : E} (hx : S x) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {y}, S y → q (y - x) ε → B y C := by
  by_contra! h
  choose y hy hq' hn using fun n : ℕ => h (1 / (n + 1)) (by positivity) (n + 1) (by positivity)
  let f : ℕ → hq.Space := fun n => ⟨y n, hm _ (hy n)⟩
  have ht : Tendsto f atTop (𝓝 ⟨x, hm _ hx⟩) := hq.tendsto_iff.mpr fun ε he =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds he)).mono
      (fun n => hq.mono (hq' n))
  obtain ⟨C, hC⟩ := hb _ (Gauge.compact_image ht.isCompact_insert_range (fun z _ => z.mem)
    (fun _ _ => hq.tendsto_iff.mp (tendsto_id.mono_left nhdsWithin_le_nhds)))
      (by rintro _ ⟨_, (rfl | ⟨n, rfl⟩), rfl⟩ <;> [exact hx; exact hy n])
  obtain ⟨n, hlt⟩ := exists_nat_gt C
  exact hn n (hmono _ (hlt.le.trans (le_add_of_nonneg_right zero_le_one))
    (hC _ ⟨f n, Or.inr ⟨n, rfl⟩, rfl⟩))

def Test (p s k : ℕ) (g : Tensor) (C : ℝ) : Prop :=
  ∀ (z : Circle) (R : Fin 2 → Tensor) (M : ℝ), LoopTwist p z R →
    (∀ i, divert g (R i) = 0) → (∀ i, cdGauge k (R i) M) →
      ∃ u : Fin 2 → Tensor, LoopTwist p z u ∧ (∀ i, gravLin g (u i) = R i) ∧
        ∀ i, cdGauge s (u i) (C * M)

lemma test_mono {s : ℕ} : Monotone (Test p s k g) := by
  intro C C' hC h z R M ht hd hr
  obtain ⟨u, hu, he, hb⟩ := h z R M ht hd hr
  exact ⟨u, hu, he, fun i => (cdGauge_valid _).mono (hb i)
    (mul_le_mul_of_nonneg_right hC (hr i).nonneg)⟩

section
variable [SpaceHAPI] [SystemAPI] [TransferAPI] [Gas.StabilityAPI]
    [StationAPI] [Cap.DZAPI] [Gravity.API] [Gas.Conservation] [BridgeAPI] [LinearAPI]

lemma test_compact {s n : ℕ} (hn : 100 + densityLevel + s ≤ n)
    (hk : 4000 + coreLevel + loss 1 + n ≤ k) (hp : 0 < p)
    (K : Set Tensor) (hc : (cdGauge k).Compact K) (h : ∀ g ∈ K, VacGood k k p g) :
    ∃ C, ∀ g ∈ K, Test p s k g C := by
  -- Obtain one solver.
  have hk' : coreLevel ≤ k := by omega
  have ho := vac_cloud isCut_two hp le_rfl (by omega) le_rfl hc
    (fun _ hg => (h _ hg).plot hk' hk') (fun _ hg => (h _ hg).damped)
  have hl : 1000 + baseReg cv n ≤ k := by
    change 1000 + (3000 + baseLevel) ≤ k
    have := densityLevel_eq'
    omega
  obtain ⟨inv, hi⟩ := LinearAPI.solver rfl
    (ho.setup (by omega) hl (by omega))
    (StationAPI.high_plot (by omega) ho.compact (fun _ hy => ho.reg hy)
      (fun _ hy => ho.gentle hy)).1 ∅ (by simp)
  obtain ⟨B, _, hb⟩ := hi.bound
  -- Convert norms for input and output.
  have hf : Drop (forceC cv k) (forceH cv n) :=
    drop_forceC_H (by exact_mod_cast (show 5 ≤ n by omega)) (Nat.cast_le.mpr (by omega))
  have hx : Drop (ctrlH cv n n) (ctrlC cv (s + 8)) :=
    drop_ctrlH_C (by exact_mod_cast (show s + 8 + 4 ≤ n by omega)) (fun _ => by omega)
  obtain ⟨A, _, ha⟩ := hf.bound
  obtain ⟨D, _, hd⟩ := hx.bound
  refine ⟨D * (B * A), ?_⟩
  intro g hg z R M ht hv hr
  let f : Fin 2 → Force := fun i => (R i, 0)
  let d := stationed (g, 0)
  have hmem : d ∈ stationed '' (inc '' K) := ⟨inc g, ⟨g, hg, rfl⟩, rfl⟩
  let x i := inv d (f i)
  have hf' i : forceH cv n (f i) (A * M) :=
    ha _ _ ⟨hr i, .zero, (cdGauge_valid _).zero_of_nonneg (hr i).nonneg⟩
  have mf i : (forceH cv n).mem (f i) := ⟨_, hf' i⟩
  have bx i : ctrlC cv (s + 8) (x i) (D * (B * A) * M) := by
    rw [mul_assoc, mul_assoc]
    exact hd _ _ (hb hmem (mf i) (.inl rfl) (hf' i))
  refine ⟨_, (hi.twist hmem mf (ht.prod .zero)).fst.fst, fun i => ?_, fun i =>
    (bx i).1.1.lower (by omega)⟩
  -- Recover gravity from solving the joint system.
  obtain ⟨hb, had⟩ := StationAPI.baseline_plot ((h g hg).plot hk' hk')
  have he : linOp d (x i) = (R i, -divert g (R i)) := by
    rw [hv i, neg_zero]; exact hi.solves hmem (mf i)
  have hc := hb.tune.cap_of_lin rfl (baseline_triker hb (reference hb had))
    ((ctrlC_drop (by omega)).mem ⟨_, bx i⟩)
    ((hr i).isCd.of_le (by exact_mod_cast (show 1 ≤ k by omega))) he
  change Cap 2 (stressLin (g, 0) _ - _) at hc
  rw [stressLin_vac] at hc
  exact sub_eq_zero.mp (hc.eq_zero_two (by simp [(hr i).isCd.at_zero]))

end

/-! ## Providing all the solvers -/

public theorem provide [SpaceHAPI] [SystemAPI] [TransferAPI] [Gas.StabilityAPI]
    [ProcessAPI] [Picard.API] [StationAPI] [Cap.DZAPI] [Gravity.API] [Gas.Conservation]
    [Awaken] [BridgeAPI] [Witness.API] [LinearAPI] : API where
  stable {M p g} hM h := by
    have hp := h.plot hM le_rfl
    have hs : Garden cv p coreLevel M {(g, 0)} :=
      { Garden.singleton hp le_rfl hp.mem hp.damped hp.gentle with
          high := hM
          damped := by rintro _ rfl; exact h.damped
          gentle := by intro _ _ hc; cases hc }
    have ht : ∀ᶠ y in (seedC cv coreLevel).around (g, 0),
        Damped M y.1 ∧ (ExactSeed 2 y → ∀ q, 0 < q → p ∣ q → Loops q y → Plot cv q y) := by
      apply seedC_solid.valid.around_uf_iff.mpr
      intro y hy
      have hx : Tracks p (seedC cv coreLevel) {(g, 0)} y :=
        .of_near seedC_solid rfl hp.mem hp.loops hy
      exact (hs.ev_damped hx).and (hs.standing hx)
    obtain ⟨ε, he, hu⟩ := seedC_solid.valid.around_iff.mp ht
    refine ⟨ε, he, fun {q} hq hpq {f} hl hv hf => ?_⟩
    obtain ⟨hd, hr⟩ := hu (f, 0) (by rw [Prod.mk_sub_mk, sub_self]; exact seedC_vac.mpr hf)
    have ho := hr (exactSeed_vac.mpr (vac_iff.mpr hv)) q hq hpq
      (((loops_field _).mpr hl).prod .zero)
    exact vac_good ho hd (mem_seedC_vac.mp ho.mem)
  retract hp hm hmM hc h := by
    have hlow := (Nat.le_add_right _ _).trans hm
    have hs := vac_cloud isCut_two hp le_rfl hm hmM hc
      (fun _ hg => (h _ hg).plot (hlow.trans hmM) hlow)
      (fun _ hg => (h _ hg).damped)
    obtain ⟨P, F, hw⟩ := construction hs
    obtain ⟨ε, he⟩ := hw.area hs
    refine ⟨ε, he.pos, vacP P, ?_⟩
    rintro k hk g hl hc ⟨g₀, h₀, hg⟩
    have hx := he.works hk (y := inc g)
      ⟨inc g₀, ⟨g₀, h₀, rfl⟩, by rw [← map_sub]; exact seedC_vac.mpr hg⟩
      (mem_seedC_vac.mpr (hl.cd_mem hp hc))
    have hy := hx.vac_loops ((loops_field _).mpr hl)
    exact ⟨vac_good (hx.vac_solved.reg hp dvd_rfl (hy.prod .zero))
        hx.vac_solved.damped hx.vac_smooth.apply_mem,
      fun hv => hx.vac_fixed (vac_iff.mpr hv), hx.vac_smooth⟩
  physical {p y} hp hl he hg hm h := by
    refine ⟨hp, hl, he, ?_, hg, hm⟩
    have hb : Baseline cg p (stationed y) :=
      prepare_baseline isCut_two hp hl hm (hg.damped.of_le (le_gasBudget _))
        (fun _ => hg) (exact_iff.mpr he)
    exact intrinsic_baseline hb
      (BridgeAPI.jointDense hb (.inr one_lt_two) (canonical_adapted _) h)
      (baseline_triker hb (reference hb (canonical_adapted _)))
  gas {p k y} hk h hg hm := by
    have hs : Cloud cg p 1 k k {y} :=
      ⟨Garden.singleton h.plot (by omega) hm (hg.damped.of_le (le_gasBudget _)) (fun _ => hg),
        le_rfl, hk, fun _ => rfl⟩
    obtain ⟨P, F, hw⟩ := construction hs
    obtain ⟨ε, he⟩ := hw.area hs
    have hv := seedC_solid (c := cg) (k := k) |>.valid
    have ht : ∀ᶠ z in (seedC cg k).around y, Works cg p 1 k k P F z := by
      filter_upwards [hv.around_ball he.pos, hv.around_mem hm] with z hz hz'
      exact he.works ⟨le_rfl, le_rfl⟩ ⟨y, rfl, hz⟩ hz'
    obtain ⟨C, hC, hc⟩ := correction (hv.around_self ht) h.exact
    obtain ⟨δ, hd, hu⟩ := hv.around_iff.mp (ht.and hc)
    refine ⟨δ, hd, C, hC, P, fun {z} hz hz' => ?_⟩
    obtain ⟨hx, hcorr⟩ := hu z hz'
    have hy := hx.css rfl hz
    exact ⟨gas_good ((hx.solved (fun _ => hz)).reg h.pos dvd_rfl (hy.loops _)),
      hy, hx.smooth, fixed hx, hcorr hx⟩
  twist s := by
    refine ⟨_, ?_, fun {p} {g} h =>
      of_compact (cdGauge_valid _) (fun _ h => h.mem) (fun _ => test_mono)
        (test_compact le_rfl le_rfl h.pos) h⟩
    omega

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Station.provide

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Station
