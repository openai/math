module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Legs.Prediction
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.ClockNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

namespace Legs

open Filter Metric Set OAI.MathematicalPhysics.NewtonianGravity.NC
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Compactness helpers

We can take the buffer r arbitrarily small. Use M = 1/r for the
other uniform bounds.
-/

local notation "tiny" => 𝓝[>] (0 : ℝ)

private theorem small_pos : ∀ᶠ r in tiny, 0 < r := self_mem_nhdsWithin

private theorem small (C : ℝ) {s : ℝ} (hs : 0 < s) : ∀ᶠ r in tiny, C * r ≤ s := by
  have h : Tendsto (fun r => C * r) tiny (𝓝 0) := by
    have h : Tendsto (fun r => C * r) tiny (𝓝 (C * 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul C)
    rwa [mul_zero] at h
  exact h.eventually (ge_mem_nhds hs)

private theorem large (M : ℝ) : ∀ᶠ r in tiny, M ≤ r⁻¹ :=
  tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop _)

section

variable {E : Type} [PseudoMetricSpace E] {K U : Set E}

private theorem thick (hc : IsCompact K) (hu : U ∈ 𝓝ˢ K) :
    ∀ᶠ r in tiny, thickening (64 * r) K ⊆ U := by
  obtain ⟨_, hs, hsu⟩ := (hasBasis_nhdsSet_thickening hc).mem_iff.mp hu
  exact (small 64 hs).mono (fun _ hr => (thickening_mono hr _).trans hsu)

private theorem thick_all (hc : IsCompact K) {p : ℝ → E → Prop}
    (h : ∀ x ∈ K, ∀ᶠ w in tiny ×ˢ 𝓝 x, p w.1 w.2) :
    ∀ᶠ r in tiny, ∀ x ∈ thickening (64 * r) K, p r x := by
  obtain ⟨_, hr, _, hu, hp⟩ := Filter.mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall h)
  filter_upwards [hr, thick hc hu] with r hr ht x hx
  exact @hp (r, x) ⟨hr, ht hx⟩

end

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  {f : E → F} {x : E} {K : Set E}

private theorem nc_thick (hc : IsCompact K) (hf : ∀ x ∈ K, NCAt f x) :
    ∀ᶠ r in tiny, NCOn f (thickening (64 * r) K) := by
  obtain ⟨_, hu, h⟩ := NCAt.nc_compact hc hf
  exact (thick hc hu).mono (fun _ hr => h.mono hr)

private theorem uniform (hc : IsCompact K) (hf : ∀ x ∈ K, NCAt f x) :
    ∀ᶠ r in tiny, NCOn f (thickening (64 * r) K) ∧
      ∀ x ∈ K, ABound (64 * r) f x r⁻¹ := by
  have := Coord.finiteDimensional F
  obtain ⟨_, hs, M, _, hg⟩ := exists_aBound_compact (fun x hx => (hf x hx).analyticAt) hc
  filter_upwards [nc_thick hc hf, small 64 hs, large M] with r hr hs hM
  exact ⟨hr, fun x hx => ((hg x hx).shrink hs).mono hM⟩

private theorem uniform_ball (hf : NCAt f x) :
    ∀ᶠ r in tiny, NCOn f (ball x (64 * r)) ∧ ABound (64 * r) f x r⁻¹ := by
  filter_upwards [uniform isCompact_singleton
    (show ∀ y ∈ ({x} : Set E), NCAt f y by simpa)] with r hr
  exact ⟨hr.1.mono (ball_subset_thickening (mem_singleton x) _), hr.2 x rfl⟩

private theorem choose_ball (hf : NCAt f x) {s : ℝ} (hs : 0 < s) :
    ∃ ρ > 0, ρ ≤ s ∧
      Tube (2 * ρ) f x (f x) s ∧ NCOn f (ball x (2 * ρ)) := by
  obtain ⟨r, hr, hn, ha⟩ := (small_pos.and (uniform_ball hf)).exists
  have h64 : 0 < 64 * r := by est [hr]
  obtain ⟨ρ, hρ, h₁, h₂, h₃⟩ :=
    (small_pos.and ((small 1 hs).and ((small 2 h64).and
      (small (4 * r⁻¹) (mul_pos hs h64))))).exists
  exact ⟨ρ, hρ, by rwa [one_mul] at h₁,
    (ha.variation h₂).mono (by est [h₃, hr]), hn.mono (ball_subset_ball h₂)⟩

end

/-! ## Chart and step margins -/

private theorem post {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
    {x : E} {f : E → F} {g : F → G} (hf : NCAt f x) (hg : NCAt g (f x)) :
    NCAt (fun z => g (f z)) x := hg.comp hf

namespace Data

variable {P Z : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable {d : Data P Z}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P] [NormedSpace ℝ Z] [Coord Z] in
private theorem band_compact (d : Data P Z) : IsCompact d.band :=
  isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)

section
omit [NormedSpace ℝ P] [Coord P] [NormedSpace ℝ Z] [Coord Z]

private theorem centers_compact (d : Data P Z) : IsCompact d.centers :=
  isCompact_singleton.prod (d.band_compact.insert _)

private theorem base_compact (d : Data P Z) : IsCompact d.base :=
  isCompact_singleton.prod (isCompact_singleton.prod d.band_compact)

private theorem bound (d : Data P Z) : ∀ᶠ r in tiny, ∀ x ∈ d.centers, ‖x‖ + 1 ≤ r⁻¹ := by
  obtain ⟨M, hM⟩ := (d.centers_compact.image (continuous_norm.add_const 1)).bddAbove
  exact (large M).mono (fun _ hr x hx => (hM ⟨x, hx, rfl⟩).trans hr)

end

variable (hd : d.engine.Ready d.p₀ d.z₀)
include hd

private theorem center_regular {x} (hx : x ∈ d.centers) :
    Regular (d.engine.c x.1) x.2.1 x.2.2.2 := by
  rcases x with ⟨p, y⟩
  change p = d.p₀ ∧ (y = d.tip ∨ _) at hx
  rcases hx with ⟨rfl, rfl | hy⟩
  · exact ⟨hd.c_pos, 0, Forward.of_neg (critical_neg hd.c_pos), clock_critical hd.c_pos⟩
  · exact Regular.of_profile hd.c_pos hy

private theorem chart_inputs {x} (hx : x ∈ d.centers) :
    NCAt (fun y => (d.engine.c y.1, y.2.1, y.2.2.2)) x := by
  have hi := NCAt.id (x := x)
  refine (NCAt.comp ?_ hi.fst).pair (hi.snd.fst.pair hi.snd.snd.snd)
  exact (show x.1 = _ from hx.1).symm ▸ hd.c_nc

private theorem chart_ncAt (x) (hx : x ∈ d.centers) : NCAt d.chart x := by
  have hi := NCAt.id (x := x)
  have hy := chart_inputs hd hx
  have hk : NCAt (fun y => d.engine.κ y.1) x :=
    NCAt.comp ((show x.1 = _ from hx.1).symm ▸ hd.k_nc) hi.fst
  have h := center_regular hd hx
  exact hi.snd.snd.fst.pair ((post (hk.pair hy) (h.ncAt_radius _)).pair
    (post hy h.ncAt_velocity))

private theorem regular :
    ∀ᶠ r in tiny, ∀ x ∈ thickening (64 * r) d.centers,
      Regular (d.engine.c x.1) x.2.1 x.2.2.2 ∧ r < (d.chart x).2.1 := by
  apply thick_all d.centers_compact
  intro x hx
  have h := center_regular hd hx
  have hp : 0 < (d.chart x).2.1 := h.radius_pos ((show x.1 = _ from hx.1).symm ▸ hd.k_pos)
  have hz := (chart_ncAt hd x hx).snd.fst.continuousAt
  exact (tendsto_snd.eventually ((chart_inputs hd hx).continuousAt.eventually h.eventually)).and
    (tendsto_fst.mono_right nhdsWithin_le_nhds |>.eventually_lt (hz.tendsto.comp tendsto_snd) hp)

private theorem mirror_ncAt : NCAt d.mirror (d.p₀, d.tip) := by
  have hi := NCAt.id (x := (d.p₀, d.tip))
  have hf : Forward 0 d.tip.2.2 := Forward.of_neg (critical_neg hd.c_pos)
  have h := post ((post hi.fst hd.c_nc).pair (NCAt.zero.pair hi.snd.snd.snd)) (hf.ncAt_clock _)
  have h2 : NCAt (fun _ => (2 : ℝ)) (d.p₀, d.tip) := by nc
  exact ((h2.mul h).sub hi.snd.fst).pair hi.snd.snd

private theorem energy_ncAt : NCAt d.energy (d.p₀, 0) := by
  have hi := NCAt.id (x := (d.p₀, (0 : ℝ)))
  have hf : Forward 0 (-1) := Forward.of_neg (by est)
  have hu : NCAt (fun _ => (1 : ℝ)) (d.p₀, (0 : ℝ)) := by nc
  have hv : NCAt (fun _ => (2 / 3 : ℝ)) (d.p₀, (0 : ℝ)) := by nc
  have h := post ((post hi.fst hd.c_nc).pair (NCAt.zero.pair hu.neg)) (hf.ncAt_clock _)
  exact (h.rpow hv (hf.clock_pos hd.c_pos).ne').neg.div
    ((hu.add hi.snd).rpow hv (by norm_num)) (by simp)

private theorem report_ncAt (b : Bool) : ∀ x ∈ d.base, NCAt (d.report b) x := by
  intro ⟨p, ε, y⟩ hx
  change p = d.p₀ ∧ ε = 0 ∧ _ at hx
  rcases hx with ⟨rfl, rfl, hy⟩
  exact (hd.step b).nc y hy

/-- Step error is divisible by the fourth power, including the scaled-time
component for free. -/
private theorem dev_germ (b : Bool) (y : Knot Z) (hy : y ∈ d.band) :
    ∃ g : P × ℝ × Knot Z → Aug Z,
      AnalyticAt ℝ g (d.p₀, 0, y) ∧
      ∀ᶠ w in 𝓝 (d.p₀, 0, y),
        d.deviation b w.2.1 (w.1, w.2.2) = w.2.1 ^ (4 : ℕ) • g w := by
  obtain ⟨f, hf, he⟩ := (hd.step b).model y hy
  refine ⟨fun w => ((f w).1, (f w).2, (d.report b w).2.2),
    (AnalyticAt.ngFst hf).prod ((AnalyticAt.ngSnd hf).prod
      (report_ncAt hd b _ (d.base_mem hy)).snd.snd.analyticAt), ?_⟩
  filter_upwards [he] with w hw
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact sub_eq_of_eq_add' (congrArg Prod.fst hw)
  · exact (congrArg Prod.snd hw).trans (zero_add _)

private theorem dev_uniform (b : Bool) :
    ∀ᶠ r in tiny, ∀ y ∈ thickening (64 * r) d.band,
      ∃ g : P × ℝ × Knot Z → Aug Z, ABound (64 * r) g (d.p₀, 0, y) r⁻¹ ∧
        ∀ w ∈ ball (d.p₀, 0, y) (64 * r),
          d.deviation b w.2.1 (w.1, w.2.2) = w.2.1 ^ (4 : ℕ) • g w := by
  apply thick_all d.band_compact
  intro y hy
  obtain ⟨g, hg, he⟩ := dev_germ hd b y hy
  have := Coord.finiteDimensional Z
  obtain ⟨s, hs, M, _, ha⟩ := exists_aBound hg
  obtain ⟨t, ht, he⟩ := Metric.mem_nhds_iff.mp he
  have hu := half_pos (lt_min hs ht)
  filter_upwards [tendsto_fst.eventually (small 64 hu), tendsto_fst.eventually (large M),
    tendsto_snd.eventually (ball_mem_nhds y hu)] with ⟨r, z⟩ hr hM hz
  have hd' : dist (d.p₀, (0 : ℝ), z) (d.p₀, 0, y) + 64 * r ≤ min s t := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
      max_eq_right dist_nonneg, max_eq_right dist_nonneg]
    exact (add_le_add (mem_ball.mp hz).le hr).trans_eq (add_halves _)
  exact ⟨g, (ha.move (hd'.trans (min_le_left ..))).mono hM,
    fun _ hw => he (ball_subset_ball' ((add_comm ..).trans_le (hd'.trans (min_le_right ..))) hw)⟩

private theorem dev_ab (b : Bool) :
    ∀ᶠ r in tiny, ∀ y ∈ d.band, ∀ ε : ℝ, 0 < ε → ε ≤ r →
      ABound (32 * r) (d.deviation b ε) (d.p₀, y) (r⁻¹ * ε ^ (4 : ℕ)) := by
  filter_upwards [small_pos, dev_uniform hd b] with r hr hurd y hy ε hε hε'
  obtain ⟨g, hg, he⟩ := hurd y (self_subset_thickening (by est [hr]) _ hy)
  have hi := Tube.id (d.p₀, y) (32 * r)
  have hc : Tube (32 * r) (fun _ => ε) (d.p₀, y) 0 (32 * r) :=
    Tube.of_ab ((ABound.const _).mono (by est [hε, hε']))
  have ht := hi.fst.prodMk (hc.prodMk hi.snd)
  have hs : 32 * r < 64 * r := by est [hr]
  refine (((ABound.const (ε ^ (4 : ℕ))).smul (ht.post hg hs)).congr ?_).mono ?_
  · exact fun _ hw => he _ ((ht.bound hw).trans_lt hs)
  · rw [Real.norm_of_nonneg (pow_nonneg hε.le _), mul_comm]

private theorem hasSetup (hδ : 0 < d.δ) : ∃ D : Setup P Z, D.toData = d := by
  suffices ∀ᶠ _r in tiny, ∃ D : Setup P Z, D.toData = d from this.exists.choose_spec
  filter_upwards [small_pos, small 128 zero_lt_one, small 128 hδ, large 1, d.bound,
    regular hd, uniform d.centers_compact (chart_ncAt hd), uniform_ball (mirror_ncAt hd),
    eventually_all.mpr (dev_ab hd),
    eventually_all.mpr fun b => nc_thick d.base_compact (report_ncAt hd b)]
    with r hr h₁ h₂ hM hb hreg hc hm ha hn
  have he := choose_ball (energy_ncAt hd) (show 0 < r / 128 by est [hr])
  have he₀ : d.energy (d.p₀, 0) = d.e₀ :=
    show turnEnergy d.c₀ (1 + 0) = _ by rw [add_zero, turnEnergy_one]; rfl
  rw [he₀] at he
  obtain ⟨ρ, hρ, hρ', het, hen⟩ := he
  exact ⟨{
    toData := d, r := r, ρ := ρ, M := r⁻¹
    cpos := hd.c_pos
    rpos := hr, small := h₁, inside := h₂
    ρpos := hρ, ρsmall := hρ'
    big := hM, bound := hb
    regular := hreg
    chart_ab := hc.2, chart_nc := hc.1
    mirror_ab := hm.2, mirror_nc := hm.1
    energy_tube := het, energy_nc := hen
    dev_ab := ha, report_nc := hn
  }, rfl⟩

end Data

/-! ## Assembly -/

private theorem Setup.Base.excursions
    {P Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
    {d : Setup P Z} {J : Bool → ℕ} {s₀ : Ports Z} (h : d.Base J s₀) :
    Excursions d.engine d.p₀ s₀ d.δ d.ρ d.tol J (fun K => d.tour ⟨J, K⟩ s₀) where
  valid := by
    rw [h.record]
    exact h.eventually_fits.mono (fun _ hf _ hx => (hf.ok hx).valid)
  bounds := h.eventually_bounds
  runs := h.runs
  converges := by
    rw [h.record]
    exact fun _ hs _ _ _ => h.converges hs

private theorem finish : ExcursionPrinciple := by
  intro P Z _ _ _ _ _ _ e p₀ z₀ hd δ hδ
  obtain ⟨d, he⟩ := Data.hasSetup (d := ⟨e, p₀, z₀, δ⟩) hd hδ
  have he' : e = d.engine := congrArg Data.engine he.symm
  have hp : p₀ = d.p₀ := congrArg Data.p₀ he.symm
  have hz : z₀ = d.z₀ := congrArg Data.z₀ he.symm
  have hδ' : δ = d.δ := congrArg Data.δ he.symm
  rw [he', hp, hz, hδ']
  obtain ⟨Jmin, hm⟩ := eventually_atTop.1 d.eventually_high
  refine ⟨_, d.ρpos, _, d.tol_pos, Jmin, ?_⟩
  intro J hJ s₀ hc hr
  have h : d.Base J s₀ := ⟨fun b => hm _ (hJ b), hc, hr⟩
  exact ⟨_, h.excursions⟩

end Legs

/-- Long excursion, given a prepared single-cycle engine. -/
public theorem excursionPrinciple : ExcursionPrinciple := Legs.finish

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
