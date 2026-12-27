module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped ENNReal

namespace BSD.P2.Edges.Opp.Stage

open SharedCat

variable {O : H.Arith} {S : Stage O} {f g k : Profile}

private theorem scheffe (p : TimeAxis → Profile) (hp : ∀ y, 0 ≤ p y) (z : TimeAxis)
    (hm : Tendsto (fun y => (p y).mu) (𝓝 z) (𝓝 (p z).mu))
    (ha : ∀ᵐ x, ContinuousAt (fun y => p y x) z) :
    Tendsto (fun y => |p y - p z|.mu) (𝓝 z) (𝓝 0) := by
  have hi : Tendsto (fun y => (p y ⊓ p z).mu) (𝓝 z) (𝓝 (p z).mu) := by
    refine tendsto_integral_filter_of_dominated_convergence (p z)
      (Eventually.of_forall fun _ => (Profile.integrable _).1)
      (Eventually.of_forall fun y => Eventually.of_forall fun x => ?_)
      (p z).integrable ?_
    · rw [Real.norm_of_nonneg ((le_inf (hp y) (hp z)) x)]
      exact min_le_right ..
    · filter_upwards [ha] with x hx
      simpa only [min_self,Profile.inf_apply] using hx.tendsto.min (tendsto_const_nhds (x := p z x))
  have t := (hm.add_const (p z).mu).sub (hi.add hi)
  rw [sub_self] at t
  refine t.congr fun y => ?_
  have eq : |p y - p z| = p y + p z - ((p y ⊓ p z) + (p y ⊓ p z)) := by
    ext
    simp
    grind
  rw [eq,Profile.mu_sub,Profile.mu_add,Profile.mu_add]

theorem lsc_combine [S.Laws] [S.Tame] (hf : f.Phase S.F) (hg : g.Phase S.F) :
    LowerSemicontinuous (fun z => S.E (combine z f g)) := by
  intro z r hr
  have hp y := phase_combine y hf hg
  refine S.E_lsc (hp z) (Eventually.of_forall hp) (scheffe _ (fun y => (hp y).nonneg)
    z ?_ ?_) ?_ hr
  · simp only [mu_combine]
    exact (show Continuous (fun y : TimeAxis => f.mu + y.R*g.mu) by fun_prop).tendsto z
  · filter_upwards [(measurePreserving_mul_left volume z).quasiMeasurePreserving.ae
      hg.bv.ae_continuousAt] with x hx
    have h : ContinuousAt (fun y => g (y*x)) z := ContinuousAt.comp hx
      (continuousAt_id.mul continuousAt_const)
    simp [combine]
    fun_prop
  · simpa only [nu_combine] using tendsto_const_nhds (x := f.nu + g.nu)

private theorem fatou {h : TimeAxis → ℝ}
    {p : ℕ → Profile} (hp : ∀ n, 0 ≤ p n)
    {C : ℝ} (up : ∀ n, (p n).mu ≤ C)
    (lo : ∀ᵐ z, ∀ r < h z, ∀ᶠ n in atTop, r < p n z) :
    ∫⁻ z, ENNReal.ofReal (h z) ≤ ENNReal.ofReal C := by
  refine le_trans ?_ ((lintegral_liminf_le (μ := volume) (u := atTop)
    (fun n => (p n).measurable.ennreal_ofReal)).trans ?_)
  · refine lintegral_mono_ae (lo.mono fun z hz => ?_)
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto (h z)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (h z)))) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact le_liminf_of_le (h := (hz r hr).mono fun _ hi => ENNReal.ofReal_le_ofReal hi.le)
  · refine liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently
    rw [← ofReal_integral_eq_lintegral_ofReal (p n).integrable (Eventually.of_forall (hp n))]
    exact ENNReal.ofReal_le_ofReal (up n)

variable [S.Laws] [Gigs O] [S.Local] [S.Affine]

namespace Patch

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Grid Film

variable (P : S.Patch)

omit [S.Affine] in
private lemma step {n} (A : Step S.F (dy n)) {C} (h : P.Often k C) (ha : A.prof ≤ k) :
    ∫⁻ z, ENNReal.ofReal (A.prof z * cost (P.merged z)) ≤ ENNReal.ofReal C := by
  have e j : (Grid.sub A j).prof ≤ k := by rw [prof_sub]; exact ha
  exact fatou (fun j => h.nonneg (e j)) (fun j => h.integral (e j))
    (Eventually.of_forall fun _ _ => h.pointwise ha)

theorem lower (hk : k.Phase S.F) {C : ℝ}
    (h : ∃ᶠ τ in 𝓝[>] (0 : ℝ), cost (P.J (τ • k)) / τ ≤ C) :
    Integrable (fun z => k z * S.E (combine z P.f P.g)) ∧
      P.c * (P.x*k.mu+P.y*k.nu) + ∫ z, k z * S.E (combine z P.f P.g) ≤ C := by
  let X := fun z => P.c * (P.x*k z + P.y*(z.R*k z))
  have hx := k.integrable.const_mul P.x
  have hy := k.integrable_R.const_mul P.y
  have i : Integrable X := (hx.add hy).const_mul P.c
  let Y := fun z => k z * S.E (combine z P.f P.g)
  let Z := fun z => k z * cost (P.merged z)
  have m (p : Profile) : Measurable (fun z => p z * cost (P.merged z)) := by
    simp only [P.cost_merged]
    have mk := p.measurable
    have my := (lsc_combine P.hf P.hg).measurable
    fun_prop
  have nz : 0 ≤ᵐ[volume] Z :=
    Eventually.of_forall fun z => mul_nonneg (hk.nonneg z) (P.rat_merged z).nonneg
  have cn : 0 ≤ C := by
    obtain ⟨τ,b,(ht : 0 < τ)⟩ := (h.and_eventually self_mem_nhdsWithin).exists
    exact (div_nonneg (P.rat_J (smul_nonneg ht.le hk.nonneg)).nonneg ht.le).trans b
  have eq : Z = X + Y := by
    ext z
    simp only [Z,X,Y,Pi.add_apply,P.cost_merged]; ring
  have le : ∫⁻ z, ENNReal.ofReal (Z z) ≤ ENNReal.ofReal C := by
    obtain ⟨p,l,f,u,e⟩ := hk.exists_lower
    let A n := l.toBasic.inner S.F (dy n)
    have r : p.Rises (fun n => (A n).prof) := l.rises_inner f Grid.lim
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (m (A n).prof).ennreal_ofReal.aemeasurable) ?_ ?_)
        (fun n => P.step (A n) h ((r.le n).trans u))
    · exact Eventually.of_forall fun z _ _ a => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mono_inner _ _ a z) (P.rat_merged z).nonneg)
    · filter_upwards [e] with z ez
      simp only [Z,← ez]
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((r.lim z).mul_const _)
  have j : Integrable Z := (lintegral_ofReal_ne_top_iff_integrable (m k).aestronglyMeasurable nz).mp
    (le.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal j nz, ENNReal.ofReal_le_ofReal_iff cn] at le
  rw [eq] at j le
  have jy : Integrable Y := by simpa using j.sub i
  rw [integral_add' i jy] at le
  unfold X at le
  rw [integral_const_mul,integral_add hx hy,integral_const_mul,integral_const_mul] at le
  exact ⟨jy,le⟩

variable {u v : ℝ}

omit [Gigs O] [S.Affine] in
private theorem room (hk : k.Phase S.F) (hu : 0 < u) (hv : 0 < v)
    (h : S.E k < u*v) {τ : ℝ} (hτ : 0 < τ) :
    0 < cod (S.tri (τ*(k.nu+v)) (τ*(k.mu+u)) (τ • k)) := by
  refine lt_of_lt_of_le ?_ (S.cod_tri_lower (hk.smul hτ.le) ?_ ?_)
  · rw [Profile.nu_smul,Profile.mu_smul,S.E_scale hk hτ.le]
    linear_combination τ^2 * h
  · rw [Profile.nu_smul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv.le) hτ.le
  · rw [Profile.mu_smul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu.le) hτ.le

theorem bound (hk : k.Phase S.F) (hu : 0 < u) (hv : 0 < v)
    (h : S.E k < u*v) :
    Integrable (fun z => k z * S.E (combine z P.f P.g)) ∧
      ∫ z, k z * S.E (combine z P.f P.g) ≤
        P.c * (P.x*u+P.y*v) + (k.mu+u)*S.E P.f + (k.nu+v)*S.E P.g := by
  rw [← add_le_add_iff_left (P.c*(P.x*k.mu+P.y*k.nu))]
  apply P.lower hk
  refine Eventually.frequently ?_
  have t (c : ℝ) : Tendsto (fun τ => τ*c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    nth_rw 3 [← zero_mul c]
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const c
  filter_upwards [self_mem_nhdsWithin,
    (t (k.nu+v)).eventually (gt_mem_nhds P.hx),
    (t (k.mu+u)).eventually (gt_mem_nhds P.hy)] with τ (hτ : 0 < τ) hx hy
  have hd := mul_pos hτ (add_pos_of_nonneg_of_pos hk.nu_nonneg hv)
  have he := mul_pos hτ (add_pos_of_nonneg_of_pos hk.mu_nonneg hu)
  rw [div_le_iff₀ hτ]
  linear_combination P.upper (hk.smul hτ.le) hd he hx hy (room hk hu hv h hτ) +
    mul_nonneg P.c_nn (mul_pos hd he).le

end Patch

private theorem bound (hf : f.Phase S.F) (hg : g.Phase S.F) (hk : k.Phase S.F)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : S.E k < u*v) :
    Integrable (fun z => k z * S.E (combine z f g)) ∧
      ∫ z, k z * S.E (combine z f g) ≤ (k.mu+u)*S.E f + (k.nu+v)*S.E g := by
  have b {x : ℝ} (hx : 0 < x) := Patch.bound ⟨f,g,hf,hg,x,x,hx,hx⟩ hk hu hv h
  simp only [Patch.c] at b
  refine ⟨(b one_pos).1,?_⟩
  have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t := (((t.mul_const u).add (t.mul_const v)).const_mul (f.nu+g.nu)).add_const
    ((k.mu+u)*S.E f) |>.add_const ((k.nu+v)*S.E g)
  rw [zero_mul,zero_mul,zero_add,mul_zero,zero_add] at t
  exact ge_of_tendsto t (Eventually.mono self_mem_nhdsWithin fun _ h => (b h).2)

/-- Optimizing at fixed product. -/
private theorem optimize {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : ∀ (u v : ℝ), 0 < u → 0 < v → u*v = c → r ≤ u*a + v*b) :
    r ≤ 2 * Real.sqrt (a*b*c) := by
  have z (d) : Tendsto (fun x : ℝ => x*d) (𝓝[>] 0) (𝓝 0) := by
    nth_rw 3 [← zero_mul d]
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const d
  rcases ha.eq_or_lt with e|p
  · rw [← e,zero_mul,zero_mul,Real.sqrt_zero,mul_zero]
    refine ge_of_tendsto (z b) ?_
    filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    simpa [← e] using h _ v (div_pos hc hv) hv (div_mul_cancel₀ _ hv.ne')
  rcases hb.eq_or_lt with e|q
  · rw [← e,mul_zero,zero_mul,Real.sqrt_zero,mul_zero]
    refine ge_of_tendsto (z a) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simpa [← e] using h u _ hu (div_pos hc hu) (mul_div_cancel₀ _ hu.ne')
  have t := Real.sqrt_pos.mpr (mul_pos (mul_pos p q) hc)
  have hh := h _ _ (div_pos t p) (div_pos t q) (by
    rw [div_mul_div_comm,← sq,Real.sq_sqrt (by positivity),
      mul_div_cancel_left₀ _ (mul_pos p q).ne'])
  rw [two_mul]
  rwa [div_mul_cancel₀ _ p.ne', div_mul_cancel₀ _ q.ne'] at hh

/-- Restriction inequality. -/
theorem restriction (hf : f.Phase S.F) (hg : g.Phase S.F) (hk : k.Phase S.F) :
    Integrable (fun z => k z * S.E (combine z f g)) ∧
      ∫ z, k z * S.E (combine z f g) ≤
        k.mu*S.E f + k.nu*S.E g + 2*Real.sqrt (S.E f*S.E g*S.E k) := by
  have p := S.E_nonneg hk
  constructor
  · exact (bound hf hg hk one_pos (p.trans_lt (lt_add_one _)) (by rw [one_mul]; exact lt_add_one _)).1
  rw [← sub_le_iff_le_add']
  have t : Tendsto id (𝓝[>] (S.E k)) (𝓝 (S.E k)) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ge_of_tendsto ((t.const_mul _).sqrt.const_mul 2) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : S.E k < c)
  refine optimize (S.E_nonneg hf) (S.E_nonneg hg) (p.trans_lt hc) ?_
  intro u v hu hv he
  linarith only [(bound hf hg hk hu hv (he.symm ▸ hc)).2]

end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
