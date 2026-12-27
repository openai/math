module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Pair

/-! # Variation against a W map

Pairwise interpolation plus minimality on one side for J (W competitor)
and near-minimality on the other for proximal cost (trial sequence).
After integration by parts send the amount of interpolation down like `2^-n`,
passing to a.e. limit on both sides. We obtain the weak Laplacian inequality

```
time * Δs ≥ jac * (s + d(f,x)^2 - d(f,g)^2).
```

Here g is the W competitor, x the measurable limit of the trial,
s their squared distance. This is on sufficiently small cells in pane
coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

open scoped Laplacian ContDiff

structure Test (k : Set ℂ) (φ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  nonneg : ∀ z, 0 ≤ φ z
  supp : tsupport φ ⊆ interior k

variable {k : Set ℂ} {φ : ℂ → ℝ}

lemma Test.lip (h : Test k φ) (z) : LipAt φ z :=
  (h.smooth.of_le (by decide : (1:ℕ∞ω) ≤ 2)).contDiffAt.lipAt

lemma Test.zero (h : Test k φ) {z} (hz : z ∉ interior k) : φ =ᶠ[𝓝 z] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun he ↦ hz (h.supp he))

lemma lap_cont {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  have hd v : Continuous (Dv v (Dv v f)) :=
    continuous_iff_continuousAt.mpr (fun _ ↦ (Dv_contDiffAt
      (Dv_contDiffAt hf.contDiffAt v (m:=1) le_rfl) v (m:=0) le_rfl).continuousAt)
  exact ( (hd 1).add (hd Complex.I) ).congr (fun _ ↦ (laplacian_Dv hf.contDiffAt).symm)

lemma Test.smul (h : Test k φ) {δ : ℝ} (hδ : 0 ≤ δ) : Test k (δ • φ) where
  smooth := contDiff_const.mul h.smooth
  nonneg z := mul_nonneg hδ (h.nonneg z)
  supp := tsupport_mul_subset_right.trans h.supp

private lemma density_gap {d : ℂ → ℝ} {z}
    (hd : DifferentiableAt ℝ d z) (hφ : DifferentiableAt ℝ φ z) (h : φ z ∈ Icc 0 1) :
    dirDensity (fun w ↦ (1 - 2 * φ w) * d w) z - dirDensity d z ≤
      -gradDot φ (fun w ↦ (1 - 2 * φ w) * d w ^ 2) z := by
  have ha := (hφ.hasFDerivAt.const_mul 2).const_sub 1
  rw [dirDensity_scalar (ha.fun_mul hd.hasFDerivAt),dirDensity_scalar hd.hasFDerivAt]
  unfold gradDot Dv
  simp_rw [sq (d _)]
  rw [(ha.fun_mul (hd.hasFDerivAt.fun_mul hd.hasFDerivAt)).fderiv]
  simp
  have := h.1
  have := sub_nonneg.mpr h.2
  linear_combination 2 * φ z * (1 - φ z) * sq_nonneg (fderiv ℝ d z 1) +
    2 * φ z * (1 - φ z) * sq_nonneg (fderiv ℝ d z Complex.I)

lemma scalar_gap {d : ℂ → ℝ} (hk : IsCompact k)
    (hd : ∀ z ∈ k, LipAt d z) (hφ : Test k φ) (h : ∀ z, φ z ≤ 1) :
    ((dir ℝ).mass (fun z ↦ (1 - 2 * φ z) * d z)).real k - ((dir ℝ).mass d).real k ≤
      ∫ z in k, (1 - 2 * φ z) * d z ^ 2 * Δ φ z := by
  have ha z := (lipAt_const (y:=(1:ℝ))).sub ((lipAt_const (y:=2)).mul (hφ.lip z))
  have hb z (hz : z ∈ k) : LipAt (fun w ↦ (1 - 2 * φ w) * d w) z := (ha z).mul (hd z hz)
  have hc z (hz : z ∈ k) : LipAt (fun w ↦ (1 - 2 * φ w) * d w ^ 2) z := by
    simp only [sq]
    exact (ha z).mul ((hd z hz).mul (hd z hz))
  have hi {f : ℂ → ℝ} (hf : ∀ z ∈ k, LipAt f z) :=
    (integrable_dirDensity hk.measurableSet hf (dir_mass_lt_top hk
      (fun z hz ↦ (hf z hz).niceAt))).integrable
  have he := integral_gradDot hk (fun _ _ ↦ hφ.smooth.contDiffAt) hc
    (fun _ hz ↦ .inl (hφ.zero hz.2))
  rw [dir_mass_real hk.measurableSet hb,dir_mass_real hk.measurableSet hd,
    ← integral_sub (hi hb) (hi hd), ← neg_neg (∫ z in k, _ * Δ φ z), ← he,
    ← integral_neg]
  refine integral_mono_ae ((hi hb).sub (hi hd))
    (integrable_gradDot hk (fun z _ ↦ hφ.lip z) hc).integrable.neg ?_
  filter_upwards [ae_restrict_of_ae (ae_diff d), ae_restrict_mem hk.measurableSet]
    with z hdiff hz
  exact density_gap (hdiff (hd z hz)) (hφ.smooth.differentiable (by decide) z)
    ⟨hφ.nonneg z,h z⟩

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {u : Box X} {r : ℝ} {p : ℍ} {g : ℂ → X}

structure Rival (u : Box X) (g : ℂ → X) : Prop where
  field : W.IsDisk g
  nice : ∀ z ∈ W.inner, NiceAt g z
  bound : ∀ z ∈ W.disk, dist (g z) u.o ≤ u.B

lemma primitive_gap (e : Primitive X) (hk : IsCompact k)
    {x : ℂ → X} (hx : ∀ z ∈ k, NiceAt x z)
    (hg : ∀ z ∈ k, NiceAt g z) (hw : W.On g k)
    (hφ : Test k φ) (h : ∀ z, φ z ≤ 1) :
    2 * ((e.mass (fun z ↦ mix (φ z) (x z) (g z))).real k - (e.mass x).real k) ≤
      ∫ z in k, (1 - 2 * φ z) * dist (x z) (g z) ^ 2 * Δ φ z := by
  have he z (hz : z ∉ k) : φ z = 0 :=
    (hφ.zero (fun hi ↦ hz (interior_subset hi))).eq_of_nhds
  have ht z (_ : z ∈ k) := (hφ.lip z).niceAt
  have hm := e.min_real hk hg (fun z hz ↦ (ht z hz).mix (hg z hz) (hx z hz))
    (fun z hz ↦ by rw [he z hz,mix_zero]) hw
  have hp := e.pair hk hx hg ht (fun z ↦ ⟨hφ.nonneg z,h z⟩) he
  linear_combination 2 * hp + 2 * hm +
    scalar_gap hk (fun z hz ↦ ((hx z hz).dist (hg z hz)).lipAt) hφ h

lemma variation_raw (hk : Cell r p k) (t : Trial u) (n : ℕ)
    (hg : Rival u g) (hφ : Test k φ) (h : ∀ z, φ z ≤ 1) :
    let x := t.seq n ∘ pane r p
    let f := u.f ∘ pane r p
    (∫ z in k, φ z * (jac r z * ((1 - φ z) * dist (x z) (g z)^2 +
      dist (f z) (x z)^2 - dist (f z) (g z)^2))) ≤
      time * (∫ z in k, (1 - 2 * φ z) * dist (x z) (g z)^2 * Δ φ z) +
        slack n * u.K.index := by
  intro x f
  let a z := mix (φ z) (x z) (g z)
  let e := W.radial u.o
  have ht z : φ z ∈ Icc 0 1 := ⟨hφ.nonneg z,h z⟩
  have hx := hk.nice (t.ok n)
  have hg' z (hz : z ∈ k) := hg.nice z (hk.inner hz)
  have ha z (hz : z ∈ k) : NiceAt a z :=
    (hφ.lip z).niceAt.mix (hx z hz) (hg' z hz)
  have hp := primitive_gap e hk.compact hx hg' (fun z hz ↦ hg.field.on z (hk.inner hz)) hφ h
  have hm := hk.minimality t n ha (fun z hz ↦ closed_mix (ht z) ((t.ok n).bound _)
    (hg.bound z (hk.disk hz))) (fun z hz ↦ by
      have he : φ z = 0 := (hφ.zero (fun hi ↦ hz (interior_subset hi))).eq_of_nhds
      simp only [a,he,mix_zero,x]) e
  rw [coeff,mul_comm 2 time,mul_assoc] at hm
  refine le_trans ?_ (hm.trans (add_le_add (mul_le_mul_of_nonneg_left hp time_pos.le) le_rfl))
  have cf : ContinuousOn f k := hk.cont u.ok
  have cx : ContinuousOn x k := hk.cont (t.ok n)
  have cg := hg.field.continuousOn.mono hk.disk
  have ca : ContinuousOn a k := fun z hz ↦ (ha z hz).continuousAt.continuousWithinAt
  have ct := hφ.smooth.continuous.continuousOn (s:=k)
  have cj := jac_cont.mono hk.dom
  apply integral_mono
  · exact (ct.mul (cj.mul ((((continuousOn_const.sub ct).mul
      ((dist_on cx cg).pow 2)).add ((dist_on cf cx).pow 2)).sub
        ((dist_on cf cg).pow 2)))).integrableOn_compact hk.compact
  · exact (cj.mul (((dist_on cf cx).pow 2).sub ((dist_on cf ca).pow 2))).integrableOn_compact hk.compact
  · intro z
    change _ ≤ jac r z * (dist (f z) (x z)^2 - dist (f z) (mix (φ z) (x z) (g z))^2)
    have hj := jac_nonneg r z
    linear_combination jac r z * dist_mix_sq_le (ht z) (f z) (x z) (g z)


/-- Uniformly bounded, continuous approximants with a.e. limit. -/
structure Tracks (k : Set ℂ) (F : ℕ → ℂ → ℝ) (f : ℂ → ℝ) : Prop where
  cont : ∀ n, ContinuousOn (F n) k
  bound : ∃ B ≥ 0, ∀ n z, z ∈ k → |F n z| ≤ B
  tends : ∀ᵐ z ∂volume.restrict k, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z))

namespace Tracks
variable {F G : ℕ → ℂ → ℝ} {a b : ℂ → ℝ}

lemma add (hf : Tracks k F a) (hg : Tracks k G b) :
    Tracks k (fun n z ↦ F n z + G n z) (fun z ↦ a z + b z) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  obtain ⟨D,hD,h'⟩ := hg.bound
  refine ⟨fun n ↦ (hf.cont n).add (hg.cont n), ⟨_,add_nonneg hC hD,fun n z hz ↦
    (abs_add_le ..).trans (add_le_add (h n z hz) (h' n z hz))⟩,?_⟩
  filter_upwards [hf.tends,hg.tends] with z hz hz' using hz.add hz'

lemma mul (hf : Tracks k F a) (hg : Tracks k G b) :
    Tracks k (fun n z ↦ F n z * G n z) (fun z ↦ a z * b z) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  obtain ⟨D,hD,h'⟩ := hg.bound
  refine ⟨fun n ↦ (hf.cont n).mul (hg.cont n), ⟨_,mul_nonneg hC hD,fun n z hz ↦
    (abs_mul ..).trans_le (mul_le_mul (h n z hz) (h' n z hz) (abs_nonneg _) hC)⟩,?_⟩
  filter_upwards [hf.tends,hg.tends] with z hz hz' using hz.mul hz'

lemma const (c : ℝ) : Tracks k (fun _ _ ↦ c) (fun _ ↦ c) :=
  ⟨fun _ ↦ continuousOn_const, ⟨_,abs_nonneg _,fun _ _ _ ↦ le_rfl⟩,
    .of_forall fun _ ↦ tendsto_const_nhds⟩

lemma sub (hf : Tracks k F a) (hg : Tracks k G b) :
    Tracks k (fun n z ↦ F n z - G n z) (fun z ↦ a z - b z) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

lemma fixed (hk : IsCompact k) (ha : ContinuousOn a k) : Tracks k (fun _ ↦ a) a := by
  obtain ⟨B,h⟩ := hk.exists_bound_of_continuousOn ha
  exact ⟨fun _ ↦ ha,⟨max B 0,le_max_right ..,fun _ _ hz ↦ (h _ hz).trans (le_max_left ..)⟩,
    .of_forall fun _ ↦ tendsto_const_nhds⟩

lemma integral (hf : Tracks k F a) (hk : IsCompact k) :
    Tendsto (fun n ↦ ∫ z in k, F n z) atTop (𝓝 (∫ z in k, a z)) := by
  obtain ⟨B,_,h⟩ := hf.bound
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun n ↦ (hf.cont n).aestronglyMeasurable hk.measurableSet)
    (integrableOn_const hk.measure_lt_top.ne) (fun n ↦ ?_) hf.tends
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz using h n z hz

lemma integrable (hf : Tracks k F a) (hk : IsCompact k) : IntegrableOn a k := by
  obtain ⟨B,_,h⟩ := hf.bound
  refine (integrableOn_const hk.measure_lt_top.ne (C:=B)).integrable.mono'
    (aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hf.cont n).aestronglyMeasurable hk.measurableSet)
      hf.tends) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet,hf.tends] with z hz ht
  exact le_of_tendsto' ht.norm (fun n ↦ h n z hz)

lemma dist2 (hk : Cell r p k) (t : Trial u)
    (hc : ContinuousOn g k) (hb : ∀ z ∈ k, dist (g z) u.o ≤ u.B) :
    Tracks k (fun n z ↦ dist (t.seq n (pane r p z)) (g z)^2)
      (fun z ↦ dist (t.x (pane r p z)) (g z)^2) := by
  refine ⟨fun n ↦ (dist_on (hk.cont (t.ok n)) hc).pow 2,
    ⟨(2*u.B)^2,sq_nonneg _,fun n z hz ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (u.diam ((t.ok n).bound _) (hb z hz)) _⟩,?_⟩
  rw [ae_restrict_iff' hk.meas]
  filter_upwards [(pane_ae hk.tiny p hk.dom (fun q ↦ Tendsto (fun n ↦ t.seq n q)
    atTop (𝓝 (t.x q)))).mp (t.tendsto.mono fun _ ht _ ↦ ht)] with z ht hz
  exact ((ht hz).dist tendsto_const_nhds).pow 2

end Tracks

/-- Distributional inequality on a cell. Stated with any lower bound q
for ease of application. -/
lemma variation (hk : Cell r p k) (t : Trial u) (hg : Rival u g) (hφ : Test k φ)
    (q : ℂ → ℝ) (hi : IntegrableOn (fun z ↦ φ z * q z) k)
    (hq : ∀ z ∈ k, time * q z ≤
      jac r z * (dist (t.x (pane r p z)) (g z)^2 +
        dist (u.f (pane r p z)) (t.x (pane r p z))^2 - dist (u.f (pane r p z)) (g z)^2)) :
    (∫ z in k, φ z * q z) ≤
      ∫ z in k, dist (t.x (pane r p z)) (g z)^2 * Δ φ z := by
  let f := u.f ∘ pane r p
  let d (n : ℕ) := (1/2:ℝ)^n
  have hd n : 0 < d n := by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd' : Tracks k (fun n _ ↦ d n) (fun _ ↦ 0) :=
    ⟨fun _ ↦ continuousOn_const,⟨1,by norm_num,fun n _ _ ↦
      (abs_of_pos (hd n)).trans_le (pow_le_one₀ (by norm_num) (by norm_num))⟩,
      .of_forall fun _ ↦ ht⟩
  have cg := hg.field.continuousOn.mono hk.disk
  have hxg := Tracks.dist2 hk t cg (fun z hz ↦ hg.bound z (hk.disk hz))
  have cfg := Tracks.fixed hk.compact ((dist_on (hk.cont u.ok) cg).pow 2)
  have cfx : Tracks k (fun n z ↦ dist (f z) (t.seq n (pane r p z))^2)
      (fun z ↦ dist (f z) (t.x (pane r p z))^2) := by
    simp only [dist_comm (f _)]
    exact Tracks.dist2 hk t (hk.cont u.ok) (fun _ _ ↦ u.bound _)
  have cj := Tracks.fixed hk.compact (jac_cont.mono hk.dom)
  have ct := Tracks.fixed hk.compact hφ.smooth.continuous.continuousOn
  have cl := ct.mul (cj.mul (((((Tracks.const 1).sub (hd'.mul ct)).mul hxg).add cfx).sub cfg))
  have cr := (((Tracks.const 1).sub ((Tracks.const 2).mul (hd'.mul ct))).mul hxg).mul
    (Tracks.fixed hk.compact (lap_cont hφ.smooth).continuousOn)
  simp only [Function.comp_apply,Pi.pow_apply,zero_mul,mul_zero,sub_zero,one_mul] at cl cr
  apply le_of_mul_le_mul_right _ time_pos
  rw [mul_comm _ time,mul_comm (∫ z in k, _ * Δ φ z)]
  rw [← integral_const_mul]
  refine le_trans (integral_mono_ae (hi.integrable.const_mul _) (cl.integrable hk.compact) ?_)
    (le_of_tendsto_of_tendsto (cl.integral hk.compact)
      (show Tendsto _ _ _ from by
        rw [← add_zero (time * _)]
        exact ((cr.integral hk.compact).const_mul time).add
          (show Tendsto (fun n ↦ d n * u.K.index) _ _ from by simpa using ht.mul_const _))
      ?_)
  · filter_upwards [ae_restrict_mem hk.meas] with z hz
    rw [mul_left_comm time]
    exact mul_le_mul_of_nonneg_left (hq z hz) (hφ.nonneg z)
  · obtain ⟨C,hC⟩ := hk.compact.exists_bound_of_continuousOn hφ.smooth.continuous.continuousOn
    filter_upwards [(ht.mul_const C).eventually (ge_mem_nhds (by simp : 0*C < 1))] with n hn
    have he z : d n * φ z ≤ 1 := by
      by_cases hz : z ∈ interior k
      · exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _ (interior_subset hz)))
          (hd n).le).trans hn
      · simp [(hφ.zero hz).eq_of_nhds]
    have h := variation_raw hk t n hg (hφ.smul (hd n).le) he
    have hs : slack n = d n * d n := by unfold slack d; rw [← mul_pow]; norm_num
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,
      InnerProductSpace.laplacian_smul _ hφ.smooth.contDiffAt, hs] at h
    apply le_of_mul_le_mul_left _ (hd n)
    rw [mul_add,mul_left_comm _ time,← integral_const_mul,← integral_const_mul]
    simp_rw [← mul_assoc (d n) (φ _), mul_comm (d n) (_ * Δ φ _),
      mul_assoc _ (Δ φ _) (d n),mul_comm (Δ φ _) (d n),← mul_assoc (d n) (d n)]
    exact h

end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
