module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# A criterion for continuous differentiability

A map of finite-dimensional real vector spaces is continuously differentiable on
an open set if at each point it respects smooth quadruples (`Quad.contDiffOn`).

There is also a version with parameters for joint continuity of the derivative.
Using a *single* infinitesimal scale in each quadruple can simplify the estimates
for this approach to the differentiability of a composition.

Indeed, the criterion already implies a local Lipschitz estimate. Also, at any
fixed infinitesimal increment, the increment of the function is determined modulo
little-o (of the size of that increment) just by that increment and the standard
part of the basepoint (in the single-function setting). So we can compare that
to that at a standard point of differentiability sufficiently close. This determines
the linear term in the asymptotics, using Rademacher's theorem to find a cluster
point of derivatives nearby.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

set_option autoImplicit false

open Filter Topology SmoothBranching.Ultra

variable {S E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Preservation of smooth quadruples above `x`, uniformly in a parameter
which is constant across each secant but may differ between secants. -/
@[expose] public def Regular (L : Filter S) (f : S → E → F) (x : E) : Prop :=
  ∀ (θ : Quad) (q : Hy (Four → E)), θ.Smooth q → limit q = x →
    ∀ s : Hy (Bool → S), (∀ i, Near L (s i)) →
      θ.Smooth (fun a => f (s a.1) (q a))

namespace Regular
variable {L : Filter S} {f : S → E → F} {x : E} {s : S}

public lemma tendsto [L.IsCountablyGenerated] (h : Regular L f x) (hs : pure s ≤ L) :
    Tendsto (fun p => f p.1 p.2) (L ×ˢ 𝓝 x) (𝓝 (f s x)) := by
  obtain ⟨e, he⟩ := exists_near (𝓝[>] (0 : ℝ))
  let θ : Quad := ⟨e, he.mem_of_within, near_zero_iff.mp he.of_within⟩
  refine tendsto_iff_near.mpr fun z hz => ?_
  let q : Hy (Four → E) := fun a => if a.1 then z.2 else x
  have hq (a) : Near (𝓝 x) (q a) := by
    rcases a with ⟨_ | _, _⟩
    · exact .const _
    · exact hz.tendsto.snd
  have hqs : θ.Smooth q := .of_trivial hq (fun _ => .of_forall rfl)
  have hout := h θ q hqs (limit_eq_of_near (hq _)) (fun i => if i then z.1 else s) (by
    rintro (_ | _)
    · exact tendsto_const_pure.mono_right hs
    · exact hz.tendsto.fst)
  rw [← (hout.near (false, false)).eq_of_const (b := f s x) (.of_forall rfl)]
  exact hout.near (true, false)

variable [FiniteDimensional ℝ E]

-- Compare any increment with one at the base parameter, after translation.

private lemma compare (h : Regular L f x) (hs : pure s ≤ L)
    {u : Hy S} (hu : Near L u)
    {y z a : Hy E} (hy : Near (𝓝 x) y) (hz : Near (𝓝 x) z) (ha : Near (𝓝 x) a) :
    ‖f u y - f u z‖ ≲ ‖y - z‖ ∧
      ∀ δ : ℝ, 0 < δ →
        Ev (‖f u y - f u z - (f s (a + (y - z)) - f s a)‖ ≤ δ * ‖y - z‖) := by
  by_cases he : Ev (y = z)
  · refine ⟨⟨1, one_pos, ?_⟩, fun _ _ => ?_⟩ <;>
      filter_upwards [he] with _ he <;> simp [he]
  have hstep : Near (𝓝 (0 : E)) (y - z) := by simpa using hy.sub hz
  let θ : Quad := {
    ε := ‖y - z‖
    pos := by simpa [sub_eq_zero] using ev_not.mpr he
    small := near_zero_iff.mp (by simpa using hstep.norm) }
  let q : Hy (Four → E) := fun b =>
    if b.1 then (if b.2 then y else z)
    else (if b.2 then a + (y - z) else a)
  have hq (b) : Near (𝓝 x) (q b) := by
    rcases b with ⟨_ | _, _ | _⟩
    · exact ha
    · simpa [q] using ha.add hstep
    · exact hz
    · exact hy
  obtain ⟨v, hv⟩ := exists_near_of_norm_le
    (x := θ.ε⁻¹ • (y - z)) (C := 1) (by
      filter_upwards [θ.pos] with _ hpos
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])
  have hqs : θ.Smooth q := .of_near (v := v) hq (by
    rintro (_ | _)
    · simpa [slope, q]
    · exact hv)
  let out : Hy (Four → F) := fun b => f (if b.1 then u else s) (q b)
  have hout : θ.Smooth out :=
    h θ q hqs (limit_eq_of_near (hq _)) (fun i => if i then u else s) (by
      rintro (_ | _)
      · exact tendsto_const_pure.mono_right hs
      · exact hu)
  refine ⟨hout.rate true, fun δ hδ => ?_⟩
  have err := ((hout.secant true).sub (hout.secant false)).norm
  rw [hout.sec_const true false, sub_self, norm_zero] at err
  filter_upwards [err.ev_lt (.const _) hδ, θ.pos] with _ hk hpos
  rw [slope, slope, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_lt_iff₀ hpos, mul_comm _ δ] at hk
  exact hk.le

private lemma lip (h : Regular L f x) (hs : pure s ≤ L) :
    ∃ C, ∃ D ∈ 𝓝 x, LipschitzOnWith C (f s) D := by
  have ho : (fun p : E × E => ‖f s p.1 - f s p.2‖) =O[𝓝 (x, x)]
      (fun p : E × E => ‖p.1 - p.2‖) :=
    isBigO_iff_bound.mpr fun _ hp =>
      (h.compare hs (tendsto_const_pure.mono_right hs) hp.fst hp.snd (.const _)).1
  obtain ⟨C, hC, ho⟩ := Asymptotics.isBigO_iff'.mp ho
  simp only [norm_norm] at ho
  simp only [← dist_eq_norm_sub, nhds_prod_eq] at ho
  obtain ⟨D, hD, hl⟩ := (eventually_prod_self_iff
    (r := fun y z => dist (f s y) (f s z) ≤ C * dist y z)).mp ho
  exact ⟨⟨C, hC.le⟩, D, hD, LipschitzOnWith.of_dist_le_mul hl⟩

variable [FiniteDimensional ℝ F]

open MeasureTheory in
private lemma cluster (h : Regular L f x) (hs : pure s ≤ L) :
    ∃ d : E →L[ℝ] F, ∀ D ∈ 𝓝 x, ∀ δ : ℝ, 0 < δ →
      ∃ a ∈ D, DifferentiableAt ℝ (f s) a ∧ ‖fderiv ℝ (f s) a - d‖ < δ := by
  obtain ⟨C, D, hD, hl⟩ := h.lip hs
  borelize E
  let T := {a | a ∈ D → DifferentiableWithinAt ℝ (f s) D a}
  have ht : Dense T := Measure.dense_of_ae (μ := Measure.addHaar)
    hl.ae_differentiableWithinAt_of_mem
  have : (𝓝[T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (ht x)
  obtain ⟨a, ha⟩ := exists_near (𝓝[T] x)
  have hm : Ev (D ∈ 𝓝 a) := ha.of_within.ev (eventually_eventually_nhds.mpr hD)
  have hdiff : Ev (DifferentiableAt ℝ (f s) a) := by
    filter_upwards [hm, ha.mem_of_within] with _ hm ht
    exact (ht (mem_of_mem_nhds hm)).differentiableAt hm
  obtain ⟨d, hd⟩ := exists_near_of_norm_le (x := fderiv ℝ (f s) a) (C := C) (by
    filter_upwards [hm, hdiff] with _ hm hd
    exact hd.hasFDerivAt.le_of_lipschitzOn hm hl)
  refine ⟨d, fun D hD δ hδ => ?_⟩
  apply ev_const.mp
  filter_upwards [ha.of_within.mem hD, hdiff, hd.mem (Metric.ball_mem_nhds _ hδ)]
    with _ h1 h2 h3
  exact ⟨_, h1, h2, by rwa [← dist_eq_norm_sub]⟩

omit [FiniteDimensional ℝ F] in
private lemma estimate (h : Regular L f x) (hs : pure s ≤ L) {d : E →L[ℝ] F}
    (hd : ∀ D ∈ 𝓝 x, ∀ δ : ℝ, 0 < δ →
      ∃ a ∈ D, DifferentiableAt ℝ (f s) a ∧ ‖fderiv ℝ (f s) a - d‖ < δ)
    {u : Hy S} (hu : Near L u)
    {y z : Hy E} (hy : Near (𝓝 x) y) (hz : Near (𝓝 x) z) {c : ℝ} (hc : 0 < c) :
    Ev (‖f u y - f u z - d (y - z)‖ ≤ c * ‖y - z‖) := by
  have hδ : 0 < c / 3 := by positivity
  -- Comparison works for *all* translated increments at nearby points.
  obtain ⟨D, hD, cmp⟩ := exists_set_of_near (l := 𝓝 x)
    (fun a => ‖f u y - f u z - (f s (a + (y - z)) - f s a)‖ ≤ c / 3 * ‖y - z‖)
    (fun _ ha => (h.compare hs hu hy hz ha).2 _ hδ)
  -- So use a translated increment at a standard point of differentiability.
  obtain ⟨a, ha, hf, he⟩ := hd D hD _ hδ
  have ta : Near (𝓝 a) (a + (y - z)) := by simpa using (Near.const a).add (hy.sub hz)
  filter_upwards [cmp, ta.ev (hf.hasFDerivAt.isLittleO.def hδ)] with _ h₁ h₂
  rw [add_sub_cancel_left] at h₂
  have h₃ := (fderiv ℝ (f s) a - d).le_of_opNorm_le he.le (y - z)
  rw [← dist_eq_norm_sub]
  apply (dist_triangle4 _ (f s (a + (y - z)) - f s a) (fderiv ℝ (f s) a (y - z)) _).trans
  simp only [dist_eq_norm_sub]
  exact (add_le_add (add_le_add (h₁ a ha) h₂) h₃).trans (by apply le_of_eq; ring)

public lemma hasStrict (h : Regular L f x) (hs : pure s ≤ L) :
    HasStrictFDerivAt (f s) (fderiv ℝ (f s) x) x := by
  obtain ⟨d, hd⟩ := h.cluster hs
  have hf : HasStrictFDerivAt (f s) d x :=
    hasStrictFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun _ hc =>
      eventually_iff_near.mpr fun _ hp =>
        h.estimate hs hd (tendsto_const_pure.mono_right hs) hp.fst hp.snd hc)
  rwa [hf.hasFDerivAt.fderiv]

public lemma tendsto_fderiv [L.IsCountablyGenerated] (h : Regular L f x) (hs : pure s ≤ L)
    (hD : ∀ᶠ p in L ×ˢ 𝓝 x, DifferentiableAt ℝ (f p.1) p.2) :
    Tendsto (fun p => fderiv ℝ (f p.1) p.2) (L ×ˢ 𝓝 x) (𝓝 (fderiv ℝ (f s) x)) := by
  let d := fderiv ℝ (f s) x
  refine Metric.tendsto_nhds.mpr fun c hc => ?_
  have he : ∀ᶠ p in L ×ˢ 𝓝 (x, x),
      ‖f p.1 p.2.1 - f p.1 p.2.2 - d (p.2.1 - p.2.2)‖ ≤ c / 2 * ‖p.2.1 - p.2.2‖ := by
    refine eventually_iff_near.mpr fun p hp => ?_
    have hp' : Near (𝓝 (x, x)) p.2 := hp.tendsto.snd
    exact h.estimate hs (d := d)
      (fun _ hn _ hδ => ⟨x, mem_of_mem_nhds hn,
        (h.hasStrict hs).hasFDerivAt.differentiableAt, by simpa [d]⟩)
      hp.tendsto.fst hp'.fst hp'.snd (half_pos hc)
  rw [nhds_prod_eq] at he
  obtain ⟨T, hT, _, hw, he⟩ := mem_prod_iff.mp he
  obtain ⟨D, hn, hsub⟩ := mem_prod_same_iff.mp hw
  filter_upwards [hD, prod_mem_prod hT (eventually_eventually_nhds.mpr hn)] with p hp hmem
  have happ : ApproximatesLinearOn (f p.1) d D ⟨c / 2, (half_pos hc).le⟩ :=
    fun y hy z hz => he (a := (p.1, y, z)) ⟨hmem.1, hsub ⟨hy, hz⟩⟩
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt ((hp.hasFDerivAt.sub d.hasFDerivAt).le_of_lipschitzOn hmem.2
    happ.lipschitzOnWith) (half_lt_self hc)

end Regular

/-- A quadruple criterion for C¹ regularity. -/
public lemma contDiffOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {D : Set E} (hD : IsOpen D) {f : E → F}
    (h : ∀ (θ : Quad) (q : Hy (Four → E)), θ.Smooth q → limit q ∈ D →
      θ.Smooth (fun a => f (q a))) :
    ContDiffOn ℝ 1 f D := by
  have hr (x) (hx : x ∈ D) : Regular (pure ()) (fun _ => f) x :=
    fun θ q hq he _ _ => h θ q hq (he ▸ hx)
  have hd (x) (hx : x ∈ D) : DifferentiableAt ℝ f x :=
    ((hr x hx).hasStrict le_rfl).hasFDerivAt.differentiableAt
  rw [← zero_add 1, contDiffOn_succ_iff_fderiv_of_isOpen hD, contDiffOn_zero]
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, fun x hx => ?_⟩
  apply ContinuousAt.continuousWithinAt
  have ht := (hr x hx).tendsto_fderiv le_rfl (by
    filter_upwards [prod_mem_prod univ_mem (hD.mem_nhds hx)] with _ hp using hd _ hp.2)
  exact ht.comp (tendsto_const_pure.prodMk tendsto_id)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad
