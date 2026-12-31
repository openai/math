module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Stability of the tangent tests

Elementary rules such as downgrading precision. Stability with the loss
of a unit of precision; we show this for the through-cut comparison, and
for the waveform test.

Loss is convenient here: even with strict pointwise bounds, there's a jump
in which chart to use (stereographic choice), so we assume bounds with margin.
For through-cut the loss also lets us start a little earlier in retarded
time, to cover directions at which the final cut is close to the starting time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology Matrix.Norms.Elementwise ContDiff

/-! ## Elementary rules -/

theorem tol_pos (k : ℕ) : 0 < tol k := by
  unfold tol
  positivity

theorem tol_strictAnti : StrictAnti tol :=
  fun _ _ h => inv_strictAnti₀ (by positivity) (by gcongr)

theorem tendsto_tol : Tendsto tol atTop (𝓝 0) := by
  unfold tol
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

theorem exists_tol_lt {ε : ℝ} (h : 0 < ε) : ∃ k, tol k < ε :=
  (tendsto_tol.eventually (gt_mem_nhds h)).exists

theorem shiftTol_pos {m : ℝ} (hm : 0 < m) (k : ℕ) : 0 < shiftTol m k :=
  Real.rpow_pos_of_pos hm _

theorem shiftTol_antitone {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1) : Antitone (shiftTol m) :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_ge hm hm'
    (sub_le_sub_left (tol_strictAnti.antitone h) _)

section
variable {k l : ℕ} {ε δ : ℝ}

namespace JetClose
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f g f' g' : A → B} {x : A}

protected theorem refl (h : 0 < ε) : JetClose k ε f f x :=
  fun _ _ => by simpa only [sub_self, norm_zero]

protected theorem symm (h : JetClose k ε f g x) : JetClose k ε g f x :=
  fun j hj => by rw [norm_sub_rev]; exact h j hj

protected theorem trans (h : JetClose k ε f g x) (h' : JetClose k δ g g' x) :
    JetClose k (ε + δ) f g' x :=
  fun j hj => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add (h j hj) (h' j hj))

theorem mono (h : JetClose k ε f g x) (hl : l ≤ k) (hδ : ε ≤ δ) :
    JetClose l δ f g x :=
  fun j hj => (h j (hj.trans hl)).trans_le hδ

theorem congr (h : JetClose k ε f g x) (hf : f' =ᶠ[𝓝 x] f) (hg : g' =ᶠ[𝓝 x] g) :
    JetClose k ε f' g' x := by
  intro j hj
  rw [(hf.iteratedFDeriv ℝ j).self_of_nhds, (hg.iteratedFDeriv ℝ j).self_of_nhds]
  exact h j hj

theorem dist_lt (h : JetClose k ε f g x) : dist (f x) (g x) < ε := by
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← dist_eq_norm_sub,
    (continuousMultilinearCurryFin0 ℝ A B).symm.isometry.dist_eq] using h 0 (Nat.zero_le _)

end JetClose

namespace TraceClose
variable {f g f' g' : cyl → Mat 3 3} {q : cyl}

protected theorem refl (h : 0 < ε) : TraceClose k ε f f q := JetClose.refl h

protected theorem symm (h : TraceClose k ε f g q) : TraceClose k ε g f q := JetClose.symm h

protected theorem trans (h : TraceClose k ε f g q) (h' : TraceClose k δ g g' q) :
    TraceClose k (ε + δ) f g' q :=
  JetClose.trans h h'

theorem mono (h : TraceClose k ε f g q) (hl : l ≤ k) (hδ : ε ≤ δ) :
    TraceClose l δ f g q :=
  JetClose.mono h hl hδ

theorem congr (h : TraceClose k ε f g q) (hf : f' =ᶠ[𝓝 q] f) (hg : g' =ᶠ[𝓝 q] g) :
    TraceClose k ε f' g' q :=
  JetClose.congr h (cyl.inChart_congr hf (cyl.mem q)) (cyl.inChart_congr hg (cyl.mem q))

theorem dist_lt (h : TraceClose k ε f g q) : dist (f q) (g q) < ε := by
  rw [← cyl.inChart_center f q, ← cyl.inChart_center g q]
  exact JetClose.dist_lt h

end TraceClose

namespace ClockClose
variable {f g g' : sph 2 → ℝ}

protected theorem refl (h : 0 < ε) : ClockClose k ε f f := fun _ => JetClose.refl h

protected theorem symm (h : ClockClose k ε f g) : ClockClose k ε g f :=
  fun θ => (h θ).symm

protected theorem trans (h : ClockClose k ε f g) (h' : ClockClose k δ g g') :
    ClockClose k (ε + δ) f g' :=
  fun θ => (h θ).trans (h' θ)

theorem mono (h : ClockClose k ε f g) (hl : l ≤ k) (hδ : ε ≤ δ) :
    ClockClose l δ f g :=
  fun θ => (h θ).mono hl hδ

theorem dist_lt (h : ClockClose k ε f g) (θ) : dist (f θ) (g θ) < ε := by
  simpa only [Function.comp_apply, ((sph 2).chart θ).left_inv ((sph 2).mem θ)]
    using (h θ).dist_lt

end ClockClose

theorem Fits.mono {r : Scale} {O o : Offset} (h : Fits r O o k)
    (hm : 0 < r.m) (hm' : r.m ≤ 1) (hl : l ≤ k) :
    Fits r O o l :=
  ⟨h.ref, h.smooth, fun p => (h.sync p).mono hl (shiftTol_antitone hm hm' hl),
   fun p => (h.timing p).mono hl (tol_strictAnti.antitone hl)⟩

section
variable {m : ℝ} {p : Pol} {t : sph 2 → ℝ}

theorem continuous_stamp (h : Continuous t) : Continuous (stamp m p t) :=
  ((h.comp continuous_snd).add (continuous_const.mul continuous_fst)).prodMk continuous_snd

variable {U U' : Set cyl} {τ τ' f : cyl → Mat 3 3} {q : cyl}

theorem Pulse.mono (h : Pulse U τ m p t f k ε q) (hl : l ≤ k) (hδ : ε ≤ δ) :
    Pulse U τ m p t f l δ q :=
  ⟨h.1, h.2.mono hl hδ⟩

theorem Pulse.congr (h : Pulse U τ m p t f k ε q)
    (ht : Continuous t) (hm : stamp m p t q ∈ U')
    (hτ : τ' =ᶠ[𝓝 (stamp m p t q)] τ) :
    Pulse U' τ' m p t f k ε q := by
  refine ⟨hm, h.2.congr ?_ .rfl⟩
  exact (hτ.comp_tendsto (continuous_stamp ht).continuousAt).const_smul m

theorem Through.mono {last d : sph 2 → ℝ} {B : Set cyl} {K L : ℕ}
    (h : Through U τ m t last d B f K k) (hL : L ≤ K) (hl : l ≤ k) :
    Through U τ m t last d B f L l := by
  have he := tol_strictAnti.antitone hl
  refine ⟨h.deadline.mono hL he, ?_⟩
  intro q hq hq'
  obtain ⟨hqB, hp⟩ := h.pulse q ((neg_le_neg (Nat.cast_le.mpr hl)).trans hq) hq'
  exact ⟨hqB, hp.mono hL he⟩

theorem Experiment.Test.Pass.mono {E : Experiment} {a : E.Test} {o : Offset}
    (h : a.Pass U τ m o k) (hl : l ≤ k) : a.Pass U τ m o l :=
  fun q hq => (h q hq).mono hl (tol_strictAnti.antitone hl)

end

namespace Center
variable {X : Universe} {C : Center X} {r : Scale}

theorem Valid.mono {T : ℝ} (h : C.Valid k T) (hl : l ≤ k) : C.Valid l T :=
  ⟨h.toGood, (Nat.cast_le.mpr hl).trans_lt h.large,
    fun y hy he => (h.timing y hy he).trans_le (tol_strictAnti.antitone hl)⟩

theorem Hit.mono {d : Data} (h : C.Hit r d k) (hl : l ≤ k) : C.Hit r d l :=
  ⟨h.toValid.mono hl, fun x hx =>
    (h.close x (hx.trans (Nat.cast_le.mpr hl))).mono hl (tol_strictAnti.antitone hl)⟩

end Center

end

/-! ## Stability -/

/-- Stress convergence at q, formulated in the preferred chart at q. -/
def StressLimit {ι : Type} (k : ℕ∞ω) (l : Filter ι)
    (τ : ι → cyl → Mat 3 3) (τ₀ : cyl → Mat 3 3) (q : cyl) : Prop :=
  TendsCAt k l (fun i => cyl.inChart (τ i) (cyl.chart q)) (cyl.inChart τ₀ (cyl.chart q))
    (cyl.chart q q)

/-! ## Sampling in a fixed cylinder chart -/

theorem cd_stamp {k : ℕ∞ω} {m : ℝ} {p : Pol} {t : sph 2 → ℝ} (ht : Cd (sph 2) line k t) :
    Cd cyl cyl k (stamp m p t) := by
  have h : Cd (line ×ᵐ line) line k (fun z : ℝ × ℝ => z.1 + p.sign * m * z.2) :=
    (cd_iff_contDiff (line ×ᵐ line) line).mpr (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  have h₂ : Cd cyl (sph 2) k Prod.snd := cd_snd (sph.reg _ _)
  exact (h.comp ((ht.comp h₂).prodMk (cd_fst reg_line))).prodMk h₂

private def vec (r : ℝ) : V 3 := vprod 1 2 ((fun _ => r), 0)

private theorem shift_chart (r : ℝ) (a q : cyl) :
    cyl.chart a ((q.1 : ℝ) + r, q.2) = cyl.chart a q + vec r := by
  rw [chart_prod_apply, chart_prod_apply, vec, ← map_add]
  congr 1
  exact Prod.ext rfl (add_zero _).symm

private theorem chart_target (a : cyl) (y : V 3) : y ∈ (cyl.chart a).target :=
  ⟨trivial, trivial, trivial⟩

private theorem shift_symm (r : ℝ) (a : cyl) (y : V 3) :
    (cyl.chart a).symm (y + vec r) =
      ((((cyl.chart a).symm y).1 : ℝ) + r, ((cyl.chart a).symm y).2) := by
  have h := shift_chart r a ((cyl.chart a).symm y)
  rw [(cyl.chart a).right_inv (chart_target _ _)] at h
  rw [← h]
  have hq := (cyl.chart a).map_target (chart_target a y)
  exact (cyl.chart a).left_inv ⟨⟨trivial, hq.1.2⟩, trivial⟩

private theorem jac_shift (r : ℝ) (a : cyl) (y : V 3) :
    jac (flat 3) cyl (cyl.chart a).symm (y + vec r) =
      jac (flat 3) cyl (cyl.chart a).symm y := by
  let F := cyl.chart ((cyl.chart a).symm y) ∘ (cyl.chart a).symm
  have h : (fun z => F (z + vec r)) = fun z => F z + vec r := by
    funext z
    unfold F
    rw [Function.comp_apply, Function.comp_apply, shift_symm, shift_chart]
  have h' : fderiv ℝ F (y + vec r) = fderiv ℝ F y := by
    rw [← fderiv_comp_add_right, h, fderiv_add_const]
  rw [jac, jac, inCharts, shift_symm]
  exact congrArg _ h'

/-- Sampling along a time change in a fixed chart: slots are identified
by translation *even in chart representation*. -/
theorem inChart_sample (τ : cyl → Mat 3 3) (s : cyl → cyl) (hs : ∀ q, (s q).2 = q.2)
    (a : cyl) :
    cyl.inChart (τ ∘ s) (cyl.chart a) =
      cyl.inChart τ (cyl.chart a) ∘ inCharts cyl cyl s a a := by
  funext y
  obtain ⟨r, hr⟩ : ∃ r : ℝ, s ((cyl.chart a).symm y) =
      ((((cyl.chart a).symm y).1 : ℝ) + r, ((cyl.chart a).symm y).2) := by
    let q := (cyl.chart a).symm y
    exact ⟨((s q).1 : ℝ) - q.1, Prod.ext (add_sub_cancel _ _).symm (hs q)⟩
  have hz : inCharts cyl cyl s a a y = y + vec r := by
    rw [inCharts, Function.comp_apply, Function.comp_apply, hr, shift_chart,
      (cyl.chart a).right_inv (chart_target _ _)]
  rw [Function.comp_apply, hz, Mfd.inChart, Mfd.inChart, Mfd.pullback, Mfd.pullback,
    Function.comp_apply, jac_shift, shift_symm, hr]

section
open SmoothBranching.Extensions

variable {ι : Type} {l : Filter ι} {k K : ℕ} {ε : ℝ}

/-! ## Joint limits in preferred charts -/

private theorem by_side {θ : ι → sph 2} {θ₀ : sph 2} (h : Tendsto θ l (𝓝 θ₀)) {P : ι → Prop}
    (step : ∀ a, θ₀ ∈ ((sph 2).chart a).source →
      ∀ᶠ i in l, (sph 2).chart (θ i) = (sph 2).chart a → P i) :
    ∀ᶠ i in l, P i := by
  suffices ∀ᶠ i in l, ∀ b, sph.side (θ i) = b → P i from
    this.mono (fun _ hi => hi _ rfl)
  refine eventually_all.mpr (fun b => ?_)
  by_cases hb : sph.denom b θ₀.1 = 0
  · have hc : Continuous (fun a : sph 2 => sph.denom b a.1) :=
      (sph.contDiff_denom b 1).continuous.comp continuous_subtype_val
    have hlt : sph.denom b θ₀.1 < 1 := hb.trans_lt zero_lt_one
    filter_upwards [(hc.continuousAt.tendsto.comp h).eventually (gt_mem_nhds hlt)] with i hi he
    exact (not_lt_of_ge (he ▸ sph.denom_side (θ i)) hi).elim
  · have hm : θ₀ ∈ ((sph 2).chart (sph.pole b)).source := by
      rw [sph.chart, sph.side_pole]
      exact hb
    filter_upwards [step _ hm] with i hi he
    apply hi
    exact congrArg (sph.stereo (n := 2)) (he.trans (sph.side_pole b).symm)

private theorem close_jets
    {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : ι → A → B} {f₀ : A → B} {x y : ι → A} {a : A}
    (h : TendsCAt k l f f₀ a) (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 a)) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f i) (x i) - iteratedFDeriv ℝ j f₀ (y i)‖ < ε := by
  refine (eventually_all_finite (finite_Iic k)).mpr ?_
  intro j hj
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast (show j ≤ k from hj)
  have h₁ := (h.tendsto_jet j hj').comp (tendsto_id.prodMk hx)
  have h₂ := (h.contDiffAt.continuousAt_iteratedFDeriv hj').tendsto.comp hy
  have h₃ := (h₁.sub h₂).norm
  rw [sub_self, norm_zero] at h₃
  exact h₃.eventually (gt_mem_nhds hε)

private theorem uniform_sphere {p : ι → sph 2 → Prop}
    (h : ∀ θ, ∀ᶠ z in l ×ˢ 𝓝 θ, p z.1 z.2) : ∀ᶠ i in l, ∀ θ, p i θ :=
  (isCompact_univ.eventually_all (fun θ _ => h θ)).mono (fun _ hi θ => hi θ (mem_univ _))

private theorem clock_close {d : ι → sph 2 → ℝ} {d₀ : sph 2 → ℝ}
    (h : ∀ θ, TendsMCAt (sph 2) line k l d d₀ θ) (hε : 0 < ε) :
    ∀ᶠ i in l, ClockClose k ε (d i) d₀ := by
  unfold ClockClose
  refine uniform_sphere (fun θ => by_side tendsto_snd ?_)
  intro a ha
  have hx : Tendsto (fun z => (sph 2).chart a z.2) (l ×ˢ 𝓝 θ) (𝓝 ((sph 2).chart a θ)) :=
    (((sph 2).chart a).continuousAt ha).tendsto.comp tendsto_snd
  refine (close_jets (((h θ).tendsCAt_line ha).reindex tendsto_fst) hx hx hε).mono ?_
  intro z hz he
  rw [he]
  exact hz

/-- Preferred jet. -/
private def jet (j : ℕ) (τ : cyl → Mat 3 3) (q : cyl) :=
  iteratedFDeriv ℝ j (cyl.inChart τ (cyl.chart q)) (cyl.chart q q)

private theorem tensor_close {x y : ι → cyl} {q : cyl} {τ : ι → cyl → Mat 3 3}
    {τ₀ : cyl → Mat 3 3} (h : cyl.TendsTensorAt k l τ τ₀ q) (hx : Tendsto x l (𝓝 q))
    (hy : Tendsto y l (𝓝 q)) (he : ∀ i, (x i).2 = (y i).2) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ j ≤ k, ‖jet j (τ i) (x i) - jet j τ₀ (y i)‖ < ε := by
  refine by_side ((continuous_snd.tendsto q).comp hx) ?_
  intro θ hθ
  let a : cyl := (0, θ)
  have ha : q ∈ (cyl.chart a).source := ⟨⟨trivial, hθ⟩, trivial⟩
  have hc := (cyl.chart a).continuousAt ha
  refine (close_jets (h a ha) (hc.tendsto.comp hx) (hc.tendsto.comp hy) hε).mono ?_
  intro i hi hchart j hj
  have aux (r : cyl) (hr : (sph 2).chart r.2 = (sph 2).chart θ) :
      cyl.chart r = cyl.chart a :=
    congrArg (prodChart line (sph 2) (line.chart a.1)) hr
  rw [jet, jet, aux _ hchart, aux (y i) (by rw [← he i]; exact hchart)]
  exact hi j hj

/-! ## Sampling -/

private theorem sample {m : ℝ} {p : Pol} {t : sph 2 → ℝ} {q : cyl}
    {τ : ι → cyl → Mat 3 3} {τ₀ : cyl → Mat 3 3}
    (ht : Cd (sph 2) line k t) (h : StressLimit k l τ τ₀ (stamp m p t q)) :
    cyl.TendsTensorAt k l (fun i => m • (τ i ∘ stamp m p t))
      (m • (τ₀ ∘ stamp m p t)) q := by
  let s := stamp m p t
  have hs : CdAt cyl cyl k s q := cd_stamp ht q
  have hm : s q ∈ (cyl.chart q).source := cyl.mem (s q)
  have h₀ : TendsCAt k l (fun i => cyl.inChart (τ i) (cyl.chart q))
      (cyl.inChart τ₀ (cyl.chart q)) (inCharts cyl cyl s q q (cyl.chart q q)) := by
    rw [inCharts, Function.comp_apply, Function.comp_apply, (cyl.chart q).left_inv (cyl.mem q)]
    exact h
  have hr : Reg cyl ((k : ℕ∞ω) + 1) := reg_line.prod (sph.reg _ _)
  have hc : cyl.TendsTensorAt k l (fun i => τ i ∘ s) (τ₀ ∘ s) q := by
    apply (Mfd.tendsTensorAt_iff_chart (hr q) (cyl.mem q)).mpr
    have e : (fun i => cyl.inChart (τ i ∘ s) (cyl.chart q)) =
        fun i => cyl.inChart (τ i) (cyl.chart q) ∘ inCharts cyl cyl s q q :=
      funext (fun i => inChart_sample (τ i) s (fun _ => rfl) q)
    rw [e, inChart_sample _ s (fun _ => rfl)]
    exact (hs.contDiffAt (cyl.mem q) hm).tendsCAt.andThen h₀
  exact hc.smul (tendsMCAt_fixed (N := line) (b := m))

private theorem uniform_tensor {τ : ι → cyl → Mat 3 3} {τ₀ : cyl → Mat 3 3}
    {S : Set cyl} (hS : IsCompact S) (h : ∀ q ∈ S, cyl.TendsTensorAt k l τ τ₀ q) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ q ∈ S, TraceClose k ε (τ i) τ₀ q :=
  hS.eventually_all (fun q hq => tensor_close ((h q hq).reindex tendsto_fst)
    tendsto_snd tendsto_snd (fun _ => rfl) hε)

/-! ## Testing under a moving deadline -/

private theorem uniform_to_deadline {a : ℝ} {d : ι → sph 2 → ℝ} {d₀ : sph 2 → ℝ}
    (hd : ∀ θ, Tendsto (fun z => d z.1 z.2) (l ×ˢ 𝓝 θ) (𝓝 (d₀ θ)))
    {P : ι → cyl → Prop}
    (step : ∀ q : cyl, a ≤ q.1 → q.1 ≤ d₀ q.2 → ∀ᶠ z in l ×ˢ 𝓝 q, P z.1 z.2) :
    ∀ᶠ i in l, ∀ q : cyl, a ≤ q.1 → q.1 ≤ d i q.2 → P i q := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ i in l, ∀ θ ∈ (univ : Set (sph 2)), d i θ ≤ b := by
    have hm : Monotone (fun b (z : ι × (sph 2)) => d z.1 z.2 ≤ b) :=
      fun _ _ h _ hz => hz.trans h
    have hl (θ) : ∃ b, ∀ᶠ z in l ×ˢ 𝓝 θ, d z.1 z.2 ≤ b :=
      let ⟨b, hb⟩ := exists_gt (d₀ θ); ⟨b, (hd θ).eventually (ge_mem_nhds hb)⟩
    obtain ⟨b, hb⟩ := isCompact_univ.exists_uniform_bound hm (fun θ _ => hl θ)
    exact ⟨b, hb.all_of_nhdsSet⟩
  let S : Set cyl := Icc a b ×ˢ univ
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have h : ∀ᶠ i in l, ∀ q ∈ S, q.1 ≤ d i q.2 → P i q := by
    apply hS.eventually_all
    intro q hq
    rcases le_or_gt q.1 (d₀ q.2) with he|he
    · exact (step q hq.1.1 he).mono (fun _ hz _ => hz)
    · have h₁ : Tendsto (fun z => z.2.1) (l ×ˢ 𝓝 q) (𝓝 (q.1 : ℝ)) :=
        (continuous_fst.tendsto q).comp tendsto_snd
      have h₂ : Tendsto (fun z => d z.1 z.2.2) (l ×ˢ 𝓝 q) (𝓝 (d₀ q.2)) :=
        (hd q.2).comp (tendsto_id.prodMap (continuous_snd.tendsto q))
      exact (h₂.eventually_lt h₁ he).mono (fun _ hz hle => (hz.not_ge hle).elim)
  filter_upwards [hb, h] with i hbi hi q hlo hup
  exact hi q ⟨⟨hlo, hup.trans (hbi _ (mem_univ _))⟩, mem_univ _⟩ hup

/-- Transfer the comparison to a neighborhood of a point which may be
on the old deadline. Clamp from above when using the old comparison. -/
private theorem comparison_near_deadline
    {d : sph 2 → ℝ} {B : Set cyl} {τ : ι → cyl → Mat 3 3} {τ₀ signal : cyl → Mat 3 3}
    {a a' ε' : ℝ} {q : cyl}
    (h : ∀ x : cyl, a' ≤ x.1 → x.1 ≤ d x.2 → x ∈ B ∧ TraceClose K ε' τ₀ signal x)
    (ha : a' < a) (hε : ε' < ε) (hB : IsOpen B) (hl : a ≤ q.1) (hu : q.1 ≤ d q.2)
    (hd : ContinuousAt d q.2)
    (hs : ∀ x ∈ B, cyl.TensorAt K signal x)
    (hτ : cyl.TendsTensorAt K l τ τ₀ q) :
    ∀ᶠ z in l ×ˢ 𝓝 q, z.2 ∈ B ∧ TraceClose K ε (τ z.1) signal z.2 := by
  have hlow : a' < q.1 := ha.trans_le hl
  have hq : q ∈ B := (h q hlow.le hu).1
  let clamp (x : cyl) : cyl := (min (x.1 : ℝ) (d x.2), x.2)
  have hc : Tendsto (fun z => clamp z.2) (l ×ˢ 𝓝 q) (𝓝 q) := by
    have hc : ContinuousAt clamp q :=
      (continuous_fst.continuousAt.min (hd.comp continuous_snd.continuousAt)).prodMk_nhds
        continuous_snd.continuousAt
    have he : clamp q = q := Prod.ext (min_eq_left hu) rfl
    rw [ContinuousAt, he] at hc
    exact hc.comp tendsto_snd
  have hc' : ∀ᶠ z in l ×ˢ 𝓝 q, a' ≤ (clamp z.2).1 :=
    ((continuous_fst.tendsto q).comp hc).eventually (le_mem_nhds hlow)
  have hδ : 0 < (ε - ε') / 2 := half_pos (sub_pos.mpr hε)
  have h₁ := tensor_close (hτ.reindex tendsto_fst) tendsto_snd hc (fun _ => rfl) hδ
  have h₃ := tensor_close (hs q hq).tendsTensorAt hc tendsto_snd (fun _ => rfl) hδ
  filter_upwards [h₁, hc', h₃, tendsto_snd.eventually (hB.mem_nhds hq)]
    with z h₁z hz h₃z hzB
  refine ⟨hzB, ?_⟩
  intro j hj
  have h₂z := (h (clamp z.2) hz (min_le_right ..)).2 j hj
  change ‖jet j τ₀ (clamp z.2) - jet j signal (clamp z.2)‖ < ε' at h₂z
  have h₂₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add h₂z (h₃z j hj))
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add (h₁z j hj) h₂₃)).trans_eq (by ring)

end

/-! ## Stability results -/

theorem stability_pass {ι : Type} {k : ℕ} {l : Filter ι}
    {τ : ι → cyl → Mat 3 3} {τ₀ : cyl → Mat 3 3} {U : ι → Set cyl} {U₀ : Set cyl}
    {m : ℝ} {E : Experiment} {a : E.Test} {o : Offset}
    (h : a.Pass U₀ τ₀ m o (k+1))
    (ho : Cd (sph 2) line k (o a.w.pol))
    (hτ : ∀ q ∈ a.K, StressLimit k l τ τ₀ (stamp m a.w.pol (o a.w.pol) q))
    (hdom : ∀ᶠ i in l, ∀ q ∈ a.K, stamp m a.w.pol (o a.w.pol) q ∈ U i) :
    ∀ᶠ i in l, a.Pass (U i) (τ i) m o k := by
  have hε := tol_strictAnti (Nat.lt_succ_self k)
  have hcmp := uniform_tensor a.compact (fun q hq => sample ho (hτ q hq)) (sub_pos.mpr hε)
  filter_upwards [hcmp, hdom] with i hi hm q hq
  have h₀ := (h q hq).2.mono (Nat.le_succ k) le_rfl
  exact ⟨hm q hq, ((hi q hq).trans h₀).mono le_rfl (sub_add_cancel _ _).le⟩

theorem stability_through {ι : Type} {K k : ℕ} {l : Filter ι}
    {τ : ι → cyl → Mat 3 3} {τ₀ : cyl → Mat 3 3} {U : ι → Set cyl} {U₀ : Set cyl}
    {m : ℝ} {t last₀ d : sph 2 → ℝ} {last : ι → sph 2 → ℝ}
    {B : Set cyl} {signal : cyl → Mat 3 3}
    (h : Through U₀ τ₀ m t last₀ d B signal K (k+1))
    (ht : Cd (sph 2) line K t)
    (hlast : ∀ θ, TendsMCAt (sph 2) line K l last last₀ θ)
    (hB : IsOpen B) (hs : ∀ q ∈ B, cyl.TensorAt K signal q)
    (hτ : ∀ q : cyl, -(k : ℝ) ≤ q.1 → q.1 ≤ moving m t last₀ q.2 →
      StressLimit K l τ τ₀ (stamp m .future t q))
    (hdom : ∀ᶠ i in l, ∀ q : cyl, -(k : ℝ) ≤ q.1 → q.1 ≤ moving m t (last i) q.2 →
      stamp m .future t q ∈ U i) :
    ∀ᶠ i in l, Through (U i) (τ i) m t (last i) d B signal K k := by
  have hε := tol_strictAnti (Nat.lt_succ_self k)
  have hd (θ) : TendsMCAt (sph 2) line K l (fun i => moving m t (last i))
      (moving m t last₀) θ := by
    have hc : Cd (line ×ᵐ line) line K (fun z : ℝ × ℝ => (z.1 - z.2) / m) :=
      (cd_iff_contDiff (line ×ᵐ line) line).mpr ((contDiff_fst.sub contDiff_snd).div_const m)
    exact ((hlast θ).prodMk (ht θ).tendsMCAt).post (hc _)
  have hc := clock_close hd (sub_pos.mpr hε)
  let s := stamp m .future t
  have h₀ : ∀ q : cyl, -((k+1 : ℕ) : ℝ) ≤ q.1 → q.1 ≤ moving m t last₀ q.2 →
      q ∈ B ∧ TraceClose K (tol (k+1)) (m • (τ₀ ∘ s)) signal q :=
    fun q h₁ h₂ => ⟨(h.pulse q h₁ h₂).1, (h.pulse q h₁ h₂).2.2⟩
  have ha : -((k+1 : ℕ) : ℝ) < -(k : ℝ) := neg_lt_neg (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  have hcmp : ∀ᶠ i in l, ∀ q : cyl, -(k : ℝ) ≤ q.1 → q.1 ≤ moving m t (last i) q.2 →
      q ∈ B ∧ TraceClose K (tol k) (m • (τ i ∘ s)) signal q :=
    uniform_to_deadline
      (d := fun i => moving m t (last i)) (d₀ := moving m t last₀)
      (P := fun i q => q ∈ B ∧ TraceClose K (tol k) (m • (τ i ∘ s)) signal q)
      (fun θ => (hd θ).tendsto) (fun q hl hu =>
        comparison_near_deadline (τ := fun i => m • (τ i ∘ s)) h₀ ha hε hB hl hu
          (hd _).continuousAt hs (sample ht (hτ q hl hu)))
  filter_upwards [hc, hcmp, hdom] with i hci hi hm
  refine ⟨(hci.trans h.deadline).mono le_rfl (sub_add_cancel _ _).le, ?_⟩
  intro q hl hu
  exact ⟨(hi q hl hu).1, hm q hl hu, (hi q hl hu).2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent
