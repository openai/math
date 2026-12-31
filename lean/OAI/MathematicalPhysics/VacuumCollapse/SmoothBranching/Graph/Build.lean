module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.CharInv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.Angular
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.ScopedNS

/-!
# Proof of the graph criterion

Use HJ solver to construct the radial graph for each sufficiently
late launch; gauge API for nullness and finite past; Ascoli to
show convergence even though we needn't identify a unique limit
for the scaled section itself; finally angular dynamics to complete
the profile and propagate smoothness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open Set _root_.Filter
open scoped Matrix.Norms.Elementwise ContDiff NNReal Topology
open scoped FastInstances FastInstances.Elementwise
open HJ (seam shift Problem Fiber)
open SphereField (Good φ)

variable {p : Problem (V 3)}

abbrev SectionMap := ℝ × V 3 → Fiber (V 3)

/-- Angular velocity field: restrict the characteristic velocity to the section. -/
def wind (p : Problem (V 3)) (i : ℕ) (u : SectionMap) (q : ℝ × V 3) : V 3 :=
  (p.v i (q.1, q.2, u q)).1

def profile (p : Problem (V 3)) (i : ℕ) (s : Gauge) (u : SectionMap)
    (b : V 3) : Horizon where
  toRadGraph := s.front u
  flow := φ (wind p i u)
  label := SphereField.label (wind p i u)
  star := b

variable {k : ℕ} {o lo R : ℝ} {L : ℝ≥0}
variable {gate cap : RadGraph} {m : NSModel} {g : ℕ → V 4 → Mat 4 4} {s : ℕ → Gauge}
variable {x : V 3} {t : ℝ}

/-! ## Convergence -/

section

variable {ι : Type} {i j : ι → ℕ} {u : ℕ → SectionMap}

/-- Uniform jets for the HJ sections give local compactness of their translates,
one derivative down. -/
theorem section_limit {l : Ultrafilter ι}
    (hk : k + 1 ≤ p.J)
    (hu : ∀ᶠ a in (l : Filter ι), HJ.Output p.τ (p.H (i a)) p.J p.T p.cap R (u (i a)))
    (ht : ∀ᶠ z in (l : Filter ι) ×ˢ 𝓝 t, seam p.T (j z.1) + z.2 < p.T)
    (hx : ‖x‖ < 10) :
    ∃ f, TendsCAt k l (fun a => shift (seam p.T (j a)) (u (i a))) f (t, x) := by
  refine ⟨_, TendsCAt.ascoli (B := R) ?_⟩
  filter_upwards [tendsto_fst.eventually hu,
    (tendsto_id.prodMap continuousAt_fst).eventually ht,
    (continuousAt_snd.norm.tendsto.comp tendsto_snd).eventually (gt_mem_nhds hx)]
      with ⟨a, t', x'⟩ hh ht' hx'
  refine ⟨HJ.shift_contDiffAt ((hh.toStrong.of_le hk).cd ht' hx'), jnorm_le_iff.mpr ?_⟩
  intro n hn
  rw [HJ.iteratedFDeriv_shift]
  exact hh.jet ht' hx' n (hn.trans hk)

/-- After restricting to an ultrafilter we can assume the scaled height converges
locally smoothly through k. Radius converges independently of that scaled limit,
since we're in the shrinking gauge. -/
theorem radius_tends {l : Filter ι} [l.NeBot]
    (hk : k + 1 ≤ p.J)
    (hu : ∀ᶠ a in l, HJ.Output p.τ (p.H (i a)) p.J p.T p.cap R (u (i a)))
    (hgauge : ∀ q, TendsCAt k l (fun a => shift (seam p.T (j a)) (s (i a)).radFn)
      (fun r => m.r.r (r.1, r.2.1)) q)
    (ht : ∀ᶠ z in l ×ˢ 𝓝 t, seam p.T (j z.1) + z.2 < p.T)
    (hx : ‖x‖ < 10) :
    TendsCAt k l (fun a => shift (seam p.T (j a)) ((s (i a)).front (u (i a))).r)
      m.r.r (t, x) := by
  apply TendsCAt.of_ultrafilter
  intro w hw
  obtain ⟨f, hf⟩ := section_limit hk (hu.filter_mono hw)
    (ht.filter_mono (prod_mono hw le_rfl)) hx
  have hpair := contDiffAt_fst.tendsCAt.prodMk
    (contDiffAt_snd.tendsCAt.prodMk (hf.andThen contDiffAt_fst.tendsCAt))
  exact hpair.andThen ((hgauge _).filter_mono hw)

end

lemma in_ball (hx : rad x = 1) : ‖x‖ < 10 :=
  (norm_le_rad x).trans_lt (by rw [hx]; norm_num)

/-- Any fixed time relative to a sufficiently remote seam is allowed. -/
lemma remote_time {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∀ᶠ z in atTop ×ˢ 𝓝 t, seam T z.1 + z.2 < T :=
  (((HJ.seam_tendsto hT).comp tendsto_fst).atBot_add tendsto_snd).eventually
    (eventually_lt_atBot T)

/-- Likewise for the angular field: its limit is independent of any scaled limit,
since the base velocity in the model is independent of the fiber. -/
theorem wind_tends (h : Criterion k o p.T lo L gate cap m g p s) {i : ℕ} {u : SectionMap}
    (hu : HJ.Output p.τ (p.H i) p.J p.T p.cap R u)
    (hb : ∀ q, TendsCAt (p.J + 1 : ℕ) atTop (p.block i) p.model q)
    (t) {x} (hx : rad x = 1) :
    TendsCAt k atTop (fun j => shift (seam p.T j) (wind p i u)) m.B (t, x) := by
  apply TendsCAt.of_ultrafilter
  intro w hw
  obtain ⟨f, hf⟩ := section_limit (l := w) (i := fun _ => i) (u := fun _ => u) (j := id) h.budget
    (.of_forall fun _ => hu) ((remote_time h.valid.pos t).filter_mono (prod_mono hw le_rfl))
    (in_ball hx)
  have hpair := contDiffAt_fst.tendsCAt.prodMk (contDiffAt_snd.tendsCAt.prodMk hf)
  have hk := (Nat.le_succ k).trans (h.budget.trans (Nat.le_succ _))
  rw [show m.B = fun q => (p.model (q.1, q.2, f q)).1 by
      funext q; exact (h.base _ _ _).symm]
  have hb' := ((hb (t, x, f (t, x))).filter_mono hw).of_le (Nat.cast_le.mpr hk)
  exact (hpair.andThen hb').andThen contDiffAt_fst.tendsCAt

lemma seam_cover {T : ℝ} (hT : 0 < T) (ht : t < o) :
    ∃ j r, r ∈ Icc (o - T) o ∧ t = seam T j + r := by
  let j := ⌊(o - t) / T⌋₊
  have hl : j * T ≤ o - t := (le_div_iff₀ hT).mp <|
    Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.le) hT.le)
  have hu : o - t < (j + 1 : ℝ) * T := (div_lt_iff₀ hT).mp <| Nat.lt_floor_add_one _
  refine ⟨j, t - seam T j, ⟨?_, ?_⟩, (add_sub_cancel _ _).symm⟩ <;> unfold seam <;>
    linarith only [hl, hu]

/-- Joint convergence gives the needed angular Lipschitz bound.
Here we use seam windows reaching all the way up to the deadline `o`. -/
lemma eventual_lip (h : Criterion k o p.T lo L gate cap m g p s)
    {r : ℕ → ℝ × V 3 → ℝ}
    (htends : ∀ {t x}, t < p.T → ‖x‖ < 10 →
      TendsCAt k (comap Prod.fst atTop)
        (fun ij => shift (seam p.T ij.2) (r ij.1)) m.r.r (t, x)) :
    ∀ᶠ i in atTop, ∀ t < o, LipschitzOnWith L (fun x => r i (t, x)) {x | rad x = 1} := by
  let K := Icc (o - p.T) o ×ˢ Metric.closedBall (0 : V 3) 1
  let f (ij : ℕ × ℕ) := shift (seam p.T ij.2) (r ij.1)
  have ev : ∀ᶠ ij in comap Prod.fst atTop, ∀ q ∈ K, DifferentiableAt ℝ (f ij) q ∧
      ‖fderiv ℝ (f ij) q‖ ≤ L := by
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    apply hK.eventually_all
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have h1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast h.one_le
    have hc := (htends (ht.2.trans_lt h.times.2) (hx1.trans_lt (by norm_num))).of_le h1
    have hd := (hc.fderiv_right (m := 0) (by simp)).tendsto
    filter_upwards [hc.eventually_contDiffAt le_rfl (by simp),
      hd.norm.eventually (gt_mem_nhds (h.model_bound t x hx1))]
      with z hcd hbd
    exact ⟨hcd.differentiableAt one_ne_zero, hbd.le⟩
  filter_upwards [eventually_comap.mp ev] with i hi
  intro t ht
  obtain ⟨j, a, ha, rfl⟩ := seam_cover h.valid.pos ht
  have hK : Convex ℝ K := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hl : LipschitzOnWith L (f (i, j)) K := by
    have he := hi (i, j) rfl
    exact hK.lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx => (he x hx).1)
      (fun x hx => (he x hx).2)
  have mem {x} (hx : rad x = 1) : (a, x) ∈ K :=
    ⟨ha, mem_closedBall_zero_iff.mpr ((norm_le_rad x).trans_eq hx)⟩
  intro x hx y hy
  simpa [Prod.edist_eq, f, shift] using hl (mem hx) (mem hy)

/-! ## Reaching the gate -/

theorem turn (h : Criterion k o p.T lo L gate cap m g p s)
    {a : Horizon} {v : ℝ × V 3 → V 3} {d : V 3 → ℕ∞}
    (b : a.Basic k (Iio o))
    (htends : TendsCAt k atTop (fun j => shift (seam p.T j) a.r)
      m.r.r (0, m.src))
    (ha : a.Along o p.T m v d) :
    a.Turn gate (Iio o) := by
  intro x hx hne T
  let f j := a.flow (seam p.T j, x)
  have hf : Tendsto f atTop (𝓝 m.src) := by
    unfold f; rw [ha.flow]; exact ha.stats.ordinary hx hne
  have hr : Tendsto (fun j => a.r (seam p.T j, f j)) atTop (𝓝 (m.r.r (0, m.src))) := by
    simpa only [shift, add_zero] using htends.tendsto_apply (tendsto_const_nhds.prodMk_nhds hf)
  obtain ⟨j, hj, hc⟩ := ((HJ.seam_tendsto h.valid.pos).eventually (eventually_lt_atBot T) |>.and
    ((tendsto_id.prodMk (hf.prodMk_nhds hr)).eventually h.gate_clear)).exists
  have ht := (HJ.seam_nonpos h.valid.pos.le j).trans_lt h.times.1
  have hy := b.rad_flow ht hx
  refine ⟨_, ht, hj, sub_neg.mpr ?_⟩
  rw [Horizon.cyl, b.reg.rad_pt ht hy, b.reg.base_pt ht hy]
  exact hc hy

/-! ## Smoothness along ordinary generators -/

lemma smooth_aux {I : Set ℝ} {a : Horizon} (b : a.Basic k I)
    (H : ∀ {x}, rad x = 1 → x ≠ a.star → ∀ {t}, t ∈ I →
      ContDiffAt ℝ ∞ a.r (t, a.flow (t, x)) ∧
      ContDiffAt ℝ ∞ a.flow (t, x) ∧ ContDiffAt ℝ ∞ a.label (t, a.flow (t, x))) :
    a.Smooth I where
  cd_flow ht hx hn := (H hx hn ht).2.1
  cd_label ht hx hn := by
    simpa only [b.flow_label ht hx] using (H (b.rad_label ht hx) hn ht).2.2
  cd_r ht hx hn := by
    simpa only [b.flow_label ht hx] using (H (b.rad_label ht hx) hn ht).1

/-- Once we know the metric is smooth along all ordinary generators,
the graph too is smooth there. -/
theorem smooth_profile (h : Criterion k o p.T lo L gate cap m g p s)
    {i : ℕ} (hi : CriterionAt k o p.T lo cap m g p s i)
    (reg : HJ.Reg p.τ (p.H i))
    {u : SectionMap} (hu : HJ.Output p.τ (p.H i) p.J p.T p.cap R u)
    {b : V 3} {d : V 3 → ℕ∞} :
    let a := profile p i (s i) u b
    a.Basic k (Iio o) → a.Along o p.T m (wind p i u) d →
    (∀ {t x}, t < o → rad x = 1 → x ≠ b → ContDiffAt ℝ ∞ (g i) (a.cyl (t, x))) →
    a.Smooth (Iio o) := by
  intro a basic along hg
  apply smooth_aux basic
  intro x hx hn t ht
  -- Thus the characteristic field is smooth along the lift of this generator.
  have hchar s (hs : s < o) :
      ContDiffAt ℝ ∞ (p.v i) (s, a.flow (s, x), u (s, a.flow (s, x))) :=
    hi.valid.smooth _ _ _ _ hs (basic.rad_flow hs hx)
      (hu.height (hs.trans h.times.2) (in_ball (basic.rad_flow hs hx))) (hg hs hx hn)
  -- Near the generator we have a C¹ invariant graph for this field.
  have hinv (s) (hs : s < o) :
      ∀ᶠ q in 𝓝 (s, a.flow (s, x)), DifferentiableAt ℝ u q ∧
        p.v i (q.1, q.2, u q) = (wind p i u q, fderiv ℝ u q (1, wind p i u q)) := by
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (hs.trans h.times.2)),
      continuousAt_snd.norm.eventually (gt_mem_nhds (in_ball (basic.rad_flow hs hx)))]
        with ⟨t, y⟩ hs hy
    have hcd := hu.cd hs hy
    refine ⟨hcd.differentiableAt ?_, Prod.ext rfl ?_⟩
    · exact_mod_cast Nat.ne_zero_of_lt h.valid.one_le
    · have hj : (2 : ℕ∞ω) ≤ p.J := by
        exact_mod_cast (Nat.add_le_add_right h.one_le 1).trans h.budget
      refine (HJ.SolAt.deriv_char reg.pos.ne' (reg.cd.differentiable one_ne_zero _)
        (hcd.of_le hj) ?_).symm
      change t < _ at hs
      change ‖y‖ < _ at hy
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hs),
        continuousAt_snd.norm.eventually (gt_mem_nhds hy)]
      exact fun _ ht hx => hu.sol ht hx
  -- The generator goes to source; pick a seam where we can initialize smoothly.
  have hseed : ∃ s ∈ Iio o, ContDiffAt ℝ ∞ (fun y => u (s, y)) (a.flow (s, x)) := by
    have hx := (along.stats.ordinary hx hn).eventually (isOpen_interior.mem_nhds h.source)
    obtain ⟨j, hj, hcap⟩ := (hu.smooth.and hx).exists
    exact ⟨_, (HJ.seam_nonpos h.valid.pos.le j).trans_lt h.times.1, hj _ hcap⟩
  -- Propagate by characteristic flow.
  obtain ⟨hc, hfl⟩ := along.field.smooth_invariant hx hchar hinv hseed ht
  exact ⟨Gauge.front_cd hi.valid.center_cd.contDiffAt hi.valid.scale_cd.contDiffAt hc, hfl⟩

/-! ## Assembly -/

/-- Make a horizon at one launch given a successful HJ output with convergence data
and resulting Lipschitz estimate. -/
theorem single [GaugeAPI] (h : Criterion k o p.T lo L gate cap m g p s)
    {i : ℕ} (hi : CriterionAt k o p.T lo cap m g p s i)
    (reg : HJ.Reg p.τ (p.H i)) (cd : ContDiff ℝ (p.J + 1 : ℕ) (p.v i))
    (hb : ∀ q, TendsCAt (p.J + 1 : ℕ) atTop (p.block i) p.model q)
    {u : SectionMap} (hu : HJ.Output p.τ (p.H i) p.J p.T p.cap R u)
    (lip : ∀ t < o, LipschitzOnWith L (fun x => ((s i).front u).r (t, x)) {x | rad x = 1}) :
    ∃ b, (profile p i (s i) u b).Valid k o p.T lo L gate cap m (g i) := by
  have tailr (t) {x} (hx : rad x = 1) : TendsCAt k atTop
      (fun j => shift (seam p.T j) ((s i).front u).r) m.r.r (t, x) :=
    radius_tends (i := fun _ => i) (u := fun _ => u) h.budget
      (.of_forall fun _ => hu) hi.tail (remote_time h.valid.pos t) (in_ball hx)
  have tailvk := wind_tends h hu hb
  have hj := (Nat.add_le_add_right h.one_le 1).trans h.budget
  have hk : (k : ℕ∞ω) ≤ p.J := Nat.cast_le.mpr ((Nat.le_succ k).trans h.budget)
  have hk1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast h.one_le
  have tailv (t) {x} (hx : rad x = 1) := (tailvk t hx).of_le hk1
  -- Translate HJ to a radial graph with barriers; gives in particular tangency
  -- to the sphere for the angular field.
  have hs := hi.valid.transfer hi.metric hu h.times.2.le hj reg
  have hw : SphereField.Good (wind p i u) k (Iio o) := {
    one_le := hk1
    le_infty := WithTop.coe_le_coe.mpr le_top
    zero_mem := h.times.1
    interval := isPreconnected_Iio
    cd := by
      intro t x ht hx
      change t < o at ht
      have hc := hu.cd (ht.trans h.times.2) (in_ball hx)
      have hv := cd.of_le (hk.trans (Nat.cast_le.mpr (Nat.le_succ _)))
      exact (hv.contDiffAt.comp _ (contDiffAt_fst.prodMk
        (contDiffAt_snd.prodMk (hc.of_le hk)))).fst
    tangent := hs.tangent
  }
  have hw1 := hw.one
  -- Use angular dynamics to find the star and describe ordinary generators.
  obtain ⟨d, b, hd⟩ := NS.stats_of_flow h.model_good.field tailv h.model_good.model
    h.model_good.T_pos hw1
  let a := profile p i (s i) u b
  have width {t x} (ht : t < o) (hx : rad x = 1) : a.r (t, x) ∈ Set.Ioo World.rim World.stop :=
    hi.valid.width ht hx (hu.height (ht.trans h.times.2) (in_ball hx))
  have basic : a.Basic k (Iio o) :=
    ⟨hs.reg.of_le hk, fun ht hx => (width ht hx).1, fun ht hx => (width ht hx).2, hd.star_mem,
      hw.cd_φ, hw.cd_label, hw.rad_φ, hw.rad_label, hw.label_φ, hw.φ_label,
      fun _ => SphereField.φ_zero ..⟩
  have along : a.Along o p.T m _ _ := ⟨hw1, tailv, hd, rfl, rfl⟩
  have fit {t x} (ht : t < o) (hx : rad x = 1) : a.r (t, x) ∈ Icc lo (cap.r (t, x)) :=
    hi.fit ht hx (hu.height (ht.trans h.times.2) (in_ball hx))
  refine ⟨b, {
    basic := basic
    null := ⟨hs.outflow, ?_⟩
    turn := turn h basic (tailr _ h.model_good.model.src_mem) along
    brief := hs.brief
    front := fun ht => ⟨h.rim_lt, fun hx => (fit ht hx).1, fun hx => (width ht hx).2.le, lip _ ht⟩
    le_cap := fun ht hx => (fit ht hx).2
    tends := tailr
    full := ⟨_, _, along, hw, fun t _ => tailvk t⟩
    smooth := smooth_profile h hi reg hu basic along
  }⟩
  intro t x ht hx
  have hd := hs.reg.cd_pt ht (hw.rad_φ ht hx)
  have hnz : (p.J : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt h.valid.one_le
  have hchain := (hd.differentiableAt hnz).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_id' t).prodMk (hw.hasDerivAt_φ ht hx))
  rw [show deriv (fun s => a.cyl (s, x)) t = _ from hchain.deriv]
  exact hs.causal ht (hw.rad_φ ht hx)

lemma evChoose {α β : Type} [Nonempty β] {l : Filter α} {q : α → β → Prop}
    (h : ∀ᶠ a in l, ∃ b, q a b) : ∃ f : α → β, ∀ᶠ a in l, q a (f a) :=
  ⟨fun a => Classical.epsilon (q a), h.mono fun _ => Classical.epsilon_spec⟩

/-- Apply HJ solver. Joint convergence for the resulting radial graphs
gives the required Lipschitz control for the single-launch result. -/
public theorem solve_open [GaugeAPI] [HJ.Solver] {T : ℝ}
    (hin : Input k o T lo L gate cap m g) :
    ∃ h, Output k o T lo L gate cap m g h ∧
      ∀ {t x}, t < T → ‖x‖ < 10 →
        TendsCAt k (comap Prod.fst atTop)
          (fun ij => shift (seam T ij.2) (h ij.1).r) m.r.r (t, x) := by
  obtain ⟨p, s, h⟩ := hin
  obtain rfl := h.T_eq
  obtain ⟨R, _, ev⟩ := HJ.Solver.solve h.valid
  obtain ⟨u, hu⟩ := evChoose ev
  have hc {t x} (ht : t < p.T) (hx : ‖x‖ < 10) :
      TendsCAt k (comap Prod.fst atTop)
        (fun ij => shift (seam p.T ij.2) ((s ij.1).front (u ij.1)).r) m.r.r (t, x) := by
    refine radius_tends h.budget (tendsto_comap.eventually hu) h.tends ?_ hx
    exact (tendsto_snd.eventually (gt_mem_nhds ht)).mono fun _ hlt =>
      (add_le_of_nonpos_left (HJ.seam_nonpos h.valid.pos.le _)).trans_lt hlt
  have hs : ∀ᶠ i in atTop,
      ∃ b, (profile p i (s i) (u i) b).Valid k o p.T lo L gate cap m (g i) := by
    filter_upwards [h.eventually_at, h.valid.reg, h.valid.cd, h.valid.tail, hu,
      eventual_lip h (r := fun i => ((s i).front (u i)).r) hc]
    exact fun _ hi reg cd hb ho => single h hi reg cd hb ho
  obtain ⟨b, hb⟩ := evChoose hs
  exact ⟨fun i => profile p i (s i) (u i) (b i),
    ⟨h.model_good, hb, fun ht hx => hc (ht.trans h.times.2) (in_ball hx)⟩, hc⟩

public theorem makeAPI [GaugeAPI] [HJ.Solver] : API where
  solve hin := (solve_open hin).imp fun _ => And.left

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
