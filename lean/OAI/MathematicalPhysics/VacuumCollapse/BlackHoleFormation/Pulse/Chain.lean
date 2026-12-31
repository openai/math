module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ensemble
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Cuts

/-!
# From an initial pulse family to realized charts

We have an initial pulse family in service. Its energy, in the
AP-frame cost accounting, has exactly a prescribed form: we
predict Schwarzschild final charges with positive mass, varying in
the prescribed way with the strength parameter and independent
of steering. This implies exact memory equality, also angular
energy equality for the second experiment.

This cost accounting is stable under a further marking step
to obtain coordinate charts. The chart construction adds small
markers while minding not just finite readings and memory but price:
it makes angular energy change exactly as required for the
prediction to stay on Schwarzschild charges. In the second
experiment the background variations (those within the chosen
subspace) maintain exactly the energy and memory, so the
prediction stays there. In the first, off center, use instead
the openness of positive strength derivative (at every mass
and angle). Here we do that accounting, and chain the necessary
experiments in service:

* add markers (use the same perturbation argument with zero increment
  on the old news, just the late-only change);
* vary background;
* vary again, to test continuity.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix
noncomputable section

section
namespace Pulse
open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology

open ADM

section Pricing

variable {mode : Mode}

lemma slope_add {m g : ℝ → ℝ} (hm : mode.Slope m) (hg : mode.Slope g) :
    mode.Slope (fun t => m t + g t) := by
  cases mode with
  | line =>
    refine ⟨hm.1.add hg.1, fun b hb => ?_⟩
    rw [deriv_fun_add ((hm.1.differentiable (by simp)) b) ((hg.1.differentiable (by simp)) b)]
    exact add_pos (hm.2 b hb) (hg.2 b hb)
  | curve =>
    obtain ⟨_, rfl⟩ := hm
    obtain ⟨_, rfl⟩ := hg
    exact ⟨_, rfl⟩

lemma slope_mul {m : ℝ → ℝ} (hm : mode.Slope m) {R : ℝ} (hR : 0 < R) :
    mode.Slope (fun t => R * m t) := by
  cases mode with
  | line =>
    refine ⟨contDiff_const.mul hm.1, fun b hb => ?_⟩
    rw [deriv_const_mul_field]
    exact mul_pos hR (hm.2 b hb)
  | curve =>
    obtain ⟨_, rfl⟩ := hm
    exact ⟨_, rfl⟩

variable [PredictionAPI] {q : ℕ} {T : SNews →L[ℝ] V q}
    {B : Bridge} {f : Param → SNews} {C : NewsBook} {U : Set SNews}

lemma Initial.mark [NewsBookAPI] (h : Initial mode T B f) (hB : B.Good) (a : ℝ) :
    ∃ C : ℕ → NewsBook,
      Faint a (fun i z => (C i).base z - (f z).val) ∧
      ∀ i, ∃ U, Augments mode T f a B.price (C i) U := by
  have facts := PredictionAPI.facts hB
  obtain ⟨m, hm, -, sch⟩ := h.cost
  refine NewsBookAPI.augment _ _ _ h.family h.reading
    (fun z hz => facts.memory (f z).schwartz (f 0).schwartz
      (sch z hz) (sch 0 zero_mem_params))
    ?_ h.line _ _ facts.price_cd facts.price_pos
  rintro rfl
  obtain ⟨_, rfl⟩ := hm
  exact fun z hz => facts.energy (f z).schwartz (f 0).schwartz
    (sch z hz) (sch 0 zero_mem_params)

lemma Augments.cost {a : ℝ} (h : Augments mode T f a B.price C U)
    (hB : B.Good) (hf : Costed mode B f) :
    Costed mode B (C.f 0) := by
  obtain ⟨m, hm, pos, sch⟩ := hf
  obtain ⟨g, hg, nonneg, energy⟩ := h.base_energy
  exact ⟨_, slope_add hm hg,
    fun b hb => add_pos_of_pos_of_nonneg (pos b hb) (nonneg b hb),
    fun z hz => (PredictionAPI.facts hB).shift (sch z hz)
      (h.base_memory z) (energy z hz)⟩

omit [PredictionAPI] in
lemma fine_predict (h : C.Valid mode T params U) (h0 : 0 ∈ U)
    (B : Bridge) {s} (hs : s ∈ U ∩ C.work mode) (hf : mode.fine s)
    {z} (hz : z ∈ params) :
    B.predict (C.f s z).val = B.predict (C.f 0 z).val := by
  rcases hf with rfl | rfl
  · have hm : s ∈ C.E := hs.2
    have hm' : 0 ∈ C.E := C.E.zero_mem
    apply B.predict_congr
    · rw [h.memory s hs.1 z hz, h.memory 0 h0 z hz,
        h.admissible hm rfl, h.admissible hm' rfl]
    · rw [h.energy rfl s hs.1 hm z hz, h.energy rfl 0 h0 hm' z hz]
  · rfl

lemma pay (h : C.Valid mode T params U) (h0 : 0 ∈ U)
    (hB : B.Good) (hf : Costed mode B (C.f 0)) (w : Voltmeter) :
    ∃ W ∈ 𝓝 (0 : SNews), ∀ U' ⊆ U ∩ W, Yard.Paid mode w B C U' := by
  obtain ⟨m, hm, pos, sch⟩ := hf
  have strict : ∀ᶠ s in 𝓝 (0 : SNews), mode = .line → ∀ z ∈ params,
      StrengthAt (fun t => (C.f s (t,z.2)).val)
        (fun t => B.four w (C.f s (t,z.2)).val) z.1 := by
    by_cases he : mode = .line
    · subst mode
      have hv : Tendsto SNews.val (𝓝 0) newsSmall := by
        simpa only [SNews.val_zero, sub_zero, id_eq] using
          (SNews.tendsto_iff.mp (tendsto_id (x := 𝓝 (0 : SNews))))
      filter_upwards [hv.eventually
        (PredictionAPI.strength hB h.family hm.1 pos hm.2 sch w)]
        with s hs _ z hz
      have E := funext (h.translate rfl s)
      rw [E]
      exact hs z hz
    exact Eventually.of_forall fun _ h => (he h).elim
  refine ⟨_, strict, fun U' hU => ?_⟩
  have fine {s} (hs : s ∈ U') (hw : s ∈ C.work mode)
      (hf : mode.fine s) {z} (hz : z ∈ params) :
      (B.predict (C.f s z).val).Sch (m z.1) := by
    rw [fine_predict h h0 B ⟨(hU hs).1, hw⟩ hf hz]
    exact sch z hz
  exact ⟨fun _ huse => ⟨fun hl _ hs => (hU hs).2 hl,
    _, B.restSky, huse, slope_mul hm hB.unit, fun s hs hw hf z hz =>
      let sch' := fine hs hw hf hz
      ⟨mul_pos hB.unit (pos _ hz.1), B.four_sch sch' w,
        PredictionAPI.rest hB (C.f s z).schwartz.toSmooth sch'⟩⟩,
    fun _ hs hf _ hz => ⟨_, fine hs.1 hs.2 hf hz⟩⟩

end Pricing

/-- Choosing stations nearby with errors tending to zero (no continuity elsewhere
required). Pick error nearly optimal at each background; this is possible since
we have a continuous, point-separating distance. -/
lemma choose_station {M : Type} {U : Set SNews} {P : SNews → M → Prop}
    {C : M → M → ℝ → Prop}
    (self : ∀ m e, 0 < e → C m m e)
    (mono : ∀ {x y d e}, 0 < d → d ≤ e → C x y d → C x y e)
    (h : ∀ s ∈ U, ∃ m, P s m ∧
      ∀ e > 0, ∀ᶠ t in 𝓝[U] s, ∃ x, P t x ∧ C x m e)
    (s : SNews) (hs : s ∈ U) :
    ∃ m : SNews → M, (∀ t ∈ U, P t (m t)) ∧
      ∀ e > 0, ∀ᶠ t in 𝓝[U] s, C (m t) (m s) e := by
  obtain ⟨m, hm, get⟩ := h s hs
  obtain ⟨Y, _, _, L, hL⟩ := SNews.exists_separating
  let costs t := {e | 0 < e ∧ ∃ x, P t x ∧ C x m e}
  have pick (t) (ht : t ∈ U) : ∃ x, P t x ∧ (t = s → x = m) ∧
      ∀ e : ℝ, e/2 ∈ costs t → dist (L t) (L s) < e/2 → C x m e := by
    by_cases eq : t = s
    · subst t
      exact ⟨m, hm, fun _ => rfl, fun _ he _ => self _ _ (by simpa only [add_halves] using add_pos he.1 he.1)⟩
    by_cases ne : (costs t).Nonempty
    · obtain ⟨d, ⟨hd, x, hx, hc⟩, hlt⟩ :=
        exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ (dist_pos.mpr (hL.ne eq)))
      refine ⟨x, hx, fun h => (eq h).elim, fun e he hdist => mono hd ?_ hc⟩
      have bound : BddBelow (costs t) := ⟨0, fun _ h => h.1.le⟩
      exact hlt.le.trans ((add_le_add (csInf_le bound he) hdist.le).trans_eq (add_halves e))
    · obtain ⟨x, hx, -⟩ := h t ht
      exact ⟨x, hx, fun h => (eq h).elim, fun _ he => (ne ⟨_, he⟩).elim⟩
  let : Nonempty M := ⟨m⟩
  choose! ms hP heq hC using pick
  refine ⟨ms, hP, fun e he => ?_⟩
  rw [heq s hs rfl]
  filter_upwards [self_mem_nhdsWithin, get _ (half_pos he),
    L.continuous.continuousWithinAt (Metric.ball_mem_nhds _ (half_pos he))]
    with t ht h hd using hC t ht e ⟨half_pos he, h⟩ hd

namespace Yard

open Manifest
variable [Edge.TankAPI] {k j d N : ℕ} {Y : Yard N}
    {a : ℝ} {B : Bridge} {mode : Mode} {q : ℕ} {T : SNews →L[ℝ] V q}
    {m : Manifest} {f : Param → SNews}

structure Loss (k j : ℕ) : Prop where
  reg : 10 ≤ k
  more : k ≤ j
  step : Step k j

lemma Station.advance (h : Y.Station j (d+1) B f m)
    (loss : Loss k j) (ha : Safe B a)
    {s : ℕ → News} {w} {g : ℕ → Param → SNews}
    (hs : Tendsto s atTop newsSmall) (hw : Faint a w)
    (he : ∀ i z, (f z).val + s i + w i z = (g i z).val)
    (e : ℝ) (he' : 0 < e) :
    ∀ᶠ i in atTop, ∃ m',
      Y.Station k d B (g i) m' ∧ Close k Y.Z Y.M.a m' m e := by
  obtain ⟨v, hv, hle, room⟩ := h.2.room loss.reg loss.more h.1.toGood he'
  filter_upwards [loss.step Y.width h.1 ha hs hw v hv] with i ⟨m', hm, hc⟩
  refine ⟨m', ⟨?_, room m' hc hm.toGood⟩, hc.mono le_rfl hv hle⟩
  have E : (fun z => waveform f z + s i + w i z) = waveform (g i) :=
    funext (he i)
  rwa [← E]

lemma Station.background {C : NewsBook} {U : Set SNews} {s}
    (h : Y.Station j (d+1) B (C.f s) m)
    (loss : Loss k j) (ha : Safe B a)
    (hg : Augments mode T f a B.price C U) (hs : s ∈ U)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ s' in 𝓝 s, ∃ m',
      Y.Station k d B (C.f s') m' ∧ Close k Y.Z Y.M.a m' m e := by
  refine eventually_iff_seq_eventually.mpr (fun s' hs' => ?_)
  refine h.advance (g := C.f ∘ s') loss ha
    (SNews.tendsto_iff.mp hs') (hg.faint s hs s' hs') ?_ e he
  intro i z
  rw [Pi.sub_apply]
  dsimp only [NewsBook.bump, Function.comp_apply]
  abel

lemma Station.mark [NewsBookAPI] [PredictionAPI]
    (h : Y.Station j (d+1) B f m) (loss : Loss k j) (ha : Safe B a)
    (hf : Initial mode T B f) :
    ∃ C U, Augments mode T f a B.price C U ∧
      ∃ m', Y.Station k d B (C.f 0) m' := by
  obtain ⟨C, faint, aug⟩ := hf.mark h.1.bridge a
  have hs : Tendsto (0 : ℕ → News) atTop newsSmall :=
    tendsto_const_pure.mono_right pure_le_newsSmall
  obtain ⟨i, m', hm', -⟩ := (h.advance (g := fun i => (C i).f 0) loss ha
    hs faint (by intro i z; simp [NewsBook.base]) 1 one_pos).exists
  obtain ⟨U, hg⟩ := aug i
  exact ⟨C i, U, hg, m', hm'⟩

lemma chain [NewsBookAPI] [PredictionAPI] {i n l}
    (one : Loss k j) (two : Loss j i) (three : Loss i n) (start : Start n l) :
    Chain k l := by
  intro N Y invite mode q T w
  obtain ⟨B, f, m, hf, hm⟩ := start Y invite mode T
  have hB := hm.1.bridge
  obtain ⟨a, ha⟩ : ∃ a, Safe B a :=
    let ⟨c, h⟩ := hB.bounded_below 0
    let ⟨a, ha⟩ := exists_lt c
    ⟨a, fun v hv N hN => ha.trans_le (h v hv N hN)⟩
  obtain ⟨C, U, aug, _, h0⟩ := hm.mark three ha hf
  obtain ⟨W, hW, paid⟩ :=
    pay aug.toValid aug.zero hB (aug.cost hB hf.cost) w
  have hstep := h0.background two ha aug aug.zero 1 one_pos

  obtain ⟨V, hV, op, zero⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem (aug.isOpen.mem_nhds aug.zero) hW) hstep)
  have sub : V ⊆ U ∩ W := hV.trans inter_subset_left
  refine ⟨B, C, V, op, zero, aug.toValid.mono Subset.rfl
    (sub.trans inter_subset_left), paid V sub, choose_station Close.self
      (fun hd hde hc => hc.mono le_rfl hd hde) (fun s hs => ?_)⟩
  obtain ⟨m, hm, -⟩ := (hV hs).2
  exact ⟨m, hm.lower one.more, fun e he => eventually_nhdsWithin_of_eventually_nhds
    (hm.background one ha aug (sub hs).1 e he)⟩

end Yard

public theorem chaining [Edge.TankAPI] [Tank.PerturbAPI]
    [NP.G.IntegralAPI] [NewsBookAPI] [PredictionAPI]
    [StartAPI] : ChainAPI where
  plan k hk := by
    have loss (k) (hk : 10 ≤ k) : ∃ n, Yard.Loss k n :=
      let ⟨n, hn, hr⟩ := Post.responds k hk
      ⟨n, hk, hn, Post.step hr⟩
    obtain ⟨_, x⟩ := loss k hk
    obtain ⟨_, y⟩ := loss _ (x.reg.trans x.more)
    obtain ⟨_, z⟩ := loss _ (y.reg.trans y.more)
    obtain ⟨l, hl, start⟩ := StartAPI.plan _ (z.reg.trans z.more)
    exact ⟨l, x.more.trans (y.more.trans (z.more.trans hl)), Yard.chain x y z start⟩

end Pulse
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.chaining
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
