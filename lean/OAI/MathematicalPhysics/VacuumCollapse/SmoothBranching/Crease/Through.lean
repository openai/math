module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AttachDeckTests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Stability of tests through the middle

We show the tests persist, working in
closed regions throughout. Along the way we prove general facts about
compactness of causal relations through the middle; these are used in the
verification at reference level too.

We work with a bad (ultrafilter) limit; bounded variables then have genuine
limits, hence we can transfer successes from the limit problem. Compare Ij.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Through

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set Lor Middle Attach World World.Panel
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {B : Middle.Base} {g : Met} {M : ℝ} {U : Set (V 4)}
variable {p q r : V 4} {u : V 3}

/-! ## Control on a middle neighborhood, through the exit zone -/

public section

lemma hold_tx {t : ℝ} :
    tx t u ∈ B.hold ↔ t ∈ Icc 0 1 ∧ B.A u ≤ B.last := by simp [Middle.Base.hold]

structure Kit (B : Middle.Base) (U : Set (V 4)) (g : Met) (M : ℝ) : Prop where
  ok : B.Ok 1 10
  pos : 0 < M
  sub : B.hold ⊆ U
  openU : IsOpen U
  top (p : V 4) : p ∈ U → B.A (sp p) < B.hi
  reg (p : V 4) : p ∈ U → Bichar.Regular g p
  speed (p : V 4) : p ∈ B.hold → SpeedAt M (g p) p
  exit (p : V 4) : p ∈ U → B.last ≤ B.A (sp p) → ExitAt B.A (g p) p

lemma jac_line {f : V 4 → ℝ} (v : V 4) :
    (jac (flat 4) line f p *ᵥ v) 0 = fderiv ℝ f p v := by
  rw [jac_mulVec]
  rfl

namespace Kit

variable (k : Kit B U g M)
include k

lemma cont : ContinuousOn g U := fun _ hp => (k.reg _ hp).cd.continuousAt.continuousWithinAt

lemma regular : (ofSlice g).Regular 1 U :=
  regular_ofSlice (fun _ hp => (k.reg _ hp).sliced) k.openU
    fun _ hp => ((k.reg _ hp).cd.of_le (by decide)).contDiffWithinAt

lemma good : (ofSlice g).GoodOn U := k.regular.toGoodOn

lemma clock : (ofSlice g).TemporalOn (fun p : V 4 => p 0) U :=
  temporalOn_ofSlice fun _ hp => (k.reg _ hp).sliced

lemma side (hp : p ∈ U) (h : B.last ≤ B.A (sp p)) :
    (ofSlice g).TemporalAt (B.A ∘ sp) p := by
  have cd := (k.ok.radial.cd (k.top _ hp).le).of_le k.ok.radial.one
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
    (cd.comp p (spCLM 3).contDiff.contDiffAt), ?_⟩
  intro v hv hn
  rw [jac_line, ((cd.differentiableAt (by decide)).hasFDerivAt.comp p (spCLM 3).hasFDerivAt).fderiv]
  exact k.exit _ hp h v hv hn

/-- On the low side of the label we have a past set. -/
lemma low (h : (ofSlice g).Causal U p q) (hq : B.A (sp q) ≤ B.last) :
    B.A (sp p) ≤ B.last := by
  by_contra! high
  have c := k.ok.radial.cont.comp continuous_sp
  have o := isOpen_lt (continuous_const (y := B.last)) c
  obtain ⟨r, hr, j, -⟩ := h.exit o high (not_lt_of_ge hq)
  have cl := isClosed_le (continuous_const (y := B.last)) c
  have s : closure {r : V 4 | B.last < B.A (sp r)} ⊆ {r : V 4 | B.last ≤ B.A (sp r)} :=
    closure_minimal (fun x hz => le_of_lt (show B.last < B.A (sp x) from hz)) cl
  have le := j.temporal_le fun _ hx => k.side hx.1 (s hx.2)
  exact (o.frontier_eq ▸ hr).2 (high.trans_le le)

lemma catchPath [PathTheory] (hp : p ∈ B.hold) (hq : q ∈ B.hold)
    (h : (ofSlice g).Chron U p q) :
    (ofSlice g).Chron B.hold p q :=
  h.restrict k.good fun _ l r =>
    ⟨⟨hp.1.1.trans (l.temporal_le k.clock), (r.temporal_le k.clock).trans hq.1.2⟩, k.low r hq.2⟩

lemma push [PathTheory] [PushAPI] : (ofSlice g).PushUp B.hold where
  left l r := k.catchPath l.left_mem r.right_mem
    (k.regular.pushUp.left (l.mono k.sub) (r.mono k.sub))
  right l r := k.catchPath l.left_mem r.right_mem
    (k.regular.pushUp.right (l.mono k.sub) (r.mono k.sub))

lemma ne (hp : p ∈ B.hold) : sp p ≠ 0 :=
  k.ok.radial.ne_zero (hp.2.trans k.ok.gap.le)

/-- As in `Glue.Roof`. -/
lemma distance (h : (ofSlice g).Causal B.hold p q) :
    |Far.t p - Far.t q| ≤ M := by
  let L : V 4 →L[ℝ] ℝ := M • ContinuousLinearMap.proj 0
  have clocks (p : V 4) (hp : p ∈ B.hold) :
      (Lor.ofSlice g).TemporalAt (fun p : V 4 => L p + Far.t p) p ∧
      (Lor.ofSlice g).TemporalAt (fun p : V 4 => L p - Far.t p) p := by
    have hz := k.ne hp
    have ht := Far.contDiffAt_t (k := 1) hz
    have hℓ := (Middle.L_cd (k := 1) hz).differentiableAt (by decide)
    have bd (v : V 4) (hv : (ofSlice g).causal p v) (hn : v ≠ 0) :
        |fderiv ℝ Far.t p v| < L v := by
      change |fderiv ℝ (Middle.L ∘ sp) p v| < L v
      rw [(hℓ.hasFDerivAt.comp p (spCLM 3).hasFDerivAt).fderiv]
      exact k.speed p hp v hv hn
    constructor
    · refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (L.contDiff.contDiffAt.add ht), ?_⟩
      intro v hv hn
      rw [jac_line, fderiv_fun_add L.differentiableAt (ht.differentiableAt (by decide)),
        L.fderiv, add_apply]
      exact neg_lt_iff_pos_add'.mp (abs_lt.mp (bd v hv hn)).1
    · refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (L.contDiff.contDiffAt.sub ht), ?_⟩
      intro v hv hn
      rw [jac_line, fderiv_fun_sub L.differentiableAt (ht.differentiableAt (by decide)),
        L.fderiv, sub_apply]
      exact sub_pos.mpr (abs_lt.mp (bd v hv hn)).2
  have hp : 0 ≤ L p := mul_nonneg k.pos.le h.left_mem.1.1
  have hq : L q ≤ M := mul_le_of_le_one_right k.pos.le h.right_mem.1.2
  have h₁ := h.temporal_le fun p hp => (clocks p hp).1
  have h₂ := h.temporal_le fun p hp => (clocks p hp).2
  exact abs_le.mpr ⟨by linarith only [h₂, hp, hq], by linarith only [h₁, hp, hq]⟩

lemma closed : IsClosed B.hold :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_le (k.ok.radial.cont.comp continuous_sp) continuous_const)

/-- Truncate the region far out. -/
lemma compact (a : ℝ) : IsCompact {p ∈ B.hold | a ≤ Far.t p} := by
  convert (k.ok.compact 0 1 a).inter_left k.closed using 1
  ext p
  exact and_congr_right fun hp => iff_of_eq <| by
    change (_ : Prop) = (_ ∧ _ ∧ _)
    rw [and_iff_right hp.1, and_iff_right (hp.2.trans k.ok.gap.le)]
    rfl

end Kit

end

variable {ι : Type} {l : Ultrafilter ι} {x y : ι → V 4} {G : ι → Met}
variable {U' : Set (V 4)} {M' : ℝ}

public lemma grab {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    {f : ι → X} (h : ∀ᶠ i in l, f i ∈ K) :
    ∃ x ∈ K, Tendsto f l (𝓝 x) :=
  isCompact_iff_ultrafilter_le_nhds'.mp hc (l.map f) h

/-- Upper semicontinuity, including no escape. -/
public lemma Kit.limit [Geometry.TubeAPI] (k : Kit B U g M)
    (ev : ∀ᶠ i in l, Kit B U' (G i) M')
    (lim : TendstoLocallyUniformlyOn G g l B.hold)
    (c : ∀ᶠ i in l, (ofSlice (G i)).Causal B.hold (x i) (y i))
    (h : Tendsto x l (𝓝 p) ∨ Tendsto y l (𝓝 p)) :
    ∃ p₀ q₀, Tendsto x l (𝓝 p₀) ∧ Tendsto y l (𝓝 q₀) ∧ (ofSlice g).Causal B.hold p₀ q₀ := by
  have hp : p ∈ B.hold :=
    h.elim (fun hx => k.closed.mem_of_tendsto hx (c.mono fun _ h => h.left_mem))
      (fun hy => k.closed.mem_of_tendsto hy (c.mono fun _ h => h.right_mem))
  obtain ⟨a, ha⟩ := exists_lt (Far.t p)
  have near : {x | a ≤ Far.t x} ∈ 𝓝 p :=
    (Far.contDiffAt_t (k := 1) (k.ne hp)).continuousAt (le_mem_nhds ha)
  let K := {p ∈ B.hold | a - M' ≤ Far.t p}
  have c' : ∀ᶠ i in l, (ofSlice (G i)).Causal K (x i) (y i) := by
    rcases h with hx|hy
    · filter_upwards [c, ev, hx near] with i ci ki (hx : a ≤ _)
      exact ci.restrict fun _ j _ => ⟨j.right_mem,
        sub_le_comm.mp ((sub_le_sub_right hx _).trans (abs_le.mp (ki.distance j)).2)⟩
    filter_upwards [c, ev, hy near] with i ci ki (hy : a ≤ _)
    exact ci.restrict fun _ _ j => ⟨j.left_mem,
      (sub_le_sub_right hy _).trans (le_sub_iff_add_le'.mp
        (abs_le.mp (ki.distance j)).1)⟩
  obtain ⟨p₀, -, hx⟩ := grab (k.compact _) (c'.mono fun _ h => h.left_mem)
  obtain ⟨q₀, -, hy⟩ := grab (k.compact _) (c'.mono fun _ h => h.right_mem)
  exact ⟨_, _, hx, hy, (Geometry.TubeAPI.causal_closed (k.compact _)
    (fun _ hp => k.reg _ (k.sub hp.1))
    (ev.mono fun _ ki _ hp => ki.reg _ (ki.sub hp.1))
    (lim.mono fun _ hp => hp.1) c' hx hy).mono fun _ hp => hp.1⟩

/-- Stability of strict signals, including endpoints on the cap. -/
public lemma Kit.send [Geometry.TubeAPI] [PathTheory] {f : Filter ι} [f.NeBot]
    (k : Kit B U g M)
    (ev : ∀ᶠ i in f, Kit B U' (G i) M')
    (lim : TendstoLocallyUniformlyOn G g f U')
    (hx : Tendsto x f (𝓝 p)) (ex : ∀ᶠ i in f, x i ∈ B.hold)
    (hy : Tendsto y f (𝓝 q)) (ey : ∀ᶠ i in f, y i ∈ B.hold)
    (h : (ofSlice g).Chron B.hold p q) :
    ∀ᶠ i in f, (ofSlice (G i)).Chron B.hold (x i) (y i) := by
  obtain ⟨_, k'⟩ := ev.exists
  have sub : B.hold ⊆ U ∩ U' := subset_inter k.sub k'.sub
  have good := Geometry.TubeAPI.chron_open (k.openU.inter k'.openU) (k.cont.mono inter_subset_left)
    (lim.mono inter_subset_right) (h.mono sub) hx hy
  filter_upwards [ev, ex, ey, good] with i k a b j
  exact k.catchPath a b (j.mono inter_subset_right)

public lemma steady : TendstoLocallyUniformlyOn (fun _ : ι => g) g l B.hold :=
  TendstoUniformlyOn.tendstoLocallyUniformlyOn fun _ h =>
    Eventually.of_forall fun _ _ _ => refl_mem_uniformity h

section

variable [Geometry.TubeAPI] [PathTheory] [PushAPI]

lemma Kit.safe (k : Kit B U g M) : B.SafePaths g where
  push := k.push
  future p := by
    refine isCompact_iff_ultrafilter_le_nhds'.mpr fun l hl => ?_
    have c : ∀ᶠ q in l, (ofSlice g).Causal B.hold p q := hl
    obtain ⟨p', q, hx, hy, j⟩ := k.limit (Eventually.of_forall fun _ => k) steady c
      (Or.inl tendsto_const_nhds)
    obtain rfl : p = p' := tendsto_nhds_unique tendsto_const_nhds hx
    exact ⟨q, j, tendsto_id'.mp hy⟩
  past q := by
    refine isCompact_iff_ultrafilter_le_nhds'.mpr fun l hl => ?_
    have c : ∀ᶠ p in l, (ofSlice g).Causal B.hold p q := hl
    obtain ⟨p, q', hx, hy, j⟩ := k.limit (Eventually.of_forall fun _ => k) steady c
      (Or.inr tendsto_const_nhds)
    obtain rfl : q = q' := tendsto_nhds_unique tendsto_const_nhds hy
    exact ⟨p, j, tendsto_id'.mp hx⟩

lemma Kit.back (k : Kit B U g M) (hq : q ∈ B.hold) (ht : 0 < q 0) :
    ∃ p : V 4, p 0 = 0 ∧ (ofSlice g).Chron B.hold p q := by
  have step (p : V 4) (hp : p ∈ B.hold) (ht : 0 < p 0) :
      ∃ r, (ofSlice g).Chron B.hold r p ∧ r 0 < p 0 := by
    obtain ⟨r, j, t⟩ :=
      ((k.good.frequent_chron (k.openU.mem_nhds (k.sub hp))).2.and_eventually
        ((continuous_apply _).continuousAt (le_mem_nhds ht))).exists
    have lt := j.temporal_lt k.good k.clock
    exact ⟨r, k.catchPath ⟨⟨t, lt.le.trans hp.1.2⟩,
      k.low (j.causal k.good) hp.2⟩ hp j, lt⟩
  obtain ⟨r, hr, -⟩ := step q hq ht
  obtain ⟨p, hp, hm⟩ := (k.safe.past r).exists_isMinOn
    ⟨r, Causal.refl hr.left_mem⟩ (continuous_apply 0).continuousOn
  change (ofSlice g).Causal B.hold p r at hp
  refine ⟨p, hp.left_mem.1.1.eq_or_lt.resolve_right ?_ |>.symm, k.push.right hp hr⟩
  intro ht
  obtain ⟨s, hs, lt⟩ := step p hp.left_mem ht
  exact lt.not_ge (hm ((hs.causal (k.good.mono k.sub)).trans hp))

lemma Kit.ahead (k : Kit B U g M) (hp : p ∈ B.hold) (ht : p 0 < 1)
    (avoid : ∀ q : V 4, (ofSlice g).Causal B.hold p q → B.A (sp q) < B.last) :
    ∃ q : V 4, q 0 = 1 ∧ (ofSlice g).Chron B.hold p q := by
  have step (q : V 4) (hq : (ofSlice g).Causal B.hold p q) (ht : q 0 < 1) :
      ∃ r, (ofSlice g).Chron B.hold q r ∧ q 0 < r 0 := by
    obtain ⟨r, j, t, a⟩ :=
      ((k.good.frequent_chron (k.openU.mem_nhds (k.sub hq.right_mem))).1.and_eventually
        (inter_mem ((continuous_apply _).continuousAt (ge_mem_nhds ht))
          ((k.ok.radial.cont.comp continuous_sp).continuousAt (ge_mem_nhds (avoid _ hq))))).exists
    have lt := j.temporal_lt k.good k.clock
    exact ⟨r, k.catchPath hq.right_mem ⟨⟨hq.right_mem.1.1.trans lt.le, t⟩, a⟩ j, lt⟩
  obtain ⟨r, hr, -⟩ := step p (.refl hp) ht
  obtain ⟨q, hq, hm⟩ := (k.safe.future r).exists_isMaxOn
    ⟨r, Causal.refl hr.right_mem⟩ (continuous_apply 0).continuousOn
  have j := k.push.left hr hq
  refine ⟨q, j.right_mem.1.2.eq_or_lt.resolve_right ?_, j⟩
  intro ht
  obtain ⟨s, hs, lt⟩ := step q (j.causal (k.good.mono k.sub)) ht
  exact lt.not_ge (hm (Causal.trans hq (hs.causal (k.good.mono k.sub))))

end

variable {μ m : ℝ}

/-- Spatially far out. -/
public lemma label_low (ok : B.Ok 1 10) (tail : B.StaticTail μ) (hm : m < B.last) :
    ∃ a, ∀ p ∈ B.hold, Far.t p < a → B.A (sp p) < B.last ∧ L (B.Z (sp p)) < m := by
  obtain ⟨r, hr⟩ := tail.mark
  obtain ⟨R, hR, h0⟩ : ∃ R, r ≤ R ∧ 0 < R := ⟨max r 1, le_max_left ..,
    zero_lt_one.trans_le (le_max_right ..)⟩
  refine ⟨min m (-Real.log R), fun p hp h => ?_⟩
  obtain ⟨ha, hb⟩ := lt_min_iff.mp h
  have ht := hp.2.trans_lt ok.gap
  have low : L (B.Z (sp p)) < m := by
    rw [hr]
    · exact ha
    exact hR.trans_lt ((Real.log_lt_log_iff h0
      (rad_pos_iff.mpr (ok.radial.ne_zero ht.le))).mp (neg_lt_neg_iff.mp hb))
  exact ⟨(ok.lt_iff ht ok.lo_le).mpr (low.trans hm), low⟩

public lemma of_runs {f : Filter ι} (ok : B.Ok 1 10)
    {G : ℕ → Met} (runs : Runs B 1 10 G)
    {n : ι → ℕ} (tn : Tendsto n f atTop) :
    ∃ U M, TendstoLocallyUniformlyOn (G ∘ n) B.gm f U ∧
      ∀ᶠ i in f, Kit B U (G (n i)) M := by
  obtain ⟨ε, M, hε, pos, tends, ev⟩ := runs
  have sub : B.hold ⊆ B.slab 1 B.mid ε := fun _ hp =>
    Middle.Base.box_subset hε ⟨hp.1, hp.2.trans_lt ok.last_mid⟩
  have o := ok.slab_open B.mid ε
  refine ⟨_, M, (tends.reindex tn).tendstoLocallyUniformlyOn, ?_⟩
  filter_upwards [tn.eventually ev] with i h
  exact ⟨ok, pos, sub, o, fun _ hp => hp.2.trans ok.mid_hi,
    fun _ hp => ⟨(h _ hp).1.cd.of_le (by decide),
      mem_of_superset (o.mem_nhds hp) fun _ hx => (h _ hx).1.sliced⟩,
    fun _ hp => (h _ (sub hp)).2.1, fun _ hp => (h _ hp).2.2 zero_lt_one⟩

public lemma of_ref [ReferenceAPI] (ok : B.Ok 1 10) (tail : B.StaticTail μ) :
    ∃ U M, Kit B U B.gm M := by
  have he := ReferenceAPI.end_static (le_refl _) ok tail
  obtain ⟨U, M, -, h⟩ := of_runs ok (ReferenceAPI.runs (le_refl _) ok he) tendsto_id
  exact ⟨U, M, h.exists.choose_spec⟩

/-- Path properties used also at reference level by the Attach verification. -/
public theorem referencePaths [ReferenceAPI] [Geometry.TubeAPI] [PathTheory] [PushAPI] :
    Middle.SafePathsAPI where
  ref hk ok tail := by
    obtain ⟨_, _, k⟩ := of_ref (ok.of_le hk (by decide)) tail
    exact k.safe

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Crease.Through.referencePaths

/-! ## Stability -/

public lemma pick {α : Type} [Nonempty α] {P : ι → α → Prop} (h : ∀ᶠ i in l, ∃ x, P i x) :
    ∃ x : ι → α, ∀ᶠ i in l, P i (x i) := by
  classical
  exact ⟨fun i => Classical.epsilon (P i), h.mono fun _ h => Classical.epsilon_spec h⟩

public lemma all_x {α : Type} [Nonempty α] {P : ι → α → Prop}
    (h : ∀ x : ι → α, ∀ᶠ i in l, P i (x i)) :
    ∀ᶠ i in l, ∀ x, P i x := by
  by_contra! hh
  obtain ⟨x, hx⟩ := pick hh
  exact (h x).frequently hx

public lemma assuming {P Q : ι → Prop} (h : (∀ᶠ i in l, P i) → (∀ᶠ i in l, Q i)) :
    ∀ᶠ i in l, P i → Q i := by
  by_cases p : ∃ᶠ i in l, P i
  · exact (h (Ultrafilter.frequently_iff_eventually.mp p)).mono fun _ q _ => q
  exact (not_frequently.mp p).mono fun _ np p => (np p).elim

open Geometry

local notation "tubeE" => tube rim stop (Iic 0)
local notation "full" => tube rim stop univ

structure Shift (l : Ultrafilter ι) (B : Middle.Base)
    (g : Met) (E G : ι → Met) (σ : Shaft) (s m D : ℝ) (z : ι → V 3) where
  y : V 3
  valid : ∃ ge, σ.Valid ge B
  ref : Probe g B.gm B σ s m D y
  source : ∀ᶠ i in l, tx s (z i) ∈ tubeE
  near : Tendsto z l (𝓝 y)
  labels (u : V 3) : B.A u ≤ B.last ↔ u ∈ labels eCoords

  tube : Setup g rim stop
  tubes : ∀ᶠ i in l, Setup (E i) rim stop
  lim : TendstoLocallyUniformlyOn E g l full

  μ : ℝ
  tail : B.StaticTail μ
  K : Set (V 4)
  W : Set (V 4)
  M : ℝ
  N : ℝ
  kit : Kit B K B.gm M
  kits : ∀ᶠ i in l, Kit B W (G i) N
  glim : TendstoLocallyUniformlyOn G B.gm l W

lemma tube_good {S : Set (V 4)} (h : ∀ x ∈ S, Bichar.Regular g x) :
    (ofSlice g).GoodOn S :=
  goodOn_ofSlice (fun _ hx => (h _ hx).sliced)
    fun _ hx => (h _ hx).cd.continuousAt.continuousWithinAt

lemma tube_clock {S : Set (V 4)} (h : ∀ x ∈ S, Bichar.Regular g x) :
    (ofSlice g).TemporalOn (fun x : V 4 => x 0) S :=
  temporalOn_ofSlice fun _ hx => (h _ hx).sliced

lemma rim_full (h : rad (sp p) = rim) : p ∈ full :=
  ⟨trivial, h.ge, h.le.trans (by norm_num [rim, stop])⟩

lemma rim_step [TubeAPI] [PathTheory] (t : Setup g rim stop) (h : rad (sp p) = rim) :
    ∃ q, (ofSlice g).Chron full p q := by
  let ρ := fun p : V 4 => rad (sp p)
  have ne := rad_pos_iff.mp (rim_pos.trans_le h.ge)
  have ta : (ofSlice g).TemporalAt ρ p := by
    refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
      ((contDiffAt_rad ne).comp p (spCLM 3).contDiff.contDiffAt), ?_⟩
    intro v hv hn
    rw [jac_line, ← grad_dot]
    exact t.inner rim_pos.ne' p h v hv hn
  obtain ⟨S, o, sub, reg, cv⟩ := t.nhds ordConnected_univ
  have good := tube_good reg
  have hp := rim_full h
  let V := {x ∈ S | (ofSlice g).TemporalAt ρ x ∧ ρ x ≤ stop}
  have nb : V ∈ 𝓝 p := by
    have ev := ta.eventually good (sub hp)
    rw [o.nhdsWithin_eq (sub hp)] at ev
    exact inter_mem (o.mem_nhds (sub hp)) (inter_mem ev
      ((continuous_rad.comp continuous_sp).continuousAt (ge_mem_nhds (h.trans_lt t.lt))))
  have s : V ⊆ S := fun _ hx => hx.1
  obtain ⟨q, j⟩ := ((good.mono s).frequent_chron nb).1.exists
  have ht : (ofSlice g).TemporalOn ρ V := fun _ hx => hx.2.1
  have lt := j.temporal_lt (good.mono s) ht
  exact ⟨q, cv.chron good (j.mono s) hp ⟨trivial, h.ge.trans lt.le, j.right_mem.2.2⟩⟩

lemma split_top [PathTheory] (t : Setup g rim stop) (j : (ofSlice g).Chron full p q)
    (hp : p 0 < 0) (hq : 0 < q 0) :
    ∃ u, (ofSlice g).Chron tubeE p (tx 0 u) := by
  obtain ⟨c, hc, m, rfl, rfl⟩ := j
  obtain ⟨a, ha, e⟩ := intermediate_value_Ioo zero_le_one
    ((continuous_apply 0).comp_continuousOn hc.continuousOn) ⟨hp, hq⟩
  change (c a : V 4) 0 = 0 at e
  have j := hc.chron_of_lt m ha.1 (Icc_subset_Icc le_rfl ha.2.le)
  refine ⟨sp (c a), ?_⟩
  rw [show tx 0 (sp (c a)) = c a by rw [← e, tx_sp]]
  exact j.restrict (tube_good t.reg) fun _ _ r =>
    ⟨(r.temporal_le (tube_clock t.reg)).trans e.le, r.left_mem.2⟩

variable {s D : ℝ} {z w : ι → V 3} {E : ι → Met}

public lemma limit_tx (t : ℝ) (h : Tendsto z l (𝓝 u)) :
    Tendsto (fun i => tx t (z i)) l (𝓝 (tx t u)) :=
  ((continuous_const.tx continuous_id).tendsto u).comp h

public lemma extract_tx {t : ℝ} (h : Tendsto (fun i => tx t (z i)) l (𝓝 p)) :
    ∃ u, Tendsto z l (𝓝 u) ∧ p = tx t u :=
  have s : Tendsto z l (𝓝 (sp p)) :=
    ((continuous_sp.tendsto p).comp h).congr fun _ => sp_tx ..
  ⟨_, s, tendsto_nhds_unique h (limit_tx t s)⟩

variable {σ : Shaft}

namespace Shift

variable (d : Shift l B g E G σ s m D z)
include d

lemma tube₀ : Tube g rim stop (Iic 0) := d.tube.mono (subset_univ _)

lemma tubes₀ : ∀ᶠ i in l, Tube (E i) rim stop (Iic 0) :=
  d.tubes.mono fun _ t => t.mono (subset_univ _)

lemma lim₀ : TendstoLocallyUniformlyOn E g l tubeE := d.lim.mono (tube_mono (subset_univ _))

lemma sub : B.hold ⊆ d.W := d.kits.exists.choose_spec.sub

variable [TubeAPI]

lemma hit (hx : Tendsto x l (𝓝 p))
    (h : ∀ᶠ i in l, (ofSlice (E i)).Causal tubeE (x i) (tx 0 (w i))) :
    ∃ u, Tendsto w l (𝓝 u) ∧ (ofSlice g).Causal tubeE p (tx 0 u) := by
  obtain ⟨u, -, hu⟩ := grab isCompact_annulus
    (h.mono fun _ c => (tx_mem_eCoords.mp c.right_mem).2)
  exact ⟨_, hu, d.tube₀.causal_limit isClosed_Iic d.lim₀ d.tubes₀ h hx (limit_tx 0 hu)⟩

lemma arrival (hs : ∀ᶠ i in l, x i 0 = s)
    (h : ∀ᶠ i in l, (ofSlice (E i)).Causal tubeE (x i) (tx 0 (w i))) :
    ∃ p : V 4, ∃ u, p 0 = s ∧ Tendsto w l (𝓝 u) ∧ (ofSlice g).Causal tubeE p (tx 0 u) := by
  obtain ⟨p, hp, hx⟩ := grab (f := x) (compact_tx (isCompact_singleton (x := s)) isCompact_annulus)
    ((h.and hs).mono fun _ hh => ⟨hh.2, hh.1.left_mem.2⟩)
  obtain ⟨_, hu, c⟩ := d.hit hx h
  exact ⟨_, _, hp.1, hu, c⟩

lemma shine (hx : Tendsto x l (𝓝 p)) (ex : ∀ᶠ i in l, x i ∈ tubeE)
    (hy : Tendsto y l (𝓝 q)) (ey : ∀ᶠ i in l, y i ∈ tubeE)
    (h : (ofSlice g).Chron tubeE p q) :
    ∀ᶠ i in l, (ofSlice (E i)).Chron tubeE (x i) (y i) := by
  filter_upwards [ex, ey, d.tube₀.chron_limit ordConnected_Iic d.lim₀ h hx hy] with i a b c using c a b

lemma reached (h : ∀ᶠ i in l, Reached (E i) (G i) B s (w i)) :
    ∃ u, Tendsto w l (𝓝 u) ∧ Reached g B.gm B s u := by
  obtain ⟨p, h⟩ := pick h
  obtain ⟨x, h⟩ := pick h
  obtain ⟨p₀, u, hp₀, hx, c⟩ := d.arrival (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1)
  have ha := limit_tx 0 ((contDiff_invert.continuous.tendsto u).comp hx)
  obtain ⟨a, q, ha', hq, j⟩ := d.kit.limit d.kits (d.glim.mono d.sub)
    (h.mono fun _ h => h.2.2) (Or.inl ha)
  obtain rfl := tendsto_nhds_unique ha' ha
  obtain ⟨v, hw, rfl⟩ := extract_tx hq
  exact ⟨_, hw, p₀, u, hp₀, c, j⟩

omit d [TubeAPI] in
lemma gate {gm : Met} (h : Reached g gm B s u) : tx 1 u ∈ B.hold := by
  obtain ⟨_, _, _, _, j⟩ := h
  exact j.right_mem

variable [PathTheory]

lemma send (hx : Tendsto x l (𝓝 p)) (ex : ∀ᶠ i in l, x i ∈ B.hold)
    (hy : Tendsto y l (𝓝 q)) (ey : ∀ᶠ i in l, y i ∈ B.hold)
    (h : (ofSlice B.gm).Chron B.hold p q) :
    ∀ᶠ i in l, (ofSlice (G i)).Chron B.hold (x i) (y i) :=
  d.kit.send d.kits d.glim hx ex hy ey h

omit d in
lemma step -- also at the rim, by inflow
    (t : Setup g rim stop) (h : rad (sp p) ∈ Icc rim 0.135) :
    ∃ q, (ofSlice g).Chron full p q := by
  rcases h.1.eq_or_lt with h|hl
  · exact rim_step t h.symm
  have n : full ∈ 𝓝 p := by
    have h' := Icc_mem_nhds hl (h.2.trans_lt (by norm_num [stop] : (0.135 : ℝ) < stop))
    exact mem_of_superset ((continuous_rad.comp continuous_sp).continuousAt h')
      (fun _ hx => ⟨trivial, hx⟩)
  exact ((tube_good t.reg).frequent_chron n).1.exists

/-- Hit the top, allowing the leg to collapse. -/
lemma ankle (hx : Tendsto x l (𝓝 p)) (ex : ∀ᶠ i in l, x i ∈ tubeE)
    (hr : rad (sp p) ∈ Icc rim 0.135)
    (h : p = tx 0 u ∨ (ofSlice g).Chron tubeE p (tx 0 u)) :
    ∃ w, Tendsto w l (𝓝 u) ∧ ∀ᶠ i in l,
      tx 0 (w i) ∈ tubeE ∧
        (x i = tx 0 (w i) ∨ (ofSlice (E i)).Chron tubeE (x i) (tx 0 (w i))) := by
  rcases h.symm with j|ht
  · exact ⟨_, tendsto_const_nhds,
      (d.shine hx ex tendsto_const_nhds (.of_forall fun _ => j.right_mem) j).mono
        (fun _ ji => ⟨ji.right_mem, .inr ji⟩)⟩
  obtain ⟨q, j⟩ := step d.tube hr
  have ht0 : p 0 = 0 := ht ▸ rfl
  have lt := ht0.symm.trans_lt (j.temporal_lt (tube_good d.tube.reg) (tube_clock d.tube.reg))
  have ev := d.tube.chron_limit ordConnected_univ d.lim j hx tendsto_const_nhds
  have ev' : ∀ᶠ i in l, ∃ w, tx 0 w ∈ tubeE ∧
      (x i = tx 0 w ∨ (ofSlice (E i)).Chron tubeE (x i) (tx 0 w)) := by
    filter_upwards [d.tubes, ex, ev] with i t xi step
    rcases (show x i 0 ≤ 0 from xi.1).eq_or_lt with e|neg
    · have eq : tx 0 (sp (x i)) = x i := by rw [← e, tx_sp]
      exact ⟨_, eq.symm ▸ xi, .inl eq.symm⟩
    obtain ⟨w, h⟩ := split_top t (step ⟨trivial, xi.2⟩ j.right_mem) neg lt
    exact ⟨w, h.right_mem, .inr h⟩
  obtain ⟨w, hw⟩ := pick ev'
  have c : ∀ᶠ i in l, (ofSlice (E i)).Causal tubeE (x i) (tx 0 (w i)) := by
    filter_upwards [hw, d.tubes₀] with i h t
    rcases h.2 with e|j
    · rw [e]; exact .refl h.1
    · exact j.causal (tube_good t.reg)
  obtain ⟨v, tw, c⟩ := d.hit hx c
  have h : p = tx 0 v := by
    by_contra ne
    exact (c.temporal_lt (tube_good d.tube₀.reg) (tube_clock d.tube₀.reg) ne).ne ht0
  obtain rfl : v = u := by simpa using congrArg sp (h.symm.trans ht)
  exact ⟨w, tw, hw⟩

omit d [TubeAPI] [PathTheory] in
lemma viaE (ht : ∀ᶠ i in l, -D ≤ x i 0) (ex : ∀ᶠ i in l, x i ∈ tubeE) :
    ∃ p ∈ tubeE, -D ≤ p 0 ∧ Tendsto x l (𝓝 p) := by
  obtain ⟨p, hp, hx⟩ := grab (f := x) (compact_tx
    (isCompact_Icc (a := -D) (b := 0)) isCompact_annulus)
    ((ht.and ex).mono fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  exact ⟨p, ⟨hp.1.2, hp.2⟩, hp.1.1, hx⟩

omit [PathTheory] in
lemma high : ∀ᶠ i in l, ∀ p ∈ eCoords, -D ≤ p 0 → 0.183 ≤ rad (sp p) →
    (ofSlice (E i)).Chron eCoords (tx s (z i)) p := by
  refine all_x fun x => assuming fun ex => assuming fun ht => assuming fun hr => ?_
  obtain ⟨p, hp, ht, hx⟩ := viaE ht ex
  exact d.shine (limit_tx s d.near) d.source hx ex
    (d.ref.high hp ht (ge_of_tendsto (((continuous_rad.comp continuous_sp).tendsto _).comp hx) hr))

/-- Transfer inner test. -/
lemma inner : ∀ᶠ i in l, ∀ p ∈ eCoords, -D ≤ p 0 → rad (sp p) ≤ 0.135 →
    (∃ u, radClock u < 1 ∧
      (p = tx 0 u ∨ (ofSlice (E i)).Chron eCoords p (tx 0 u))) ∨
      ∀ u, Reached (E i) (G i) B s u →
        ∃ w, 1 / 20 < radClock w ∧
          (p = tx 0 w ∨ (ofSlice (E i)).Chron eCoords p (tx 0 w)) ∧
            (ofSlice (G i)).Chron B.hold (tx 0 (invert w)) (tx 1 u) := by
  refine all_x fun x => assuming fun ex => assuming fun ht => assuming fun hr => ?_
  obtain ⟨p, hp, ht, hx⟩ := viaE ht ex
  have rp : rad (sp p) ≤ 0.135 :=
    le_of_tendsto (((continuous_rad.comp continuous_sp).tendsto _).comp hx) hr
  rcases d.ref.inner hp ht rp with ⟨w₀, rw, j⟩|all
  · obtain ⟨w, tw, h⟩ := d.ankle hx ex ⟨hp.2.1, rp⟩ j
    filter_upwards [h, ((continuous_radClock.tendsto _).comp tw) (gt_mem_nhds rw)] with i h hr
    exact .inl ⟨_, hr, h.2⟩
  refine Ultrafilter.eventually_or.mpr (.inr ?_)
  refine all_x fun u => assuming fun hu => ?_
  obtain ⟨u₀, tu, reached⟩ := d.reached hu
  obtain ⟨w₀, rw, j, j'⟩ := all _ reached
  obtain ⟨w, tw, h⟩ := d.ankle hx ex ⟨hp.2.1, rp⟩ j
  have start : ∀ᶠ i in l, tx 0 (invert (w i)) ∈ B.hold := h.mono fun _ h =>
    hold_tx.mpr ⟨⟨le_rfl, zero_le_one⟩, (d.labels _).mpr (invert_mem_labels h.1)⟩
  have end_leg := d.send (limit_tx 0 ((contDiff_invert.continuous.tendsto _).comp tw)) start
    (limit_tx 1 tu) (hu.mono fun _ => gate) j'
  filter_upwards [h, end_leg, ((continuous_radClock.tendsto _).comp tw) (lt_mem_nhds rw)]
    with i h ji hr
  exact ⟨_, hr, h.2, ji⟩

variable [PushAPI]

/-- Out the tail we have strict access, both to a low gate label and off the side. -/
lemma drift (mem : ∀ᶠ i in l, x i ∈ B.hold) (ht : ∀ᶠ i in l, x i 0 < 1) :
    (∃ p ∈ B.hold, Tendsto x l (𝓝 p)) ∨
      ∀ᶠ i in l, ∃ u, B.A u < B.last ∧ L (B.Z u) < m ∧
        (ofSlice (G i)).Chron B.hold (x i) (tx 1 u) := by
  obtain ⟨a, low⟩ := label_low d.kit.ok d.tail d.ref.low
  by_cases tail : ∀ᶠ i in l, Far.t (x i) < a - d.N
  · right
    filter_upwards [tail, mem, d.kits, ht] with i hit hp k ht
    have small (q : V 4) (j : (ofSlice (G i)).Causal B.hold (x i) q) :=
      low q j.right_mem (by linarith only [hit, (abs_le.mp (k.distance j)).1])
    obtain ⟨q, eq, j⟩ := k.ahead hp ht (fun q c => (small q c).1)
    obtain ⟨ha, hl⟩ := small _ (j.causal (k.good.mono k.sub))
    exact ⟨sp q, ha, hl, (show q = tx 1 (sp q) by rw [← eq, tx_sp]) ▸ j⟩
  push Not at tail
  obtain ⟨p, hp, hx⟩ := grab (d.kit.compact _) (mem.and tail)
  exact .inl ⟨_, hp.1, hx⟩

omit [PushAPI] in
lemma resonant (mem : ∀ᶠ i in l, x i ∈ B.hold) (hx : Tendsto x l (𝓝 p))
    (all : ∀ u, Reached g B.gm B s u → (ofSlice B.gm).Chron B.hold p (tx 1 u)) :
    ∀ᶠ i in l, ∀ u, Reached (E i) (G i) B s u → (ofSlice (G i)).Chron B.hold (x i) (tx 1 u) := by
  refine all_x fun u => assuming fun hu => ?_
  obtain ⟨u₀, tu, reached⟩ := d.reached hu
  exact d.send hx mem (limit_tx 1 tu) (hu.mono fun _ => gate) (all _ reached)

/-- Transfer front test. -/
lemma front : ∀ᶠ i in l, ∀ z, B.A z ≤ B.last → -1 ≤ radClock z →
    (∃ u, L (B.Z u) < m ∧ (ofSlice (G i)).Chron B.hold (tx 0 z) (tx 1 u)) ∨
      ∀ u, Reached (E i) (G i) B s u → (ofSlice (G i)).Chron B.hold (tx 0 z) (tx 1 u) := by
  refine all_x fun w => assuming fun hw => assuming fun hr => ?_
  have mem : ∀ᶠ i in l, tx 0 (w i) ∈ B.hold :=
    hw.mono fun _ hi => hold_tx.mpr ⟨⟨le_rfl, zero_le_one⟩, hi⟩
  rcases (d.drift mem (.of_forall fun _ => zero_lt_one)).symm with tail|⟨p, hp, hx⟩
  · exact tail.mono fun _ ⟨_, _, hl, j⟩ => .inl ⟨_, hl, j⟩
  obtain ⟨z, tw, rfl⟩ := extract_tx hx
  have hz := ge_of_tendsto ((continuous_radClock.tendsto _).comp tw) hr
  rcases d.ref.front (hold_tx.mp hp).2 hz with ⟨u, hu, j⟩|all
  · have ev := d.send hx mem tendsto_const_nhds (Eventually.of_forall fun _ => j.right_mem) j
    exact ev.mono fun _ ji => Or.inl ⟨u, hu, ji⟩
  exact (d.resonant mem hx all).mono fun _ => Or.inr

/-- Transfer illumination, even when its middle leg collapses. -/
lemma litUp (hx : Tendsto x l (𝓝 p)) (mem : ∀ᶠ i in l, x i ∈ B.hold)
    (lit : LitUp g B.gm B s d.y p) :
    ∀ᶠ i in l, LitUp (E i) (G i) B s (z i) (x i) := by
  obtain ⟨u, j, case⟩ := lit
  rcases case.symm with j'|rfl
  · filter_upwards [
      d.shine (limit_tx s d.near) d.source tendsto_const_nhds
        (Eventually.of_forall fun _ => j.right_mem) j,
      d.send tendsto_const_nhds (Eventually.of_forall fun _ => j'.left_mem) hx mem j']
      with i ji ji'
    exact ⟨u, ji, Or.inr ji'⟩
  -- Collapsed second leg. Get a foot at each stage.
  have legs : ∀ᶠ i in l, ∃ w, tx 0 w = x i ∨ (ofSlice (G i)).Chron B.hold (tx 0 w) (x i) := by
    filter_upwards [d.kits, mem] with i k hi
    rcases hi.1.1.eq_or_lt with e|pos
    · exact ⟨_, Or.inl ((congrArg (fun t => tx t (sp (x i))) e).trans (tx_sp _))⟩
    obtain ⟨q, eq, c⟩ := k.back hi pos
    exact ⟨sp q, Or.inr (by rw [← eq, tx_sp]; exact c)⟩
  obtain ⟨w, hw⟩ := pick legs
  have causes : ∀ᶠ i in l, (ofSlice (G i)).Causal B.hold (tx 0 (w i)) (x i) := by
    filter_upwards [d.kits, mem, hw] with i k hi h
    rcases h with e|c
    · rw [e]
      exact .refl hi
    exact c.causal (k.good.mono k.sub)
  -- The feet necessarily tend to the limit foot.
  obtain ⟨q, p, tq, tp, c⟩ := d.kit.limit d.kits (d.glim.mono d.sub) causes (Or.inr hx)
  obtain rfl := tendsto_nhds_unique tp hx
  obtain ⟨v, tw, rfl⟩ := extract_tx tq
  obtain rfl : v = invert u := by
    have e : tx 0 v = tx 0 (invert u) := by
      by_contra ne
      have lt := (c.mono d.kit.sub).temporal_lt d.kit.good d.kit.clock ne
      simp only [tx_zero, lt_self_iff_false] at lt
    simpa using congrArg sp e
  -- Invert the feet back, to be precisely reachable in E.
  have b := radClock_annulus (tx_mem_eCoords.mp j.right_mem).2
  have back := (contDiff_invert.continuous.tendsto _).comp tw
  rw [invert_invert (Ioo_subset_Icc_self b)] at back
  have neg : radClock (invert u) < 0 := by
    have high := d.ref.early (tx_zero ..) (j.causal (tube_good d.tube₀.reg))
    rw [radClock_invert (Ioo_subset_Icc_self b), neg_lt_zero, ← not_le, radClock_nonpos]
    exact not_le_of_gt ((show rim < 0.135 by norm_num [rim]).trans high)
  have fit : ∀ᶠ i in l, w i ∈ Panel.labels eCoords ∧ radClock (w i) < 0 :=
    (causes.mono fun _ c => (d.labels _).mp (hold_tx.mp c.left_mem).2).and
      (((continuous_radClock.tendsto _).comp tw) (gt_mem_nhds neg))
  have ev := d.shine (limit_tx s d.near) d.source (limit_tx 0 back)
    (fit.mono fun _ h => invert_of_mem_labels Subset.rfl h.1 h.2) j
  filter_upwards [ev, hw, fit] with i shine leg hw
  refine ⟨invert (w i), shine, ?_⟩
  rwa [invert_invert ⟨(radClock_of_mem_labels Subset.rfl hw.1).le, hw.2.le.trans (by norm_num)⟩]

/-- Transfer side test. -/
lemma side : ∀ᶠ i in l, ∀ q, q ∈ B.hold → B.A (sp q) = B.last →
    LitUp (E i) (G i) B s (z i) q := by
  refine all_x fun x => assuming fun mem => assuming fun sx => ?_
  obtain ⟨a, low⟩ := label_low d.kit.ok d.tail d.ref.low
  obtain ⟨p, hp, hx⟩ := grab (f := x) (d.kit.compact a)
    ((mem.and sx).mono fun _ h => ⟨h.1, le_of_not_gt fun lt => (low _ h.1 lt).1.ne h.2⟩)
  have cp := d.kit.ok.radial.cont.comp continuous_sp
  exact d.litUp hx mem (d.ref.side hp.1 ((isClosed_eq cp continuous_const).mem_of_tendsto hx sx))

lemma alight (hx : Tendsto x l (𝓝 p)) (mem : ∀ᶠ i in l, x i ∈ B.hold)
    (ht : ∀ᶠ i in l, x i 0 < 1) (h : p 0 = 1) (ha : B.A (sp p) < B.last) :
    ∀ᶠ i in l, ∃ u, B.A u < B.last ∧ (ofSlice (G i)).Chron B.hold (x i) (tx 1 u) := by
  have avoid : ∀ᶠ i in l, ∀ q, (ofSlice (G i)).Causal B.hold (x i) q → B.A (sp q) < B.last := by
    refine all_x fun y => assuming fun hy => ?_
    obtain ⟨p', q, hx', ty, j⟩ := d.kit.limit d.kits (d.glim.mono d.sub) hy (.inl hx)
    obtain rfl := tendsto_nhds_unique hx hx'
    obtain rfl : p = q := by
      by_contra ne
      exact ((j.mono d.kit.sub).temporal_lt d.kit.good d.kit.clock ne).not_ge
        (j.right_mem.1.2.trans h.ge)
    exact (((d.kit.ok.radial.cont.comp continuous_sp).tendsto _).comp ty) (gt_mem_nhds ha)
  filter_upwards [mem, ht, d.kits, avoid] with i hp ht k avoid
  obtain ⟨q, eq, j⟩ := k.ahead hp ht avoid
  exact ⟨sp q, avoid _ (j.causal (k.good.mono k.sub)), by rwa [← eq, tx_sp]⟩

omit [PathTheory] [TubeAPI] [PushAPI] in
lemma custody (hx : Tendsto x l (𝓝 p)) (mem : ∀ᶠ i in l, x i ∈ B.hold)
    (h : p ∈ σ.shafted) : ∀ᶠ i in l, x i ∈ σ.shafted := by
  obtain ⟨ge, v⟩ := d.valid
  obtain ⟨r, ⟨ht, hr⟩, rfl⟩ := h
  have hv : r ∈ σ.slab :=
    ⟨⟨ht.1, ht.2.le.trans (sub_le_self _ (mul_nonneg (by norm_num) v.delay.le))⟩,
      hr.1.le, hr.2.le.trans (by norm_num)⟩
  have hs := (v.chart hv).1
  have hm := σ.mid.map_source hs
  have tr : Tendsto (σ.mid.symm ∘ x) l (𝓝 r) := by
    simpa only [σ.mid.left_inv hs] using (σ.mid.symm.continuousAt hm).tendsto.comp hx
  filter_upwards [hx (σ.mid.open_target.mem_nhds hm), mem, tr (v.floor hv),
    (((continuous_apply _).tendsto _).comp tr) (gt_mem_nhds ht.2),
    (((continuous_rad.comp continuous_sp).tendsto _).comp tr)
      (Ioo_mem_nhds hr.1 hr.2)] with i hm hi ht hu hr
  have e : σ.mid ((σ.mid.symm ∘ x) i) = x i := σ.mid.right_inv hm
  exact ⟨_, ⟨⟨ht.1.mp (e.symm ▸ hi.1.1), hu⟩, hr⟩, e⟩

lemma center : ∀ᶠ i in l, ∀ q ∈ B.hold, q 0 < 1 →
    LitUp (E i) (G i) B s (z i) q ∨ q ∈ σ.shafted ∨
      (∃ u, B.A u < B.last ∧ (ofSlice (G i)).Chron B.hold q (tx 1 u)) ∨
        ∀ u, Reached (E i) (G i) B s u → (ofSlice (G i)).Chron B.hold q (tx 1 u) := by
  refine all_x fun x => assuming fun mem => assuming fun ht => ?_
  rcases (d.drift mem ht).symm with tail|⟨p, hp, hx⟩
  · exact tail.mono fun _ ⟨u, hu, _, j⟩ => .inr (.inr (.inl ⟨u, hu, j⟩))
  rcases hp.1.2.eq_or_lt with e|lt
  · rcases hp.2.eq_or_lt with side|lt
    · exact (d.litUp hx mem (d.ref.side hp side)).mono fun _ => Or.inl
    · exact (d.alight hx mem ht e lt).mono fun _ h => .inr (.inr (.inl h))
  rcases d.ref.center hp lt with h|h|⟨u, hu, j⟩|all
  · exact (d.litUp hx mem h).mono fun _ => Or.inl
  · exact (d.custody hx mem h).mono fun _ hi => .inr (.inl hi)
  · have ev := d.send hx mem tendsto_const_nhds (Eventually.of_forall fun _ => j.right_mem) j
    exact ev.mono fun _ ji => .inr (.inr (.inl ⟨u, hu, ji⟩))
  · exact (d.resonant mem hx all).mono fun _ h => .inr (.inr (.inr h))

lemma transfer : ∀ᶠ i in l, Probe (E i) (G i) B σ s m D (z i) := by
  have early : ∀ᶠ i in l, ∀ p : V 4, ∀ u, p 0 = s →
      (ofSlice (E i)).Causal eCoords p (tx 0 u) → 0.135 < rad u := by
    refine all_x fun x => all_x fun w => assuming fun hs => assuming fun hit => ?_
    obtain ⟨_, u, e, tw, c⟩ := d.arrival hs hit
    exact ((continuous_rad.tendsto _).comp tw) (lt_mem_nhds (d.ref.early e c))
  have exclude : ∀ᶠ i in l, ∀ u, Reached (E i) (G i) B s u → m < L (B.Z u) := by
    refine all_x fun w => assuming fun hw => ?_
    obtain ⟨u, tw, reach⟩ := d.reached hw
    have hu := (hold_tx.mp (gate reach)).2.trans_lt d.kit.ok.gap
    have tz := (d.kit.ok.mark.cd hu).continuousAt.tendsto.comp tw
    have tl := (L_cd (k := 1) (d.kit.ok.mark.bij.mapsTo hu).1).continuousAt.tendsto.comp tz
    exact tl (lt_mem_nhds (d.ref.exclude reach))
  filter_upwards [early, exclude, d.side, d.front, d.inner, d.high, d.center]
    with i a b c f g h r
  exact ⟨d.ref.low, a _ _, b _, c _, f _, g _, h _, r _⟩

end Shift

section Application
open scoped Assembly.Merger
open Merger BaseStation

variable [BaseStation]

lemma cone_ge (p : V 4) : ∃ c : ℝ, 0 < c ∧
    (ofSlice ge).cone p = ((ofSlice e).cone p).scale c :=
  ⟨_, Real.exp_pos _, Cone.ofSlice_smul (Real.exp_pos _) _⟩

public lemma same : (ofSlice ge).SameCones (ofSlice e) where
  time := by
    funext p
    obtain ⟨c, _, eq⟩ := cone_ge p
    unfold Lor.time
    rw [eq]
    rfl
  causal := by
    funext p v
    obtain ⟨c, hc, eq⟩ := cone_ge p
    unfold Lor.causal
    rw [eq]
    exact propext (Cone.scale_causal _ hc)

lemma restore {y : V 3} (h : Probe e B.gm B σ s m D y) : Probe ge B.gm B σ s m D y :=
  h.transport (congrFun same.causal_rel.symm _) (congrFun same.chron.symm _) B.hi

lemma flow (p : V 4) (h : RadialAt e p) : RadialAt ge p := by
  intro v hv hn
  apply h v _ hn
  exact (show (ofSlice e).causal p v from by rw [← same.causal]; exact hv)

public lemma tube [Bus] : Setup ge rim stop where
  inflow ne p hp r := flow p (Bus.etube.inflow ne p hp r)
  outflow p hp r := flow p (Bus.etube.outflow p hp r)
  inner_nonneg := rim_pos.le
  lt := Bus.etube.lt
  reg p hp := by
    have h := Bus.etube.reg p hp
    refine ⟨?_, h.sliced_near.mono fun _ hs => hs.smul (Real.exp_pos _)⟩
    have hc : ContDiffAt ℝ 2 (fun p : V 4 => Real.exp (2 * stamp 0 (-p 0))) p := by
      simp only [stamp, Pi.zero_apply]
      fun_prop
    exact hc.smul h.cd

/-- The finite communication tests in the actual sequence.
Here the foot correspondence to the side is assumed; see the trim.
`D` will be the Network release delay. -/
public theorem actual [Run] [BaseOK] [Stride] [IField] [ITracks] [EField] [ETracks]
    [Bus] [Network] [ECore] [Deck] [DeckTests] [Mids] [MidsOK]
    [ReferenceAPI] [TubeAPI] [PathTheory] [PushAPI]
    (inside : ECore.src 0 ∈ interior annulus)
    (ok : Deck.ref.Ok 1 10) (tail : Deck.ref.StaticTail μ)
    (labels : ∀ u, Deck.ref.A u ≤ Deck.ref.last ↔ u ∈ labels eCoords)
    (delay : 0 < D) :
    ∃ σ : Shaft, σ.Valid e Deck.ref ∧
    ∃ k : ℕ, 0 < k ∧ ∃ m, ∃ U ∈ 𝓝 (ECore.src 0), ∀ᶠ n in atTop, ∀ z ∈ U,
      Probe (Chambers.ge n) (Mids.gm n) Deck.ref σ (-(k : ℝ) * Chambers.period) m D z := by
  obtain ⟨σ, v, safe⟩ := DeckTests.safe
  refine ⟨σ, v, ?_⟩
  have mul : Tendsto (fun k => k * Stride.reps) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ Stride.pos) tendsto_id
  obtain ⟨k, pos, m, h⟩ := ((eventually_gt_atTop 0).and
    (mul.eventually (safe D delay))).exists
  rw [Nat.cast_mul, neg_mul, mul_assoc, ← neg_mul] at h
  let s := -(k : ℝ) * Chambers.period
  have sn : s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg k)) Chambers.period_pos.le
  suffices ev : ∀ᶠ i in atTop ×ˢ 𝓝 (ECore.src 0),
      Probe (Chambers.ge i.1) (Mids.gm i.1) Deck.ref σ s m D i.2 by
    obtain ⟨_, hn, U, hu, hh⟩ := mem_prod_iff.mp ev
    exact ⟨k, pos, m, U, hu, mem_of_superset hn (fun n hn z hz => hh (a := (n,z)) ⟨hn, hz⟩)⟩
  refine mem_iff_ultrafilter.mpr fun l hl => ?_
  have tn := tendsto_fst.mono_left hl
  have tz := tendsto_snd.mono_left hl
  have lim : TendsCOn (order Run.r) atTop Chambers.ge ge full := fun p _ => ETracks.local p
  obtain ⟨_, _, kit⟩ := of_ref ok tail
  obtain ⟨_, _, glim, kits⟩ := of_runs ok (MidsOK.runs.of_le (by omega)) tn
  let d : Shift l Deck.ref ge (Chambers.ge ∘ Prod.fst) (Mids.gm ∘ Prod.fst) σ s m D Prod.snd := {
    y := _
    valid := ⟨_, v⟩
    ref := restore h
    source := mem_of_superset (tz (mem_interior_iff_mem_nhds.mp inside))
      fun _ hx => tx_mem_eCoords.mpr ⟨sn, hx⟩
    near := tz
    labels := labels
    tube := tube
    tubes := (tn.eventually Network.tubes).mono fun _ hu => hu.2
    lim := (lim.reindex tn).tendstoLocallyUniformlyOn
    μ := μ
    tail := tail
    K := _
    W := _
    M := _
    N := _
    kit := kit
    kits := kits
    glim := glim
  }
  exact d.transfer

end Application

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Through
