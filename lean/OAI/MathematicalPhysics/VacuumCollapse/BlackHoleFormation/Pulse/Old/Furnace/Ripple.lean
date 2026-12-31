module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseOldFurnaceReserve

/-!
# Differences through characteristic preparation

This is the quantitative difference version of the conormal seed estimates
in NP.SE. It is used at positive (standard) blending radius, with
that radius fixed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Furnace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Comparing stored solves: drafting

Compare two solutions at the same (fixed) blending radius.
This part contains difference estimates through the blueprint
stage (including the gauge).
-/

section

open SmoothBranching.Cartan SmoothBranching.Ultra SmoothBranching.NP.G SmoothBranching.NP.SE

variable {r : Rig} {k : Reference} {q : ℝ} {d w : Hy ℝ}

/-- A stored solution and an infinitesimally nearby stored solution
at the same blending radius. -/
structure Ripple [Profile] (P : WP.Buffer r) (ε : Hy ℝ) (a : Hy (SE.Seed r k))
    (a₀ : SE.Seed r k) (b : Hy Batch) (b₀ : Batch) : Prop extends Drift ε a a₀ where
  left : Ev (Stored P a b)
  right : Stored P a₀ b₀

lemma rank_sub (x : V 4) (l m : Mat 6 6) :
    rank x (l - m) = rank x l - rank x m := by
  funext i
  simp only [rank, lin_upper.map_sub, Pi.sub_apply, mul_sub]

lemma row_sub (x : V 4) (u v : WVal) :
    readRow (u - v) x = readRow u x - readRow v x := by
  simp only [readRow, lin_wRow.map_sub, evalOne, Pi.sub_apply, smul_sub,
    Finset.sum_sub_distrib]

lemma wrap_sub {ι : Type} (κ : ℝ) (g h : V 4 → ι → ℝ) (x : V 4) :
    wrap κ (fun z => g z - h z) x = wrap κ g x - wrap κ h x := by
  unfold wrap
  split
  · exact smul_sub ..
  · exact (sub_self _).symm

lemma fill_diff {ι : Type} [Fintype ι] {p : ι → ℕ} {f g : Hy (V 4 → ι → ℝ)}
    (h : Kit r k) (s : View r q d)
    (hf : ∀ t : SE.Station r k q d, t.Toll w (fun z => act p d (f z) - act p d (g z))) :
    s.Fee p w (fun z => fill k f z - fill k g z) := by
  refine (h.fee_fill (g := fun z => f z - g z) s ?_).congr
    (.of_forall (.of_forall fun z => (wrap_sub ..).symm))
  simpa only [act_sub]

namespace Ripple

variable [Profile] {P : WP.Buffer r} {a₀ : SE.Seed r k} {b₀ : Batch}
  {ε : Hy ℝ} {a : Hy (SE.Seed r k)} {b : Hy Batch}
  (h : Ripple P ε a a₀ b b₀)
include h

lemma kit : Kit r k := h.right.adm.kit

variable (s : View r q d)

include s in
lemma wt : ε * d ^ q ≺ 1 := s.weight_tiny h.tiny

variable [IntegralAPI] (t : SE.Station r k q d)

/-! Compare in three steps just as in the blueprint construction.

First the shift and target curvatures (news integration estimates).
The blending contributions cancel, so in particular we get our
estimate on the reset, hence the initial draft. We need stability
of the fixed draft on microscopic and macroscopic scales, which we
get respectively from comparison with the quiet solution and
the `fine` condition at the shadow point.

Next adjust transverse derivatives to match the curvature prescription
(`needle` uses the mismatch between actual and target curvatures).
This gives the estimate on the uncorrected field.

Finally estimate the current to control the gauge.
-/

lemma inputs :
    (∀ i, t.Toll (ε * d ^ q) (fun p => outS k d a.f i p - outS k d a₀.f i p)) ∧
    t.Toll (ε * d ^ q) (fun p => outL k d a.f p - outL k d a₀.f p) ∧
    ∀ i, t.Toll (ε * d ^ q) (fun p => outE k d a.f i p - outE k d a₀.f i p) := by
  have hk := h.right.adm.decay
  have hf := h.left.mono fun hl => hl.adm.decay
  have v := IntegralAPI.difference hk (h.left.mono fun hl => hl.adm.data) h.pos h.tiny.bound
    h.close t.round t.allowed
  exact ⟨fun i => t.toll_of (hf.mono fun hf _ hp =>
      (t.kit.cdS d hf hp i).sub (t.kit.cdS d hk hp i)) (v.shift_est i),
    t.toll_of (hf.mono fun hf _ hp =>
      (t.kit.cdGoals d hf hp).1.sub (t.kit.cdGoals d hk hp).1) v.lv,
    fun i => t.toll_of (hf.mono fun hf _ hp =>
      ((t.kit.cdGoals d hf hp).2 i).sub ((t.kit.cdGoals d hk hp).2 i)) (v.va i)⟩

lemma changeE (i) :
    t.Toll (ε * d ^ q) (fun p => boostAdj d (a.changeE p i) - boostAdj d (a₀.changeE p i)) := by
  refine ((h.inputs t).1 i).on_cyl ?_
  filter_upwards [h.radius] with _ he p _
  simp only [Seed.changeE, Seed.β, he, (lin_boostAdj _).map_sub, sub_sub_sub_cancel_right,
    outS]

lemma reset : s.Fee pW (ε * d ^ q) (fun z => fill k a.reset z - fill k a₀.reset z) := by
  refine fill_diff h.kit s fun t => (t.toll_w.smul (SE.Station.Toll.sum fun i =>
    (t.toll_nE i).rank (h.changeE t i))).on_cyl ?_
  filter_upwards [t.ring.nz] with _ hd p _
  simp only [Seed.scale_reset _ hd, rank_sub, Finset.sum_sub_distrib, smul_sub]

variable [RefAPI]

lemma solid_draft₀ : s.Solid a₀.draft := by
  by_cases hd : d ≺ 1
  · exact (h.right.adm.visit s hd).regime.solid_draft s
  obtain ⟨_, hf, x, hx, hn⟩ := (s.sample.cases.resolve_left fun h => hd h.1).resolve_left
    (fun h => hd h.1)
  have hn : Near (𝓝 x) s.z := by simpa only [View.z, hf, id_eq] using hn
  refine s.local_solid hf hn (h.right.fine x hx ?_).1
  rintro rfl; exact hd (s.sample.early hn).1

lemma draft : s.Gap pW (ε * d ^ q) a.draft a₀.draft := by
  refine .of_diff (h.solid_draft₀ s).fee ((h.reset s).congr ?_) (h.wt s).bound
  filter_upwards [h.radius] with _ he
  exact .of_forall fun _ => by simp only [Seed.draft, Seed.blend, Seed.β, he,
    add_sub_add_left_eq_sub]

variable [ReducedAPI] [GaugeAPI]

include s in
lemma delta :
    t.Toll (ε * d ^ q) (fun p => boostAdj d (a.deltaL p) - boostAdj d (a₀.deltaL p)) ∧
    ∀ i, t.Toll (ε * d ^ q) (fun p => d • boostAdj d (a.deltaE p i) -
      d • boostAdj d (a₀.deltaE p i)) := by
  have v := t.toll_actual (fun s => h.solid_draft₀ s) (fun s => h.draft s) (h.wt s)
  simp only [Seed.deltaL, Seed.deltaE, (lin_boostAdj _).map_sub, smul_sub]
  exact ⟨(v.1.sub (h.inputs t).2.1).on_cyl (.of_forall fun _ _ => sub_sub_sub_comm ..),
    fun i => (((h.inputs t).2.2 i).sub (v.2 i)).on_cyl
      (.of_forall fun _ _ => sub_sub_sub_comm ..)⟩

lemma needle : s.Fee (raise pW 2) (ε * d ^ q)
    (fun z => fill k a.needle z - fill k a₀.needle z) := by
  refine fill_diff h.kit s fun t =>
    ((t.toll_w.pow 2).smul ((t.toll_nV.rank (h.delta s t).1).add
      (SE.Station.Toll.sum fun i => (t.toll_nE i).rank ((h.delta s t).2 i)))).on_cyl ?_
  filter_upwards [t.ring.nz] with _ hd p _
  rw [Seed.scale_needle _ hd, Seed.scale_needle _ hd, ← smul_sub]
  simp only [rank_sub, Finset.sum_sub_distrib, ← sub_add_sub_comm]

variable [SampleAPI] [ProfileAPI]

lemma base : Controlled r 1 a₀.u a₀.h := h.right.adm.controlled

lemma field : s.Gap pW (ε * d ^ q) a.u a₀.u := by
  refine .of_diff (h.base.solid s).fee ?_ (h.wt s).bound
  simp only [Seed.u, ← sub_add_sub_comm, ← smul_sub]
  exact (h.draft s).diff.add (h.needle s).times

lemma drive_gap : s.Gap pH (ε * d ^ q) (drive r.b a.u) (drive r.b a₀.u) :=
  (h.base.solid s).drive_gap (h.field s) (h.wt s)

lemma current_gap : s.Gap pR (ε * d ^ q) (current r a.u) (current r a₀.u) :=
  (h.base.solid s).residual_gap (h.field s) (h.drive_gap s) (h.wt s)

lemma last : s.Fee (raise pH 2) (ε * d ^ q) (fun z => fill k a.last z - fill k a₀.last z) := by
  refine fill_diff h.kit s fun t => ?_
  have g := t.toll_of_view (f := fun z => act pR d (current r a.u z - current r a₀.u z))
    fun s _ => (h.current_gap s).diff
  simp only [Seed.last, scale_row, ← row_sub, ← act_sub]
  exact g.readRow t.toll_nV

lemma gauge_gap : s.Gap pH (ε * d ^ q) a.h a₀.h := by
  refine .of_diff (h.base.hg s).left ?_ (h.wt s).bound
  simp only [Seed.h, ← sub_add_sub_comm, ← smul_sub]
  exact (h.drive_gap s).diff.add (h.last s).times

/-- Also get the unit estimates relative to the quiet solution,
by triangle inequality. This will ensure safe indicial transport. -/
lemma controlled : Controlled r 1 a.u a.h where
  bound := .rfl
  solid s := (h.base.solid s).perturb (h.field s) (h.wt s)
  wg s := ((h.field s).mono (h.tiny.bound.mul .rfl)).trans (h.base.wg s)
  hg s := ((h.gauge_gap s).mono (h.tiny.bound.mul .rfl)).trans (h.base.hg s)

end Ripple

end

/-!
## Comparing stored solves: indicial correction

We do not need continuity of formal solutions produced e.g. by Borel.
We **do** need continuity of the representatives through second jet.
These result from solving one specific indicial transport.
-/

section

open SmoothBranching.Cartan SmoothBranching.Ultra SmoothBranching.NP.G SmoothBranching.NP.SE SmoothBranching.NP.Clock SmoothBranching.NP.SE.Formal

variable {r : Rig} {k : Reference} {q : ℝ} {d w : Hy ℝ} {c : Hy (V 4)}

lemma flow_diff {ι : Type} [Fintype ι] {A B : V 4 → Transport.Op ι}
    {u v f g : V 4 → ι → ℝ} (h : Transport.Flow A f u) (j : Transport.Flow B g v) :
    Transport.Flow A (fun y => f y - g y + (A y - B y) (v y)) (fun y => u y - v y) where
  coeff := h.coeff
  source c hc := ((h.source c hc).sub (j.source c hc)).add
    (((h.coeff c hc).sub (j.coeff c hc)).clm (j.fast.sm c hc))
  fast := ⟨fun c hc => (h.fast.sm c hc).sub (j.fast.sm c hc),
    fun c hc ht n => (h.fast.decay c hc ht n).sub (j.fast.decay c hc ht n)⟩
  ode c hc := by
    filter_upwards [h.ode c hc, j.ode c hc, (h.fast.sm c hc).eventually,
      (j.fast.sm c hc).eventually] with x hu hv su sv
    rw [pd_fun_sub su.diff sv.diff, hu, hv, map_sub, sub_apply]
    abel

lemma coeff_sub (κ : ℝ) (m : ℕ) (f g : WField) (x : V 4) :
    Formal.coeff κ m (fun y => f y - g y) x = Formal.coeff κ m f x - Formal.coeff κ m g x := by
  unfold Formal.coeff SE.extend
  rw [← wrap_sub]
  simp only [unpack, ← act_sub]
  rfl

lemma close_lead {κ : ℝ} {f g : Hy WField} (hr : SE.Collar r κ)
    (hc : Ev (c ∈ cyl)) (h : Close w f g c) :
    Close w (lead (depth r) cross 1 f) (lead (depth r) cross 1 g) c := by
  refine ⟨hr.lead_cost hc h.left _, hr.lead_cost hc h.right _,
    (hr.lead_cost hc h.diff 1).congr ?_⟩
  filter_upwards [h.left.sm, h.right.sm] with _ hf hg
  filter_upwards [hf.eventually, hg.eventually] with _ hf hg
  simp only [lead, along, fderiv_fun_sub hf.diff hg.diff, sub_apply,
    smul_sub]

lemma close_step {κ : ℝ} {f g : Hy WField} (hr : SE.Collar r κ)
    (hc : RingPoint q d c)
    (h : ∀ s : View r q d, Ev (s.z = cz c) → s.Gap pR w f g) :
    Close w (step r 0 f) (step r 0 g) c := by
  refine close_lead hr hc.mem ⟨hr.fee_window hc (fun s he => (h s he).left),
    hr.fee_window hc (fun s he => (h s he).right), ?_⟩
  simpa only [Lens.read_sub] using hr.fee_window hc fun s he => (h s he).diff

lemma gap_sub {p : Slot → ℕ} {s : View r q d} {f g u v : Hy WField}
    (hf : s.Gap p w f g) (hu : s.Gap p w u v) :
    s.Gap p w (fun y => f y - u y) (fun y => g y - v y) := by
  simp only [View.Gap, Lens.read_sub]
  exact hf.close.sub hu.close

lemma close_columns {ι : Type} [Fintype ι] {f g : Hy (ι → V 4 → ι → ℝ)}
    (h : ∀ i, Close w (f i) (g i) c) :
    Close w (fun y => Transport.columns (fun i => f i y))
      (fun y => Transport.columns (fun i => g i y)) c := by
  have s : Close w (fun y i => f i y) (fun y i => g i y) c := .pi h
  have j := s.map Transport.columns
  exact j

namespace Ripple

variable [Profile] {P : WP.Buffer r} {a₀ : SE.Seed r k} {b₀ : Batch}
  {ε : Hy ℝ} {a : Hy (SE.Seed r k)} {b : Hy Batch}
  (h : Ripple P ε a a₀ b b₀)
include h

variable [SampleAPI] [IntegralAPI] [RefAPI] [ReducedAPI] [GaugeAPI] [ProfileAPI]

/-! Compare the indicial source and drift matrices at cylinder points.
In particular, in estimating drift, just as in formal preparation,
probe by constant columns and note that we retain stability of the
fields at the face. We need the differences of the resulting columns. -/

lemma residuals (s : View r q d) :
    s.Gap pR (ε * d ^ q) (residual r.b a.u a.h) (residual r.b a₀.u a₀.h) :=
  (h.base.solid s).residual_gap (h.field s) (h.gauge_gap s) (h.wt s)

lemma sources (hc : RingPoint q d c) :
    Close (ε * d ^ q) (source r 0 a.u a.h) (source r 0 a₀.u a₀.h) c :=
  (cost_normalizer h.kit.collar 0 hc.mem).close.smul
    (close_step h.kit.collar hc fun s _ => h.residuals s)

lemma columns (hc : RingPoint q d c) (i : Slot) :
    Close (ε * d ^ q) (col r k.κ 0 a.u a.h i) (col r k.κ 0 a₀.u a₀.h i) c := by
  refine close_step h.kit.collar hc fun s he => ?_
  have hz : Ev (s.z ∈ scri) := (he.and hc.mem).mono fun hm => hm.1.symm ▸ cone_mem hm.2
  have hs := solid_column h.kit.collar 0 i s (h.base.solid s) hz
  refine gap_sub (hs.residual_gap ?_ (h.gauge_gap s) (h.wt s)) (h.residuals s)
  refine .of_diff hs.fee ?_ (h.wt s).bound
  simpa only [correct, add_sub_add_right_eq_sub] using (h.field s).diff

lemma drifts (hc : RingPoint q d c) :
    Close (ε * d ^ q) (drift r k.κ 0 a.u a.h) (drift r k.κ 0 a₀.u a₀.h) c := by
  refine (cost_normalizer h.kit.collar 0 hc.mem).close.smul ?_
  apply close_columns
  exact h.columns hc

variable [GAPI] [YMAPI] [IndicialAPI]

/-! Estimate the fixed correction (unit cost suffices), then the difference
of corrections. In the latter we also pay for the drift difference.
Each time we use the cylinder transport estimate; `corrections` works
with projected coefficients since we form the difference *after*
projection of both transport systems. -/

lemma unit_ψ (hc : RingPoint q d c) : Cost 1 b₀.ψ c := by
  have sa := safe h.kit.collar (.of_forall h.right.adm.ready.toBoundary) h.base
  obtain ⟨s, _⟩ := h.kit.collar.view hc
  refine (sa.cost_solution (ε := 1) (.of_forall h.right.corr) ?_ ⟨hc.mem, trivial⟩).mono ?_
  · intro y hy
    obtain ⟨_, hf⟩ := exists_fits (y 0)
    have ring := ring_of hy.1 hf
    exact (cost_source h.kit.collar 0 ring (fun s => h.base.residual_fee s)).mono
      (Bound.mul .rfl ring.weight.1)
  · simpa using hc.weight.2.trans s.sample.rpow_bound

lemma corrections (hc : RingPoint q d c) :
    Cost (ε * d ^ q) (fun y => b.ψ y - b₀.ψ y) c := by
  have hf := h.left.mono fun l => flow_diff l.corr h.right.corr
  have sa := safe h.kit.collar (h.left.mono fun l => l.adm.ready.toBoundary) h.controlled
  refine (sa.project.estimate hf ?_ ⟨hc.mem, trivial⟩).mono (Bound.mul .rfl hc.weight.2)
  intro y hy
  obtain ⟨_, hs⟩ := exists_fits (y 0)
  have ring := ring_of hy.1 hs
  have cost := (Transport.project_cost hy.1 (h.drifts ring).diff).clm' (h.unit_ψ ring)
  simp only [mul_one] at cost
  exact ((Transport.project_cost hy.1 (h.sources ring).diff).add cost).mono
    (Bound.mul .rfl ring.weight.1)

lemma representatives (s : View r q d) :
    s.Fee pW (ε * d ^ q)
      (fun y => correct r k.κ 0 a.u b.ψ y - correct r k.κ 0 a₀.u b₀.ψ y) := by
  simp only [correct, ← sub_add_sub_comm, ← smul_sub, ← coeff_sub]
  exact (h.field s).diff.add (fee_correction h.kit.collar 0 s fun _ => h.corrections)

end Ripple

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Furnace
