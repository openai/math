module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Diff
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-! # Using a mounted card -/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma mirror (v : Fabric) : revMet (geP v) = gi (PRS.face true v) := by
  rw [geP_mirror, revMet_revMet]

lemma east_form {p n : ℕ} {v : Fabric} (hv : Echo p v) (hc : IsCd n v) :
    MR.Form n eastWindow (Cyl.shift p) (geP v) where
  cd _ _ := contDiffAt_back (WithTop.coe_le_coe.mpr le_top)
    (hc.contDiffAt (place_ne _ _))
  symm _ _ := .of_forall fun _ => back_symm ..
  periodic := hv.back _

lemma face_cd {v : Fabric} {n : ℕ} (hc : IsCd n v) : IsCd n (PRS.face true v) :=
  ⟨by simpa using hc.at_zero,
    fun hx => PRS.contDiffAt_face (WithTop.coe_le_coe.mpr le_top) hx
      (hc.contDiffAt (PRS.turn_mem.mpr hx))⟩

namespace Partner
open scoped SmoothBranching.Ultra.UPar

variable [SiteCore] [SiteData] {f e : Env} (h : Partner f e)
include h

lemma loss (P : ℝ) : 6 + (f.job P).loss = e.eastDepth := by
  change 6 + (f.design.J + 4 * f.θ.a + 150) = _
  rw [h.optical, Env.θ, h.farm, Env.eastDepth, h.depth]

lemma arithmetic (ok : e.farm.Valid) :
    6 ≤ f.θ.S ∧ e.farm.j ≤ e.eastDepth ∧ e.eastDepth ≤ 75 * e.θ.S / 100 := by
  rw [Env.θ, h.farm, Env.eastDepth, h.depth]
  unfold Env.θ
  upar at ok.turf.tower

variable {s : Site}

lemma six (hg : PolicyGrade e s) : 6 ≤ f.θ.S :=
  (h.arithmetic hg.header.choose_spec.farm).1

variable [HeaderWorld]

omit h [SiteData] in
lemma sliced (hg : PolicyGrade e s) {x} (hx : x ∈ enclosure) :
    ∀ᶠ y in 𝓝 x, Sliced (s.rev.i y) := by
  have hr : rad (sp x) < 0.14 := lt_of_le_of_lt hx (by norm_num)
  exact ((continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds hr)).mono
    fun _ hy => hg.header.choose_spec.rev.base.sliced_i hy

lemma scene (hg : PolicyGrade e s) : Scene (f.job s.P) e.eastDepth s.e s.rev.i where
  depth := (h.loss _).le
  form := east_form hg.header.choose_spec.echo hg.cd
  sliced _ hx := hg.header.choose_spec.base.sliced_eP (le_trans (by norm_num) hx)
  rev := mirror _
  metric x hx :=
    have hc : ContDiffAt ℝ e.eastDepth s.rev.i x :=
      contDiffAt_back (WithTop.coe_le_coe.mpr le_top)
        ((face_cd hg.cd).contDiffAt (place_ne .i _))
    ⟨⟨hc.of_le (by unfold Env.eastDepth; norm_cast; omega), sliced hg hx⟩, hc⟩

end Partner

variable [SiteCore] {e : Env} {s : Site}

structure Motion (e : Env) (s : Site) (t : Hy Site) : Prop where
  base : PolicyGrade e s
  move : Ev (t.shell = s.shell.move t.g)
  grade : Ev (PolicyGrade e t)
  tends : TendsCOn e.eastDepth uf (fun _ => t.g) s.g X

namespace Motion

variable {t : Hy Site} (m : Motion e s t)
include m

lemma period : Ev (t.P = s.P) := by
  filter_upwards [m.move] with _ eq
  unfold Site.P
  rw [eq]
  rfl

lemma high : TendsCOn e.eastDepth uf (fun _ => t.rev.g) s.rev.g X :=
  PRS.tendsCOn_face (WithTop.coe_le_coe.mpr le_top) m.tends true

variable [SiteData] {f : Env} (h : Partner f e)
include h

lemma strong : StrongShell f.farm uf (fun _ => t.rev.shell) s.rev.shell := by
  rw [h.farm]
  have hd := m.base.header.choose_spec
  have hl := (h.arithmetic hd.farm).2.1
  have ht : StrongShell e.farm uf (fun _ => s.shell.move t.g) s.shell := by
    apply hd.coated.strong_move _ _ (fun _ hx => (m.tends _ hx).of_le (Nat.cast_le.mpr hl))
    · filter_upwards [m.grade, m.move] with _ hg eq
      have := hg.header.choose_spec.echo
      rw [eq] at this
      exact this
    · filter_upwards [m.grade] with _ hg
      exact hg.header.choose_spec.isCd
  suffices StrongShell e.farm uf (fun _ => t.shell) s.shell from this.rev
  refine ⟨?_, ?_, ht.tends, ht.tends_f.congr (fun _ _ => ?_) (fun _ _ => .rfl)⟩
  · filter_upwards [m.move] with _ eq
    rw [eq]
    rfl
  · filter_upwards [m.grade] with _ hg
    exact hg.header.choose_spec.coated
  · filter_upwards [tendsto_fst.eventually m.move] with _ eq
    exact congrFun (congrArg Shell.f eq.symm) _

variable [HeaderWorld]

lemma scene : Ev (Scene (f.job s.P) e.eastDepth t.e t.rev.i) := by
  filter_upwards [m.grade, m.period] with _ hg eq
  rw [← eq]
  exact h.scene hg

lemma metric : TendsMetric (f.job s.P) e.eastDepth enclosure uf
    (fun _ => t.rev.i) s.rev.i where
  tends _ _ := tendsCOn_back (WithTop.coe_le_coe.mpr le_top) m.high .i _ trivial
  base _ hx := ((h.scene m.base).metric _ hx).1
  sliced x hx := by
    have hr : rad (sp x) < 0.14 := lt_of_le_of_lt hx (by norm_num)
    filter_upwards [tendsto_fst.eventually m.grade,
      tendsto_snd.eventually
        ((continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds hr))]
      with _ hg hy
    exact hg.header.choose_spec.rev.base.sliced_i hy
  periodic := m.base.header.choose_spec.rev.echo.back .i
  eventuallyPeriodic := by
    filter_upwards [m.grade, m.period] with _ hg eq
    rw [← eq]
    exact hg.header.choose_spec.rev.echo.back .i

variable [MarkAPI] {c : Card} {u : Knob → ℝ} {z : Hy (Knob → ℝ)}

lemma accepts (hw : c.kit.Works (f.job s.P) f.θ.S)
    (hi : c.Installed (f.job s.P) s.rev.i u s.record)
    (hk : MR.AtKeys ↑(c.device (f.job s.P)).keys uf @z u) :
    Ev (c.kit.Accepts (f.job s.P) enclosure t.rev.i (c.knob (f.job s.P) z) 0) :=
  MarkAPI.eventually_accepts hw hi.mounted.accepts
    (((m.metric h).mono interior_subset).of_le (by rw [← h.loss s.P]; omega))
    (fun a _ => c.tendsto_knob _ hk a) (tendsSlip_zero _ _)

lemma drift [SiteContinuation] (hs : e.policy.Supports s)
    (hw : c.kit.Works (f.job s.P) f.θ.S)
    (hi : c.Installed (f.job s.P) s.rev.i u s.record)
    (hk : MR.AtKeys ↑(c.device (f.job s.P)).keys uf @z u)
    (hr : Ev (t.record = (c.device (f.job s.P)).update t.e z s.record))
    (hz : Ev ((c.device (f.job s.P)).Zero t.e z)) :
    Ev (e.policy.Supports t ∧ e.policy.Mount t (c.device (f.job s.P)) z) := by
  have hl : Ev ((c.device (f.job s.P)).Live t.e z) := by
    filter_upwards [m.scene h, m.accepts h hw hi hk] with _ hg ha using hg.live ha
  have he : Ev (c.Installed (f.job s.P) t.rev.i z t.record) := by
    filter_upwards [m.scene h, hl, hr, hz] with _ hg hl eq hz
    rw [eq]
    exact hg.solve hw hl hz _
  have hloss : (f.job s.P).loss ≤ e.eastDepth := by rw [← h.loss s.P]; omega
  have ht : StrongSite f uf (fun _ => t.rev) s.rev := by
    refine ⟨m.strong h, ?_, ?_, fun _ hx => (m.high _ hx).of_le (Nat.cast_le.mpr hloss), ?_⟩
    · filter_upwards [m.move] with _ eq
      rw [Site.rev_shell, eq, Shell.move_rev, Shell.move_dirty]
      exact subset_rfl
    · refine (MarkAPI.tendsto_update hw hi.mounted
        (((m.metric h).mono interior_subset).of_le hloss)
        (z := fun i => c.knob (f.job s.P) (@z i))
        (fun _ _ => c.tendsto_knob _ hk _)).congr' ?_
      filter_upwards [m.scene h, hl, hr] with _ hg hl eq
      rw [Site.rev_program, eq, c.update_of_live _ hl, hg.view]
    · filter_upwards [he,m.period] with _ hg eq
      rw [Site.rev_P, eq]
      exact MarkAPI.mounted hw hg.mounted
  obtain ⟨hp, hm⟩ := h.supports_iff.mp hs
  filter_upwards [hp.strong ht.shell ht.dirty, hm.strong hp.header ht, he, m.period]
    with _ hp' hm' he' eq
  refine ⟨h.supports_iff.mpr ⟨hp', hm'⟩, ?_⟩
  rw [h.partner]
  exact ⟨c, by rw [eq]; exact hw, by rw [eq], by rw [eq]; exact he'⟩

end Motion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
