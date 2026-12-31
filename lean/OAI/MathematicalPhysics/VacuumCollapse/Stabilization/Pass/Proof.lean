module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.FireAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Tight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ShadowAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Proof

open Stabilization

/-!
# Firewall proof

Use the tighter footprint on the slow site. Locality carries the
entire procedure over to the actual site, including the record
update. Thus for the site marks one can use strong transfer on the
slow side and then the interior transfer, only needing weak
transfer for the posture.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching
open scoped SmoothBranching.Ultra.UPar

variable [SiteCore] {e : Env} {s : Site} {a g : Hy Shell} {δ : Hy ℝ}
  (h : Firewall e s.shell a g δ)
include h

lemma depth : e.eastDepth ≤ Firewall.depth e := by
  rw [Env.eastDepth, h.depth_eq]
  unfold Firewall.depth Env.θ
  upar at h.header.farm.turf.tower

lemma grade {v : Site} (hg : Header e.farm (cap false) v.shell)
    (hc : IsCd (Firewall.depth e) v.g) : PolicyGrade e v :=
  ⟨⟨_, hg⟩, hc.at_zero, fun hx => (hc.contDiffAt hx).of_le (Nat.cast_le.mpr (depth h))⟩

lemma motion (t : Hy Site) : Motion e s ⟨g,t.program,t.record⟩ where
  base := grade h h.header h.cd
  move := h.slow_move
  grade := by
    filter_upwards [h.slow_header,h.slow_cd] with _ hg hc
    exact grade h hg hc
  tends _ hx := (h.slow _ hx).of_le (Nat.cast_le.mpr (depth h))

lemma pace : TendsCOn e.eastDepth uf (fun _ => δ⁻¹ • (g.rev.i - s.rev.i)) 0 enclosure := by
  have le : (Firewall.depth e : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have ht := tendsCOn_back le (PRS.tendsCOn_face le h.pace true) .i
  have hz : back .i (PRS.face true 0) = 0 := by
    rw [← sub_self s.g, PRS.face_sub, back_sub, sub_self]
  simp only [PRS.face_smul, PRS.face_sub, hz, back_smul, back_sub] at ht
  exact fun x _ => (ht x trivial).of_le (Nat.cast_le.mpr (depth h))

lemma period : Ev (a.P = s.P) := by
  filter_upwards [h.actual_p] with _ eq
  rw [Shell.P,eq]

variable [SiteData] {f : Env} (hp : Partner f e)
include hp

lemma scene [HeaderWorld] :
    Ev (Scene (f.job s.P) e.eastDepth a.e a.rev.i) := by
  filter_upwards [h.actual_header,h.actual_cd,period h] with _ hg hc eq
  rw [← eq]
  exact hp.scene (s := ⟨a,s.program,s.record⟩) (grade h hg hc)

lemma posture [SiteIntro] (hs : e.policy.Supports s)
    {c ci : Hy Corr} (ht : HeaderLimit e.farm (cap false) a.rev c ci s.shell.rev) :
    Ev (Posture f false a.rev) := by
  rw [← hp.farm] at ht
  have hv := (hp.supports_iff.mp hs).1.safe.weak ht (h.dirty.mono fun eq => eq.subset)
  filter_upwards [ht.header,hv] with _ hg hv
  exact .of_header hg fun _ => hv

lemma transfer [ShadowAPI] {t : Hy Site}
    (hg : Ev (e.policy.Supports ⟨g,t.program,t.record⟩))
    (ha : Ev (Posture f false a.rev))
    (hm : Ev (IsMarked (f.job s.P) a.rev.i t.record)) :
    Ev (e.policy.Supports ⟨a,t.program,t.record⟩) := by
  have hg' : Ev (g.P = s.P) := (motion h t).period
  filter_upwards [hg, ha, hm, period h, hg', h.sheet_eq, h.dirty, h.slow_move, h.shelters,
    h.agree,h.agree_f] with _ hg ha hm ap gp sheet dirty mv safe eq eqf
  obtain ⟨hx,hy⟩ := hp.supports_iff.mp hg
  refine hp.supports_iff.mpr ⟨ha,ShadowAPI.marks (g := g.rev) hx.header ha.header
    (ap.trans gp.symm) sheet ?_ ?_ ?_ hy ?_⟩
  · rw [dirty,mv,Shell.move_rev,Shell.move_dirty]
  · exact fun _ hz => eq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (safe hz))
  · exact fun _ hz => eqf.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (safe hz))
  · rw [← ap] at hm
    exact hm

variable [HeaderFace] [HeaderWorld] [MarkAPI] [CellAPI]
  [SiteIntro] [SiteContinuation] [ShadowAPI]

lemma shield {c : Card} {u : Knob → ℝ} {k : Hy (Knob → ℝ)}
    (hs : e.policy.Supports s)
    (hi : c.Installed (f.job s.P) s.rev.i u s.record)
    (hb : c.kit.Built (f.job s.P) f.θ.S (aperture s.rev.shell)
      s.rev.i (c.knob (f.job s.P) u) s.record)
    (hk : MR.AtKeys ↑(c.device (f.job s.P)).keys uf @k u) :
    Firewall.Protected e s (c.device (f.job s.P)) a g k := by
  let j := f.job s.P
  let d := c.device j
  have protect : Ev (d.Live a.e k ∧ d.val a.e k = d.val g.e k ∧
      d.update a.e k = d.update g.e k) := by
    have m := motion h s
    have hd : 1 + (f.job s.P).loss ≤ e.eastDepth := by rw [← hp.loss s.P]; omega
    obtain ⟨p,w⟩ := hp.supports_iff.mp hs
    have ha := tighten p.header w.geo.source (le_trans (by decide) (hp.six m.base))
      hb h.tiny h.pos ((m.metric hp).of_le hd)
      (fun _ hx => (pace h _ hx).of_le (Nat.cast_le.mpr hd))
      (m.accepts hp hb.works hi hk)

    have hscene : Ev (Scene j e.eastDepth g.e g.rev.i) := m.scene hp
    filter_upwards [ha,hscene,scene h hp,h.agree] with _ ha x y eq
    let U := enclosure ∩ Firewall.collar s.shell δ
    have sub : U ⊆ enclosure := inter_subset_left
    have yp : Function.Periodic a.rev.i (tx j.P 0) := by
      rw [← y.view]; exact viewed_periodic hb.works.job.1
    obtain ⟨ha',mt⟩ := localized (g := g.rev.i) (U := U) hb.works ha
      (fun _ h => x.reg j.loss (by omega) _ (sub (interior_subset h))) yp
      (fun _ h => (eq (interior_subset h).2).symm)
    have l := x.live (ha.mono sub)
    have l' := y.live (ha'.mono sub)
    rw [c.val_of_live _ l,c.val_of_live _ l',c.update_of_live _ l,c.update_of_live _ l',
      x.view,y.view]
    exact ⟨l', congrArg _ (score_congr mt).symm, (update_congr mt).symm⟩

  refine ⟨protect.left, protect.mono (fun h _ _ => congrFun h.2.1 _), ?_⟩
  intro _ _ ht hz t eq hr

  -- Recalibration in the slow world.
  have rg : Ev (t.record = d.update g.e k s.record) :=
    (hr.and protect).mono fun h => h.1.trans (congrFun h.2.2.2 _)
  have zg : Ev (d.Zero g.e k) := by
    filter_upwards [hz,protect] with _ hz hp
    rw [EastDevice.Zero, ← hp.2.1]
    exact hz
  have hg := ((motion h t).drift hp hs hb.works hi hk rg zg).left

  -- Recalibration at the actual site.
  have hj : Ev (c.Installed j a.rev.i k t.record) := by
    filter_upwards [hr,scene h hp,protect,hz] with _ hr x p hz
    rw [hr]
    exact x.solve hb.works p.1 hz _
  have ht' := transfer h hp (t := t) hg (posture h hp hs ht)
    (hj.mono fun h => MarkAPI.mounted hb.works h.mounted)
  filter_upwards [eq,hj,ht',period h] with _ eq hj ht' eP
  rw [← eq] at ht' hj eP
  refine ⟨ht',?_⟩
  rw [hp.partner]
  change t.P = s.P at eP
  exact ⟨c, by rw [eP]; exact hb.works, by rw [eP], by rw [eP]; exact hj⟩

omit h hp in
theorem provide : FireAPI where
  fireproof hp := by
    intro _ _ _ hm hs _ _ _ _ h hk
    rw [hp.partner] at hs
    obtain ⟨c,rfl,hi,hb⟩ := hs
    exact shield h hp hm.supports hi hb hk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Pass.Proof.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Proof
