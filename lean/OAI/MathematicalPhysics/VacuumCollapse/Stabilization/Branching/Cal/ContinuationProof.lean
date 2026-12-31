module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header.StrongMarks

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CountableKeys
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Preservation of calibrated sites

Put together persistence of header, marked geometry, optical markings
and port coverage to implement the continuation contracts.
-/

set_option autoImplicit false
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching

open Set Filter SmoothBranching.Ultra SmoothBranching.Geometry Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar
open scoped Topology Matrix.Norms.Elementwise

variable {E : Env} {b : Bool} {r : ℝ} {ι : Type} {l : Filter ι} {n : ℕ}

section Repeat
variable [Hb.MarkAPI] [Hb.GraphPersistenceAPI] [Hb.DAGAPI] {s : Site}

lemma marks_repeat (h : SiteMarks E s) (hc : IsCd (E.job s.P).loss s.g) (hn : 0 < n) :
    SiteMarks E (s.rep n) := by
  obtain ⟨m, -⟩ := Hb.MarkAPI.repeatP h.marked
    (fun _ _ => contDiffAt_back (WithTop.coe_le_coe.mpr le_top)
      (hc.contDiffAt (place_ne .i _))) hn
  have hp : (s.rep n).P = n * s.P := s.shell.rep_P n
  refine ⟨?_, ?_, ?_, h.hits.rep n⟩
  · rw [hp]
    exact m
  · rw [hp]
    exact h.geo.repMarks hn
  · rw [hp]
    exact h.crossing.rep h.geo.valid hn m.boxed

end Repeat

variable [SiteCore]

lemma Header.two {φ : Farm} {s : Shell} (h : Header φ r s) :
    (2 : WithTop ℕ∞) ≤ φ.j := by
  exact_mod_cast (show 2 ≤ φ.j by upar at h.farm.turf.tower)

section Marks
open SmoothBranching.Extensions

/- The hit condition survives strong moves by reservation; Lite
comparison for actual bridge rays only requires through-disk
convergence at low order. -/

variable [Hb.EndAPI] [Hb.DAGAPI] [PortAPI] [HeaderWeak]
    {s₀ : Site} (h : SiteMarks E s₀) (d : Header E.farm r s₀.shell)
include h d

open scoped SmoothBranching.Hb.CountableKeys in
lemma hits_move {s : ι → Site} (t : StrongSite E l s s₀) :
    ∀ᶠ i in l, Hits E.farm E.circuit (s i).shell (s i).program := by
  let U := {z : V 4 | rad (sp z) < 0.14}
  have ho : IsOpen U := isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
  obtain ⟨W, hw⟩ := h.hits.web d
  obtain ⟨L, _, le, ht, hd, hp⟩ :=
    (t.shell.coarsen.and (t.dirty.coarsen.and t.program.coarsen)).exists
  refine le (eventually_iff_near.mpr fun i hi => ?_)
  have sh := ht.reindex hi.tendsto
  have mt := (sh.chamber_i.of_le d.two).mono (subset_univ U)
  have bl := baseLimit_of_symm ho mt (fun _ hz => d.base.sliced_i (le_of_lt hz))
    (fun _ _ => Eventually.of_forall fun _ => back_symm ..)
  refine hw.transfer (d.strongLimit sh).ports (.of_disjoint (hi.ev hd) hw.clean)
    (hp.comp hi.tendsto) ?_ (lite_of_tends bl (mt.of_le (by decide)))
  intro j hj u
  have cl := h.geo.dag.closedRay hj
  have thru := h.geo.dag.whole hj (cl.end_self _ 0) u
  rw [cl.zero] at thru
  exact thru.mono fun _ hz => hz.2.trans_lt (by norm_num [Sector.R])

variable [Hb.GraphPersistenceAPI] [HeaderFace] [HeaderStrong]
    {s : ι → Site}

lemma markings_move (t : StrongSite E l s s₀) :
    Hb.ProgramBundle (E.job s₀.P) l (fun i => (s i).i) (fun i => (s i).program) s₀.program ∧
    (∀ᶠ i in l, SiteMarks E (s i)) := by
  have same : ∀ᶠ i in l, (s i).P = s₀.P := t.shell.same_P
  have marked : ∀ᶠ i in l, Hb.IsMarked (E.job s₀.P) (s i).i (s i).program := by
    filter_upwards [same, t.marked] with i hi hm
    rwa [← hi]
  obtain ⟨gs, cs⟩ := d.marked_strong t.shell rfl h.marked h.geo t.program marked
  have sc : ∀ᶠ i in l, SiteMarks E (s i) := by
    filter_upwards [gs.geo, cs h.crossing, hits_move h d t, t.marked, same]
      with i hg hc hh hm he
    exact ⟨hm, by rw [he]; exact hg, by rw [he]; exact hc, hh⟩
  exact ⟨gs.programBundle, sc⟩

end Marks

omit [SiteCore] in
lemma cap_le : cap true ≤ cap b := by cases b <;> norm_num

variable [SiteData] [SiteIntro]

section Posture
variable {s₀ : Shell} (h : Posture E b s₀)
include h

lemma posture_repeat [HeaderWorld] (hn : 0 < n) :
    Posture E b (s₀.rep n) :=
  Posture.of_header (h.header.rep hn)
    (by rintro rfl; exact h.safe.rep h.header _ hn)

lemma posture_post [HeaderWorld] :
    Posture E true s₀ :=
  Posture.of_header (h.header.mono (cap_lo _).le cap_le) (by simp)

lemma posture_move [HeaderWeak] [HeaderStrong] {s : ι → Shell}
    (sh : StrongShell E.farm l s s₀) (hd : ∀ᶠ i in l, (s i).dirty ⊆ s₀.dirty) :
    ∀ᶠ i in l, Posture E b (s i) := by
  have hf := h.header.strong' sh
  have hs : ∀ᶠ i in l, b = false → E.safety.Stable E.farm (s i) := by
    cases b
    · exact (h.safe.strong h.header sh hd).mono
        fun _ hi _ => hi
    · simp
  filter_upwards [hf, hs] with i hi si
  exact Posture.of_header hi si

end Posture

public theorem continuationProvider [SiteAssets] [HeaderFace] [HeaderWeak] [PortAPI]
    [Hb.EndAPI] [Hb.DAGAPI] [Hb.GraphPersistenceAPI] [Hb.MarkAPI]
    [HeaderStrong] [HeaderWorld] [SiteBridge] :
    SiteContinuation where
  marks_rep h _ := marks_repeat h
  bundle h d t := (markings_move h d t).1
  marks_strong h d t := (markings_move h d t).2
  posture_post h := posture_post h
  posture_rep h := posture_repeat h
  posture_strong h := posture_move h
  post h := SiteGood.of_marks (posture_post h.posture)
    (h.heart.mono (cap_lo _).le cap_le) h.marks
  rep h hc hn := by
    exact SiteGood.of_marks (posture_repeat h.posture hn) (h.heart.rep hn)
      (marks_repeat h.marks hc hn)
  strong h t hh := by
    filter_upwards [posture_move h.posture t.shell t.dirty, hh,
      (markings_move h.marks h.header t).2] with i hp heart hm
    exact SiteGood.of_marks hp heart hm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cal.continuationProvider

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
