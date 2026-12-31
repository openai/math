module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Header.SiteStrongMarks

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CountableKeys

/-!
# Preservation of calibrated sites

Put together persistence of header, marked geometry, optical markings,
port coverage and red winding to implement the continuation contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
open scoped Ultra.UPar

open Set Filter Ultra Geometry Cyl Bichar
open scoped Topology Matrix.Norms.Elementwise

variable {E : Env} {b : Bool} {r : ℝ} {ι : Type} {l : Filter ι} {n : ℕ}

section Repeat
variable [Hb.MarkAPI] [Hb.GraphPersistenceAPI] [Hb.DAGAPI] {s : Site}

lemma scaffold_repeat (h : Scaffold E s) (hc : IsCd (E.job s.P).loss s.g) (hn : 0 < n) :
    Scaffold E (s.rep n) ∧
    (Hb.SpinOK (E.job s.P) s.i s.program →
      Hb.SpinOK (E.job (s.rep n).P) (s.rep n).i (s.rep n).program) := by
  obtain ⟨m, spin⟩ := Hb.MarkAPI.repeatP h.marked
    (fun _ _ => contDiffAt_back (WithTop.coe_le_coe.mpr le_top)
      (hc.contDiffAt (place_ne .i _))) hn
  have hp : (s.rep n).P = n * s.P := s.shell.rep_P n
  refine ⟨⟨?_, ?_, ?_, h.hits.rep n⟩, ?_⟩
  · rw [hp]
    exact m
  · rw [hp]
    exact h.geo.repMarks hn
  · rw [hp]
    exact h.crossing.rep h.geo.valid hn m.boxed
  · rw [hp]
    exact spin

lemma marks_repeat (h : SiteMarks E s) (hc : IsCd (E.job s.P).loss s.g) (hn : 0 < n) :
    SiteMarks E (s.rep n) := by
  obtain ⟨hs, hb⟩ := scaffold_repeat h.scaffold hc hn
  exact hs.marks (hb h.spin)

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
    {s₀ : Site} (h : Scaffold E s₀) (d : Header E.farm r s₀.shell)
include h d

open scoped Hb.CountableKeys in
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

variable [Hb.GraphPersistenceAPI] [Hb.MarkAPI] [HeaderFace] [HeaderStrong]
    {s : ι → Site}

lemma markings_move (t : StrongSite E l s s₀) :
    Hb.ProgramBundle (E.job s₀.P) l (fun i => (s i).i) (fun i => (s i).program) s₀.program ∧
      (∀ᶠ i in l, Scaffold E (s i)) ∧
      (Hb.SpinOK (E.job s₀.P) s₀.i s₀.program →
        ∀ᶠ i in l, SiteMarks E (s i)) := by
  have same : ∀ᶠ i in l, (s i).P = s₀.P := t.shell.same_P
  have marked : ∀ᶠ i in l, Hb.IsMarked (E.job s₀.P) (s i).i (s i).program := by
    filter_upwards [same, t.marked] with i hi hm
    rwa [← hi]
  obtain ⟨gs, cs⟩ := d.marked_strong t.shell rfl h.marked h.geo t.program marked
  have sc : ∀ᶠ i in l, Scaffold E (s i) := by
    filter_upwards [gs.geo, cs h.crossing, hits_move h d t, t.marked, same]
      with i hg hc hh hm he
    exact ⟨hm, by rw [he]; exact hg, by rw [he]; exact hc, hh⟩
  refine ⟨gs.programBundle, sc, fun hs => ?_⟩
  have spin := d.spin_strong t.shell rfl h.marked h.geo t.program marked t.high hs
  filter_upwards [spin, sc, same] with i hsi hc he
  exact hc.marks (by rw [he]; exact hsi)

end Marks

omit [SiteCore] in
lemma cap_le : cap true ≤ cap b := by cases b <;> norm_num

variable [SiteData] [SiteIntro] [SiteAssets]

section Posture
variable {s₀ : Shell} (h : Posture E b s₀)
include h

lemma posture_repeat [HeaderWorld] {e : Phase}
    (ht : E.pinned = true → Pin.Tangency s₀.e s₀.P E.K e) (hn : 0 < n) :
    Posture E b (s₀.rep n) :=
  Posture.of_header (h.header.rep ht hn) (h.winds.rep hn)
    (by rintro rfl; exact h.safe.rep h.header _ hn)

lemma posture_post [HeaderWorld] :
    Posture E true s₀ :=
  Posture.of_header (h.header.mono (cap_lo _).le cap_le) h.winds (by simp)

lemma posture_move [HeaderFace] [HeaderStrong] [WindLaw] {s : ι → Shell}
    (sh : StrongShell E.farm l s s₀) (hd : ∀ᶠ i in l, (s i).dirty ⊆ s₀.dirty) :
    ∀ᶠ i in l, Posture E b (s i) := by
  have hf := h.header.strong' sh
  have hp := tends_redPoint (n := 0) ((h.header.faceConvergence' sh).red.of_le bot_le)
  have hw := WindLaw.via' h.header.redPoint_sliced
    (fun t => sh.chamber_i.of_le h.header.two _ trivial)
    (.of_forall fun _ _ => .rfl) hp sh.same_P h.winds
  have hs : ∀ᶠ i in l, b = false → E.safety.Stable E.farm (s i) := by
    cases b
    · exact (h.safe.persists h.header sh.tends sh.tends_f (hf.and (sh.same.and hd))).mono
        fun _ hi _ => hi
    · simp
  filter_upwards [hf, hw, hs] with i hi wi si
  exact Posture.of_header hi wi si

end Posture

public theorem continuationProvider [HeaderFace] [HeaderWeak] [PortAPI]
    [Hb.EndAPI] [Hb.DAGAPI] [Hb.GraphPersistenceAPI] [Hb.MarkAPI]
    [HeaderStrong] [HeaderWorld] [WindLaw] [SiteBridge] :
    SiteContinuation where
  scaffold_rep h _ hc hn := (scaffold_repeat h hc hn).1
  marks_rep h _ := marks_repeat h
  bundle h d t := (markings_move h d t).1
  scaffold_strong h d t := (markings_move h d t).2.1
  marks_strong h d t := (markings_move h.scaffold d t).2.2 h.spin
  posture_post h := posture_post h
  posture_rep h := posture_repeat h
  posture_strong h := posture_move h
  post h := SiteGood.of_marks (posture_post h.posture)
    (h.heart.mono (cap_lo _).le cap_le) h.marks
  rep h hc hn := by
    obtain ⟨_, ht⟩ := h.heart.tangent
    exact SiteGood.of_marks (posture_repeat h.posture ht hn) (h.heart.rep hn)
      (marks_repeat h.marks hc hn)
  strong h t hh := by
    filter_upwards [posture_move h.posture t.shell t.dirty, hh,
      (markings_move h.scaffold h.header t).2.2 h.spin] with i hp heart hm
    exact SiteGood.of_marks hp heart hm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.continuationProvider

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
