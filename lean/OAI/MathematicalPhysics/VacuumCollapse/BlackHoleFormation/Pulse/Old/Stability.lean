module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.ReapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Land
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Future
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Trim
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.SlabMono

/-!
# Perturbing an old solution

After evolving we still have to fit the AP gauge and all the
boundary faces including horizon. This is done through margins,
then trimming the slabs to the exact faces. The quantitative
conclusions track enough derivatives to gather the incoming
datum and the horizon labelling on the perturbed cut.

The construction:
* `Scene` is the setup including moving cores. First evolve the
  future metric. Solve the eikonal problem for the horizon through
  the cut. Reset the AP gauge through a fixed margin. We now have
  all the fields and chart maps, a `Schedule`.
* Mark both incoming faces in conformity with this chart. Find the
  moving seam and edge. Specify compact sets cut out locally by
  these boundaries, including physical-side and slice conditions.
  Result: a `Plan`, giving the perturbed slabs.
* Verify the descriptions of all boundaries including
  intersections, and agreement on the bottom. This uses upper
  convergence repeatedly: local correspondences in a germ near
  the reference objects suffice to check the conditions *on* the
  perturbed objects.
* Return to the metric and stability conclusions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Pulse.Old
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Stability of the old horizon

We want an optical label for the perturbed horizon, even on a
margin. In prescribing the bottom value near the old section we
simply rescale radius per direction to align the markings (using
degree zero of `sec`). This is `initialH`.

Then use recovery from rays. For the original slab, each point of
the horizon lies on a regular ray back to the bottom. This allows
perturbation via standard inversion even through a neighborhood of
the target point; use a consistent footpoint selection as in SB.
Finally retain this marking only near the old horizon and give the
label negative elsewhere.
-/

section
lemma tx_cont : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id

namespace Scene
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star
variable (s : Scene)

/-- Stability of the horizon label, with marking across a
neighborhood of the bottom. -/
structure Optical (G : ℕ → V 4 → Mat 4 4) (H : ℕ → V 4 → ℝ) : Prop
    extends Mask s.k s.b.late.K univ s.b.h H where
  optical {p} : p ∈ s.b.late.K → s.b.h p = 0 →
    ∀ᶠ z in atTop ×ˢ 𝓝 p, Bichar.Optical (G z.1) (H z.1) z.2
  mark {x} : tx 0 x ∈ s.b.late.K → ∀ᶠ z in atTop ×ˢ 𝓝 x,
    (H z.1 (tx 0 z.2) ≤ 0 ↔ (s.ci z.1).sec z.2 ≤ rad z.2) ∧
    (H z.1 (tx 0 z.2) = 0 ↔ (s.ci z.1).sec z.2 = rad z.2)

def offset (i : ℕ) (x : V 3) : V 3 := (s.c.sec x / (s.ci i).sec x) • x
def initialH (i : ℕ) := s.b.h ∘ tx 0 ∘ s.offset i
def raw (G : ℕ → V 4 → Mat 4 4) (i : ℕ) :=
  s.initialH i ∘ Eikonal.foot (G i) 0 (s.initialH i) (Eikonal.back s.G s.b.h 0)

variable {x : V 3}

lemma knot_of_late (hx : tx 0 x ∈ s.b.late.K) (hz : s.b.late.f (tx 0 x) = 0) :
    ∃ p ∈ s.knot, s.b.late.χ p = tx 0 x := by
  obtain ⟨p, hp, e⟩ := s.ok.shape.late.cut.surjOn (show tx 0 x ∈ _ from ⟨hx, hz⟩)
  have hw := (s.ok.shape.late.bottom_cut hp).mp (by rw [e]; rfl)
  exact ⟨p, ⟨⟨hp.1, hw.le⟩, hp⟩, e⟩

private lemma sign (hx : tx 0 x ∈ s.b.ch) :
    ∀ᶠ y in 𝓝 x, (s.b.h (tx 0 y) ≤ 0 ↔ s.c.sec y ≤ rad y) ∧
      (s.b.h (tx 0 y) = 0 ↔ s.c.sec y = rad y) := by
  have h := s.ok.shape
  have hr : rad x < 0.2 := by
    rw [← (h.mark hx.1).mp hx.2]
    exact (s.clean.sec_lt_rim x).trans (by norm_num [World.rim])
  have hn : s.b.late.f (tx 0 x) < 0 := by
    refine (h.late.label hx.1).1.lt_of_ne fun hz => ?_
    obtain ⟨p, hp, e⟩ := s.knot_of_late hx.1 hz
    exact hr.not_gt (by simpa [e] using s.knot_outer hp)
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hr),
    tx_cont.continuousAt.eventually ((h.late.label hx.1).2.1 hn),
    tx_cont.continuousAt.eventually (h.late.local_iff hx.1)]
      with y hy hf he
  have a := fun hu => he.mpr ⟨le_rfl, hu, hf.le⟩
  have b := fun hs => (h.bottom y).mpr ⟨(h.past.disk (le_of_lt hy)).1, hs⟩
  exact ⟨⟨fun hu => s.bottom_rad (a hu),
      fun hs => (h.late.label_h (b hs)).1⟩,
    fun e => (h.mark (a e.le)).mp e, fun e => (h.mark (b e.le)).mpr e⟩

private lemma offset_tends (hx : x ≠ 0) : TendsCAt s.j atTop s.offset id x := by
  have ht := s.tends.sec hx
  refine ((ht.contDiffAt.tendsCAt.div ht (s.clean.sec_pos x).ne').smul tendsCAt_id).congr
    (.of_forall fun _ => rfl) ?_
  exact .of_forall fun y => by simp [(s.clean.sec_pos y).ne']

private lemma initial_tends (hx : tx 0 x ∈ s.b.ch) :
    ∀ᶠ y in 𝓝 x, TendsCAt (s.k+1) atTop s.initialH (s.b.h ∘ tx 0) y := by
  have d := (s.ok.shape.late.label_h hx.1).2.2 hx.2
  filter_upwards [eventually_ne_nhds (s.bottom_ne hx.1),
    tx_cont.continuousAt.eventually (d.eventually (nat_lt_smooth _).ne)] with y hy d
  have hj := s.hj
  have h := d.comp y (contDiffAt_const.tx contDiffAt_id)
  exact ((s.offset_tends hy).of_le (by norm_cast; omega)).andThen
    (h.of_le (by norm_cast; omega)).tendsCAt

variable {s} {G : ℕ → V 4 → Mat 4 4} (h : s.Future G)
include h

private lemma stable [Eikonal.API] [AddressAPI] {p} (hp : p ∈ s.b.ch) :
    ∀ᶠ q in 𝓝 p, TendsCAt s.k atTop (s.raw G) s.b.h q ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 q, Bichar.Optical (G z.1) (s.raw G z.1) z.2 ∧
        (z.2 0 = 0 → s.raw G z.1 z.2 = s.initialH z.1 (sp z.2)) := by
  have reg := AddressAPI.regular (by norm_cast; omega) s.ok.shape.late s.ok.fits.future
    (fun _ hp hz => s.ok.fits.late_transverse s.ok.shape
      (by norm_cast; omega) s.he hp.1 hz hp.2)
  obtain ⟨γ, r, m⟩ := WebAPI.reach reg hp
  change Eikonal.Reach s.G s.b.h 0 p γ at r
  have xb : tx 0 (sp (γ 0)) ∈ s.b.ch := by
    have e := tx_sp (γ 0)
    rw [r.time 0 left_mem_uIcc] at e
    rw [e]
    exact m left_mem_uIcc
  let Z := {y | TendsCAt (s.k+1) atTop s.initialH (s.b.h ∘ tx 0) (sp y)}
  have hZ : Z ∈ 𝓝 (γ 0) := continuous_sp.continuousAt (s.initial_tends xb)
  let S := {y | TendsCAt (s.k+1) atTop G s.G y ∧
    ∀ᶠ z in atTop ×ˢ 𝓝 y, Sliced (G z.1 z.2)}
  have hS : ∀ t ∈ uIcc 0 (p 0), S ∈ 𝓝 (γ t) := by
    intro t ht
    filter_upwards [h.tends (m ht).1, enear (h.vac (m ht).1)] with y hy hv
    exact ⟨hy.of_le (by norm_cast; omega), hv.mono fun _ h => h.2.1⟩
  have hk : (1 : ℕ∞ω) ≤ s.k := by norm_cast; exact (by decide : 1 ≤ 42).trans s.hk
  filter_upwards [Eikonal.API.reach_eventually r hS hZ] with q ⟨_, r, hx, hs⟩
  have t := Eikonal.API.perturb hk (nat_lt_smooth _).le r .rfl hx
    (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2)
  exact ⟨t.tends_u, t.eventually_foot.mono fun z h =>
    ⟨h.optical, fun e => congrArg (s.initialH z.1) (h.trace e)⟩⟩

lemma optical [Eikonal.API] [AddressAPI] : ∃ H, s.Optical G H := by
  obtain ⟨H, m, e⟩ := mask (subset_univ _) s.ok.shape.late.compact s.ok.shape.late.label_h
    (fun _ hp hz => (stable h ⟨hp, hz⟩).mono fun _ h _ => h.1)
  refine ⟨H, m, ?_, ?_⟩
  · intro p hp hz
    filter_upwards [(stable h ⟨hp, hz⟩).self_of_nhds.2, egerm (e p hp hz)] with z hv he
    have he' : H z.1 =ᶠ[𝓝 z.2] s.raw G z.1 := he
    have hg : grad (H z.1) z.2 = grad (s.raw G z.1) z.2 := by
      funext i
      simp only [grad, pd, he'.fderiv_eq]
    rw [Bichar.Optical, hg]
    exact hv.1
  · intro x hx
    have hn := s.bottom_ne hx
    rcases (m.nonpos hx).lt_or_eq with hneg | hz
    · have lt := (s.bottom_rad hx).lt_of_ne (mt (s.ok.shape.mark hx).mpr hneg.ne)
      filter_upwards [evia tx_cont.continuousAt.tendsto (m.neg hx hneg),
        (s.tends.sec hn).tendsto.eventually_lt
          ((continuous_rad.tendsto x).comp tendsto_snd) lt]
        with z h h' using ⟨iff_of_true h.le h'.le, iff_of_false h.ne h'.ne⟩
    · filter_upwards [
        evia tx_cont.continuousAt.tendsto ((e _ hx hz).and
          (stable h ⟨hx, hz⟩).self_of_nhds.2),
        (s.offset_tends hn).tendsto.eventually (s.sign ⟨hx, hz⟩),
        tendsto_fst.eventually s.replies] with z ⟨e₁, _, e₂⟩ hs hc
      have hpos := div_pos (s.clean.sec_pos z.2) (hc.1.sec_pos z.2)
      have c : s.c.sec z.2 / (s.ci z.1).sec z.2 * (s.ci z.1).sec z.2 = s.c.sec z.2 :=
        div_mul_cancel₀ _ (hc.1.sec_pos z.2).ne'
      rw [e₁.trans (e₂ rfl), sp_tx]
      refine ⟨hs.1.trans ?_, hs.2.trans ?_⟩
      · rw [offset, s.c.sec_smul hpos, rad_smul, abs_of_pos hpos]
        nth_rw 1 [← c]
        exact mul_le_mul_iff_right₀ hpos
      · rw [offset, s.c.sec_smul hpos, rad_smul, abs_of_pos hpos]
        nth_rw 1 [← c]
        exact mul_right_inj' hpos.ne'

end Scene

end

/-!
## Perturbed fields on neighborhoods of the original compact sets
-/

section
structure Schedule extends Scene where
  newG : ℕ → V 4 → Mat 4 4
  future : toScene.Future newG
  H : ℕ → V 4 → ℝ
  opt : toScene.Optical newG H
  t : ℕ → Reap
  reap : Reap.Conv k ε toSol u newG t

lemma schedule [CurvatureAPI] [SecondAPI] [SurfaceAPI]
    [PDE.Ein.Evolution] [PDE.Ein.CauchyAPI] [PDE.Ein.Reduction]
    [Seeley.Theory] [Eikonal.API] [AddressAPI] (s : Scene) :
    ∃ d : Schedule, d.toScene = s := by
  obtain ⟨G, f⟩ := s.future_step
  obtain ⟨H, o⟩ := Scene.optical f
  obtain ⟨t, h⟩ := Collar.reap ((by decide : 10 ≤ 42).trans s.hk) s.he s.rig
    s.hf s.hu s.conv (s.ok.mono (by omega)) f.toEvolved
  exact ⟨⟨s, G, f, H, o, t, h⟩, rfl⟩

namespace Schedule
variable (s : Schedule)

def past (i : ℕ) : V 4 → V 4 := s.b.past.χ ∘ (s.t i).y
def late (i : ℕ) : V 4 → V 4 := s.b.late.χ ∘ (s.t i).y

def bottom (i : ℕ) (p : V 4) : ℝ := s.late i p 0
def horizon (i : ℕ) := s.H i ∘ s.late i

variable {p : V 4}

lemma shape : s.b.Shape s.k s.r s.c.sec :=
  s.ok.shape.mono (by norm_cast; omega)

lemma one : (1 : ℕ∞ω) ≤ s.k := by norm_cast; exact (by decide : 1 ≤ 42).trans s.hk

lemma w_hi (hp : p ∈ s.b.hi) : 0 < W p :=
  (s.shape.cut.bounds (rad_N hp.1.2.1)).1.trans_le hp.2

lemma y (hp : p ∈ s.b.cut) :
    Tendsto (fun z : ℕ × V 4 => (s.t z.1).y z.2) (atTop ×ˢ 𝓝 p) (𝓝 p) :=
  ((s.reap.through hp).self_of_nhds hp.2.2.1).tendsto

lemma tp (hp : p ∈ s.b.lo) (hw : 0 < W p) :
    TendsCAt s.k atTop s.past s.b.past.χ p :=
  (s.reap.bulk hp.1 hw).andThen (s.shape.past.chart hp).1.tendsCAt

lemma tl (hp : p ∈ s.b.hi) : TendsCAt s.k atTop s.late s.b.late.χ p :=
  (s.reap.bulk hp.1 (s.w_hi hp)).andThen (s.shape.late.chart hp).1.tendsCAt

lemma mem_rig (hp : p ∈ s.b.past.K) : p ∈ s.r.K ∧ 0 ≤ s.r.F p :=
  let h := (s.shape.past.local_iff hp).self_of_nhds.mp hp
  ⟨h.1, h.2.1⟩

lemma past_motion :
    ∃ f, Part.Motion s.b.past s.b.v s.b.lo s.r.K s.past f := by
  have hp := s.shape.past
  apply Part.motion (hp.toOk.mono s.one) s.shape.cut.compact_lo
    (fun _ hp => (s.mem_rig hp).1)
  intro p h
  filter_upwards [s.reap.through h.1, hp.scri_cut h,
    ((hp.chart h).1.of_le s.one).eventually (by decide)] with q y e d m
  exact (y (e.1.mp (s.rig.upper m))).andThen d.tendsCAt

lemma late_motion :
    ∃ f, Part.Motion s.b.late s.b.v s.b.hi univ s.late f := by
  have hp := s.shape.late
  apply Part.motion (hp.toOk.mono s.one) s.shape.cut.compact_hi (subset_univ _)
  intro p h
  filter_upwards [s.reap.through h.1,
    continuous_W.continuousAt.eventually (le_mem_nhds (s.w_hi h)),
    ((hp.chart h).1.of_le s.one).eventually (by decide)] with q y w d _
  exact (y w).andThen d.tendsCAt

lemma agree (hp : p ∈ s.toScene.knot) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p,
      (s.r.F (s.past z.1 z.2) = 0 ↔ s.late z.1 z.2 0 = 0) ∧
      (s.late z.1 z.2 0 = 0 → s.r.σ (sp (s.late z.1 z.2)) = s.past z.1 z.2) :=
  (s.y hp.1.1).eventually (s.shape.seam hp.1 hp.2)

lemma knot_at {n} (hn : rad n = 1) : ap s.b.v (s.b.seam n) n ∈ s.toScene.knot :=
  let h := s.shape.cut
  ⟨h.ap_lo hn ⟨(h.bounds hn).1.le, le_rfl⟩, h.ap_hi hn ⟨le_rfl, (h.bounds hn).2.1.le⟩⟩

lemma seam_cross :
    Crossing s.k s.b.v s.b.seam (fun p => s.b.late.χ p 0) s.bottom where
  hk := s.one
  at_root {n} hn := by
    have hp := s.knot_at hn
    have h := s.shape.cut
    refine ⟨h.seam_lt hn, h.seam_cd hn, s.toScene.knot_bottom hp,
      (s.tl hp.2).post (contDiff_apply ..).contDiffAt, ?_⟩
    have d := (s.toScene.late_cd hp.2).differentiableAt one_ne_zero
    rw [fderiv_apply d]
    exact s.ok.fits.later_time hp.2

lemma edge_cross :
    Crossing s.k s.b.v s.b.edge (s.b.h ∘ s.b.late.χ) s.horizon where
  hk := s.one
  at_root {n} hn := by
    have h := s.shape.cut
    have hp := h.ap_hi hn ⟨(h.bounds hn).2.1.le, le_rfl⟩
    have lt := (h.bounds hn).2.2
    have hz := (s.shape.late.horizon_cut hp).mpr
      (by rw [W_ap _ lt hn, N_ap _ lt hn])
    have m := (s.shape.late.cut.mapsTo hp).1
    exact ⟨lt, h.edge_cd hn, hz, (s.tl hp).andThen (s.opt.tends m hz),
      s.shape.late.inc_edge hp hz⟩

lemma early_cross :
    Crossing s.k s.b.v s.b.seam (-(s.r.F ∘ s.b.past.χ))
      (fun i => -(s.r.F ∘ s.past i)) where
  hk := s.one
  at_root {n} hn := by
    have hp := s.knot_at hn
    have h := s.shape.cut
    have hz := ((s.shape.seam hp.1 hp.2).self_of_nhds.1.mpr (s.toScene.knot_bottom hp))
    have m := (s.mem_rig (s.shape.past.cut.mapsTo hp.1).1).1
    refine ⟨h.seam_lt hn, h.seam_cd hn, neg_eq_zero.mpr hz,
      ((s.tp hp.1 (s.w_hi hp.2)).post
        ((s.rig.cd_F _ (s.rig.sub m)).of_le (nat_lt_smooth _).le)).neg, ?_⟩
    rw [fderiv_neg, neg_apply, neg_pos]
    exact s.toScene.knot_neg hp

private lemma fixed_past (hp : p ∈ s.b.past.K) :
    Shut {q ∈ s.r.K | 0 ≤ s.r.F q} (fun _ => {q ∈ s.r.K | 0 ≤ s.r.F q}) p := by
  have m := (s.mem_rig hp).1
  have ht := s.rig.time_lt _ (s.rig.sub m)
  obtain ⟨t, a, b⟩ := exists_between ht
  apply Shut.fixed
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds a)]
    with q hq hn
  by_cases h : q ∈ s.r.K
  · have d := s.rig.cd_F _ (s.rig.sub h)
    have hx : s.r.F q < 0 := lt_of_not_ge fun he => hn ⟨h, he⟩
    exact (d.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ h hx => hx.2.not_gt h
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (ge_mem_nhds hq),
      (s.rig.compact t b).isClosed.isOpen_compl.eventually_mem (show q ∉ _ from fun a => h a.1)]
      with x hx hc hb using hc ⟨hb.1, hx⟩

private lemma fixed_late (p : V 4) :
    Shut {q | 0 ≤ q 0} (fun _ => {q | 0 ≤ q 0}) p :=
  .fixed (.of_forall fun _ h =>
    (isClosed_le continuous_const (continuous_apply 0)).isOpen_compl.eventually_mem h)

def base (f : V 4 → ℝ) := {p ∈ s.r.K | 0 ≤ s.r.F p} ∩ {p | f p ≤ 0}
def region (h f : V 4 → ℝ) :=
  ({p | 0 ≤ p 0} ∩ {p | h p ≤ 0}) ∩ {p | f p ≤ 0}

end Schedule

open Schedule

/-- The moving faces and new domains. -/
structure Plan extends Schedule where
  seam : ℕ → V 3 → ℝ
  edge : ℕ → V 3 → ℝ
  seam_roots : Roots k b.v b.seam toSchedule.bottom seam
  edge_roots : Roots k b.v b.edge toSchedule.horizon edge
  P : ℕ → V 4 → ℝ
  L : ℕ → V 4 → ℝ
  pm : Part.Motion b.past b.v b.lo r.K toSchedule.past P
  lm : Part.Motion b.late b.v b.hi univ toSchedule.late L
  PK : ℕ → Set (V 4)
  LK : ℕ → Set (V 4)
  pt : Trimmed b.past.K (fun i => toSchedule.base (P i)) PK
  lt' : Trimmed b.late.K (fun i => region (H i) (L i)) LK

lemma plan (s : Schedule) : ∃ d : Plan, d.toSchedule = s := by
  obtain ⟨seam, a⟩ := s.seam_cross.solve
  obtain ⟨edge, b⟩ := s.edge_cross.solve
  obtain ⟨P, pm⟩ := s.past_motion
  obtain ⟨L, lm⟩ := s.late_motion
  have h := s.shape.past
  have local_p (p) (hp : p ∈ s.b.past.K) :
      ∀ᶠ q in 𝓝 p, q ∈ s.b.past.K ↔ q ∈ s.base s.b.past.f :=
    (h.local_iff hp).mono fun _ e => e.trans and_assoc.symm
  obtain ⟨PK, pt⟩ := trim h.compact local_p
    (fun _ hp => pm.mask.shut hp (s.fixed_past hp) (sep_subset _ _))
  have h := s.shape.late
  have local_l (p) (hp : p ∈ s.b.late.K) :
      ∀ᶠ q in 𝓝 p, q ∈ s.b.late.K ↔ q ∈ region s.b.h s.b.late.f :=
    (h.local_iff hp).mono fun _ e => e.trans and_assoc.symm
  obtain ⟨LK, lt⟩ := trim h.compact local_l
    (fun _ hp => lm.mask.shut hp
      (s.opt.shut hp (fixed_late _) (subset_univ _)) (subset_univ _))
  exact ⟨⟨s, seam, edge, a, b, P, L, pm, lm, PK, LK, pt, lt⟩, rfl⟩

namespace Plan
variable (s : Plan)

def cut (i : ℕ) : Cut := ⟨s.b.v, s.seam i, s.edge i⟩

def slab (i : ℕ) : Slab where
  toCut := s.cut i
  past := ⟨s.PK i, s.P i, s.past i⟩
  late := ⟨s.LK i, s.L i, s.late i⟩
  h := s.H i

def sol (i : ℕ) : Sol := ⟨s.slab i, s.newG i, (s.t i).r, s.ci i, (s.t i).cap⟩

lemma move : Cut.Move s.k s.cut s.b.toCut :=
  ⟨s.shape.cut, fun _ => rfl, s.seam_roots.tends, s.edge_roots.tends⟩

end Plan

end

/-!
## Verification of the quiet portion

The crossing test gives the bottom restriction on the AP cut:
upper bound on $w$ by the seam. The null infinity test is
unchanged: $0 ≤ w$. These are what delimit membership in the
quiet slab locally on the cut (`past_face`). Then for the whole
quiet slab, use upper convergence under the trim, with the moving
coordinates.
-/

section
/-- Remove a second-factor within restriction by implication. -/
lemma ewithin {X : Type*} [TopologicalSpace X] {A : Set X} {p : X} {P : ℕ × X → Prop}
    (h : ∀ᶠ z in atTop ×ˢ 𝓝[A] p, P z) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∈ A → P z := by
  obtain ⟨_, a, _, b, c⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr ⟨_, a, _, eventually_nhdsWithin_iff.mp b,
    fun {_} hi {_} hx m => c hi (hx m)⟩

namespace Plan
variable (s : Plan) {p : V 4}

/-- The chosen seam was computed in late coordinates; the same
coordinate on the AP cut also gives the zero of the marking of
the early bottom, via common seam germs. -/
private lemma roots : Roots s.k s.b.v s.b.seam
    (fun i => -(s.r.F ∘ s.past i)) s.seam where
  tends := s.seam_roots.tends
  root {n} hn := by
    have t := (s.seam_roots.tends hn).tendsto
    have ta : Tendsto (fun z : ℕ × V 3 => ap s.b.v (s.seam z.1 z.2) z.2)
        (atTop ×ˢ 𝓝 n) (𝓝 (ap s.b.v (s.b.seam n) n)) :=
      continuous_ap.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (t.prodMk_nhds tendsto_snd))
    filter_upwards [s.seam_roots.root hn, ealong ta (s.agree (s.knot_at hn))]
      with z r e hz using neg_eq_zero.mpr (e.1.mpr (r hz))

lemma past_time (hp : p ∈ s.b.lo) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 0 = s.b.v →
      Sense (s.r.F (s.past z.1 z.2)) ((s.cut z.1).seam (N z.2)) (W z.2) := by
  rcases hp.2.eq_or_lt with e | w
  · exact (s.early_cross.sign s.roots hp.1.2.1 e).mono fun _ h v => Sense.of_neg (h v)
  · have h := s.shape.past
    obtain ⟨m, a⟩ := s.mem_rig (h.cut.mapsTo hp).1
    have lt := a.lt_of_ne' (mt (h.bottom_cut hp).mp w.ne)
    have t := (s.rig.cd_F _ (s.rig.sub m)).continuousAt.tendsto.comp
      (s.pm.tends hp).tendsto
    filter_upwards [t.eventually (lt_mem_nhds lt),
      ((continuous_W.tendsto p).comp tendsto_snd).eventually_lt
        (s.move.tseam hp.1.2.1) w] with z a w _ using Sense.pos a w

lemma cone (hp : p ∈ s.b.lo) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, (s.past z.1 z.2 ∈ NP.cone ↔ 0 ≤ W z.2) ∧
      (s.past z.1 z.2 ∈ NP.scri ↔ W z.2 = 0) := by
  have t := (s.reap.through hp.1).self_of_nhds hp.1.2.2.1
  have sign := Collar.sign_stable hp.1.2.1 t
    (.of_forall fun _ h => (congrArg _ (s.reap.fixed _ h)).trans h)
  filter_upwards [t.tendsto.eventually (s.shape.past.scri_cut hp), sign]
    with z e g using ⟨e.1.trans g.1, e.2.trans g.2⟩

lemma past_face (hp : p ∈ s.b.lo) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p,
      z.2 ∈ (s.cut z.1).lo ↔ z.2 0 = s.b.v ∧ s.past z.1 z.2 ∈ s.PK z.1 := by
  have m := (s.shape.past.cut.mapsTo hp).1
  have t := (s.pm.tends hp).tendsto
  filter_upwards [ealong t (s.pt.mem m), s.pm.cal hp, s.past_time hp, s.cone hp,
    t.eventually (s.rig.local_iff _ (s.mem_rig m).1),
    tendsto_fst.eventually s.move.valid,
    tendsto_snd.eventually (continuous_W.continuousAt.eventually (gt_mem_nhds hp.1.2.1))]
    with z h c e g r valid w
  constructor
  · intro hz
    have a := (e hz.1.1).nonneg.mpr hz.2
    refine ⟨hz.1.1, h.mpr ⟨⟨r.mpr ⟨g.1.mpr hz.1.2.2.1, ?_⟩, a⟩,
      (c.trans (sub_eq_zero.mpr hz.1.1)).le⟩⟩
    exact (neg_neg_of_pos s.rig.wall_pos).le.trans a
  · rintro ⟨v, m⟩
    obtain ⟨k, a⟩ := (h.mp m).1
    have le := (e v).nonneg.mp a
    exact ⟨⟨v, w, g.1.mp (s.rig.upper k), le.trans (valid.bounds (rad_N w)).2.1.le⟩, le⟩

private lemma keep {K : Set (V 4)} (hc : IsCompact K)
    (h : ∀ p ∈ K, p ∈ s.b.past.K ∧ s.b.past.f p < 0) :
    ∀ᶠ i in atTop, ∀ p ∈ K, p ∈ s.PK i ∧ s.P i p < 0 := by
  apply hc.eventually_forall_within
  intro p hp
  obtain ⟨m, hn⟩ := h p hp
  have t : atTop (α := ℕ) ×ˢ 𝓝[K] p ≤ atTop ×ˢ 𝓝 p :=
    prod_mono le_rfl nhdsWithin_le_nhds
  filter_upwards [((s.pt.mem m).and (s.pm.mask.neg m hn)).filter_mono t,
    tendsto_snd.eventually (eventually_mem_set.mpr self_mem_nhdsWithin)]
    with z ⟨e, n⟩ hz using ⟨e.mpr ⟨s.mem_rig (h _ hz).1, n.le⟩, n⟩

lemma past_cd : ∀ᶠ i in atTop, ∀ p ∈ (s.cut i).lo, ContDiffAt ℝ s.k (s.past i) p := by
  apply s.move.lo.on
  intro p hp
  exact (ewithin (s.reap.early hp)).mono fun _ h m =>
    (h m.1.2.2.1).chart.of_le le_self_add

lemma early : ∀ᶠ i in atTop, (s.slab i).Early s.k s.r := by
  have g := s.move.lo
  have l := s.pt.local_iff
  have ok := s.pm.next s.one g s.pt.hugs s.pt.compact
    (l.mono fun _ h _ hp => ((h _ hp).self_of_nhds.mp hp).2) s.past_cd
    (fun _ => s.past_face)
  have facts : ∀ᶠ i in atTop, ∀ p ∈ (s.cut i).lo,
      Sense (s.r.F (s.past i p)) ((s.cut i).seam (N p)) (W p) ∧
      ∀ᶠ q in 𝓝 p, (s.past i q ∈ NP.cone ↔ 0 ≤ W q) ∧ (s.past i q ∈ NP.scri ↔ W q = 0) := by
    apply g.on
    intro p hp
    filter_upwards [s.past_time hp, egerm (s.cone hp)] with z t c m using ⟨t m.1.1, c⟩
  have h := s.shape.past
  have disk : IsCompact {x : V 3 | rad x ≤ 0.2} := isCompact_rad_le _
  filter_upwards [ok, l, facts, s.keep (isCompact_singleton (x := 0))
      (by rintro _ rfl; exact h.vertex),
    s.keep (disk.image s.rig.cd_σ.continuous)
      (by rintro _ ⟨x, hx, rfl⟩; exact h.disk hx)] with i ok l f v d
  exact ⟨ok, v 0 rfl, fun hp => (l _ hp).mono fun _ e => e.trans and_assoc,
    fun hx => d _ (mem_image_of_mem _ hx), fun hp => (f _ hp).1.zero.trans eq_comm,
    fun hp => (f _ hp).2⟩

end Plan

end

/-!
## Verification of the late cut

This time it's the lower bound on $w$ by the seam, and the upper
bound by the edge, that delimit membership. Both use crossing
tests.
-/

section
namespace Plan
variable (s : Plan) {p : V 4}

lemma late_time (hp : p ∈ s.b.hi) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 0 = s.b.v →
      Sense (s.late z.1 z.2 0) (W z.2) ((s.cut z.1).seam (N z.2)) := by
  rcases hp.2.eq_or_lt with e | w
  · exact s.seam_cross.sign s.seam_roots hp.1.2.1 e.symm
  · have h := s.shape.late
    have m := (h.cut.mapsTo hp).1
    have a : 0 < s.b.late.χ p 0 := by
      have hz := ((h.local_iff m).self_of_nhds.mp m).1
      exact hz.lt_of_ne' (mt (h.bottom_cut hp).mp w.ne')
    filter_upwards [
      (s.tl hp).tendsto.eventually
        ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds a)),
      (s.move.tseam hp.1.2.1).eventually_lt ((continuous_W.tendsto p).comp tendsto_snd) w]
      with z a w _ using Sense.pos a w

lemma late_edge (hp : p ∈ s.b.hi) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 0 = s.b.v →
      Sense (s.H z.1 (s.late z.1 z.2)) (W z.2) ((s.cut z.1).edge (N z.2)) := by
  rcases hp.1.2.2.2.eq_or_lt with e | w
  · exact s.edge_cross.sign s.edge_roots hp.1.2.1 e
  · have h := s.shape.late
    have m := (h.cut.mapsTo hp).1
    have a := (s.opt.nonpos m).lt_of_ne (mt (h.horizon_cut hp).mp w.ne)
    filter_upwards [
      ealong (s.tl hp).tendsto (s.opt.neg m a),
      ((continuous_W.tendsto p).comp tendsto_snd).eventually_lt
        (s.move.tedge hp.1.2.1) w] with z a w _ using Sense.neg a w

lemma late_face (hp : p ∈ s.b.hi) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p,
      z.2 ∈ (s.cut z.1).hi ↔ z.2 0 = s.b.v ∧ s.late z.1 z.2 ∈ s.LK z.1 := by
  have m := (s.shape.late.cut.mapsTo hp).1
  have wd := continuous_W.continuousAt.eventually
    (Ioo_mem_nhds (s.w_hi hp) hp.1.2.1)
  filter_upwards [ealong (s.tl hp).tendsto (s.lt'.mem m),
    s.lm.cal hp, s.late_time hp, s.late_edge hp, tendsto_snd.eventually wd] with z h c t e w
  constructor
  · intro hz
    exact ⟨hz.1.1, h.mpr ⟨⟨(t hz.1.1).nonneg.mpr hz.2,
      (e hz.1.1).nonpos.mpr hz.1.2.2.2⟩, (c.trans (sub_eq_zero.mpr hz.1.1)).le⟩⟩
  · rintro ⟨v, m⟩
    obtain ⟨a, b⟩ := (h.mp m).1
    exact ⟨⟨v, w.2, w.1.le, (e v).nonpos.mp b⟩, (t v).nonneg.mp a⟩

private lemma inc (hp : p ∈ s.b.hi) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, s.H z.1 (s.late z.1 z.2) = 0 →
      0 < fderiv ℝ (s.H z.1 ∘ s.late z.1) z.2 (inward z.2) := by
  have m := (s.shape.late.cut.mapsTo hp).1
  rcases (s.opt.nonpos m).lt_or_eq with hn | hz
  · exact (ealong (s.tl hp).tendsto (s.opt.neg m hn)).mono fun _ h e => (h.ne e).elim
  · have hw := (s.shape.late.horizon_cut hp).mp hz
    have d := s.edge_cross.der_pos (rad_N hp.1.2.1)
    rw [← hw, ← hp.1.1, ap_WN] at d
    exact d.mono fun _ h _ => h.2

lemma later : ∀ᶠ i in atTop, (s.slab i).Later s.k := by
  have g := s.move.hi
  have l := s.lt'.local_iff
  have cd : ∀ᶠ i in atTop, ∀ p ∈ (s.cut i).hi, ContDiffAt ℝ s.k (s.late i) p :=
    g.all fun _ hp => (s.tl hp).eventually_contDiffAt le_rfl (nat_lt_smooth _).ne
  have ok := s.lm.next s.one g s.lt'.hugs s.lt'.compact
    (l.mono fun _ h _ hp => ((h _ hp).self_of_nhds.mp hp).2) cd (fun _ => s.late_face)
  have lh := s.opt.label s.lt'.hugs (l.mono fun _ h _ hp => ((h _ hp).self_of_nhds.mp hp).1.2)
  have facts : ∀ᶠ i in atTop, ∀ p ∈ (s.cut i).hi,
      Sense (s.late i p 0) (W p) ((s.cut i).seam (N p)) ∧
      Sense (s.H i (s.late i p)) (W p) ((s.cut i).edge (N p)) ∧
      (s.H i (s.late i p) = 0 → 0 < fderiv ℝ (s.H i ∘ s.late i) p (inward p)) := by
    apply g.on
    intro p hp
    filter_upwards [s.late_time hp, s.late_edge hp, s.inc hp]
      with z t e d m using ⟨t m.1.1, e m.1.1, d⟩
  filter_upwards [ok, lh, facts, l] with i ok lh f m
  exact ⟨ok, fun hp => (m _ hp).mono fun _ e => e.trans and_assoc, lh,
    fun hp => (f _ hp).1.zero, fun hp => (f _ hp).2.1.zero, fun hp => (f _ hp).2.2⟩

end Plan

end

/-!
## The new common bottom

The bottom set in late coordinates should correspond to that of
the quiet slab with the section restriction. We have upper
convergence for both. So check the correspondence just locally:
* the horizon label on the bottom has the right sign relative
  to the section;
* the face label signs agree: near their zeros on the bottom,
  we have the common AP parametrization.

This gives the agreement as sets of bottom labels. Of course
getting the seed data in this marking is handled separately
(`Joins`).
-/

section
private lemma preimage_hugs {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {L : ℕ → Set X} (h : Hugs K L) {f : Y → X}
    (he : ∀ y, 𝓝 y = comap f (𝓝 (f y)))
    (hc : ∀ x ∈ K, x ∉ range f → ∀ᶠ t in 𝓝 x, t ∉ range f) :
    Hugs (f ⁻¹' K) (fun i => f ⁻¹' L i) where
  all {P} hp := by
    suffices ∀ᶠ i in atTop, ∀ x ∈ L i, ∀ y, f y = x → P i y from
      this.mono fun _ h y hy => h _ hy y rfl
    apply h.all
    intro x hx
    by_cases h : x ∈ range f
    · obtain ⟨y, rfl⟩ := h
      obtain ⟨_, a, _, b, c⟩ := eventually_prod_iff.mp (hp y hx)
      rw [he, eventually_comap] at b
      filter_upwards [tendsto_fst.eventually a, tendsto_snd.eventually b]
        with z a b y e using c a (b _ e)
    · exact (tendsto_snd.eventually (hc x hx h)).mono fun _ h y e => (h ⟨y, e⟩).elim

namespace Plan
variable (s : Plan) {x : V 3}

lemma late_hugs : Hugs (tx 0 ⁻¹' s.b.late.K) (fun i => tx 0 ⁻¹' s.LK i) := by
  refine preimage_hugs s.lt'.hugs ?_ ?_
  · intro y
    refine le_antisymm (tendsto_iff_comap.mp (tx_cont.tendsto y)) ?_
    have h : Tendsto (tx 0) (comap (tx 0) (𝓝 (tx 0 y))) (𝓝 (tx 0 y)) :=
      tendsto_iff_comap.mpr le_rfl
    have t := (continuous_sp.tendsto _).comp h
    rw [show sp ∘ tx 0 = id from funext fun _ => sp_tx .., sp_tx, tendsto_id'] at t
    exact t
  · intro p _ hn
    have he : p 0 ≠ 0 := fun e => hn ⟨sp p, by rw [← e, tx_sp]⟩
    exact ((continuous_apply 0).continuousAt.eventually_ne he).mono
      fun _ h ⟨_, e⟩ => h (by rw [← e]; rfl)

private lemma past_hugs : Hugs (s.r.σ ⁻¹' s.b.past.K) (fun i => s.r.σ ⁻¹' s.PK i) := by
  refine preimage_hugs s.pt.hugs s.rig.embedding.nhds_eq_comap ?_
  intro p hp hn
  rw [s.rig.surface] at hn ⊢
  have m := (s.mem_rig hp).1
  have he : s.r.F p ≠ 0 := fun e => hn ⟨m, e⟩
  exact ((s.rig.cd_F _ (s.rig.sub m)).continuousAt.eventually_ne he).mono
    fun _ h hz => h hz.2

private lemma right_hugs : Hugs (tx 0 ⁻¹' s.b.late.K)
    (fun i => {x | s.r.σ x ∈ s.PK i ∧ (s.ci i).sec x ≤ rad x}) := by
  refine s.past_hugs.refine (.of_forall fun _ _ hx => hx.1) ?_
  intro x hx hn
  by_cases h : x = 0
  · subst x
    have lt : rad (0 : V 3) < 0.08 := by norm_num
    filter_upwards [tendsto_fst.eventually s.replies,
      tendsto_snd.eventually (continuous_rad.continuousAt.eventually (gt_mem_nhds lt))]
        with z hz hr he
    exact (hz.1.section_lb z.2).not_gt
      ((sub_lt_self _ hz.1.b_pos).trans (he.2.trans_lt hr))
  · have hs : rad x < s.c.sec x :=
      lt_of_not_ge fun a => hn ((s.shape.bottom x).mpr ⟨hx, a⟩)
    exact (((continuous_rad.tendsto x).comp tendsto_snd).eventually_lt
      (s.tends.sec h).tendsto hs).mono fun _ h hz => h.not_ge hz.2

/-- The two moving markings agree on a common collar of the
boundary they trace out on the bottom. -/
private lemma calibrated {p} (hp : p ∈ s.knot) (e : s.b.late.χ p = tx 0 x) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, s.L z.1 (tx 0 z.2) = s.P z.1 (s.r.σ z.2) := by
  have he : ∀ᶠ z in atTop ×ˢ 𝓝 (tx 0 x),
      z.2 0 = 0 → s.L z.1 z.2 = s.P z.1 (s.r.σ (sp z.2)) := by
    rw [← e, ← s.lm.map_eq hp.2, eventually_map]
    filter_upwards [s.lm.cal hp.2, s.pm.cal hp.1, s.agree hp] with z l p a h
    rw [a.2 h, l, p]
  filter_upwards [evia (tx_cont.tendsto x) he] with z hz
  simpa using hz rfl

private lemma same_sign (hx : tx 0 x ∈ s.b.late.K) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, s.L z.1 (tx 0 z.2) ≤ 0 ↔ s.P z.1 (s.r.σ z.2) ≤ 0 := by
  by_cases h : ∃ p ∈ s.knot, s.b.late.χ p = tx 0 x
  · obtain ⟨p, hp, e⟩ := h
    exact (s.calibrated hp e).mono fun _ h => by rw [h]
  have m := ((s.shape.bottom x).mp hx).1
  have l := (s.lm.mask.nonpos hx).lt_of_ne (mt (s.knot_of_late hx) h)
  have a : s.b.past.f (s.r.σ x) < 0 := by
    refine (s.pm.mask.nonpos m).lt_of_ne fun hz => ?_
    obtain ⟨p, hp, e⟩ := s.shape.past.cut.surjOn (show s.r.σ x ∈ _ from ⟨m, hz⟩)
    have eq := (s.shape.past.bottom_cut hp).mp (by rw [e]; exact (s.rig.σ_mem x).2)
    have k : p ∈ s.knot := ⟨hp, hp.1, eq.ge⟩
    have b := s.knot_bottom k
    have xeq := s.rig.embedding.injective
      (((s.shape.seam k.1 k.2).self_of_nhds.2 b).trans e)
    exact h ⟨p, k, by rw [← xeq, ← b, tx_sp]⟩
  filter_upwards [evia (tx_cont.tendsto x) (s.lm.mask.neg hx l),
    evia (s.rig.cd_σ.continuous.tendsto x) (s.pm.mask.neg m a)] with z l p
  exact iff_of_true l.le p.le

private lemma both (hx : tx 0 x ∈ s.b.late.K) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, tx 0 z.2 ∈ s.LK z.1 ↔
      s.r.σ z.2 ∈ s.PK z.1 ∧ (s.ci z.1).sec z.2 ≤ rad z.2 := by
  have m := ((s.shape.bottom x).mp hx).1
  filter_upwards [evia (tx_cont.tendsto x) (s.lt'.mem hx),
    evia (s.rig.cd_σ.continuous.tendsto x) (s.pt.mem m),
    s.same_sign hx, s.opt.mark hx] with z l p e h
  rw [l, p, ← h.1]
  have a := s.rig.σ_mem z.2
  exact ⟨fun h => ⟨⟨⟨a.1, a.2.ge⟩, e.mp h.2⟩, h.1.2⟩,
    fun h => ⟨⟨le_refl (0 : ℝ), h.2⟩, e.mpr h.1.2⟩⟩

lemma bottoms : ∀ᶠ i in atTop, ∀ x, tx 0 x ∈ s.LK i ↔
    s.r.σ x ∈ s.PK i ∧ (s.ci i).sec x ≤ rad x := by
  have p := s.late_hugs.on (P := fun i x =>
    s.r.σ x ∈ s.PK i ∧ (s.ci i).sec x ≤ rad x)
    (fun _ hx => (s.both hx).mono fun _ h => h.mp)
  have q := s.right_hugs.on (P := fun i x => tx 0 x ∈ s.LK i)
    (fun _ hx => (s.both hx).mono fun _ h => h.mpr)
  filter_upwards [p, q] with i p q x using ⟨p x, q x⟩

lemma shapes : ∀ᶠ i in atTop, (s.slab i).Shape s.k s.r (s.ci i).sec := by
  have mark : ∀ᶠ i in atTop, ∀ x ∈ tx 0 ⁻¹' s.LK i,
      s.H i (tx 0 x) = 0 ↔ (s.ci i).sec x = rad x :=
    s.late_hugs.all fun _ hx => (s.opt.mark hx).mono fun _ h => h.2
  have seam : ∀ᶠ i in atTop, ∀ p ∈ (s.cut i).lo ∩ (s.cut i).hi, ∀ᶠ q in 𝓝 p,
      (s.r.F (s.past i q) = 0 ↔ s.late i q 0 = 0) ∧
      (s.late i q 0 = 0 → s.r.σ (sp (s.late i q)) = s.past i q) :=
    s.move.knot.all fun _ hp => egerm (s.agree hp)
  filter_upwards [s.move.valid, s.early, s.later, s.bottoms, mark, seam] with i c a l b m k
  exact ⟨c, a, l, b, fun hx => m _ hx, fun p q => k _ ⟨p, q⟩⟩

end Plan

end

/-!
## Completion of old solution stability
-/

section
namespace Plan
variable (s : Plan) {p : V 4}

lemma caps : ∀ᶠ i in atTop, OnCut s.k (s.cut i) (s.t i).cap := by
  apply s.move.cut.all
  intro p hp
  exact (egerm (ewithin (s.reap.cap.valid hp))).mono fun _ h =>
    eventually_nhdsWithin_iff.mpr h

private lemma time {χ : ℕ → V 4 → V 4} {f : V 4 → V 4}
    (ht : TendsCAt 1 atTop χ f p) (hw : W p < 2)
    (hp : 0 < fderiv ℝ f p (inward p) 0) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, 0 < fderiv ℝ (χ z.1) z.2 (inward z.2) 0 :=
  ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    ((ht.tendsto_fderiv le_rfl).prodMk_nhds
      ((cd_inward (k := 0) hw).continuousAt.tendsto.comp tendsto_snd))).eventually
    ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hp))

lemma future_vac : ∀ᶠ i in atTop, FutureVac s.k (s.slab i) (s.newG i) := by
  have h := s.lt'.hugs
  have o : ∀ᶠ i in atTop, ∀ p ∈ {p ∈ s.LK i | s.H i p = 0},
      ∀ᶠ q in 𝓝 p, Bichar.Optical (s.newG i) (s.H i) q :=
    (s.opt.zeros h).all fun _ hp => egerm (s.opt.optical hp.1 hp.2)
  have v : ∀ᶠ i in atTop, ∀ p ∈ s.LK i, ∀ᶠ q in 𝓝 p,
      ContDiffAt ℝ s.k (s.newG i) q ∧ Sliced (s.newG i q) ∧ Coord.ricci (s.newG i) q = 0 :=
    h.all fun _ hp => (egerm (s.future.vac hp)).mono fun _ h => h.mono fun _ h =>
      ⟨h.1.of_le (by norm_cast; omega), h.2⟩
  filter_upwards [o, v] with i o v using ⟨fun hp => v _ hp, fun hp hz => o _ ⟨hp, hz⟩⟩

lemma fits : ∀ᶠ i in atTop, Match s.k s.ε (s.slab i) ((s.sol i).fields (s.u i)) := by
  have p : ∀ᶠ i in atTop, ∀ p ∈ (s.cut i).lo,
      0 < fderiv ℝ (s.past i) p (inward p) 0 ∧
      ∀ᶠ q in 𝓝 p, 0 ≤ W q →
        Collar.Link s.k s.ε (s.past i) (s.t i).r (s.u i).toCap (s.t i).cap.g q :=
    s.move.lo.all fun _ hp =>
      (time (s.pm.tends hp) hp.1.2.1 (s.ok.fits.early_time hp)).and
        (egerm (ewithin (s.reap.early hp)))
  have l : ∀ᶠ i in atTop, ∀ p ∈ (s.cut i).hi,
      0 < fderiv ℝ (s.late i) p (inward p) 0 ∧
      ∀ᶠ q in 𝓝 p, (s.t i).cap.g q =
        (s.ε * W q)^2 • Coord.pullback (s.late i) (s.newG i) q :=
    s.move.hi.all fun _ hp =>
      (time (s.lm.tends hp) hp.1.2.1 (s.ok.fits.later_time hp)).and (egerm (s.reap.later hp))
  filter_upwards [p, l, s.future_vac, s.caps] with i a l f c
  refine ⟨f, ?_, fun hp => (l _ hp).2, fun hp => (a _ hp).1, fun hp => (l _ hp).1, ?_, ?_⟩
  · intro p hp
    have v := (a _ hp).2
    have r := v.self_of_nhds hp.1.2.2.1
    filter_upwards [v, r.factor.eventually (nat_lt_smooth _).ne,
      r.factor.continuousAt.eventually (lt_mem_nhds r.pos)] with q h d pos
    exact ⟨d, pos, fun w => ⟨(h w).scale, (h w).metric⟩⟩
  · intro p hp hw
    have r := (a _ hp).2.self_of_nhds hw.ge
    have m := (c _ hp.1).self_of_nhdsWithin hw.ge
    filter_upwards [r.sm hw, m.smooth hw] with q r m using ⟨r.1, r.2, m.fst⟩
  · intro p hp
    exact (eventually_nhdsWithin_iff.mp (c _ hp)).mono fun _ h w => (h w).cross

lemma step [AddressAPI] : s.toScene.Continues := by
  refine ⟨s.sol, ?_, fun _ => rfl, s.edge_roots.tends, ?_, s.reap.cap, ?_⟩
  · have d : ∀ᶠ i in atTop, ∀ x ∈ tx 0 ⁻¹' s.LK i,
        Coord.sliceData (s.newG i) 0 =ᶠ[𝓝 x] s.D i :=
      s.late_hugs.all fun _ hp => egerm (s.future.data hp)
    filter_upwards [s.shapes, s.fits, s.caps, s.replies, d, s.outer] with i sh f c r d o
    refine ⟨sh, ?_, f, r.2.1, r.2.2.1, c⟩
    refine ⟨fun _ => EventuallyEq.of_eq r.2.2.2.symm, fun h _ => d _ h, ?_⟩
    intro x hx h
    exact (d _ hx).trans ((continuous_rad.continuousAt.eventually
      (lt_mem_nhds h)).mono fun _ h => o _ h)
  · intro n hn
    have valid := AddressAPI.valid (by norm_cast; omega) s.clean s.ok.shape s.ok.fits.future
      (fun _ hp hz => s.ok.fits.late_transverse s.ok.shape
        (by norm_cast; omega) s.he hp.1 hz hp.2)
    have hk := s.hk
    exact AddressAPI.addr_tends (b' := s.slab) valid s.shape.cut
      (fun _ hp => (s.future.tends hp.1).self_of_nhds.of_le (by norm_cast; omega))
      (fun _ hp => (s.opt.tends hp.1 hp.2).of_le (by norm_cast; omega))
      tendsto_const_nhds (fun _ hp => (s.tl hp).of_le s.one) hn
      ((s.edge_roots.tends hn).of_le s.one)
  · intro p hp _
    filter_upwards [ewithin (s.reap.cap.valid hp.1), egerm (ewithin (s.reap.early hp))]
      with z c l hz
    exact ⟨congrArg s.b.past.χ (s.reap.fixed _ hz), (c hz.ge).metric.of_le s.one,
      (eventually_nhdsWithin_iff.mpr l).mono fun _ h => h.mono bot_le⟩

end Plan

public theorem perturbProvider [CurvatureAPI] [SecondAPI] [SurfaceAPI]
    [PDE.Ein.Evolution] [PDE.Ein.CauchyAPI] [PDE.Ein.Reduction]
    [Seeley.Theory] [Eikonal.API] [AddressAPI] :
    PerturbAPI := by
  apply perturb_of_continues
  intro s
  obtain ⟨d, rfl⟩ := schedule s
  obtain ⟨p, rfl⟩ := plan d
  exact p.step

end

end Pulse.Old
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Old.perturbProvider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
