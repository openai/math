module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Liaison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.AxisWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabCuspPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveJoint
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

open scoped Names

open_stabilization_methods

/-!
# Pulse emission: singular subtraction

* In a node chart, the point-source fan with lane density is `r⁻²`
  times a polar smooth function. We also prepare the chart wave operator
  for singular subtraction.
* Away from that neighborhood the emission on the operating zone
  extends smoothly with compact support on lanes. This uses a reserve of
  regularity (`Installed.extra`) and the lane edge geometry.
* Using `JointTheory`, we subtract a small singular part and are left
  with a smooth drive (`Volley`). This uses a polar blowup.
* The remaining pairing problem to actually produce pulses reduces to
  an ordinary statement (`Pairs`), even if we will need pulses at very
  small scales. In particular no uniform control of the singular part
  at different scale choices is required in the pairing.

Ref.: V.I3.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Polar Laser.GlobalK SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances
  SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

attribute [local irreducible] ContDiffWithinAt

variable {K : Key} {i : Fin K.count} {x y : V 4} {d : ℝ} {l : Label}

open SmoothBranching.Distr

variable {β : Budget} {δ r : Hy ℝ}

lemma short_duty (hd : Narrow β δ) (hr : Narrow β r) {U : Set Label} (h : U ∈ 𝓝 0) :
    Ev (duty δ r ⊆ U) := by
  obtain ⟨ε, ep, ball⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [(near_zero_iff.mpr hd.tiny).ev (gt_mem_nhds ep),
      (near_zero_iff.mpr hr.tiny).ev (gt_mem_nhds ep)]
    with _ h g x hx
  apply ball
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  exact max_lt (hx.1.trans_lt h) (hx.2.trans_lt g)

structure Input (K : Key) (i : Fin K.count) (δ r τ : Hy ℝ) (Z : Hy (Label → ℝ)) : Prop where
  dn : Narrow K.ω.sub δ
  rn : Narrow K.ω.sub r
  emits : Emits K.ω.sub δ r Z
  waits : Ev (∀ l ∈ duty δ r, K.fleet.clock i l.1 ≤ τ → Z l = 0)

lemma emission_ne {Z : Label → ℝ} (h : K.emission i Z x ≠ 0) :
    ∃ l, Z l ≠ 0 ∧ K.fleet.On i .out l x := by
  rw [Key.emission] at h
  split at h
  · exact ⟨_, fun g => h (by rw [g, mul_zero, zero_smul]), by assumption⟩
  · contradiction

lemma ahead {t} (h : K.fleet.Pass i .out l t) : K.fleet.clock i l.1 < t := by
  simpa [Half.sign] using h.side

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Hy (E → F)}

lemma tame_iff : Tame β f ↔ ∀ x : Hy E, TameAt β f x :=
  ⟨fun h x => ⟨h.jets x, fun _ => h.cd.mono fun g => g.contDiffAt⟩,
    fun h => ⟨(ev_forall.mpr fun x => (h x).sm).mono fun g => contDiff_iff_contDiffAt.mpr g,
      fun x => (h x).jet⟩⟩

lemma tame_cut {φ : E → ℝ} (p : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ)
    (h : ∀ x : Hy E, Ev (x ∈ tsupport φ) → TameAt β f x) :
    Tame β (fun x => φ x • f x) := by
  refine tame_iff.mpr fun x => ?_
  by_cases hx : Ev (x ∈ tsupport φ)
  · exact (JAt.of_compact c (fun _ _ => p.contDiffAt) hx).smul1 (h x hx)
  · exact JAt.zero.congr <| (ev_not.mpr hx).mono fun g =>
      (notMem_tsupport_iff_eventuallyEq.mp g).mono fun _ e => by
        beta_reduce; rw [e]; exact zero_smul _ _

lemma knob [FiniteDimensional ℝ E] {x : E} {U : Set E} (h : U ∈ 𝓝 x) :
    ∃ f : E → ℝ, Test f U ∧ f =ᶠ[𝓝 x] 1 := by
  simpa using exists_cutoff (K := {x}) isCompact_singleton (s := U) (by simpa)

end

variable {τ : Hy ℝ} {Z : Hy (Label → ℝ)}

lemma Input.emission_past (h : Input K i δ r τ Z) :
    Ev (∀ x : V 4, x 0 ≤ τ → K.emission i Z x = 0) := by
  filter_upwards [h.emits.support, h.waits] with _ sub past x hx
  by_contra e
  obtain ⟨l, n, o⟩ := emission_ne e
  exact n (past l (sub n) ((ahead o.toPass).le.trans hx))

lemma Input.get (h : Input K i δ r τ Z) {U} (m : U ∈ 𝓝 (0 : Label)) :
    Ev (Function.support Z ⊆ U) := by
  filter_upwards [h.emits.support, short_duty h.dn h.rn m] with _ s t using s.trans t

/-! ## Smooth drive away from launch -/

def grain (K : Key) (i : Fin K.count) (x : V 4) : Ten ℝ :=
  K.fleet.flux i x • Reduced.emit (K.base x) (K.fleet.k x)

lemma grain_eq (G : K.Core) (o : K.fleet.On i .out l x) (z : Label → ℝ) :
    K.emission i z x = z (K.fleet.label x) • grain K i x := by
  rw [G.emission_on _ o, G.geometry.on_label o, mul_comm, mul_smul]
  rfl

lemma grain_cd (G : K.Core) (o : K.fleet.On i .out l x) (hx : x ∈ K.zone) :
    ContDiffAt ℝ ∞ (grain K i) x := by
  have g := G.geometry
  have s := g.smoothD
  have p := s.phase o.lanes hx
  have k : ContDiffAt ℝ ∞ K.fleet.k x :=
    contDiffAt_pi.mpr fun j => p.pd j le_rfl
  suffices f : ContDiffAt ℝ ∞ (K.fleet.flux i) x from
    f.smul (Reduced.emit_cd (G.base_cd hx) k (G.base_good hx))
  have c := g.clock_cd i (K.fleet.phase x)
    (g.label_time (Fleet.label_small o.lanes))
  have d := s.g hx
  have n := (g.reg o.field).sliced.det_ne
  have v : ContDiffAt ℝ ∞ K.fleet.volume x :=
    ((d.matrix_det.norm ℝ n).sqrt (norm_ne_zero_iff.mpr n))
  have w := (((d.matrix_inv n).matrix_mulVec k).neg)
  have j : ContDiffAt ℝ ∞ (K.fleet.map i) (K.fleet.inv x) :=
    g.inv_eq o ▸ s.map o hx
  have z := (j.jacmat (r := ∞) le_rfl).comp x (s.inv o.lanes hx)
  have q := map_det_ne G hx o
  refine ContDiffAt.div (ContDiffAt.exp (contDiffAt_const.mul
    ((contDiffAt_apply ℝ ℝ 0 x).sub (c.comp x p))))
    ((v.mul (contDiffAt_pi.mp w 0)).mul (z.matrix_det.norm ℝ q)) ?_
  exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr n)).ne'
    (g.nullVec_pos o.lanes).ne') (norm_ne_zero_iff.mpr q)

structure Reserve (K : Key) : Prop where
  core : K.Core
  framed : K.fleet.Framed
  extra : ∃ U, ({K with zone := U} : Key).Core ∧ closure K.zone ∩ K.fleet.lanes ⊆ U

lemma Reserve.extend (R : Reserve K) (h : Input K i δ r τ Z)
    {f : V 4 → ℝ} (s : ContDiff ℝ ∞ f)
    (hz : f =ᶠ[𝓝 (K.fleet.node i).event] 0) :
    ∃ g : V 4 → ℝ, Test g K.fleet.lanes ∧
      Tame K.ω.sub (fun x => g x • K.emission i Z x) ∧
      Ev (∀ x ∈ K.zone, g x • K.emission i Z x = f x • K.emission i Z x) := by
  have geo := R.core.geometry
  obtain ⟨U, u, sub⟩ := R.extra
  obtain ⟨t, th⟩ := geo.upper
  let B := Metric.closedBall (0 : V 4) (max t K.fleet.radI)
  have bounded {l x} (o : K.fleet.On i .out l x) : x ∈ B := by
    have p := R.framed.clocks_period i _ (geo.label_time o.small)
    have q := (norm_le_rad _).trans (show rad (sp x) < _ from o.field).le
    rw [show x = tx (x 0) (sp x) from (tx_sp x).symm, Metric.mem_closedBall,
      dist_zero_right, norm_tx, Real.norm_eq_abs, abs_of_pos (p.1.trans (ahead o.toPass))]
    exact max_le_max (th o.toPass) q
  let A := B ∩ closure K.zone ∩ tsupport f
  have ac : IsCompact A :=
    ((isCompact_closedBall ..).inter_right isClosed_closure).inter_right (isClosed_tsupport _)
  let C : Set (Label × V 4) := {p | K.fleet.On i .out p.1 p.2}
  let S := {x ∈ A | (0, x) ∈ closure C}
  let D := {x ∈ U | K.fleet.On i .out (K.fleet.label x) x}
  have sc : IsCompact S := ac.inter_right
    (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
  have dn (x) (hx : x ∈ S) : D ∈ 𝓝 x := by
    have m := hx.1.1.2
    rcases geo.on_limit (geo.subset m) geo.zero_label hx.2 with o | rfl
    · exact inter_mem (u.geometry.openD.mem_nhds (sub ⟨m, o.lanes⟩)) (geo.near_on o)
    · exact ((notMem_tsupport_iff_eventuallyEq.mpr hz)
        (K.fleet.center_zero i ▸ hx.1.2)).elim
  obtain ⟨a, w, e⟩ := exists_cutoff sc dn
  have sD : Test (fun x => a x * f x) D := by
    exact w.of_map (fun _ hx => by rw [hx, zero_mul]) (fun _ _ => (w.cd.mul s).contDiffAt)
  refine ⟨_, sD.mono (fun _ hx => hx.2.lanes), tame_cut sD.cd sD.compact ?_, ?_⟩
  · intro x hx
    have b : TameAt K.ω.sub K.fleet.label x :=
      .of_compact sD.compact (fun _ g =>
        u.geometry.smoothD.label (sD.support g).2.lanes (sD.support g).1) hx
    have d : TameAt K.ω.sub (grain K i) x :=
      .of_compact sD.compact (fun _ g => grain_cd (K := {K with zone := U})
        u (sD.support g).2 (sD.support g).1) hx
    exact ((b.comp_left (tame_iff.mp h.emits.toTame _)).smul1 d).congr <|
      hx.mono fun g => (geo.near_on (sD.support g).2).mono fun _ hy => grain_eq R.core hy _
  · let O := (closure C)ᶜ ∪ Prod.snd ⁻¹' interior {x | a x = 1}
    have op : IsOpen O :=
      isClosed_closure.isOpen_compl.union (isOpen_interior.preimage continuous_snd)
    have c : {0} ×ˢ A ⊆ O := by
      rintro ⟨l, x⟩ ⟨(rfl : l = 0), hx⟩
      exact or_iff_not_imp_left.mpr fun n =>
        mem_interior_iff_mem_nhds.mpr (e _ ⟨hx, not_not.mp n⟩)
    obtain ⟨_, _, o, _, s, g, p⟩ := generalized_tube_lemma isCompact_singleton ac op c
    filter_upwards [h.get (o.mem_nhds (s rfl))] with _ z x hx
    by_cases f0 : f x = 0
    · rw [f0, mul_zero]
    by_cases z0 : K.emission i Z x = 0
    · rw [z0, smul_zero, smul_zero]
    obtain ⟨l, n, v⟩ := emission_ne z0
    have xa : x ∈ A := ⟨⟨bounded v, subset_closure hx⟩, subset_closure f0⟩
    rcases @p (l, x) ⟨z n, g xa⟩ with no|yes
    · exact (no (subset_closure v)).elim
    · rw [show a x = 1 from @interior_subset _ _ {x | a x = 1} x yes, one_mul]

/-! ## Polar lift -/

namespace Filtered

/-- Launch label and a scalar to detect launches on this side of the sky. -/
def tag (K : Key) (i : Fin K.count) (p : Pnt) : Label × ℝ :=
  let q := (K.fleet.cone i).launch p
  ((q.t, skyDrop q.u), q.u 2)

def surface (l : Label) : Label × ℝ := (l, skyDir l.2 2)

def cap (K : Key) : Set (Label × ℝ) := K.fleet.labels ×ˢ Ioi 0

/-- Polar weight with cutoff `b` on the cap. -/
def bulb (K : Key) (i : Fin K.count) (b : Label × ℝ → ℝ) (p : Pnt) : Ten ℝ :=
  b (tag K i p) • (K.fleet.density i ((tag K i p).1, p.r) •
    Reduced.emit (K.base (K.fleet.image i p)) ((K.fleet.cone i).k p))

variable {p : Pnt} {b : Label × ℝ → ℝ}

lemma tag_cd (g : K.Core) (hp : p ∈ Fleet.polar K.fleet.maxT) :
    ContDiffAt ℝ ∞ (tag K i) p := by
  have a := (g.geometry.star i).launch_cd hp
  exact (a.fst.prodMk (cd_skyDrop.contDiffAt.comp p a.snd.snd)).prodMk
    (contDiffAt_pi.mp a.snd.snd _)

lemma launch_rec (g : K.Core) (hp : p ∈ Fleet.polar K.fleet.maxT)
    (c : tag K i p ∈ cap K) :
    (K.fleet.cone i).launch p = Label.pnt (tag K i p).1 p.r :=
  Prod.ext rfl (Prod.ext ((g.geometry.star i).launch_r hp)
    (skyDir_skyDrop ((g.geometry.star i).launch_u hp) (le_of_lt c.2)).symm)

lemma bulb_cd (g : K.Core) (hp : p ∈ Fleet.polar K.fleet.maxT)
    (bt : Test b (cap K)) :
    ContDiffAt ℝ ∞ (bulb K i b) p := by
  have a := tag_cd (i := i) g hp
  by_cases h : tag K i p ∈ tsupport b
  · have c := bt.support h
    have d := g.geometry.density_cd hp c.1 (launch_rec g hp c)
    have m := g.geometry.diamond i (K.fleet.image_mem i hp)
    exact (bt.cd.contDiffAt.comp p a).smul <|
      (d.comp p (a.fst.prodMk contDiffAt_id.snd.fst)).smul
        (Reduced.emit_cd ((g.base_cd m).comp p (g.geometry.cd_image i hp))
          ((g.geometry.star i).k_cd hp) (g.base_good m))
  · apply (contDiffAt_const (c := (0 : Ten ℝ))).congr_of_eventuallyEq
    filter_upwards [a.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h)]
      with q e
    rw [bulb, e]
    exact zero_smul _ _

lemma k_rec (g : K.Core) (hp : p ∈ Fleet.polar K.fleet.maxT)
    (r : 0 < p.r) (o : K.fleet.On i .out l (K.fleet.image i p)) :
    K.fleet.k (K.fleet.image i p) = (K.fleet.cone i).k p := by
  have h : K.fleet.phase =ᶠ[𝓝 (K.fleet.image i p)] K.fleet.φ i .out := by
    filter_upwards [g.geometry.near_on o,
      (g.geometry.diamond_open i le_rfl).mem_nhds (K.fleet.image_mem i hp)] with _ a b
    exact g.geometry.phase_eq a b
  rw [← (g.geometry.star i).grad_φ (s := .out) hp (by simpa [Half.sign])]
  funext j
  rw [Fleet.k, grad, grad, pd, pd, h.fderiv_eq]

lemma bulb_eq (g : K.Core) (hp : p ∈ Fleet.polar K.fleet.maxT)
    (bt : Test b (cap K)) (r : 0 < p.r)
    {z : Label → ℝ} (all : ∀ l, z l ≠ 0 → b (surface l) = 1) :
    p.r ^ 2 • K.emission i z (K.fleet.image i p) =
    z (tag K i p).1 • bulb K i b p := by
  have s : 0 < Half.out.sign * p.r := by simpa [Half.sign]
  by_cases h : ∃ l, K.fleet.On i .out l (K.fleet.image i p)
  · obtain ⟨l, o⟩ := h
    have a := ((g.geometry.star i).on_iff hp s o.small).mp o
    have e : tag K i p = surface l := by
      simp [tag, a, Label.pnt, Pnt.t, Pnt.u, surface]
    rw [g.emission_on _ o, bulb, e, k_rec g hp r o]
    change _ = z l • (_ • (K.fleet.density i (l, p.r) • _))
    by_cases n : z l = 0
    · rw [n, mul_zero, zero_smul, smul_zero, zero_smul]
    · rw [all l n, one_smul, ← g.geometry.density_eq hp r.ne' a, ← mul_smul,
        ← mul_smul, ← mul_assoc, mul_comm _ (z l)]
  · have z0 : K.emission i z (K.fleet.image i p) = 0 := by
      by_contra n
      obtain ⟨_, _, o⟩ := emission_ne n
      exact h ⟨_, o⟩
    have e : b (tag K i p) = 0 := by
      by_contra n
      have c := bt.support (subset_closure n)
      exact h ⟨_, ((g.geometry.star i).on_iff hp s c.1).mpr (launch_rec g hp c)⟩
    rw [z0, smul_zero, bulb, e, zero_smul, smul_zero]

end Filtered

lemma inner_dia {d' : ℝ} (h : d < d') : closure (dia d) ⊆ dia d' :=
  (closure_minimal (s := dia d) (t := {x : V 4 | |x 0| + 2 * rz x ≤ d})
    (fun x g => le_of_lt (show _ + 2 * rz x < d from g))
    (isClosed_le ((continuous_apply _).abs.add (continuous_const.mul continuous_rz))
      continuous_const)).trans fun _ g => lt_of_le_of_lt g h

lemma norm_dia (hx : x ∈ dia d) : ‖x‖ < d := by
  have a := dia_time hx
  rw [← tx_sp x, norm_tx, Real.norm_eq_abs]
  refine max_lt a ((norm_le_rad _).trans_lt ?_)
  change |x 0| + 2 * rad (sp x) < d at hx
  linarith [abs_nonneg (x 0)]

lemma compact_dia (d) : IsCompact (closure (dia d)) :=
  (isCompact_closedBall (0 : V 4) d).closure_of_subset fun x hx => by
    simpa [Metric.mem_closedBall] using (norm_dia hx).le

namespace Filtered

def blow (s : ℝ × V 4) : Pnt :=
  (s.2 0, s.1 * rz s.2, sp s.2)

lemma point_blow (s) : (blow s).point = sh s.1 s.2 :=
  congrArg (tx (s.2 0)) (show (s.1 * rad (sp s.2)) • dir (sp s.2) = s.1 • sp s.2 from
    by rw [mul_smul, rad_smul_dir])

lemma blow_ok (hd : d < K.fleet.maxT) {s} (hs : s ∈ closure (axisDom d)) :
    blow s ∈ Fleet.polar K.fleet.maxT ∧ ContDiffAt ℝ ∞ blow s := by
  have r : 0 < rz s.2 := (show (0:ℝ) < 1/2 from by norm_num).trans_le
    (@closure_minimal _ _ (axisDom d) {y | 1/2 ≤ rz y.2}
      (fun _ g => (ann_zero_iff.mp g.2.1).1.le)
      (isClosed_le continuous_const (continuous_rz.comp continuous_snd)) s hs)
  have hx := inner_dia hd ((show MapsTo (fun p => sh p.1 p.2) (axisDom d) (dia d)
    from fun _ g => g.2.2).closure continuous_sh hs)
  refine ⟨⟨?_, rad_pos_iff.mp r⟩, (contDiffAt_pi.mp contDiffAt_snd 0).prodMk
    ((contDiffAt_fst.mul ((contDiffAt_rz r).comp s contDiffAt_snd)).prodMk
      (contDiff_sp.contDiffAt.comp s contDiffAt_snd))⟩
  change |s.2 0| + 2 * rz (sh s.1 s.2) < _ at hx
  rw [rz_sh_abs] at hx
  change |s.2 0| + 2 * |s.1 * rz s.2| < _
  rwa [abs_mul, abs_of_pos r]

end Filtered
open Filtered

theorem Input.emission_axis (h : Input K i δ r τ Z) (g : K.Core) (hd : d < K.fleet.maxT) :
    Axis K.ω.sub d (fun y => rz y ^ 2 • K.emission i Z (K.fleet.chart i y)) := by
  have r0 : rad (0 : V 2) < 1 := by simp
  have c : ContinuousAt surface 0 :=
    (contDiffAt_id.prodMk (contDiffAt_pi.mp ((cd_skyDir (n := ∞) r0).comp
      (0 : Label) contDiffAt_snd) 2)).continuousAt
  have n : cap K ∈ 𝓝 (surface 0) := (K.fleet.labels_open.prod isOpen_Ioi).mem_nhds
    ⟨g.geometry.zero_label, skyDir_pos r0⟩
  obtain ⟨b, bt, e⟩ := knob n
  refine ⟨_, LogChart.of_base (f := fun s => Z (tag K i (blow s)).1 • bulb K i b (blow s)) ?_, ?_⟩
  · intro s hs
    have a : IsCompact (closure (axisDom d)) :=
      (isCompact_closedBall 0 (max d 2)).closure_of_subset fun _ q => by
        simpa [Metric.mem_closedBall] using axisDom_norm q
    have t : TameAt K.ω.sub (fun y => (tag K i (blow y)).1) s :=
      .of_compact a (fun y q => ((tag_cd g (blow_ok hd q).1).comp y (blow_ok hd q).2).fst)
        (hs.mono fun q => subset_closure q)
    exact (t.comp_left (tame_iff.mp h.emits.toTame _)).smul1
      (.of_compact a (fun y q => (bulb_cd g (blow_ok hd q).1 bt).comp y (blow_ok hd q).2)
        (hs.mono fun q => subset_closure q))
  · filter_upwards [h.get (U := {l | b (surface l) = 1}) (c.eventually e)] with _ a s z hz hp
    have hr : 0 < (blow (s, z)).r := mul_pos hp hz.2.1.rz_pos
    have h := bulb_eq (i := i) g (blow_ok hd (subset_closure hz)).1 bt hr (fun _ n => a n)
    rw [Fleet.image, point_blow] at h
    rw [rz_sh hp.le]
    exact h

/-! ## Node operator -/

def nodeOp (K : Key) (i : Fin K.count) (y : V 4) : LC SymIx ℝ :=
  (K.lc (K.fleet.chart i y)).push (j2 (K.fleet.toChart i) (K.fleet.chart i y))

lemma key_lc_cd (g : K.Core) (hx : x ∈ K.zone) :
    ContDiffAt ℝ ∞ K.lc x :=
  (Reduced.lin_cd (z := K.state x) (g.base_good hx)).comp x
    (f := K.state) ((g.param_cd hx).prodMk (j2_cd (g.base_cd hx) le_rfl))

lemma cd₂ {A B D : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : A → B → D) (s : ContDiff ℝ ∞ (fun z : A × B => f z.1 z.2))
    {l : V 4 → A} {q : V 4 → B}
    (a : ContDiffAt ℝ ∞ l y) (b : ContDiffAt ℝ ∞ q y) :
    ContDiffAt ℝ ∞ (fun y => f (l y) (q y)) y :=
  s.contDiffAt.comp y (a.prodMk b)

lemma node_cd (g : K.Core) (hy : y ∈ dia K.fleet.maxT) :
    ContDiffAt ℝ ∞ (nodeOp K i) y := by
  have m : _ ∈ K.fleet.diamond i K.fleet.maxT := mem_image_of_mem _ hy
  exact cd₂ LC.push LC.push_cd
    ((key_lc_cd g (g.geometry.diamond i m)).comp y (g.geometry.chart_cd i hy))
    ((j2_cd (g.geometry.toChart_cd i m) le_rfl).comp y (g.geometry.chart_cd i hy))

lemma node_tame (g : K.Core) (hd : d < K.fleet.maxT) (z : Hy (V 4))
    (hz : Ev (diamond d z)) :
    TameAt .base (nodeOp K i) z :=
  .of_compact (compact_dia d) (fun _ m => node_cd g (inner_dia hd m))
    (hz.mono fun hy => subset_closure hy)

lemma node_principal (g : K.Core) (t : ℝ) (ht : |t| < K.fleet.maxT) :
    ∃ c : ℝ, 0 < c ∧ (nodeOp K i (tx t 0)).a = c • eta 4 := by
  have h : tx t 0 ∈ dia K.fleet.maxT := by simpa [dia]
  have m := g.geometry.diamond i (mem_image_of_mem _ h)
  have n := (g.geometry.reg ((g.geometry.subset (subset_closure m)))).sliced.inv_neg
  have e : (jacmat (K.fleet.chart i) (tx t 0))⁻¹ =
      jacmat (K.fleet.toChart i) (K.fleet.chart i (tx t 0)) := by
    apply Matrix.inv_eq_left_inv
    have j : K.fleet.toChart i ∘ K.fleet.chart i =ᶠ[𝓝 (tx t 0)] id :=
      ((open_dia _).eventually_mem h).mono fun _ => g.geometry.left_inv i
    rw [← jacmat_comp, j.jacmat_eq, jacmat_id]
    · exact (g.geometry.toChart_cd _ (mem_image_of_mem _ h)).differentiableAt (by decide)
    · exact (g.geometry.chart_cd _ h).differentiableAt (by decide)
  refine ⟨_, inv_pos.mpr (neg_pos.mpr n), ?_⟩
  rw [nodeOp, LC.a_push]
  change jacmat (K.fleet.toChart i) _ * Reduced.psym (K.base _) *
    (jacmat (K.fleet.toChart i) _)ᵀ = _
  rw [Reduced.psym_decode, ← g.metric m, Matrix.mul_smul, Matrix.smul_mul, ← e, ← inv_pull,
    K.fleet.chart_center, g.geometry.chart_ortho i t ht, inv_eta]

lemma node_factor (g : K.Core) (hd : d < K.fleet.maxT)
    (t : Hy ℝ) (ht : Ev (|t| < d)) :
    ∃ c : Hy ℝ, 1 ≲ c ∧ Ev ((nodeOp K i (tx t 0)).a = c • eta 4) := by
  let f (t : ℝ) := -(nodeOp K i (tx t 0)).a 0 0
  have h (t) (ht : |t| < K.fleet.maxT) :
      0 < f t ∧ (nodeOp K i (tx t 0)).a = f t • eta 4 := by
    obtain ⟨c, pos, e⟩ := node_principal (i := i) g t ht
    have z : f t = c := by
      dsimp only [f]
      rw [e, Matrix.smul_apply, show eta 4 0 0 = -1 from rfl]
      simp
    exact z.symm ▸ And.intro pos e
  refine ⟨f t, ?_, ht.mono fun ht => (h _ (ht.trans hd)).2⟩
  obtain ⟨b, m, n⟩ := near_of_isCompact (isCompact_Icc) (ht.mono fun q => abs_le.mp q.le)
  have bt : |b| < _ := (abs_le.mpr m).trans_lt hd
  have cd := node_cd (i := i) g (y := tx b 0) (by simpa [dia])
  have c : ContinuousAt f b := (((cd.continuousAt.fst.matrix_elem 0 0).neg).comp
    (f := fun t => tx t 0) (x := b) (continuousAt_id.tx continuousAt_const))
  obtain ⟨a, p, l⟩ := exists_between (h b bt).1
  have e : Ev (a ≤ f t) := (n.map c).ev (le_mem_nhds l)
  ugrow [e, p]

lemma node_eqn (g : K.Core) (hy : y ∈ dia K.fleet.maxT)
    {p u : MeanFn} (s : ContDiffAt ℝ ∞ u y)
    (e : p =ᶠ[𝓝 (K.fleet.chart i y)] u ∘ K.fleet.toChart i) :
    K.L p (K.fleet.chart i y) = (nodeOp K i y).resid (j2 u y) := by
  rw [Key.L, j2_congr e, j2_comp, nodeOp, LC.resid_push, g.geometry.left_inv i hy]
  · rw [g.geometry.left_inv i hy]
    exact s.of_le (by decide)
  · exact (g.geometry.toChart_cd i (mem_image_of_mem _ hy)).of_le (by decide)

/-! ## Singular subtraction -/

lemma base_len (g : K.Core) : K.fleet.L < K.fleet.maxT := by
  unfold Fleet.maxT
  linarith only [g.geometry.L_pos]

lemma small_hole : K.fleet.diamond i K.fleet.L ⊆ K.fleet.hole i := by
  rintro _ ⟨y, h, rfl⟩
  refine ⟨y, ⟨(dia_time h).le, ?_⟩, rfl⟩
  change |y 0| + 2 * rad (sp y) < _ at h
  linarith [abs_nonneg (y 0), rad_nonneg (sp y)]

lemma flight (g : K.Core) {s} (h : y ∈ dia K.fleet.maxT)
    (o : K.fleet.On i s l (K.fleet.chart i y)) :
    |y 0 - l.1| ≤ 1.05 * rz y := by
  obtain ⟨a, e⟩ := g.geometry.signed_on h o
  have t := (g.geometry.star i).launch_time (signed_mem s h a)
  rw [e] at t
  change |y 0 - l.1| ≤ 1.05 * |s.sign * rad (sp y)| at t
  rw [abs_mul, s.abs_sign, abs_of_nonneg (rad_nonneg _), one_mul] at t
  exact t

lemma vertex_dia (hd : 0 < d) : 0 ∈ dia d := by simpa [dia]

lemma chart_vertex : K.fleet.chart i 0 = (K.fleet.node i).event := by
  rw [← tx_zero_zero, Fleet.chart_center, Fleet.center_zero]

abbrev hub (K : Key) (i : Fin K.count) := K.fleet.diamond i K.fleet.L

lemma hub_event (g : K.Core) : (K.fleet.node i).event ∈ hub K i :=
  ⟨_, vertex_dia g.geometry.L_pos, chart_vertex⟩

lemma hub_main (g : K.Core) : hub K i ⊆ K.fleet.diamond i K.fleet.maxT :=
  K.fleet.diamond_mono i (base_len g).le

lemma hub_open (g : K.Core) : IsOpen (hub K i) :=
  g.geometry.diamond_open i (base_len g).le

/-- The singular solver in a small diamond, in chart coordinates. -/
structure GermPair (K : Key) (i : Fin K.count) (δ : Hy ℝ) (Z : Hy (Label → ℝ))
    (u w : Hy MeanFn) (d : ℝ) : Prop where
  len : d < K.fleet.maxT
  axis : Axis K.ω.sub K.fleet.L u
  tame (y : Hy (V 4)) : Ev (diamond K.fleet.L y) → TameAt K.ω.sub w y
  eqn : Ev (∀ y, punct K.fleet.L y → (nodeOp K i y).resid (j2 u y) =
    K.emission i Z (K.fleet.chart i y) + w y)
  travels : Ev (∀ y, diamond K.fleet.L y →
    (δ ≤ rz y → u y = 0) ∧
    ((∀ᶠ z in 𝓝 (tx (y 0) 0), punct d z → z 0 < y 0 →
      K.emission i Z (K.fleet.chart i z) = 0) → u y = 0))

variable {u w : Hy MeanFn}

lemma GermPair.short (p : GermPair K i δ Z u w d) (g : K.Core)
    (h : Input K i δ r τ Z) {B} (m : B ∈ 𝓝 (K.fleet.node i).event) :
    Ev (∀ y ∈ dia K.fleet.L, u y ≠ 0 → K.fleet.chart i y ∈ B) := by
  rw [← chart_vertex] at m
  obtain ⟨a, pos, sub⟩ := Metric.mem_nhds_iff.mp
    ((g.geometry.chart_cd i (vertex_dia g.geometry.maxT_pos)).continuousAt m)
  filter_upwards [p.travels, h.emits.support, (near_zero_iff.mpr h.dn.tiny).ev (gt_mem_nhds pos)]
    with _ tr supp tiny y hy n
  have t : |y 0| ≤ δ := by
    by_contra! lt
    apply n
    apply (tr y hy).2
    have f : ∀ᶠ z in 𝓝 (tx (y 0) (0 : V 3)), 1.05 * rz z + δ < |z 0| :=
      (isOpen_lt ((continuous_const.mul continuous_rz).add continuous_const)
        (continuous_apply 0).abs).mem_nhds (by simpa [rz])
    filter_upwards [f] with z l hz _
    by_contra e
    obtain ⟨q, w, o⟩ := emission_ne e
    have e := abs_add_le (z 0 - q.1) q.1
    rw [sub_add_cancel] at e
    exact e.not_gt
      ((add_le_add (flight g (dia_mono p.len.le hz.1) o) (supp w).1).trans_lt l)
  have r := (norm_le_rad _).trans_lt (lt_of_not_ge (fun v => n ((tr y hy).1 v)))
  refine @sub y ?_
  rw [Metric.mem_ball, dist_zero_right, ← tx_sp y, norm_tx, Real.norm_eq_abs]
  exact max_lt (t.trans_lt tiny) (r.trans tiny)

lemma punct_past (m : y ∈ dia d) :
    y ∈ closure {z | punct d z ∧ z 0 < y 0} := by
  have nz : ∀ᶠ x in 𝓝[≠] (sp y), x ≠ 0 := by
    by_cases h : sp y = 0
    · rw [h]; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds h)
  have c : Tendsto (fun p => tx p.1 p.2) (𝓝[<] (y 0) ×ˢ 𝓝[≠] (sp y)) (𝓝 y) := by
    rw [show 𝓝 y = 𝓝 (tx (y 0) (sp y)) by rw [tx_sp]]
    refine (continuousAt_fst.tx continuousAt_snd (a := (y 0, sp y))).tendsto.mono_left ?_
    rw [nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  apply mem_closure_of_tendsto c
  filter_upwards [c.eventually ((open_dia d).eventually_mem m),
    tendsto_snd.eventually nz, tendsto_fst.eventually self_mem_nhdsWithin]
    with p hm hn ht
  exact ⟨⟨hm, by simpa [rz] using rad_pos_iff.mpr hn⟩, ht⟩

lemma op_vacuum {f : MeanFn} (h : f =ᶠ[𝓝 x] 0) (l : LC SymIx ℝ) :
    l.resid (j2 f x) = 0 := by
  rw [j2_congr h]
  have j : j2 (0 : MeanFn) x = 0 :=
    Prod.ext (Prod.ext rfl (funext fun _ => pd_zero))
      (funext fun i => funext fun j => pds_zero (l := [i, j]))
  rw [j]
  exact map_zero (LC.residL _ _ l)

lemma GermPair.past (p : GermPair K i δ Z u w d) (g : K.Core)
    (h : Input K i δ r τ Z) :
    Ev (∀ y ∈ dia K.fleet.L, K.fleet.clock i (y 0) ≤ τ → u y = 0 ∧ w y = 0) := by
  have c : Ev (∀ y ∈ dia K.fleet.L, ContDiffAt ℝ ∞ w y) :=
    ev_forall.mpr (fun y => ev_imp.mpr (fun hy => (p.tame y hy).sm))
  filter_upwards [p.travels, h.emission_past, c, p.eqn] with _ tr past s e y m t
  have tim {a} (m : a ∈ dia K.fleet.L) :=
    abs_lt.mp ((dia_time m).trans (base_len g))
  have uv a (m : a ∈ dia K.fleet.L) (t : K.fleet.clock i (a 0) ≤ τ) : u a = 0 := by
    apply (tr a m).2
    exact .of_forall fun z q lt => past _ (by
      rw [Fleet.chart_time]
      exact (g.geometry.clock_mono i
        (abs_lt.mp (dia_time (dia_mono p.len.le q.1))) (tim m) lt).le.trans t)
  refine ⟨uv y m t, ?_⟩
  by_contra nz
  obtain ⟨z, n, q, lt⟩ := mem_closure_iff_nhds.mp (punct_past m) _
    ((s y m).continuousAt (eventually_ne_nhds nz))
  apply n
  have lt' := (g.geometry.clock_mono i (tim q.1) (tim m) lt).trans_le t
  have zu : u =ᶠ[𝓝 z] 0 := by
    filter_upwards [(open_dia _).mem_nhds q.1, (continuous_apply 0).continuousAt
      (gt_mem_nhds lt)] with z mz l
    exact uv _ mz ((g.geometry.clock_mono i (tim mz) (tim m) l).le.trans t)
  have op := op_vacuum zu (nodeOp K i z)
  rw [e z q, past _ (by rw [Fleet.chart_time]; exact lt'.le), zero_add] at op
  exact op

lemma hub_iff (g : K.Core) (m : y ∈ dia K.fleet.maxT) :
    K.fleet.chart i y ∈ hub K i ↔ y ∈ dia K.fleet.L := by
  refine ⟨fun hy => ?_, fun h => mem_image_of_mem _ h⟩
  exact (g.geometry.left_inv i m) ▸ g.geometry.toChart_mem (base_len g).le hy

/-- Transplant to the chamber. -/
def bud (K : Key) (i : Fin K.count) (a : V 4 → ℝ) (u : MeanFn) (x : V 4) :=
  a x • u (K.fleet.toChart i x)

variable {a : V 4 → ℝ}

lemma bud_axis (g : K.Core) (h : Axis β K.fleet.L u) (t : Test a (hub K i)) :
    Axis β K.fleet.maxT (bud K i a u ∘ K.fleet.chart i) := by
  let F (p : ℝ × V 4) := K.fleet.chart i (sh p.1 p.2)
  have fs {p} (hp : sh p.1 p.2 ∈ dia K.fleet.maxT) : ContDiffAt ℝ ∞ F p :=
    (g.geometry.chart_cd _ hp).comp (f := fun p : ℝ × V 4 => sh p.1 p.2) _
      contDiff_sh.contDiffAt
  have empty {p} (mp : p ∈ axisDom K.fleet.maxT) (np : p ∉ axisDom K.fleet.L) :
      a ∘ F =ᶠ[𝓝 p] 0 :=
    (fs mp.2.2).continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp fun h =>
      np ⟨mp.1, mp.2.1, (hub_iff g mp.2.2).mp (t.support h)⟩)
  have sub : MapsTo (fun p => sh p.1 p.2) (axisDom K.fleet.L) (dia K.fleet.L) :=
    fun _ h => h.2.2
  have c : LogChart β (axisDom K.fleet.L) (fun p : _ × ℝ => (a ∘ F) p.1) := by
    have comp : IsCompact (closure (axisDom K.fleet.L)) :=
      (isCompact_closedBall 0 (max K.fleet.L 2)).closure_of_subset fun _ q => by
        simpa [Metric.mem_closedBall] using axisDom_norm q
    exact LogChart.of_base fun _ hx => .of_compact comp
      (fun _ m => t.cd.contDiffAt.comp _
        (fs (inner_dia (base_len g) (sub.closure continuous_sh m))))
      (hx.mono fun h => subset_closure h)
  obtain ⟨b, l, e⟩ := h
  refine ⟨_, (c.smul l).extend (.of_forall ?_), ?_⟩
  · intro _ p mp np w
    filter_upwards [continuousAt_fst.eventually (empty mp np)] with _ e
    rw [e]
    exact zero_smul _ _
  · filter_upwards [e] with _ e s z m pos
    rw [Function.comp_apply, bud, g.geometry.left_inv _ m.2.2]
    change ((a ∘ F) (s, z)) • _ = ((a ∘ F) (s, z)) • _
    by_cases n : (s, z) ∈ axisDom K.fleet.L
    · rw [e s z n pos]
    · rw [(empty m n).eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]

lemma tsupp_bud (u : MeanFn) :
    tsupport (bud K i a u) ⊆ tsupport a :=
  closure_mono (fun _ n z => n (by rw [bud, z, zero_smul]))

lemma GermPair.bud_eq (p : GermPair K i δ Z u w d) (g : K.Core)
    (h : Input K i δ r τ Z) (t : Test a (hub K i))
    (e : a =ᶠ[𝓝 (K.fleet.node i).event] 1) :
    Ev (∀ x, x ∉ tsupport a ∩ tip K i →
      ContDiffAt ℝ ∞ (bud K i a u) x ∧
      K.L (bud K i a u) x = a x • K.emission i Z x + bud K i a w x) := by
  filter_upwards [p.eqn, p.short g h (B := {x | a x = 1}) e, p.axis.smooth]
    with _ eq short s x hx
  by_cases m : x ∈ tsupport a
  swap
  · have z : bud K i a u =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h => m (tsupp_bud _ h)
    refine ⟨contDiffAt_const.congr_of_eventuallyEq z, ?_⟩
    rw [Key.L, op_vacuum z, bud, image_eq_zero_of_notMem_tsupport m, zero_smul, zero_smul, add_zero]
  obtain ⟨y, q, rfl⟩ := t.support m
  have q' := dia_mono (base_len g).le q
  have n : punct K.fleet.L y := ⟨q, rad_pos_iff.mpr fun z =>
    hx ⟨m, small_hole ⟨y, q, rfl⟩, by rw [g.geometry.left_inv i q', z]⟩⟩
  have nb := (hub_open (i := i) g).eventually_mem (mem_image_of_mem _ q)
  have same {x} (mx : x ∈ hub K i) (z : (u ∘ K.fleet.toChart i) x ≠ 0) :
      a x = 1 := by
    obtain ⟨y, h, rfl⟩ := mx
    rw [Function.comp_apply, g.geometry.left_inv i (dia_mono (base_len g).le h)] at z
    exact short y h z
  have pull : bud K i a u =ᶠ[𝓝 (K.fleet.chart i y)] u ∘ K.fleet.toChart i := by
    filter_upwards [nb] with x mx
    change a x • (u ∘ K.fleet.toChart i) x = _
    by_cases z : (u ∘ K.fleet.toChart i) x = 0
    · rw [z, smul_zero]
    · rw [same mx z, one_smul]
  constructor
  · exact ((show ContDiffAt ℝ ∞ u (K.fleet.toChart i _) from
      by rw [g.geometry.left_inv i q']; exact s y n).comp _
        (g.geometry.toChart_cd i (mem_image_of_mem _ q'))).congr_of_eventuallyEq pull
  conv_rhs => rw [bud]
  rw [g.geometry.left_inv i q', ← smul_add, ← eq y n,
    ← node_eqn g q' (s y n) pull]
  by_cases z : a (K.fleet.chart i y) = 1
  · rw [z, one_smul]
  have zero : bud K i a u =ᶠ[𝓝 (K.fleet.chart i y)] 0 :=
    pull.trans <| (nb.and (t.cd.continuous.continuousAt.eventually_ne z)).mono
      fun _ h => of_not_not fun n => h.2 (same h.1 n)
  rw [Key.L, op_vacuum zero, smul_zero]

/-! ## Splitting off the pole -/

/-- Ordinary fields suitable for the pairing argument. -/
structure Shard (K : Key) (i : Fin K.count) (C : Set (V 4))
    (Z : Label → ℝ) (p G : MeanFn) : Prop where
  compact : IsCompact C
  sub : C ⊆ hub K i
  pole : tsupport p ⊆ C
  cd (x : V 4) : x ∉ C ∩ tip K i → ContDiffAt ℝ ∞ p x
  shape : AxisShape K.fleet.maxT (p ∘ K.fleet.chart i)
  test : Test G (hub K i ∪ K.fleet.lanes)
  eqn {x : V 4} : x ∈ K.zone → x ∉ C ∩ tip K i → G x + K.L p x = K.emission i Z x

structure Volley (K : Key) (i : Fin K.count) (C : Set (V 4))
    (Z : Hy (Label → ℝ)) (p G : Hy MeanFn) (τ : Hy ℝ) : Prop where
  axis : Axis K.ω.sub K.fleet.maxT (p ∘ K.fleet.chart i)
  tiny (x : Hy (V 4)) : Ev (p x ≠ 0) → Near (𝓝 (K.fleet.node i).event) x
  tame : Tame K.ω.sub G
  support : ∃ S, IsCompact S ∧ Ev (Function.support G ⊆ S)
  past : Ev (∀ x : V 4, x 0 ≤ τ → p x = 0 ∧ G x = 0)
  shard : Ev (Shard K i C Z p G)

theorem GermPair.volley (p : GermPair K i δ Z u w d) (R : Reserve K)
    (h : Input K i δ r τ Z) {U} (m : U ∈ 𝓝 (K.fleet.node i).event) :
    ∃ C ⊆ U, ∃ p G, Volley K i C Z p G τ := by
  have g := R.core
  obtain ⟨a, t', e⟩ := knob (inter_mem m ((hub_open g).mem_nhds (hub_event g)))
  have t := t'.mono inter_subset_right
  obtain ⟨b, test, tame, be⟩ := R.extend h (f := fun x => 1 - a x) (contDiff_const.sub t.cd)
    (e.mono fun _ e => (sub_eq_zero.mpr e.symm))
  let G : Hy MeanFn := fun x => b x • K.emission i Z x - bud K i a w x
  have safe : Tame K.ω.sub G := by
    have z : Tame K.ω.sub (bud K i a w) := by
      refine tame_cut t.cd t.compact fun x hx => ?_
      have c : TameAt K.ω.sub (K.fleet.toChart i) x :=
        .of_compact t.compact
          (fun _ m => g.geometry.toChart_cd i (hub_main g (t.support m))) hx
      exact c.comp_left (p.tame _ (hx.mono fun m =>
        g.geometry.toChart_mem (base_len g).le (t.support m)))
    exact tame_iff.mpr fun x => (tame_iff.mp tame x).sub (tame_iff.mp z x)
  let S := tsupport a ∪ tsupport b
  have sc := t.compact.union test.compact
  have support : Ev (Function.support G ⊆ S) := .of_forall <| by
    intro _ x n
    by_contra z
    apply n
    have za : a x = 0 := image_eq_zero_of_notMem_tsupport fun h => z (.inl h)
    have zb : b x = 0 := image_eq_zero_of_notMem_tsupport fun h => z (.inr h)
    simp only [G, bud, za, zb, zero_smul, sub_self]
  have axis := bud_axis g p.axis t
  refine ⟨_, t'.support.trans inter_subset_left, bud K i a u, G,
    axis, ?_, safe, ⟨_, sc, support⟩, ?_, ?_⟩
  · intro x hx B m
    change Ev (x ∈ B)
    filter_upwards [p.short g h m, hx] with _ f n
    have hx := t.support (tsupp_bud u (subset_closure n))
    rw [← g.geometry.right_inv (hub_main g hx)]
    apply f _ (g.geometry.toChart_mem (base_len g).le hx)
    intro z
    exact n (by rw [bud, z, smul_zero])
  · filter_upwards [p.past g h, h.emission_past] with _ pa van x hx
    simp only [G, bud, van x hx, smul_zero, zero_sub]
    by_cases z : a x = 0
    · simp [z]
    have c := t.support (subset_closure z)
    have j := pa _ (g.geometry.toChart_mem (base_len g).le c)
      (by rwa [← Fleet.chart_time, g.geometry.right_inv (hub_main g c)])
    simp [j.1, j.2]
  · filter_upwards [safe.cd, support, axis.world, be, p.bud_eq g h t e]
      with _ s sub sh eq ue
    refine ⟨t.compact, t.support, tsupp_bud _, fun x hx => (ue x hx).1, sh,
      ⟨s, sc.closure_of_subset sub, (closure_minimal sub sc.isClosed).trans
        (union_subset_union t.support test.support)⟩, fun {x} m hx => ?_⟩
    simp only [G, (ue x hx).2, eq x m, sub_smul, one_smul]
    abel

/-! ## Pole on back lanes -/

open MeasureTheory

variable {C : Set (V 4)} {G p : MeanFn} {z : Label → ℝ}

lemma Shard.clean_lane (w : Shard K i C z p G) (g : K.Core)
    {s} (o : K.fleet.On i s l x) : ContDiffAt ℝ ∞ p x :=
  w.cd _ fun h => g.geometry.off_axis o (hub_main g (w.sub h.1)) h.2.2

lemma lane_speed (g : K.Core) :
    ∃ A : ℝ, 0 < A ∧ ∀ {s l y}, y ∈ dia K.fleet.L →
      K.fleet.On i s l (K.fleet.chart i y) →
      K.fleet.clock i l.1 - K.fleet.chart i y 0 ≤ A * rz y := by
  have c : ContDiffOn ℝ ∞ (K.fleet.clock i) (Icc (-K.fleet.L) K.fleet.L) :=
    fun _ h => (g.geometry.clock_cd i _ ((abs_le.mpr h).trans_lt (base_len g))).contDiffWithinAt
  obtain ⟨A, u⟩ := c.exists_lipschitzOnWith (by decide) (convex_Icc ..) isCompact_Icc
  refine ⟨(A + 1) * 1.05, by positivity, fun {s l y} m o => ?_⟩
  have h : |l.1| ≤ K.fleet.L :=
    (g.geometry.short o.small).le.trans (by linarith [g.geometry.L_pos])
  rw [Fleet.chart_time, mul_assoc]
  apply (le_abs_self _).trans
  rw [← Real.dist_eq]
  refine (u.dist_le_mul _ (abs_le.mp h) _ (abs_le.mp (dia_time m).le)).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ dist_nonneg (by positivity))
  rw [dist_comm, Real.dist_eq]
  exact flight g (dia_mono (base_len g).le m) o

lemma Shard.line_integrable (w : Shard K i C z p G) (g : K.Core)
    (hl : l ∈ K.fleet.labels) {s : ℝ} (hs : s ≤ K.fleet.clock i l.1) :
    IntervalIntegrable (fun t => p (K.fleet.place i l t)) volume s (K.fleet.clock i l.1) := by
  let b := K.fleet.clock i l.1
  have c : ContinuousOn (fun t => p (K.fleet.place i l t)) (Ioo s b) := by
    intro t m
    have a := g.geometry.past i hl m.2
    exact ((w.clean_lane g a.on).continuousAt.comp
      (g.geometry.place_deriv a).continuousAt).continuousWithinAt
  let r : ℝ := -(1/2)
  obtain ⟨A, pA, v⟩ := lane_speed (i := i) g
  obtain ⟨B, pB, n⟩ := w.shape.growth (base_len g) (show 0 < (1/2:ℝ) from by norm_num) 0
  have h : IntervalIntegrable (fun t => (b - t) ^ r) volume s b := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := b-s) (b := 0)
      (r := r) (by unfold r; norm_num)).comp_sub_left b
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs]
  have major := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).mp
    (h.const_mul (B / A ^ r))
  refine major.mono' (c.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have pos : 0 < b - t := sub_pos.mpr ht.2
  by_cases e : p (K.fleet.place i l t) = 0
  · rw [e, norm_zero]
    positivity
  obtain ⟨y, m, j⟩ := w.sub (w.pole (subset_closure e))
  have o := (g.geometry.past i hl ht.2).on
  rw [← j] at o ⊢
  have a := v m o
  rw [j, Fleet.place_time] at a
  have ry : 0 < rz y := pos_of_mul_pos_right (pos.trans_le a) pA.le
  have q := n _ ⟨m, ry⟩
  rw [jnorm_zero, Nat.cast_zero, neg_zero, zero_sub] at q
  calc
    _ ≤ B * rz y ^ r := q
    _ = (B / A ^ r) * (A * rz y) ^ r := by
      rw [Real.mul_rpow pA.le ry.le, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos pos a (by unfold r; norm_num)) (by positivity)

/-! ## Reduction of Pulse to ordinary pairing -/

variable {e : Cal.Env} {n N : ℕ} {b : Scope e n}

lemma Shard.field (w : Shard K i C z p G) (g : K.Core) :
    tsupport G ⊆ K.fleet.field :=
  w.test.support.trans (union_subset ((hub_main g).trans (g.geometry.diamond_subset i))
    (K.fleet.lanes_subset_field))

lemma Shard.small (w : Shard K i C z p G) (ins : Installed b K N)
    (x : V 4) (h : 1/4 < rad (sp x)) : G x = 0 :=
  image_eq_zero_of_notMem_tsupport fun n => h.not_ge
    ((show rad (sp x) < _ from w.field ins.core n).le.trans (by rw [ins.radius]; norm_num))

lemma wrap_span {S : Set (V 4)} (c : IsCompact S) :
    ∃ t₁ t₂, ∀ G : MeanFn, Function.support G ⊆ S →
      Past t₁ (wrap G) ∧ Future t₂ (wrap G) := by
  have a := c.image (continuous_apply 0)
  obtain ⟨t₁, h₁⟩ := a.bddBelow
  obtain ⟨t₂, h₂⟩ := a.bddAbove
  obtain ⟨r, l⟩ := exists_lt t₁
  obtain ⟨s, u⟩ := exists_gt t₂
  exact ⟨r, s, fun _ sub =>
    ⟨fun _ le => wrap_zero fun x e => by_contra fun n =>
      (le.trans_lt l).not_ge (h₁ ⟨x, sub n, e⟩),
     fun _ le => wrap_zero fun x e => by_contra fun n =>
      (u.trans_le le).not_ge (h₂ ⟨x, sub n, e⟩)⟩⟩

lemma Shard.brief (w : Shard K i C z p G) (ins : Installed b K N) : Brief (wrap G) := by
  obtain ⟨_, _, h⟩ := wrap_span w.test.compact
  obtain ⟨l, u⟩ := h G subset_closure
  exact ⟨wrap_profile w.test.cd (w.small ins), ⟨_, l⟩, ⟨_, u⟩⟩

variable [Tracks]

/-- The ordinary pairing task (`p` singular, `G` smooth). -/
structure Match (b : Scope e n) (K : Key) (i : Fin K.count) (R : Responses n) (k : Kernel)
    (J A : Set Label) (Z : Label → ℝ) (p G : MeanFn) : Prop where
  edible (l' : Label) : l' ∈ J → K.Edible i p l'
  unstable : b.B (wrap G) = ∫ l, Z l • R.S (K.fleet.sky i l)
  readings : ∀ j, ∀ l ∈ J, ∀ n : ℕ,
    let z := Sky.shift (n * K.fleet.P) (K.fleet.sky j l)
    b.read (b.ret (wrap G)) z + (if j = i ∧ n = 0 then K.readShort i p l else 0)
      = ∫ l', Z l' * k (K.fleet.sky i l') z
  more : ∀ z ∈ b.recv, (∀ s ≤ z.t, (z.atTime b.g s).1 ∉ K.fleet.hole i) →
    (∀ l ∈ A, Free b.shell b.O (K.fleet.sky i l) z ∨ z.t < (K.fleet.sky i l).t) →
    b.read (b.ret (wrap G)) z = ∫ l, Z l * k (K.fleet.sky i l) z

def Pairs (b : Scope e n) (R : Responses n) (k : Kernel) : Prop :=
  ∀ (K : Key) (N : ℕ), Installed b K N → ∀ i : Fin K.count,
    ∀ W ∈ 𝓝 (0 : Label), ∃ A ⊆ W, ∃ J ∈ 𝓝 0, ∃ U ∈ 𝓝 (K.fleet.node i).event,
      ∀ {C Z p G}, C ⊆ U → Test Z J → Shard K i C Z p G → Match b K i R k J A Z p G

variable [JointSolver] [JointTheory]

omit [Tracks] in
theorem peels (g : K.Core) (h : Input K i δ r τ Z) :
    ∃ u w d, GermPair K i δ Z u w d := by
  obtain ⟨d, hd, m⟩ := exists_between (base_len g)
  obtain ⟨a, b, c, e⟩ := JointTheory.solve_sing
    (f := K.emission i Z ∘ K.fleet.chart i) (I := SymIx)
    g.geometry.L_pos hd K.ω.huge (node_tame (i := i) g m)
    (node_factor g m) h.dn.pos h.dn.inv (h.emission_axis g m)
  exact ⟨_, _, d, m, a, b, c, e⟩

theorem Pairs.pulse {R : Responses n} {k : Kernel}
    (pairs : Pairs b R k) : PulseAPI b R k := by
  intro K N ins i δ r τ hd hr _ Z em wait W hw
  have h : Input K i δ r τ Z := ⟨hd, hr, em, wait⟩
  obtain ⟨_, _, _, peel⟩ := peels ins.core h
  obtain ⟨A,subA,J, m, U, s, task⟩ := pairs K N ins i W hw
  obtain ⟨C, sub, p, G, w⟩ := peel.volley ⟨ins.core, ins.framed, ins.extra⟩ h s
  have sd := short_duty hd hr m
  have fits : Ev (Match b K i R k J A Z p G) := by
    obtain ⟨_, cm, n, t⟩ :=
      exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr m)
    filter_upwards [em.cd, h.get (mem_interior_iff_mem_nhds.mp n), w.shard] with _ c supp a
      using task sub ⟨c, cm.closure_of_subset supp,
        (closure_minimal supp cm.isClosed).trans (t.trans interior_subset)⟩ a
  obtain ⟨profile, tame⟩ := w.tame.wrap_force (w.shard.mono fun g => g.small ins)
  refine ⟨p, wrap G, ⟨w.axis, w.shard.mono fun g =>
    subset_closure.trans (g.pole.trans (g.sub.trans small_hole)), w.tiny, ?_⟩,
    w.shard.mono (fun g x hx => g.cd x fun m => hx.2 m.2),
    profile, tame, ?_, ?_, ?_, fits.mono fun g => g.unstable, ?_, ?_⟩
  · filter_upwards [sd, fits] with _ t g l hl using g.edible l (t hl)
  · obtain ⟨S, c, v⟩ := w.support
    obtain ⟨_, _, a⟩ := wrap_span c
    exact ⟨_, v.mono fun t => (a G t).2⟩
  · filter_upwards [w.past] with _ g x hx
    refine ⟨(g x hx).1, ?_⟩
    rw [Ground.uncurry_apply, wrap_zero (fun y e => (g y (e.le.trans hx)).2)]
    rfl
  · filter_upwards [w.shard] with _ g x hx
    have m := ins.core.geometry.subset (subset_closure hx.1)
    rw [wrap_eq _ ((show rad (sp x) < _ from m).trans (by rw [ins.radius]; norm_num))]
    exact g.eqn hx.1 fun e => hx.2 e.2
  · filter_upwards [sd, fits] with _ t g j l hl using g.readings j l (t hl)
  · exact fits.mono fun g z r h f => g.more z r h (fun _ hl => f _ (subA hl))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
