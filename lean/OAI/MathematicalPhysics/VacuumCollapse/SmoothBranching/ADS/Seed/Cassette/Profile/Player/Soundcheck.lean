module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Player.Stereo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Soundcheck

All-order estimates in anisotropic coordinates: for nonnegative retarded time,
measure the time increments against the clock (`Reel.clock`). The clock here is
frozen at the observation point. Work with a nonstandard reel so we can just
check jets at a point.

We collect estimates in a local frame. As in the paper we want especially
to isolate the mass and angular momentum signals.
Here the budgets have already captured
the requisite small errors, and we pass them through the final gauge change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Player

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith
open Set Filter
open scoped Topology ContDiff
open scoped FastInstances
open Matrix
open scoped Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Ultra

/-- Increments in parameter and spacetime. -/
abbrev Pod := V 4 × V 4

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma bound_eq {a b : Hy ℝ} (h : Ev (a = b)) : a ≲[.base] b :=
  Ultra.Budget.bound_base.mpr (Bound.of_abs_le (h.mono fun h => by rw [h]))

abbrev Amp (w : Hy ℝ) (f : Hy (Pod → E)) := AllJetAt .base w f 0

variable {w : Hy ℝ}

lemma pin (e : E) : Amp 1 (fun _ => e) := .const (.const _)

lemma amp_smul {f : Hy (Pod → ℝ)} {g : Hy (Pod → E)}
    (hf : Amp 1 f) (hg : Amp w g) : Amp w (fun x => f x • g x) := by
  simpa using hf.smul hg

lemma gainL {f g : Hy (Pod → ℝ)} (hf : Amp 1 f) (hg : Amp w g) :
    Amp w (fun x => f x * g x) := amp_smul hf hg

lemma gainR {f g : Hy (Pod → ℝ)} (hf : Amp w f) (hg : Amp 1 g) :
    Amp w (fun x => f x * g x) := by simpa using hf.mul hg

lemma pod_id : Amp 1 (fun x => x) := AllJetAt.id (.const _)

lemma piece {f : Hy (Pod → E)} (hf : Amp w f) : Amp w (fun x => f x - f 0) :=
  hf.sub (.const hf.val)

lemma reciprocal {f : Hy (Pod → ℝ)} (hf : Amp 1 f)
    (h : Ev (f 0 ∈ Icc (1 / 4) 2)) : Amp 1 (fun x => (f x)⁻¹) :=
  hf.comp_left (g := fun x => x⁻¹)
    (.of_compact isCompact_Icc (fun _ hx => contDiffAt_id.inv
      (lt_of_lt_of_le (by norm_num) hx.1).ne') h)

/-! ## The patch

Around a spacetime point in the harbor, use increments scaled only in time. -/

structure Patch where
  r : Reel
  z : V 4
  p : V 4

namespace Patch
open SmoothBranching.Extensions
variable (i : Patch)

def σ := i.r.wide.s (i.z 0)
def δ := i.r.clock (i.z 0)

def loc (x : Pod) := i.z + tx (i.δ * x.2 0) (sp x.2)
def par (x : Pod) := i.p + x.1

@[simp] lemma loc_zero : i.loc 0 = i.z := by simp [loc]
@[simp] lemma par_zero : i.par 0 = i.p := by simp [par]

lemma loc_time (x) : i.loc x 0 = i.z 0 + i.δ * x.2 0 := rfl
lemma loc_sp (x) : sp (i.loc x) = sp i.z + sp x.2 := by simp [loc, sp_add]

lemma loc_cd : ContDiff ℝ ∞ i.loc :=
  contDiff_const.add ((contDiff_const.mul (contDiff_pi.mp contDiff_snd _)).tx contDiff_snd.sp)

lemma par_cd : ContDiff ℝ ∞ i.par := contDiff_const.add contDiff_fst

end Patch

variable {m : Player} {r : Reel} {z p : V 4}

/-- A fixed compact annulus for points of interest. -/
def pad := Metric.closedBall (0 : V 4) 2 ∩ {z | |Align.v z| ≤ 3 / 5}

lemma pad_compact : IsCompact pad :=
  (isCompact_closedBall _ _).inter_right (isClosed_le Align.continuous_v.abs continuous_const)

lemma pad_positive (h : z ∈ pad) : 0 < rad (sp z) := by
  rw [← Align.one_add_v]
  rarith [(abs_le.mp (show |Align.v z| ≤ 3 / 5 from h.2)).1]

lemma Spot.pad_mem (h : m.Spot r p z) : z ∈ pad := by
  have hv := (harbor_v h.mem).le
  refine ⟨?_, hv⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  conv_lhs => rw [← tx_sp z, norm_tx, Real.norm_eq_abs]
  refine max_le (abs_le.mpr ⟨h.mem.1.1.le, h.mem.1.2.le.trans (h.small.ok.end_le.trans
    (h.small.ok.k_one.trans (by norm_num)))⟩) ((norm_le_rad _).trans ?_)
  rw [← Align.one_add_v]
  rarith [(abs_le.mp hv).2]

structure Session (m : Player) (i : Hy Patch) : Prop where
  ok : Ev (m.Spot i.r i.p i.z)

lemma bounded_by {a : Hy ℝ} (k : ℝ) (h : Ev (|a| ≤ k)) : a ≲[.base] 1 :=
  Ultra.Budget.bound_base.mpr ((Bound.of_abs_le (y := k) (h.mono
    (fun h => h.trans (le_abs_self k)))).trans (.const _))

variable {i : Hy Patch}

namespace Session
variable (s : m.Session i)
include s

lemma faint : Ev (i.σ ∈ Ioc 0 1) :=
  s.ok.mono fun h =>
    ⟨lt_of_lt_of_le (h.small.ok.hp _) (h.small.ok.wide_low _),
      (h.small.ok.wide_high _).trans h.small.ok.eps_one⟩

lemma signal : i.σ ≲[.base] 1 :=
  bounded_by 1 (s.faint.mono fun h => (abs_of_pos h.1).trans_le h.2)

lemma tick : Ev (i.δ ∈ Ioc 0 1) :=
  s.ok.mono fun h =>
    let o := h.small.ok
    ⟨(mul_pos o.tau_pos o.span_pos).trans_le (o.clock_low _),
      (o.clock_le _).trans o.tau_one⟩

lemma center : Ev (i.z ∈ pad) := s.ok.mono fun h => h.pad_mem

lemma loc : Amp 1 i.loc := by
  have k : Amp 1 (fun _ => i.δ) :=
    .const (bounded_by 1 (s.tick.mono fun h => by
      rw [Real.norm_eq_abs, abs_abs, abs_of_pos h.1]; exact h.2))
  refine AllJetAt.add (.const (bounded_by 2 ?_)) ?_
  · exact s.center.mono fun h => by simpa using h.1
  · exact ((gainL k (pod_id.snd.apply (0 : Fin 4))).prodMk
      ((pod_id.snd.map (txCLE 3).symm.toContinuousLinearMap).snd)).map
        (txCLE 3).toContinuousLinearMap

lemma par : Amp 1 i.par :=
  (AllJetAt.const (bounded_by 2 (s.ok.mono fun h => by simpa using h.par.le))).add pod_id.fst

lemma loc_post {f : V 4 → E} (hf : ∀ z ∈ pad, ContDiffAt ℝ ∞ f z) :
    Amp 1 (fun x => f (i.loc x)) :=
  s.loc.comp_left (g := f) (.of_compact pad_compact hf
    (s.center.mono fun h => by simpa))

lemma spot : Ev (∀ᶠ x in 𝓝 (0 : Pod), m.Spot i.r (i.par x) (i.loc x)) := by
  filter_upwards [s.ok] with k h
  filter_upwards [i.loc_cd.continuous.continuousAt.eventually
    ((water _).eventually_mem (by simpa using h.mem)),
    i.par_cd.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using h.par))]
    with _ hz hp
  exact ⟨h.small, hp, hz⟩

end Session

/-! ## Recording pack estimates on a pod -/

/-- Lift through the increment patch, allowing arbitrary controlled variation
in non-clock variables. -/
structure Wire (m : Player) (i : Hy Patch) (y : Hy (Pod → Y)) : Prop
    extends Session m i where
  start : Ev (0 ≤ i.z 0)
  slots : Ev (∀ x, (y x).u = i.loc x 0)
  level : Amp 1 y
  box : Ev (box i.r.endTime (y 0))

variable {y : Hy (Pod → Y)}

namespace Wire
variable (d : m.Wire i y)
include d

lemma time : Ev ((y 0).u = i.z 0) :=
  d.slots.mono fun h => by simpa using h 0

lemma ready : Ev (m.Audio i.r (y 0) i.r.wide) := by
  filter_upwards [d.ok, d.box, d.start, d.time] with _ h hy hu he
  exact h.small.ready.wide (by rw [he]; exact hu) hy

lemma pack_cd : Ev (SmoothPack (m.pack i.r) (y 0)) := by
  filter_upwards [d.ok, d.box] with _ h hy
  exact h.small.ready.canonical.smooth hy

end Wire

def redraw (k : ℝ) (y : Pod → Y) (x : Pod) : Y :=
  ((k⁻¹ * x.2 0, (y x).frame - (y 0).frame, k⁻¹ • ((y x).par - (y 0).par)), (y x).v - (y 0).v)

lemma redraw_zero (k y) : redraw k y 0 = 0 := by simp [redraw]

def meter (m : Player) (j : ℕ) (r : Reel) (y : Pod → Y) :=
  (m.fade j r.wide).test (y 0).u

namespace Wire
variable (d : m.Wire i y)
include d

lemma rewritten (k) : Amp 1 (redraw k y) :=
  ((gainL (pin k⁻¹) (pod_id.snd.apply 0)).prodMk
    ((piece d.level.fst.snd.fst).prodMk (amp_smul (pin k⁻¹) (piece d.level.fst.snd.snd)))).prodMk
      (piece d.level.snd)

lemma heard (j) :
    Ev (∀ x, y 0 + enlarge (m.meter j i.r y) (redraw (m.knob j) y x) = y x) := by
  filter_upwards [d.slots, d.time] with _ e t
  intro x
  refine Prod.ext (Prod.ext ?_ (Prod.ext (add_sub_cancel _ _) ?_)) (add_sub_cancel _ _)
  · change (y 0).u + (m.knob j * i.r.clock (y 0).u) * ((m.knob j)⁻¹ * x.2 0) = (y x).u
    rw [t, e, mul_comm (m.knob j), mul_assoc, mul_inv_cancel_left₀ (m.knob_mem j).1.ne']
    rfl
  · change (y 0).par + (m.knob j * 1) • (m.knob j)⁻¹ • ((y x).par - (y 0).par) = _
    rw [mul_one, smul_inv_smul₀ (m.knob_mem j).1.ne', add_sub_cancel]

lemma read_bulk {f : Hy Bulk}
    (cd : Ev (ContDiffAt ℝ ∞ f (y 0)))
    (b : ℕ → Hy ℝ) (hb : ∀ j, b j ≲[.base] w)
    (hf : ∀ j, Ev ((m.meter j i.r y).norm (y 0) f ≤ b j)) :
    Amp w (fun x => f (y x)) := by
  intro j
  have hj : JetAt .base j w
      (fun z => f (y 0 + enlarge (m.meter j i.r y) z)) 0 := by
    refine .of_bound (hb j) ?_
    filter_upwards [cd, hf j] with _ h e
    exact ⟨(ContDiffAt.comp (f := fun z => y 0 + enlarge (m.meter j i.r y) z) 0
      (by simpa using h) (contDiffAt_const.add (enlarge _).contDiff.contDiffAt)).of_le
        (WithTop.coe_le_coe.mpr le_top), e⟩
  have hr := d.rewritten (m.knob j)
  refine ((hr j).comp_left
    (hj.congr_point (.of_forall (by simp [redraw_zero]))) (.const _)).congr ?_
  filter_upwards [d.heard j] with _ e
  exact .of_forall fun x => congrArg f (e x).symm

lemma read_edge {f : Hy Base} (b : Hy ℝ) (hb : b ≲[.base] w)
    (hf : ∀ j, Ev (Band (m.meter j i.r y) (y 0).1 f 32 b)) :
    Amp w (fun x => f (y x).1) := by
  intro j
  have hj : JetAt .base j w ((m.meter j i.r y).zoom (y 0).1 f) 0 := by
    refine .of_bound (Ultra.Budget.Bound.mul_left (.const ((14 * max 1 32) ^ j)) hb) ?_
    filter_upwards [hf j] with _ h
    exact ⟨((Test.zoom_cd _ _ h.cd).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      Test.zoom_bound h⟩
  have hr := (d.rewritten (m.knob j)).fst
  refine ((hr j).comp_left
    (hj.congr_point (.of_forall (by simp [redraw_zero]))) (.const _)).congr ?_
  filter_upwards [d.heard j] with _ e
  exact .of_forall fun x => congrArg (fun a : Y => f a.1) (e x).symm

def bill (i : Patch) (y : Pod → Y) := i.r.wide.s (y 0).u

lemma bill_eq : Ev (bill i y = i.σ) := d.time.mono fun e => congrArg i.r.wide.s e

lemma bill_bound : bill i y ≲[.base] i.σ :=
  bound_eq d.bill_eq

lemma gauge : Amp i.σ (fun x => warpAt i.r (y x).1) :=
  d.read_edge (f := warpAt i.r) (m.M * (i.r.kappa * bill i y))
    (Ultra.Budget.Bound.mul_left (.const _) (Ultra.Budget.Bound.mul_left (by
      exact bounded_by 1 (d.ok.mono fun h => (abs_of_pos h.small.ok.k_pos).trans_le
        h.small.ok.k_one)) d.bill_bound)) (fun j => d.ready.mono fun a => (a.edge j).gauge)

lemma H (k l) :
    Amp i.σ (fun x => (m.pack i.r).H k l (y x) - rd k l) :=
  d.read_bulk (f := fun y => (m.pack i.r).H k l y - rd k l)
    (d.pack_cd.mono fun h => (h.H k l).sub contDiffAt_const)
    (fun j => m.cost j * bill i y)
    (fun _ => Ultra.Budget.Bound.mul_left (.const _) d.bill_bound)
    (fun j => d.ready.mono fun a => by
      have e : (rd k l : Bulk) = fun _ => rd k l := by unfold rd; split <;> rfl
      have h := (a.series j).H k l
      rw [e] at h
      exact h)

lemma lapse :
    Amp i.σ (fun x => (m.pack i.r).E (y x) - 1) :=
  d.read_bulk (f := fun z => (m.pack i.r).E z - 1)
    (d.pack_cd.mono fun h => h.E.sub contDiffAt_const)
    (fun j => m.cost j * bill i y)
    (fun _ => Ultra.Budget.Bound.mul_left (.const _) d.bill_bound)
    (fun j => d.ready.mono fun a => (a.series j).E)

lemma masscoef : Amp i.σ (fun x => (m.pack i.r).F (y x) -
      (1 / 2 - (y x).v * i.r.score.edge.n (y x).1)) :=
  d.read_bulk (f := fun z => (m.pack i.r).F z - (1 / 2 - z.v * i.r.score.edge.n z.1))
    (d.pack_cd.mono fun h => h.F.sub (contDiffAt_const.sub (Y.cd_v.contDiffAt.mul
      (i.r.score.mesh.n.cd.comp contDiff_fst).contDiffAt)))
    (fun j => m.cost j * bill i y)
    (fun _ => Ultra.Budget.Bound.mul_left (.const _) d.bill_bound)
    (fun j => d.ready.mono fun a => (a.series j).F)

lemma n : Amp 1 (fun x => i.r.score.edge.n (y x).1) :=
  d.read_edge (f := i.r.score.edge.n) m.M (.const _) (fun j => d.ready.mono fun a =>
    ⟨i.r.score.mesh.n.cd, by norm_num, (a.edge j).edge.mass⟩)

lemma j (k) : Amp (Real.sqrt i.σ) (fun x => i.r.score.edge.j k (y x).1) :=
  d.read_edge (f := i.r.score.edge.j k) (m.M * Real.sqrt (bill i y))
    (Ultra.Budget.Bound.mul_left (.const _) (bound_eq (d.bill_eq.mono fun h => by rw [h])))
    (fun j => d.ready.mono fun a =>
      ⟨(i.r.score.mesh.j k).cd, by norm_num, (a.edge j).edge.spin k⟩)

lemma c (k) : Amp i.σ (fun x => i.r.score.edge.c k (y x).1) := by
  have hf (a b l) : Amp i.σ (fun x => ang (i.r.score.edge.C a b) l (y x).1) :=
    d.read_edge (f := ang (i.r.score.edge.C a b) l)
      (m.M * bill i y * 32) (Ultra.Budget.Bound.mul_right
        (Ultra.Budget.Bound.mul_left (.const _) d.bill_bound) (.const _))
      (fun j => d.ready.mono fun e => Band.ang
        ⟨(i.r.score.mesh.C a b).cd, by norm_num, (e.edge j).edge.shear a b⟩ l)
  exact gainL (pin (1 / 2 : ℝ)) ((hf 0 k 0).add (hf 1 k 1))

lemma peak : i.r.kappa ≲[.base] 1 :=
  bounded_by 1 (d.ok.mono fun h => (abs_of_pos h.small.ok.k_pos).trans_le h.small.ok.k_one)

lemma echo (k) :
    Amp i.σ (fun x => atY (y x).1 (i.r.score.echo k)) :=
  d.read_edge (f := (i.r.score.echo k).fn) (m.M * (i.r.kappa * bill i y))
    (Ultra.Budget.Bound.mul_left (.const _) (d.peak.mul_left d.bill_bound))
    (fun j => d.ready.mono fun a => (a.edge j).echo k)

lemma mask : Amp i.σ (fun x => atY (y x).1 i.r.score.mask) :=
  d.read_edge (f := i.r.score.mask.fn) (m.M * bill i y)
    (Ultra.Budget.Bound.mul_left (.const _) d.bill_bound)
    (fun j => d.ready.mono fun a => (a.edge j).mask)

lemma mass :
    Amp 1 (fun x => i.r.mass (y x).u (y x).par) := by
  have hl := d.read_edge (f := (run i.r.score.loss).fn) m.M (.const _)
    (fun j => d.ready.mono fun a => (a.edge j).loss)
  refine ((pin (1 : ℝ)).sub hl).congr (.of_forall ?_)
  exact .of_forall (fun _ => (i.r.lost ..).symm)

lemma surge :
    Amp i.σ (fun x => i.r.score.edge.n (y x).1 + dt (warpAt i.r) (y x).1
      - i.r.mass (y x).u (y x).par) := by
  refine d.mask.congr (.of_forall ?_)
  refine .of_forall (fun x => ?_)
  dsimp only
  rw [← i.r.lost]; rfl

lemma rate : Amp 1 (fun x => dt (warpAt i.r) (y x).1) := by
  refine (((d.surge.mono d.signal).add d.mass).sub d.n).congr (.of_forall ?_)
  exact .of_forall (fun _ => by rarith)

lemma wind (k) :
    Amp i.σ (fun x => (m.pack i.r).Q k (y x) +
      2 / 3 * (y x).v ^ 2 * i.r.score.edge.j k (y x).1) := by
  have hf : Amp i.σ (fun x => m.error i.r k (y x)) :=
    d.read_bulk (d.pack_cd.mono fun h =>
      ((h.Q k).add (Y.cd_v.contDiffAt.mul
        ((i.r.score.mesh.c k).cd.comp contDiff_fst).contDiffAt)).add
        ((contDiffAt_const.mul (Y.cd_v.contDiffAt.pow _)).mul
          ((i.r.score.mesh.j k).cd.comp contDiff_fst).contDiffAt))
      (fun j => m.cost j * i.r.kappa * bill i y)
      (fun _ => (Ultra.Budget.Bound.mul_left (.const _) d.peak).mul_left d.bill_bound)
      (fun j => d.ready.mono fun a => (a.series j).Q k)
  refine (hf.sub (gainL d.level.snd (d.c k))).congr (.of_forall ?_)
  refine .of_forall (fun x => ?_)
  exact (show ∀ a b c : ℝ, a + b = a + c + b - c from fun _ _ _ => by rarith) _ _
    ((y x).v * i.r.score.edge.c k (y x).1)

end Wire

def Patch.source (i : Patch) (s : ℝ) (x : Pod) := headset s (i.par x, i.loc x)

def Patch.target (i : Patch) (s : ℝ) (x : Pod) := forward i.r (i.source s x)

structure Recording (m : Player) (i : Hy Patch) (s : ℝ) : Prop
    extends Wire m i (i.source s) where
  fits : Ev (∀ᶠ x in 𝓝 (0 : Pod), Fits i.r.endTime (i.par x) (i.source s x))

lemma Patch.project (i : Patch) (s x) : Cassette.project (i.source s x) = i.loc x :=
  headset_eq ..

lemma Session.recording (w : m.Session i) (start : Ev (0 ≤ i.z 0)) :
    ∃ s, m.Recording i s := by
  let c : Hy (V 4 × V 4) := (i.par 0, i.loc 0)
  obtain ⟨⟨p, z⟩, ⟨_, hz⟩, h⟩ := ((isCompact_closedBall (0 : V 4) 2).prod pad_compact)
    |>.ultrafilter_le_nhds (ultra.map @c) (le_principal_iff.mpr (show Ev (c ∈ _ ×ˢ _) from
      w.ok.mono fun h => ⟨by simpa [c] using h.par.le, by simpa [c] using h.pad_mem⟩))
  obtain ⟨s, hs, o⟩ := clear_exists (pad_positive hz)
  have f : Ev (Clear s (i.loc 0)) := h ((continuous_snd.continuousAt (x := (p, z))).eventually
    o.eventually)
  have fits : Ev (∀ᶠ x in 𝓝 (0 : Pod), Fits i.r.endTime (i.par x) (i.source s x)) := by
    filter_upwards [w.spot, f] with _ he o
    filter_upwards [he, i.loc_cd.continuous.continuousAt.eventually o.eventually]
      with _ hh ho
    exact ho.fits hs hh.par hh.strip_mem
  exact ⟨s, {
    toSession := w
    start := start
    slots := .of_forall (fun _ => rfl)
    level := (w.par.prodMk w.loc).comp_left (g := headset s) (.of_near (o.cd p) h)
    box := fits.mono (fun h => h.self_of_nhds.box)
    fits := fits }⟩

/-! ## Comparing tracks

Replace a bounded leading approximation by another, modulo the faint error.
-/

structure Blend (w : Hy ℝ) (f g : Hy (Pod → E)) : Prop where
  left : Amp 1 f
  right : Amp 1 g
  gap : Amp w (fun x => f x - g x)

namespace Blend
variable {f g f' g' : Hy (Pod → E)}

lemma of_gap (hw : w ≲[.base] 1) (hg : Amp 1 g) (h : Amp w (fun x => f x - g x)) :
    Blend w f g :=
  ⟨((h.mono hw).add hg).congr (.of_forall (.of_forall fun _ =>
    (sub_add_cancel _ _).symm)), hg, h⟩

lemma same (hf : Amp 1 f) : Blend w f f :=
  ⟨hf, hf, .congr AllJetAt.zero (.of_forall (.of_forall fun _ => sub_self _))⟩

lemma fixed (e : E) : Blend w (fun _ => e) (fun _ => e) := same (pin e)

lemma add (h : Blend w f g) (h' : Blend w f' g') :
    Blend w (fun x => f x + f' x) (fun x => g x + g' x) :=
  ⟨h.left.add h'.left, h.right.add h'.right,
    (h.gap.add h'.gap).congr (.of_forall (.of_forall fun _ => add_sub_add_comm ..))⟩

lemma sub (h : Blend w f g) (h' : Blend w f' g') :
    Blend w (fun x => f x - f' x) (fun x => g x - g' x) :=
  ⟨h.left.sub h'.left, h.right.sub h'.right,
    (h.gap.sub h'.gap).congr (.of_forall (.of_forall fun _ => sub_sub_sub_comm ..))⟩

lemma pass (h : Blend w f g) (hw : w ≲[.base] 1)
    (h' : Amp w (fun x => f' x - f x)) : Blend w f' g :=
  of_gap hw h.right ((h'.add h.gap).congr
    (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm)))

lemma map (L : E →L[ℝ] F) (h : Blend w f g) :
    Blend w (fun x => L (f x)) (fun x => L (g x)) :=
  ⟨h.left.map L, h.right.map L,
    (h.gap.map L).congr (.of_forall (.of_forall fun _ => (map_sub ..).symm))⟩

variable {a b c d : Hy (Pod → ℝ)}

lemma mul (h : Blend w a b) (h' : Blend w c d) :
    Blend w (fun x => a x * c x) (fun x => b x * d x) :=
  ⟨gainL h.left h'.left, gainL h.right h'.right,
    ((gainL h.left h'.gap).add (gainR h.gap h'.right)).congr
      (.of_forall (.of_forall fun _ => by rarith))⟩

lemma pow (h : Blend w a b) (n : ℕ) :
    Blend w (fun x => a x ^ n) (fun x => b x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fixed _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma inv (h : Blend w a b) (hl : Ev (a 0 ∈ Icc (1 / 4) 2)) (hr : Ev (b 0 ∈ Icc (1 / 4) 2)) :
    Blend w (fun x => (a x)⁻¹) (fun x => (b x)⁻¹) := by
  have p := reciprocal h.left hl
  have q := reciprocal h.right hr
  refine ⟨p, q, (gainL p (gainR h.gap.neg q)).congr ?_⟩
  filter_upwards [hl, hr, (h.left 0).cd, (h.right 0).cd] with _ hl hr gl gr
  have an : a 0 ≠ 0 := (lt_of_lt_of_le (by norm_num) hl.1).ne'
  have bn : b 0 ≠ 0 := (lt_of_lt_of_le (by norm_num) hr.1).ne'
  filter_upwards [gl.continuousAt.eventually_ne an, gr.continuousAt.eventually_ne bn] with x a' b'
  rarith [mul_inv_cancel₀ a' * (b x)⁻¹, mul_inv_cancel₀ b' * (a x)⁻¹]

lemma dot {a b c d : Hy (Pod → V 3)} (h : Blend w a b) (h' : Blend w c d) :
    Blend w (fun x => a x ⬝ᵥ c x) (fun x => b x ⬝ᵥ d x) := by
  have j (k) := (h.map (ContinuousLinearMap.proj k)).mul (h'.map (ContinuousLinearMap.proj k))
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((j _).add (j _)).add (j _)

end Blend

lemma amp_pow {f : Hy (Pod → ℝ)} (hf : Amp 1 f) (n : ℕ) : Amp 1 (fun x => f x ^ n) :=
  ((Blend.same (w := 1) hf).pow n).left

lemma amp_fade {f : Hy (Pod → ℝ)} {g : Hy (Pod → E)}
    (hf : Amp w f) (hg : Amp 1 g) : Amp w (fun x => f x • g x) := by
  simpa using hf.smul hg

/-! ## Gauge differential -/

def Patch.push (i : Patch) (x : Pod) (a : V 4) :=
  fderiv ℝ (shift i.r (i.par x)) (i.loc x) a

def Patch.offset (i : Patch) (x : Pod) :=
  shift i.r (i.par x) (i.loc x) - i.loc x

lemma Patch.pan (i : Patch) (x : Pod) (a : V 4) (ha : a 0 = 0) (t : ℝ) :
    i.loc (x + t • (0, a)) = i.loc x + t • a ∧ i.par (x + t • (0, a)) = i.par x := by
  refine ⟨same_vec ?_ ?_, ?_⟩
  · simp [loc_time, ha]
  · simp [loc_sp, sp_add, sp_smul, add_assoc]
  · simp [par]

lemma line_step {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (a : E) :
    HasDerivAt (fun t : ℝ => f (x + t • a)) (fderiv ℝ f x a) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • a) := by
    simpa using (hf.differentiableAt (by simp)).hasFDerivAt
  exact h.comp_hasDerivAt (f := fun t : ℝ => x + t • a) 0 (by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x)

lemma Spot.d_offset {i : Patch} {x}
    (h : m.Spot i.r (i.par x) (i.loc x)) (a : V 4) (ha : a 0 = 0) :
    fderiv ℝ i.offset x (0, a) = i.push x a - a := by
  have c : ContDiffAt ℝ ∞ i.offset x :=
    (h.shift_joint.comp (f := fun x => (i.par x, i.loc x)) x
      (i.par_cd.prodMk i.loc_cd).contDiffAt).sub i.loc_cd.contDiffAt
  have d : HasDerivAt (fun t : ℝ => i.loc x + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (i.loc x)
  refine (line_step c (0, a)).unique (((line_step h.shift_cd a).sub d).congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  simp only [Pi.sub_apply, Patch.offset, (i.pan x a ha t).1, (i.pan x a ha t).2]

/-- Simplified differential. Only the time-to-radial shear is retained. -/
def send (y : Y) (rate : ℝ) (a : V 4) :=
  a + (a 0 * y.v ^ 3 * rate) • tv y.frame

def Patch.virtual (i : Patch) (s : ℝ) (x : Pod) :=
  send (i.source s x) (dt (warpAt i.r) (i.source s x).1)

lemma Spot.push_err {i : Patch} {x} {s : ℝ}
    (h : m.Spot i.r (i.par x) (i.loc x)) (hy : Fits i.r.endTime (i.par x) (i.source s x)) (a) :
    i.push x a - i.virtual s x a =
      fderiv ℝ i.offset x (0, a - a 0 • tu) := by
  have hy' : m.Spot i.r (i.par x) (project (i.source s x)) := by rw [i.project]; exact h
  have e := hy'.d_time_vec hy
  rw [i.project] at e
  rw [h.d_offset _ (by simp [tu]), Patch.push, Patch.push, map_sub, map_smul, e,
    smul_add, smul_smul, Patch.virtual, send, mul_assoc (a 0)]
  abel

lemma Wire.tvAmp (d : m.Wire i y) : Amp 1 (fun x => tv (y x).frame) :=
  ((pin (0 : ℝ)).prodMk (d.level.fst.snd.fst.apply 0)).map
    (txCLE 3).toContinuousLinearMap

namespace Recording

variable {s : ℝ} (d : m.Recording i s)
include d

lemma lens_amp : Amp i.σ (fun x => lens i.r (i.par x) (i.loc x)) := by
  refine d.gauge.congr ?_
  filter_upwards [d.ok, d.fits] with _ h hf
  filter_upwards [hf] with x hy
  simpa only [i.project] using h.small.lens_eq hy

lemma offset : Amp i.σ i.offset := by
  have v := d.loc_post (fun _ hz => v_cd (pad_positive hz))
  have r := d.loc_post (fun _ hz => radialVec_cd (pad_positive hz))
  refine (amp_fade (gainL (amp_pow v 3) d.lens_amp) r).congr (.of_forall ?_)
  exact .of_forall fun x => by simp [Patch.offset, shift]

lemma differential (a) :
    Blend i.σ (fun x => i.push x a) (fun x => i.virtual s x a) := by
  refine .of_gap d.signal ((pin a).add (amp_smul (gainL
    (gainL (pin (a 0)) (amp_pow d.level.snd 3)) d.rate) d.tvAmp)) ?_
  let b : Pod := (0, a - a 0 • tu)
  have h : Amp i.σ (fun x => fderiv ℝ i.offset x b) := by
    simpa using d.offset.fderiv.clm_apply_const (c := b) (.const _)
  refine h.congr ?_
  filter_upwards [d.spot, d.fits] with _ h hf
  filter_upwards [h, hf] with x h hy
  exact h.push_err hy a

lemma stretch :
    Blend i.σ (fun x => (speed i.r (i.par x) (i.loc x))⁻¹ ^ 2) (fun _ => (1 : ℝ)) := by
  have v := d.loc_post (fun _ hz => v_cd (pad_positive hz))
  have h : Blend i.σ (fun x => speed i.r (i.par x) (i.loc x)) (fun _ => (1 : ℝ)) := by
    refine .of_gap d.signal (pin _) ((gainL (amp_pow v 2) d.lens_amp).congr (.of_forall ?_))
    exact .of_forall fun x => by simp [speed]
  have pos : Ev (speed i.r (i.par 0) (i.loc 0) ∈ Icc (1 / 4) 2) := by
    filter_upwards [d.ok] with _ h
    simp only [Patch.loc_zero, Patch.par_zero, speed]
    rcases abs_le.mp h.stretch with ⟨l, r⟩
    constructor <;> rarith [l, r]
  simpa using (h.inv pos (.of_forall (by norm_num))).pow 2

lemma playhead :
    Blend i.σ (fun x => (i.target s x).v) (fun x => (i.source s x).v) :=
  Blend.of_gap d.signal d.level.snd ((gainL (amp_pow d.level.snd 3) d.gauge).congr
    (.of_forall (.of_forall fun _ => add_sub_cancel_left ..)))

lemma replay : m.Wire i (i.target s) :=
  { d.toWire with
    level := d.level.fst.prodMk d.playhead.left
    box := by
      filter_upwards [d.spot, d.fits] with _ h hf
      have h' : m.Spot i.r (i.par 0) (project (i.source s 0)) := by
        rw [i.project]; exact h.self_of_nhds
      exact (h'.forward_fits hf.self_of_nhds).box }

end Recording

/-! ## Proxy coefficients -/

def spinRow (r : Reel) (y : Y) (k) :=
  atY y.1 (carry r.score.momentum k)

def shiftQ (r : Reel) (y : Y) (k) :=
  0 - (2 / 3 * y.v ^ 2 * spinRow r y k)

def termF (r : Reel) (y : Y) :=
  1 / 2 - y.v * (r.mass y.u y.par - dt (warpAt r) y.1)

lemma Session.soft (h : m.Session i) : Real.sqrt i.σ ≲[.base] 1 :=
  bounded_by 1 (h.faint.mono fun h => by
    rw [abs_of_pos (Real.sqrt_pos.mpr h.1)]
    exact (Real.sqrt_le_one).mpr h.2)

lemma Session.weaker (h : m.Session i) : i.σ ≲[.base] Real.sqrt i.σ :=
  .of_le (h.faint.mono fun h => h.1.le) (h.faint.mono fun h =>
    Real.le_sqrt_of_sq_le (pow_le_of_le_one h.1.le h.2 (by decide)))

lemma spin_signal (d : m.Wire i y) (k) :
    Amp (Real.sqrt i.σ) (fun x => spinRow i.r (y x) k) := by
  refine ((d.j k).sub ((d.echo k).mono d.weaker)).congr (.of_forall ?_)
  exact .of_forall (fun x => (add_sub_cancel_left ..).symm)

namespace Recording
variable {s : ℝ} (d : m.Recording i s)
include d

lemma static_mass :
    Blend i.σ (fun x => i.r.score.edge.n (i.source s x).1)
      (fun x => i.r.mass (i.source s x).u (i.source s x).par -
        dt (warpAt i.r) (i.source s x).1) :=
  ⟨d.n, d.mass.sub d.rate, d.surge.congr (.of_forall (.of_forall fun _ => by rarith))⟩

lemma shiftF :
    Blend i.σ (fun x => (m.pack i.r).F (i.target s x))
      (fun x => termF i.r (i.source s x)) :=
  ((Blend.fixed (1 / 2 : ℝ)).sub (d.playhead.mul d.static_mass)).pass d.signal d.replay.masscoef

lemma angular (k) :
    Blend i.σ (fun x => i.r.score.edge.j k (i.source s x).1)
      (fun x => spinRow i.r (i.source s x) k) :=
  ⟨(d.j k).mono d.soft, (spin_signal d.toWire k).mono d.soft,
    (d.echo k).congr (.of_forall (.of_forall fun _ => add_sub_cancel_right ..))⟩

lemma velocity (k) :
    Blend i.σ (fun x => (m.pack i.r).Q k (i.target s x))
      (fun x => shiftQ i.r (i.source s x) k) :=
  ((Blend.fixed (0 : ℝ)).sub
    (((Blend.fixed (2 / 3 : ℝ)).mul (d.playhead.pow 2)).mul (d.angular k))).pass d.signal
      ((d.replay.wind k).congr (.of_forall (.of_forall fun _ => by
        simp only [zero_sub, sub_neg_eq_add]; rfl)))

lemma plane (k l) :
    Blend i.σ (fun x => (m.pack i.r).H k l (i.target s x))
      (fun _ => rd k l) :=
  Blend.of_gap d.signal (pin _) (d.replay.H k l)

lemma measure :
    Blend i.σ (fun x => (m.pack i.r).E (i.target s x)) (fun _ => 1) :=
  Blend.of_gap d.signal (pin _) d.replay.lapse

end Recording

lemma Blend.sp {f g : Hy (Pod → V 4)} (h : Blend w f g) :
    Blend w (fun x => sp (f x)) (fun x => sp (g x)) :=
  h.map (((ContinuousLinearMap.snd ℝ ℝ (V 3))).comp (txCLE 3).symm.toContinuousLinearMap)

lemma Wire.range (d : m.Wire i y) : Ev (1 + (y 0).v ∈ Icc (1 / 4) 2) :=
  d.box.mono fun h => by
    rcases abs_lt.mp h.2 with ⟨l, r⟩
    constructor <;> rarith [l, r]

def sample (r : Reel) (y : Y) :=
  blanket y rd 1 (shiftQ r y) (termF r y)

namespace Recording
variable {s : ℝ} (d : m.Recording i s)
include d

lemma frame (k) :
    Blend i.σ (fun x => (i.target s x).frame k) (fun x => (i.source s x).frame k) :=
  Blend.same (d.level.fst.snd.fst.apply k)

lemma slot (a) :
    Blend i.σ (fun x => i.push x a 0) (fun x => i.virtual s x a 0) :=
  (d.differential a).map (ContinuousLinearMap.proj _)

lemma slip_amp (a k) :
    Blend i.σ
      (fun x => slip (i.target s x) ((m.pack i.r).hereQ (i.target s x)) (i.push x a) k)
      (fun x => slip (i.source s x) (shiftQ i.r (i.source s x)) (i.virtual s x a) k) :=
  ((((Blend.fixed (1 : ℝ)).add d.playhead).inv d.replay.range d.range).mul
    ((d.frame k.succ).dot (d.differential a).sp)).sub
      ((d.playhead.mul (d.slot a)).mul (d.velocity k))

lemma proxy (a b) :
    Blend i.σ
      (fun x => (m.pack i.r).pair (i.target s x) (i.push x a) (i.push x b))
      (fun x => sample i.r (i.source s x) (i.virtual s x a) (i.virtual s x b)) := by
  have l k := (d.slip_amp a k).mul
    (((d.plane k 0).mul (d.slip_amp b 0)).add ((d.plane k 1).mul (d.slip_amp b 1)))
  have r x := (d.frame 0).dot (d.differential x).sp
  exact (d.measure.mul ((((d.slot a).mul (r b)).add ((r a).mul (d.slot b))).sub
    ((((Blend.fixed (2 : ℝ)).mul (d.playhead.pow 2)).mul d.shiftF).mul
      ((d.slot a).mul (d.slot b))))).add ((l 0).add (l 1))

lemma approximation (a b) :
    Blend i.σ
      (fun x => bil (m.record i.r (i.par x) (i.loc x)) a b)
      (fun x => sample i.r (i.source s x) (i.virtual s x a) (i.virtual s x b)) := by
  have h := d.stretch.mul (d.proxy a b)
  simp only [one_mul] at h
  refine h.pass d.signal (.congr AllJetAt.zero ?_)
  filter_upwards [d.spot, d.fits] with _ h hf
  filter_upwards [h, hf] with x h hy
  have e : m.Spot i.r (i.par x) (project (i.source s x)) := by rw [i.project]; exact h
  have u := e.readout hy a b
  rw [i.project] at u
  exact sub_eq_zero.mpr u

end Recording

/-! ## Proxy algebra -/

lemma hoop_cross (a n t : V 3) :
    3 / 8 * ∑ b, ∑ c, swirl ((2 : ℝ) • a) b c * (n b * t c - n c * t b) =
      3 / 2 * (t ⬝ᵥ crossProduct a n) := by
  change 3 / 8 * ∑ b, ∑ c,
    ![![0, 2 * a 2, -(2 * a 1)], ![-(2 * a 2), 0, 2 * a 0], ![2 * a 1, -(2 * a 0), 0]] b c * _ = _
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  rarith

lemma spin_cross (r : Reel) (y : Y) (k) :
    spinRow r y k = 3 / 2 * (y.frame k.succ ⬝ᵥ
      crossProduct (r.whirl y.u y.par) (y.frame 0)) := by
  have e b c : atY y.1 (run (r.score.momentum b c)) =
      swirl ((2 : ℝ) • r.whirl y.u y.par) b c := r.spins _ _ _ _
  simp only [spinRow, carry, drag, Finset.sum_apply, map_sum,
    Pi.smul_apply, map_smul, smul_eq_mul, map_mul]
  simp_rw [e]
  exact hoop_cross _ _ _

def demo (r : Reel) (p z : V 4) :=
  Align.schwEnd z + tailEnd (tx (2 * r.mass (z 0) p - 2) (r.whirl (z 0) p)) z

lemma dot_from (t : ℝ) (x : V 3) (a : V 4) :
    tx t x ⬝ᵥ a = t * a 0 + x ⬝ᵥ sp a := by
  rw [dotProduct, Fin.sum_univ_succ]
  conv_lhs => simp only [tx, Fin.cons_zero, Fin.cons_succ]
  rfl

lemma spin_screen (r) (y : Y) (h : y.frame.Valid) (a) :
    (2 / 3 * spinRow r y 0) * screen y a 0 + (2 / 3 * spinRow r y 1) * screen y a 1 =
    (1 + y.v)⁻¹ *
      (crossProduct (r.whirl y.u y.par) (y.frame 0) ⬝ᵥ sp a) := by
  rw [← h.dot, dot_cross_self, spin_cross, spin_cross]
  simp only [screen, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rarith

variable {t : ℝ}

lemma demo_pair [Align.EndAPI] (r) {v : Y} (hv : Fits t p v) (a b) :
    bil (demo r p (project v)) a b =
    blanket v rd 1 0 (1 / 2 - v.v) a b +
    v.v ^ 3 * ((2 * r.mass v.u v.par - 2) * (a 0 * b 0) +
      a 0 * ((2 / 3 * spinRow r v 0) * screen v b 0 + (2 / 3 * spinRow r v 1) * screen v b 1) +
      ((2 / 3 * spinRow r v 0) * screen v a 0 + (2 / 3 * spinRow r v 1) * screen v a 1) * b 0) := by
  rw [demo, add_bil, schwarz hv (.inl rfl), spin_screen _ _ hv.valid, spin_screen _ _ hv.valid,
    project_time, tailEnd]
  simp [R, hv.project_rad, hv.project_dir, hv.project_v, hv.par,
    smul_bil, add_bil, bil_vecMulVec, dot_from, smul_dotProduct]
  simp only [mul_add]

def hum (r : Reel) (y : Y) :=
  ((2 / 3 : ℝ) * y.v ^ 3) ^ 2 * (spinRow r y 0 ^ 2 + spinRow r y 1 ^ 2)

lemma sample_eq [Align.EndAPI] (r) {v : Y} (hv : Fits t p v) (a b) :
    sample r v (send v (dt (warpAt r) v.1) a) (send v (dt (warpAt r) v.1) b) =
      bil (demo r p (project v)) a b + hum r v * (a 0 * b 0) := by
  have rad u x : radial v.frame (send v u x) =
      radial v.frame x + x 0 * v.v ^ 3 * u := by
    simp [send, radial, sp_add, sp_smul, tv, dotProduct_add, dotProduct_smul, hv.valid _ _]
  have sl u q x : slip v q (send v u x) = slip v q x := by
    rw [send, slip_add, slip_smul, slip_tv hv.valid, smul_zero, add_zero]
  have hd u x : send v u x 0 = x 0 := by simp [send, tv]
  rw [demo_pair r hv]
  simp only [sample, blanket, rad, sl, hd, rd_mv, innerR_eq]
  rw [slip_plain, slip_plain]
  simp only [slip, shiftQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hum, termF]
  rarith

lemma root_power {f : Hy (Pod → ℝ)} (hf : Amp (Real.sqrt w) f)
    (hw : Ev (0 ≤ w)) : Amp w (fun x => f x ^ 2) := by
  simp only [sq]
  exact (hf.mul hf).mono (bound_eq (hw.mono fun h => Real.mul_self_sqrt h))

lemma Wire.noise (d : m.Wire i y) :
    Amp i.σ (fun x => hum i.r (y x)) :=
  gainL (amp_pow (gainL (pin _) (amp_pow d.level.snd _)) _)
    ((root_power (spin_signal d 0) (d.faint.mono fun h => h.1.le)).add
      (root_power (spin_signal d 1) (d.faint.mono fun h => h.1.le)))

lemma Recording.error [Align.EndAPI] {s} (d : m.Recording i s) (a b) :
    Amp i.σ (fun x => bil (m.record i.r (i.par x) (i.loc x)) a b -
      bil (demo i.r (i.par x) (i.loc x)) a b) := by
  refine ((d.approximation a b).gap.add (gainR d.noise (pin (a 0 * b 0)))).congr ?_
  filter_upwards [d.fits] with _ hf
  filter_upwards [hf] with x hx
  rw [Patch.virtual, sample_eq _ hx, i.project, sub_add_eq_sub_sub,
    sub_add_cancel]

lemma amp_matrix {f : Hy (Pod → Mat 4 4)}
    (h : ∀ k l, Amp w (fun x => f x k l)) : Amp w f :=
  AllJetAt.pi (p := fun x k l => f x k l) fun k => AllJetAt.pi (h k)

variable [Align.EndAPI]

/-- All-order output estimates in clock units, including parameter increments. -/
structure Mixdown (m : Player) (i : Hy Patch) : Prop where
  level : Amp 1 (fun x => m.record i.r (i.par x) (i.loc x))
  error : Amp i.σ (fun x => m.record i.r (i.par x) (i.loc x) - demo i.r (i.par x) (i.loc x))

lemma Recording.mixdown {s} (d : m.Recording i s) : m.Mixdown i where
  level := amp_matrix (fun k l => by simpa only [bil_single] using!
    (d.approximation (Pi.single k 1) (Pi.single l 1)).left)
  error := amp_matrix (fun k l => by simpa only [bil_single] using!
    (d.error (Pi.single k 1) (Pi.single l 1)))

omit [Align.EndAPI] in
lemma demo_schw (hm : r.mass (z 0) p = 1) (hw : r.whirl (z 0) p = 0) :
    demo r p z = Align.schwEnd z := by
  simp [demo, hm, hw, tailEnd]

lemma Session.mixdown (w : m.Session i) : m.Mixdown i := by
  rcases ev_or.mp (show Ev (0 ≤ i.z 0 ∨ i.z 0 < 0) from .of_forall (le_or_gt ..)) with hu|hu
  · obtain ⟨_, d⟩ := w.recording hu
    exact d.mixdown
  have early : Ev (∀ᶠ x in 𝓝 (0 : Pod), i.loc x 0 < 0) := by
    filter_upwards [hu] with _ h
    exact ((contDiff_pi.mp i.loc_cd 0).continuous.continuousAt).eventually
      (gt_mem_nhds (by simpa using h))
  constructor
  · refine (w.loc_post (fun _ hz => Align.EndAPI.smooth_schwEnd (pad_positive hz))).congr ?_
    filter_upwards [w.spot, early] with _ h e
    filter_upwards [h, e] with x h e
    exact h.before e
  · refine .congr AllJetAt.zero ?_
    filter_upwards [w.spot, early] with _ h e
    filter_upwards [h, e] with x h e
    obtain ⟨a, b⟩ := (h.small.ok.pre (e.trans h.small.ok.solo_pos).le).self_of_nhds (i.par x)
    rw [demo_schw a b, h.before e, sub_self]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Player
