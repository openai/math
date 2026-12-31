module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathCourseBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact

/-!
# Through-ray incidence geometry

PRS IV, planning the laser paths. Here we work in shrinking coordinates.
Home cones already have the needed results on contacts and exclusivity
by `ArenaAPI`. We study the new cones from a track as seen in the away
chamber. We give a direct method not requiring comparisons with unlimited
delay: it handles all potential meetings of two rays both on their away
branches (for home-away or home-home meetings we can use pole avoidance
to bound delays).

Key observation: given an incidence at y on such an away cone,
advance along *any* shrinking-time-forward ray. There remains such an
incidence, allowing the cone vertex to move to earlier times on the
same track. Indeed, ray-tracing locally solves for the vertex time
with strictly negative derivative when the advancing ray does not have
the incident tangent; if it does, we can keep the cone unchanged.
Staying in a closed set of such incidences suffices; we need not uniquely
continue or control focus along an arbitrarily long trajectory to
propagate this.

This yields strict location outside the away sheet (else we would be
able to continue forever); exclusivity for two vertex events in
chronological order (advance to the rim, where this follows from the
home property); and no secondary meetings on a cone. Also the
home-away contact avoidance criterion needed for steering follows
from this monotonicity and its home analogue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open SmoothBranching.Extensions

section Curves
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℝ} {f : ℝ → E × F} {df : E × F}

@[elab_without_expected_type]
theorem Extensions.HasDerivAt.leftPartD (h : HasDerivAt f df x) :
    HasDerivAt (fun t => (f t).1) df.1 x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt x h

@[elab_without_expected_type]
theorem Extensions.HasDerivAt.rightPartD (h : HasDerivAt f df x) :
    HasDerivAt (fun t => (f t).2) df.2 x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt x h

@[elab_without_expected_type]
theorem Extensions.DifferentiableAt.afterCdD {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E} {f : E → F} {g : F → G}
    (h : DifferentiableAt ℝ f x) {k} (hg : ContDiffAt ℝ k g (f x)) (hk : k ≠ 0) :
    DifferentiableAt ℝ (fun y => g (f y)) x :=
  (hg.differentiableAt hk).comp x h
end Curves

/-! ## Contact along varying flights -/

open Flight.Extensions

theorem rayPairing {m : Met} {x} {u : ℝ → Sky} {v} {t : ℝ → ℝ}
    (h : (u x).LivesTo m (t x)) (hu : HasDerivAt u v x)
    (ht : DifferentiableAt ℝ t x)
    {w} (hw : HasDerivAt (fun a => ((u a).atTime m (t a)).1) w x) :
    ((u x).atTime m (t x)).cov m ⬝ᵥ w = (u x).cov m ⬝ᵥ v.1 := by
  have hd := Sky.phaseCLE.hasFDerivAt.comp_hasDerivAt x hu
  have hd : HasDerivAt (fun a => ((u a).t, (u a).phase)) (v.t, v.phase) x := hd
  have he := h.raw.contact_curve hd.leftPartD hd.rightPartD ht.hasDerivAt hw
  rw [Sky.tx_phase, Bichar.cov, Bichar.cov, Sky.tx_phase] at he
  exact he

theorem changePairing [ChangeAPI] {l m} {C : Change} {x} {u : ℝ → Sky} {v}
    (ha : C.At l m (u x).1) (hs : C.σ = -1)
    (hu : HasDerivAt (fun a => (u a).1) v x)
    {w} (hw : HasDerivAt (fun a => (onSky C l (u a)).1) w x) :
    (onSky C l (u x)).cov m ⬝ᵥ w = -((u x).cov l ⬝ᵥ v) := by
  rw [← push_dot ha hs, Change.jac, jacmat_mulVec]
  congr 1
  exact hw.unique ((ha.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x hu)

theorem Start.pairing [BasinAPI] [ChangeAPI]
    {n p} {g} {b} {x} {u : ℝ → Sky} {t : ℝ → ℝ} (H : Start n p g b (u x))
    (hx : t x ≤ (seat g b (u x)).t)
    {v} (hu : HasDerivAt u v x) (ht : DifferentiableAt ℝ t x)
    {w} (hw : HasDerivAt (fun a => (away g b (u a) (t a)).1) w x) :
    (away g b (u x) (t x)).cov (shrink (!b) g) ⬝ᵥ w = -((u x).cov (shrink b g) ⬝ᵥ v.1) := by
  have hp : DifferentiableAt ℝ (fun a => pass g b (u a) enter) x :=
    (hu.differentiableAt.prodMk (differentiableAt_const enter)).afterCdD
      (H.static.passC H enter_mem).contDiffAt (by decide)
  let j a := home g b (u a) (pass g b (u a) enter)
  have hl := (H.crossed enter_mem).run
  have hj : DifferentiableAt ℝ j x :=
    (hu.differentiableAt.prodMk hp).afterCdD hl.cd1 one_ne_zero
  have hs := (hu.differentiableAt.afterCdD H.cd_seat (by decide)).hasDerivAt
  refine (rayPairing (u := fun a => seat g b (u a)) (t := t) (H.away_goes hx).livesTo hs ht hw).trans ?_
  refine (changePairing (u := j) (H.swapAt b (H.at_collar enter_mem)) rfl hj.fst.hasDerivAt
    hs.leftPartD).trans (congrArg Neg.neg ?_)
  exact rayPairing hl hu hp hj.fst.hasDerivAt

/-! ## Parallel or transverse -/

/-- Projectively equal sky. -/
structure Linked (u v : Sky) : Prop where
  event : u.1 = v.1
  dir : SmoothBranching.dir u.2 = SmoothBranching.dir v.2

theorem Linked.symm {u v} (h : Linked u v) : Linked v u :=
  ⟨h.event.symm, h.dir.symm⟩

theorem Linked.trans {u v w} (h : Linked u v) (k : Linked v w) : Linked u w :=
  ⟨h.event.trans k.event, h.dir.trans k.dir⟩

theorem linked_dilate (u) {r} (hr : 0 < r) : Linked u (u.dilate r) :=
  ⟨rfl, (dir_smul hr _).symm⟩

theorem dilate_of_dir {x y : V 3} (hx : x ≠ 0) (hy : y ≠ 0) (he : dir x = dir y) :
    ∃ r > (0 : ℝ), y = r • x :=
  ⟨_, mul_pos (rad_pos_iff.mpr hy) (inv_pos.mpr (rad_pos_iff.mpr hx)), by
    rw [mul_smul, ← dir, he, rad_smul_dir]⟩

theorem Linked.dilate {u v} (h : Linked u v) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) :
    ∃ r > 0, v = u.dilate r := by
  obtain ⟨r, hr, he⟩ := dilate_of_dir hu hv h.dir
  exact ⟨r, hr, Prod.ext h.event.symm he⟩

theorem Linked.atTime {u v} (h : Linked u v) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) (m t) :
    Linked (u.atTime m t) (v.atTime m t) := by
  obtain ⟨_, hr, rfl⟩ := h.dilate hu hv
  rw [Sky.atTime_dilate hr]
  exact linked_dilate _ hr

def heading (m : Met) (u : Sky) : V 4 := tang (m u.1) u.2

theorem d_event {m} {u : Sky} {t} (h : u.LivesTo m t) :
    HasDerivAt (fun s => (u.atTime m s).1) (heading m (u.atTime m t)) t :=
  h.base_deriv

theorem heading_ne (m u) : heading m u ≠ 0 := fun e => one_ne_zero (congrFun e 0)

section
variable {m : Met} {u v : Sky}

theorem cov_time (hs : Sliced (m u.1)) (hu : u.2 ≠ 0)
    {w} (hw : (Cone.ofSlice (m u.1)).time w) : 0 < u.cov m ⬝ᵥ w := by
  rw [Sky.cov, wav_dot hs hu]
  exact mul_pos_of_neg_of_neg (aff_neg hs hu)
    (hs.good.bil_causal_time (tang_causal hs hu) hw (heading_ne m u))

theorem linked_of_heading (hs : Sliced (m u.1)) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0)
    (he : u.1 = v.1) (hh : heading m u = heading m v) : Linked u v := by
  refine ⟨he, (vel_eq_iff hs hu hv).mp ?_⟩
  unfold heading at hh
  rw [← he] at hh
  simpa [tang] using congrArg sp hh

theorem heading_angle (hs : Sliced (m u.1)) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0)
    (he : u.1 = v.1) (hne : ¬ Linked u v) :
    ¬ SameRay ℝ (heading m u) (heading m v) := by
  intro h
  obtain ⟨r, -, e⟩ := h.exists_pos_left (heading_ne _ _) (heading_ne _ _)
  have hr : r = 1 := by simpa [heading, tang] using congrFun e 0
  rw [hr, one_smul] at e
  exact hne (linked_of_heading hs hu hv he e)

theorem cov_heading (hs : Sliced (m u.1)) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0)
    (he : u.1 = v.1) (hne : ¬ Linked u v) :
    0 < u.cov m ⬝ᵥ heading m v := by
  rw [Sky.cov, wav_dot hs hu]
  apply mul_pos_of_neg_of_neg (aff_neg hs hu)
  refine hs.good.bil_neg_of_not_sameRay (tang_causal hs hu)
    ?_ (heading_angle hs hu hv he hne)
  unfold heading
  rw [← he]
  exact tang_causal hs hv

end

/-! ## Incidence in the away chamber -/

/-- Track on which cones are based. -/
structure Deck (n p : ℕ) (g : Fabric) (b : Bool) (x : V 3) : Prop
    extends Course.Basic n p g where
  track : Track g b x

/-- Valid launch from a track here, in shrinking time. -/
structure Cast (n p : ℕ) (g : Fabric) (b : Bool) (u : Sky) : Prop
    extends Deck n p g b (sp u.1) where
  ne : u.2 ≠ 0

variable {n p : ℕ} {g : Fabric} {b : Bool} {x : V 3} {u v : Sky} {s t : ℝ}

theorem Deck.rail (H : Deck n p g b x) : (sheet g b).Rail (shrink b g) radius x :=
  H.track.rail

namespace Cast
variable (H : Cast n p g b u)
include H

theorem vertex : (sheet g b).Vertex (shrink b g) radius u.1 := H.rail.vertex

theorem start : Start n p g b u := ⟨H.toBasic, H.vertex.gap, H.ne⟩

theorem cov_pos : 0 < u.cov (shrink b g) ⬝ᵥ tx 1 0 :=
  cov_time (H.sliced H.start.hd) H.ne H.vertex.time

theorem view (hu : rad u.2 = 1) : View g b u.1 u.2 := by
  simpa using H.track.view (u.1 0) hu

end Cast

/-- Launch from track. -/
def fire (x : V 3) (s : ℝ) (v : V 3) : Sky := (tx s x, v)

@[simp] theorem fire_t (x s v) : (fire x s v).t = s := rfl

@[simp] theorem fire_snd (x s v) : (fire x s v).2 = v := rfl

@[simp] theorem fire_sp (x s v) : sp (fire x s v).1 = x := sp_tx ..

theorem fire_eq (u : Sky) : fire (sp u.1) u.t u.2 = u :=
  Prod.ext (tx_sp _) rfl

abbrev Cue := ℝ × V 3

def fromCue (x : V 3) (z : Cue) : Sky := fire x z.1 z.2

theorem dCue {c : ℝ → Cue} {dc} (hc : HasDerivAt c dc t) (x) :
    HasDerivAt (fun r => fromCue x (c r)) (dc.1 • tx 1 0, dc.2) t := by
  simpa only [← tx_smul, smul_eq_mul, mul_one, smul_zero] using!
    (hc.leftPartD.tx (hasDerivAt_const _ x)).prodMk hc.rightPartD

theorem cd_fromCue (x) (z) {k} : ContDiffAt ℝ k (fromCue x) z :=
  (contDiffAt_fst.tx contDiffAt_const).prodMk contDiffAt_snd

/-- Some away incidence from emission no later than `s`. -/
def Seen (g : Fabric) (b : Bool) (x : V 3) (s : ℝ) (y : V 4) : Prop :=
  ∃ z : Cue, rad z.2 = 1 ∧ z.1 ≤ s ∧ y 0 ≤ (seat g b (fromCue x z)).t ∧
    (away g b (fromCue x z) (y 0)).1 = y

theorem Seen.mono {y} (h : Seen g b x s y) (hst : s ≤ t) : Seen g b x t y :=
  h.imp fun _ ⟨hu, hs, hr⟩ => ⟨hu, hs.trans hst, hr⟩

theorem Deck.cast (H : Deck n p g b x) {z : Cue} (hz : rad z.2 = 1) :
    Cast n p g b (fromCue x z) :=
  ⟨by simpa [fromCue] using H, unit_ne hz⟩

section
open PRS.Extensions
variable [BasinAPI] [ChangeAPI]

namespace Deck
variable (H : Deck n p g b x)
include H
variable {a : ℝ} {c : ℝ → Cue}

/-- The contact identity reads off the emitting-time derivative on such a family. -/
theorem rate {dc} (hc : HasDerivAt c dc a) (hz : rad (c a).2 = 1)
    {t : ℝ → ℝ} (ht : DifferentiableAt ℝ t a)
    (h : t a ≤ (seat g b (fromCue x (c a))).t)
    {d} (hd : HasDerivAt (fun r => (away g b (fromCue x (c r)) (t r)).1) d a) :
    ∃ α > (0 : ℝ), (away g b (fromCue x (c a)) (t a)).cov (shrink (!b) g) ⬝ᵥ d = -(dc.1 * α) := by
  have h0 := H.cast hz
  have he := dCue hc x
  have hp := h0.start.pairing (u := fun r => fromCue x (c r)) (t := t) h he ht hd
  dsimp only at hp
  rw [dotProduct_smul] at hp
  exact ⟨_, h0.cov_pos, hp⟩

/-- Square residual for tracing from an away receiver. -/
def error (g : Fabric) (b : Bool) (x : V 3) (Y : ℝ → V 3) (q : ℝ × Cue) : Cue :=
  (rad q.2.2 - 1, sp (away g b (fromCue x q.2) q.1).1 - Y q.1)

variable {z : Cue}

theorem shoot {Y : ℝ → V 3} (hy : ContDiffAt ℝ 1 Y t) (hz : rad z.2 = 1)
    (ht : t ≤ (seat g b (fromCue x z)).t) (he : sp (away g b (fromCue x z) t).1 = Y t) :
    ∃ c : ℝ → Cue, DifferentiableAt ℝ c t ∧ c t = z ∧
      ∀ᶠ r in 𝓝 t, rad (c r).2 = 1 ∧ sp (away g b (fromCue x (c r)) r).1 = Y r := by
  have hu := H.cast hz
  have hs := contDiffAt_snd (p := (t, z)) (𝕜 := ℝ) (n := 1)
  have ha := (((hs.andThenCd (cd_fromCue x z)).prodMk contDiffAt_fst).andThenCd
    ((hu.start.cd_away ht).of_le (by decide))).fst.andThenCd contDiff_sp.contDiffAt
  have hc : ContDiffAt ℝ 1 (error g b x Y) (t, z) :=
    ((hs.snd.andThenCd (contDiffAt_rad (unit_ne hz))).sub contDiffAt_const).prodMk
      (ha.sub ((contDiffAt_fst (p := (t, z))).andThenCd hy))
  suffices hd : (fderiv ℝ (fun a => error g b x Y (t, a)) z).IsInvertible by
    obtain ⟨_, c, hc, hz, -, he, -⟩ := (hc.tendsCAt (l := uf)).exists_implicit le_rfl
      (Prod.ext (sub_eq_zero.mpr hz) (sub_eq_zero.mpr he)) hd
    exact ⟨_, hc.contDiffAt.differentiableAt one_ne_zero, hz, he.mono fun _ e =>
      ⟨sub_eq_zero.mp (congrArg Prod.fst e), sub_eq_zero.mp (congrArg Prod.snd e)⟩⟩
  have hq : ContDiffAt ℝ 1 (fun a => (t, a)) z := contDiffAt_const.prodMk contDiffAt_id
  have hf := ((hq.andThenCd hc).differentiableAt one_ne_zero).hasFDerivAt
  apply invertible_of_ker
  rintro ⟨s, w⟩ hker
  have hs0 : s = 0 := by
    obtain ⟨c, rfl, hcurve⟩ := Bichar.exists_curve z (s, w)
    have hh := (hf.comp_hasDerivAt _ hcurve).congr_deriv hker
    have hx : HasDerivAt (fun r => sp (away g b (fromCue x (c r)) t).1) 0 0 := by
      simpa only [Function.comp, error, sub_add_cancel] using! hh.rightPartD.add_const (Y t)
    have hd : HasDerivAt (fun r => (away g b (fromCue x (c r)) t).1) 0 0 := by
      simpa only [show ∀ u, tx t (sp (away g b u t).1) = _ from
        fun u => tx_sp (away g b u t).1, tx_zero_zero] using! (hasDerivAt_const _ t).tx hx
    obtain ⟨α, hα, e⟩ := H.rate hcurve hz (differentiableAt_const t) ht hd
    simpa [hα.ne'] using e.symm
  subst s
  let f := outPos g b (tx z.1 x) t
  have hl := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hc : DifferentiableAt ℝ f z.2 :=
    hl.differentiableAt.afterCdD (hq.andThenCd ha) one_ne_zero
  have ho := hf.comp z.2 (f := fun v => (z.1, v)) hl
  have he : (z.2 ⬝ᵥ w, fderiv ℝ f z.2 w) = 0 :=
    (radial_test hz hc (Y t) w).symm.trans
      ((DFunLike.congr_fun ho.fderiv w).trans hker)
  exact Prod.ext rfl ((hu.view hz).lens _ ht _ (congrArg Prod.fst he) (congrArg Prod.snd he))

end Deck

omit [BasinAPI] [ChangeAPI] in
theorem linked_along {m} (hu : u.LivesTo m s) (hv : v.LivesTo m s)
    (h : Linked (u.atTime m s) (v.atTime m s))
    (ht : u.LivesTo m t) (hk : v.LivesTo m t) :
    Linked (u.atTime m t) (v.atTime m t) := by
  rw [← hu.comp ht, ← hv.comp hk]
  exact h.atTime hu.finish.2 hv.finish.2 m t

omit [BasinAPI] [ChangeAPI] in
theorem right_drop {f : ℝ → ℝ} {d} (h : HasDerivAt f d s) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] s, f t < f s := by
  filter_upwards [(h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually
    (gt_mem_nhds hd), self_mem_nhdsWithin] with t he ht
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr ht), zero_mul, sub_neg] at he
  exact he

namespace Deck
open Ultra.Extensions
variable (H : Deck n p g b x)
include H

/-- Advance from a given incidence at a point, locally. -/
theorem step (h : runs g (!b) v s)
    {z : Cue} (hz : rad z.2 = 1) (hs : s < (seat g b (fromCue x z)).t)
    (he : (away g b (fromCue x z) s).1 = (home g (!b) v s).1) :
    ∀ᶠ t in 𝓝[>] s, ∃ r ≤ z.1, Seen g b x r (home g (!b) v t).1 ∧
      (r < z.1 ∨ Linked (away g b (fromCue x z) s) (home g (!b) v s)) := by
  have hu := (H.cast hz).start
  have hw := (hu.away_goes hs.le).livesTo
  by_cases hl : Linked (away g b (fromCue x z) s) (home g (!b) v s)
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ge_mem_nhds hs, h.raw.eventually_end] with t ht hk
    exact ⟨_, le_rfl, ⟨z, hz, le_rfl, ht,
      (linked_along hw h hl (hu.away_goes ht).livesTo hk).event⟩, .inr hl⟩
  have hb := ((contDiffAt_const (c := v)).prodMk (contDiffAt_id (x := s))).andThenCd h.cd1
  obtain ⟨c, hc, hcs, ha⟩ := H.shoot (hb.fst.andThenCd contDiff_sp.contDiffAt)
    hz hs.le (congrArg sp he)
  subst z
  have eq : ∀ᶠ t in 𝓝 s, (away g b (fromCue x (c t)) t).1 = (home g (!b) v t).1 :=
    ha.mono fun t ht => (tx_sp (away g b _ t).1).symm.trans
      ((congrArg (tx t) ht.2).trans (tx_sp (home g (!b) v t).1))
  obtain ⟨α, hα, hd⟩ := H.rate hc.hasDerivAt hz differentiableAt_id hs.le
    ((d_event h).congr_of_eventuallyEq eq)
  have hn := cov_heading hw.finish.1.sliced hw.finish.2 h.finish.2 he hl
  have hn := hn.trans_eq hd
  have hn : (deriv c s).1 < 0 :=
    lt_of_not_ge fun e => (neg_pos.mp hn).not_ge (mul_nonneg e hα.le)
  have ht := ((Sky.continuous_t.continuousAt.comp hu.cd_seat.continuousAt).comp
    (cd_fromCue (k := 0) x _).continuousAt).tendsto.comp hc.continuousAt.tendsto
  filter_upwards [right_drop hc.hasDerivAt.leftPartD hn, eventually_nhdsWithin_of_eventually_nhds
    (ha.and (eq.and (tendsto_id.eventually_lt ht hs)))] with t hr ht
  exact ⟨_, hr.le, ⟨_, ht.1.1, le_rfl, ht.2.2.le, ht.2.1⟩, .inl hr⟩

theorem delay : ∃ C, ∀ z : Cue, rad z.2 = 1 → (seat g b (fromCue x z)).t ≤ z.1 + C := by
  have he (z : Cue) (hz : rad z.2 = 1) : ContinuousAt
      (fun z => (seat g b (fromCue x z)).t) z :=
    Sky.continuous_t.continuousAt.comp (f := fun z => seat g b (fromCue x z))
      ((H.cast hz).start.cd_seat.continuousAt.comp (cd_fromCue (k := 0) x z).continuousAt)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := 0) (b := shift p)).prod
    (isCompact_rad_eq (n := 3) 1)).exists_bound_of_continuousOn
    (fun z hz => (he z hz.2).continuousWithinAt)
  refine ⟨C, fun z hz => ?_⟩
  obtain ⟨j, hj, -⟩ := existsUnique_sub_zsmul_mem_Ico (H.per b).pos z.1 0
  simp only [zero_add, zsmul_eq_mul, ← shift_mul] at hj
  let q : Cue := (z.1 - shift (j*p), z.2)
  have h : (seat g b (fromCue x q)).t ≤ C :=
    le_trans (le_abs_self _) (hC q ⟨⟨hj.1, hj.2.le⟩, hz⟩)
  have he := (echoShift H.toBasic j).seat_eq (H.cast (z := q) hz).start
  have ee : (fromCue x q).shift (shift (j*p)) = fromCue x z := by
    simp [fromCue, fire, q, Sky.shift, ← tx_add]
  rw [← ee, he, Sky.t_shift, add_comm]
  exact add_le_add (sub_nonneg.mp hj.1) h

theorem closed (a : ℝ) : IsClosed {y | Seen g b x a y} := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
  change ∀ᶠ y' in 𝓝 y, ¬Seen g b x a y'
  refine eventually_iff_near.mpr fun y' hn => ev_not.mpr fun h => hy ?_
  obtain ⟨z, hz⟩ := ev_exists.mp h
  obtain ⟨C, hC⟩ := H.delay
  obtain ⟨z₀, h₀, hzn⟩ := ((isCompact_Icc (a := y 0 - 1 - C) (b := a)).prod
    (isCompact_rad_eq (n := 3) 1)).exists_near (x := z) (by
      filter_upwards [hz, (hn.apply 0).ev (le_mem_nhds (sub_one_lt _))] with i h hy
      exact ⟨⟨sub_le_iff_le_add.mpr (hy.trans (h.2.2.1.trans (hC z h.1))), h.2.1⟩, h.1⟩)
  have hu := (H.cast (z := z₀) h₀.2).start
  have hn' := hzn.map_nhds (cd_fromCue (k := 0) x _).continuousAt
  have hs := (hn'.map_nhds hu.cd_seat.continuousAt).map_nhds Sky.continuous_t.continuousAt
  have ht := (hn.apply 0).le hs (hz.mono fun h => h.2.2.1)
  have ha := (hn'.prodMk (hn.apply 0)).map_nhds (hu.cd_away ht).continuousAt
  exact ⟨z₀, h₀.2, h₀.1.2, ht, ha.fst.eq_of_eq hn (hz.mono fun h => h.2.2.2)⟩

theorem inset (hs : runs g (!b) v s) (ht : goes g (!b) v t) (hst : s < t)
    {z : Cue} (hz : rad z.2 = 1) (h : s ≤ (seat g b (fromCue x z)).t)
    (he : (away g b (fromCue x z) s).1 = (home g (!b) v s).1) :
    s < (seat g b (fromCue x z)).t := by
  apply ((H.cast hz).start.away_lt h).mp
  rw [he]
  exact lt_of_not_ge fun h => (after (H.base _) belt_radius hs ht.livesTo hst h).not_ge ht.finish

theorem advance (hs : runs g (!b) v s) (ht : goes g (!b) v t) (hst : s ≤ t)
    {a} (h : Seen g b x a (home g (!b) v s).1) :
    Seen g b x a (home g (!b) v t).1 := by
  let y := fun r => (home g (!b) v r).1
  have hl (r) (hr : r ∈ Icc s t) :=
    runs_between hs ht.livesTo (mem_uIcc_of_le hr.1 hr.2)
  have hc : ContinuousOn y (Icc s t) :=
    fun r hr => (d_event (hl r hr)).continuousAt.continuousWithinAt
  have hcl := hc.preimage_isClosed_of_isClosed isClosed_Icc (H.closed a)
  rw [inter_comm] at hcl
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin h ?_ ⟨hst, le_rfl⟩
  rintro r ⟨⟨z, hz, ha, hr, he⟩, hrs, hrt⟩
  have h := hl r ⟨hrs, hrt.le⟩
  exact (H.step h hz (H.inset h ht hrt hz hr he) he).mono fun _ ⟨_, hk, hy, _⟩ =>
    hy.mono (hk.trans ha)

end Deck

namespace Cast
variable (H : Cast n p g b u)
include H

omit [BasinAPI] [ChangeAPI] in
theorem cue_hit (hs : s ≤ (seat g b u).t) :
    ∃ z : Cue, rad z.2 = 1 ∧ z.1 = u.t ∧
      s ≤ (seat g b (fromCue (sp u.1) z)).t ∧
      Linked (away g b u s) (away g b (fromCue (sp u.1) z) s) := by
  refine ⟨(u.t, dir u.2), rad_dir H.ne, rfl, ?_⟩
  have hr := inv_pos.mpr (rad_pos_iff.mpr H.ne)
  have e : fromCue (sp u.1) (u.t, dir u.2) = u.dilate (rad u.2)⁻¹ :=
    Prod.ext (tx_sp _) rfl
  rw [e, seat_dilate hr, away_dilate hr]
  exact ⟨hs, linked_dilate _ hr⟩

omit [BasinAPI] [ChangeAPI] in
theorem seen (hs : s ≤ (seat g b u).t) :
    Seen g b (sp u.1) u.t (away g b u s).1 := by
  obtain ⟨_, hz, he, h, hl⟩ := H.cue_hit hs
  exact ⟨_, hz, he.le, h, hl.event.symm⟩

theorem seen_later (hs : s ≤ (seat g b u).t) (h : runs g (!b) v s)
    (he : (away g b u s).1 = (home g (!b) v s).1)
    (ht : goes g (!b) v t) (hst : s ≤ t) :
    Seen g b (sp u.1) u.t (home g (!b) v t).1 :=
  H.advance h ht hst (he ▸ H.seen hs)

theorem strict (hs : s ≤ (seat g b u).t) (h : runs g (!b) v s)
    (he : (away g b u s).1 = (home g (!b) v s).1)
    (ht : goes g (!b) v t) (hst : s < t)
    (hd : ¬ Linked (away g b u s) (home g (!b) v s)) :
    ∃ a < u.t, Seen g b (sp u.1) a (home g (!b) v t).1 := by
  obtain ⟨z, hz, hzx, hzs, hl⟩ := H.cue_hit hs
  have he' := hl.event.symm.trans he
  obtain ⟨r, ⟨a, _, hy, hk⟩, hr⟩ := ((H.step h hz (H.inset h ht hst hz hzs he') he').and
    (Ioc_mem_nhdsGT hst)).exists
  exact ⟨a, (hk.resolve_right (fun k => hd (hl.trans k))).trans_eq hzx,
    H.advance (runs_between h ht.livesTo (mem_uIcc_of_le hr.1.le hr.2)) ht hr.2 hy⟩
end Cast

omit [BasinAPI] [ChangeAPI] in
theorem sheet_through (H : Course.Basic n p g) (b) (s x t) :
    Through (shrink b g) disk s ((sheet g b).phase s x) t := by
  have hv := H.valid b
  refine ⟨hv.lives .., fun r _ => ?_⟩
  change tx r (pRay _ _ _ _).1 ∈ disk
  rw [hv.invariant, tx_mem_disk, hv.rad_phase]
  exact ((H.small ..).trans (small_enter.trans enter_lt)).le

namespace Deck
variable (H : Deck n p g b x)
include H

theorem follow (hv : goes g (!b) v t) (ht : v.t ≤ t) (h : Seen g b x s v.1) :
    Seen g b x s (home g (!b) v t).1 :=
  H.advance (hv.livesTo.sub left_mem_uIcc) hv ht (by rwa [home_self])

theorem off_sheet (a : ℝ) (y : V 3) (h : Seen g b x s (tx a y)) :
    (sheet g (!b)).gap (tx a y) ≠ 0 := by
  intro he
  obtain ⟨C, hC⟩ := H.delay
  let v := Sky.ofPhase a ((sheet g (!b)).phase a (angle y))
  obtain ⟨t, ht⟩ := exists_gt (max a (s+C))
  have hv : goes g (!b) v t := by
    unfold goes Sky.ThroughTo v
    rw [Sky.phase_ofPhase]
    exact sheet_through H.toBasic ..
  have eq : v.1 = tx a y := pt_of_gap he
  obtain ⟨z, hz, hs, hr, -⟩ := H.follow hv (max_lt_iff.mp ht).1.le (eq.symm ▸ h)
  exact (max_lt_iff.mp ht).2.not_ge ((hr.trans (hC z hz)).trans (by gcongr))

theorem outside {y : V 4} (h : Seen g b x s y) : 0 < (sheet g (!b)).gap y := by
  obtain ⟨a, w, rfl⟩ : ∃ a w, y = tx a w := ⟨_, _, (tx_sp y).symm⟩
  refine lt_of_le_of_ne (le_of_not_gt fun hn => ?_) (H.off_sheet a w h).symm
  let v : Sky := Sky.ofPhase a (w, angle w)
  obtain ⟨ht, hv, he, -⟩ := (H.ha _).hit_spec (e := (w, angle w)) hn (unit_ne (rad_angle w))
  rw [shell_eq_disk] at hv
  have hh := H.follow (v := v) (by unfold goes Sky.ThroughTo v; rw [Sky.phase_ofPhase]; exact hv)
    ht.le h
  unfold v home Sky.atTime at hh
  rw [Sky.phase_ofPhase] at hh
  exact H.off_sheet _ _ hh he
end Deck

theorem Cast.outside (H : Cast n p g b u) (hs : s ≤ (seat g b u).t) :
    0 < (sheet g (!b)).gap (away g b u s).1 :=
  H.toDeck.outside (H.seen hs)

end

/-! ## Home incidences -/

abbrev Chrono (g : Fabric) (b : Bool) :=
  (Lor.ofSlice (shrink b g)).Chron (shell 0 radius)

abbrev Inc (g : Fabric) (b : Bool) (d : ℝ) (u : Sky) :=
  Incidence (shrink b g) radius d u.1 (dir u.2)

theorem incidence_aux (h : goes g b u t) {d} (hs : 0 ≤ d * (t - u.t)) :
    Inc g b d u (home g b u t).1 := by
  refine ⟨rad_dir h.livesTo.start.2, hs, through_normed.mpr (goes_shell h), ?_⟩
  change (pRay (shrink b g) u.t (normed u.phase) t).1 = _
  rw [pRay_normed, home, Sky.atTime, Sky.ofPhase, sp_tx]
  rfl

theorem fore (h : goes g b u t) (ht : u.t ≤ t) : Inc g b 1 u (home g b u t).1 :=
  incidence_aux h (by simpa)

theorem rear (h : goes g b u t) (ht : t ≤ u.t) : Inc g b (-1) u (home g b u t).1 :=
  incidence_aux h (by simpa)

namespace Deck
variable [ArenaAPI]
variable (H : Deck n p g b x)
include H

theorem chron_iff {y} (hy : y ∈ shell 0 radius) :
    Chrono g b (tx s x) y ↔ s < emit (shrink b g) radius 1 x y :=
  (H.ha b).emit_future H.rail s hy

theorem lower (hst : s ≤ t) {y} (hy : Chrono g b (tx t x) y) :
    Chrono g b (tx s x) y :=
  (H.chron_iff hy.right_mem).mpr (hst.trans_lt ((H.chron_iff hy.right_mem).mp hy))

omit H in
theorem chron_chain {z y w} (D : Deck n p g b (sp z))
    (hy : Chrono g b z y) (hw : Chrono g b y w) : Chrono g b z w := by
  rw [← tx_sp z] at hy ⊢
  have hl := (D.ha b).emit_chron (.inl rfl) D.rail
    ⟨hw.right_mem, fun e => by norm_num at e⟩ hw
  exact (D.chron_iff hw.right_mem).mpr (((D.chron_iff hy.right_mem).mp hy).trans hl)

theorem vertical [BasinAPI] (hst : s < t) : Chrono g b (tx s x) (tx t x) := by
  have h := H.cast (z := (t, angle x)) (rad_angle x)
  have hv := h.start.goes_past le_rfl
  have hi := fore hv le_rfl
  rw [home_self] at hi
  have he := (H.ha b).emit_eq (.inl rfl) h.rail hi
  simp only [fromCue, fire, sp_tx] at he
  exact (H.chron_iff (shell_eq_disk ▸ h.start.hd)).mpr (hst.trans_eq he.symm)

end Deck

variable [ArenaAPI]

namespace Cast
variable (H : Cast n p g b u)
include H

theorem unique_inc {d} (hd : d = 1 ∨ d = -1) (he : u.1 = v.1)
    {y} (hu : Inc g b d u y) (hv : Inc g b d v y) (hne : y ≠ u.1) : Linked u v := by
  unfold Inc at hv
  rw [← he] at hv
  exact ⟨he, ((H.ha b).aim_eq hd H.rail hu hne).symm.trans
    ((H.ha b).aim_eq hd H.rail hv hne)⟩

theorem unique_home (hu : goes g b u t) (hv : goes g b v t) (he : u.1 = v.1)
    (hh : (home g b u t).1 = (home g b v t).1) (ht : t ≠ u.t) :
    Linked u v := by
  have hn : (home g b u t).1 ≠ u.1 := fun e => ht (congrFun e 0)
  have hc : v.t = u.t := congrFun he.symm 0
  rcases le_total u.t t with h | h
  · exact H.unique_inc (.inl rfl) he (fore hu h) (hh.symm ▸ fore hv (hc.trans_le h)) hn
  · exact H.unique_inc (.inr rfl) he (rear hu h) (hh.symm ▸ rear hv (h.trans_eq hc.symm)) hn

end Cast

/-! ### Ordered home launches -/

structure Duo (n p : ℕ) (g : Fabric) (b : Bool) (u v : Sky) : Prop where
  fst : Cast n p g b u
  snd : Cast n p g b v
  lt : u.t < v.t
  chron : Chrono g b u.1 v.1

structure Clash (g : Fabric) (b : Bool) (u v : Sky) (t : ℝ) : Prop where
  fst : goes g b u t
  snd : goes g b v t
  eq : (home g b u t).1 = (home g b v t).1

namespace Duo
variable (H : Duo n p g b u v)
include H

omit [ArenaAPI] in
theorem pair : (sheet g b).Pair (shrink b g) radius 1 u.1 v.1 :=
  ⟨H.fst.rail, H.snd.rail, .inl ⟨rfl, H.chron⟩⟩

theorem between (h : Clash g b u v t) : t ∈ Ioo u.t v.t := by
  constructor <;> refine lt_of_not_ge fun hl => ?_
  · have hu := rear h.fst hl
    rw [h.eq] at hu
    exact (H.fst.ha b).exclusive H.fst.rail H.snd.rail H.chron (.inr rfl)
      hu (rear h.snd (hl.trans H.lt.le))
  · have hu := fore h.fst (H.lt.le.trans hl)
    rw [h.eq] at hu
    exact (H.fst.ha b).exclusive H.fst.rail H.snd.rail H.chron (.inl rfl)
      hu (fore h.snd hl)

theorem match_eq (h : Clash g b u v t) :
    partner (shrink b g) radius 1 u.1 v.1 (dir u.2) = ((home g b v t).1, dir v.2) ∧
    partner (shrink b g) radius (-1) v.1 u.1 (dir v.2) = ((home g b v t).1, dir u.2) := by
  have hu := fore h.fst (H.between h).1.le
  rw [h.eq] at hu
  have hv := rear h.snd (H.between h).2.le
  exact ⟨(H.fst.ha b).partner_eq H.pair hu hv,
    (H.fst.ha b).partner_eq H.pair.symm hv (by rw [neg_neg];exact hu)⟩

theorem unique_time (hs : Clash g b u v s) (ht : Clash g b u v t) : s = t :=
  congrFun (congrArg Prod.fst ((H.match_eq hs).1.symm.trans (H.match_eq ht).1)) 0

theorem angle (h : Clash g b u v t) : ¬ Linked (home g b u t) (home g b v t) := by
  intro hk
  have hu := fore h.fst (H.between h).1.le
  rw [h.eq] at hu
  apply ((H.fst.ha b).transverse H.pair hu (rear h.snd (H.between h).2.le)).2.2
  change pRay _ u.t (normed u.phase) t = pRay _ v.t (normed v.phase) t
  rw [pRay_normed, pRay_normed, pRay, pRay, ← Sky.phase_atTime, ← Sky.phase_atTime]
  exact Prod.ext (congrArg sp h.eq) hk.dir

end Duo

/-! ## Away exclusivity -/
variable [BasinAPI] [ChangeAPI]

omit [ArenaAPI] [ChangeAPI] in
theorem Cast.rim (H : Cast n p g b u) :
    Inc g b 1 u (swap.f (seat g b u).1) := by
  have hi := fore ((H.start.crossed enter_mem).through H.start.hd enter_lt.le)
    (H.start.lt_pass enter_mem).le
  have he := (swap_twice (H.start.at_collar enter_mem)).self_of_nhds
  exact he.symm ▸ hi

omit [ArenaAPI] in
theorem Cast.eq_rim (H : Cast n p g b u)
    (hs : s ≤ (seat g b u).t) (hr : rpos (away g b u s).1 = radius) :
    away g b u s = seat g b u := by
  have ht : s = (seat g b u).t := hs.eq_or_lt.resolve_right
    ((H.start.away_lt hs).not.mp hr.not_lt)
  rw [ht, away, Sky.atTime_self]

omit [ArenaAPI] in
theorem Deck.rim (H : Deck n p g b x)
    {y} (hr : rpos y = radius) (hy : Seen g b x s y) :
    ∃ t ≤ s, ∃ w, Incidence (shrink b g) radius 1 (tx t x) w (swap.f y) := by
  obtain ⟨z, hz, hs, ht, he⟩ := hy
  have h := H.cast hz
  rw [h.eq_rim ht (by rw [he, hr])] at he
  rw [← he]
  exact ⟨_, hs, _, h.rim⟩

namespace Deck
variable (H : Deck n p g b x)
include H

/-- A later cone cannot reach a point that's seen. -/
theorem excludes (U : Cast n p g b u)
    (hc : Chrono g b (tx s x) u.1) (ht : t ≤ (seat g b u).t) :
    ¬ Seen g b x s (away g b u t).1 := by
  intro h
  have ha := H.advance (U.start.away_goes ht).livesTo (U.start.away_goes le_rfl) ht h
  rw [home_self] at ha
  obtain ⟨t, hle, w, hi⟩ := H.rim U.start.seat_rad ha
  exact (U.ha b).exclusive (by simpa using H.rail) U.rail (H.lower hle hc) (.inl rfl)
    hi U.rim
end Deck

theorem Cast.away_exclusive (H : Cast n p g b u) (K : Cast n p g b v)
    (hc : Chrono g b u.1 v.1) (hu : t ≤ (seat g b u).t) (hv : t ≤ (seat g b v).t) :
    (away g b u t).1 ≠ (away g b v t).1 :=
  fun he => H.excludes K (by simpa [Sky.t] using hc) hv (he ▸ H.seen hu)

namespace Cast
variable (H : Cast n p g b u)
include H
variable (K : Cast n p g b v) (he : u.1 = v.1)
include K he

theorem not_seen {a} (ha : a < u.t) (hv : t ≤ (seat g b v).t) :
    ¬ Seen g b (sp u.1) a (away g b v t).1 :=
  H.excludes K (by rw [← he]; simpa [Sky.t] using H.vertical ha) hv

omit [ChangeAPI] in
theorem unique_rim (h : (seat g b u).1 = (seat g b v).1) : Linked u v := by
  refine H.unique_inc (.inl rfl) he H.rim (by rw [h]; exact K.rim) ?_
  have hc := H.start.seat_rad
  have hi := swap_mem (hc.symm ▸ radius_mem)
  exact fun e => (H.start.small_launch.trans small_enter).not_ge (e ▸ hi.1)

/-- No meetings in the away chamber from the same vertex. -/
theorem unique_away (hu : t ≤ (seat g b u).t) (hv : t ≤ (seat g b v).t)
    (hh : (away g b u t).1 = (away g b v t).1) : Linked u v := by
  wlog hm : (seat g b v).t ≤ (seat g b u).t generalizing u v
  · exact (this K H he.symm hv hu hh.symm (le_of_not_ge hm)).symm
  have hyp : (away g b u (seat g b v).t).1 = (away g b v (seat g b v).t).1 := by
    rcases hv.eq_or_lt with rfl | ht
    · exact hh
    have hl : Linked (away g b u t) (away g b v t) := by
      by_contra hn
      obtain ⟨a, ha, h⟩ := H.strict hu (K.start.away_goes hv).livesTo hh
        (K.start.away_goes le_rfl) ht hn
      exact H.not_seen K he ha le_rfl h
    exact (linked_along (H.start.away_goes hu).livesTo (K.start.away_goes hv).livesTo hl
      (H.start.away_goes hm).livesTo (K.start.away_goes le_rfl).livesTo).event
  rw [show away g b v (seat g b v).t = _ from Sky.atTime_self ..] at hyp
  rw [H.eq_rim hm (by rw [hyp, K.start.seat_rad])] at hyp
  exact H.unique_rim K he hyp

end Cast

/-! ## Home-away contacts -/

/-- Away ray meets a home ray from the other chamber. -/
structure Mix (g : Fabric) (b : Bool) (u v : Sky) (t : ℝ) : Prop where
  fst : t ≤ (seat g b u).t
  snd : goes g (!b) v t
  eq : (away g b u t).1 = (home g (!b) v t).1

namespace Mix

variable (H : Cast n p g b u) (K : Cast n p g (!b) v)
include H K

omit [ArenaAPI] in
theorem later (h : Mix g b u v t) : v.t < t := by
  have hp := H.outside h.fst
  rw [h.eq] at hp
  exact lt_of_not_ge fun hn => (K.start.past_inside hn).asymm hp

omit [ArenaAPI] in
theorem transverse (h : Mix g b u v t) :
    ¬ Linked (away g b u t) (home g (!b) v t) := by
  intro hl
  have ht := (h.later H K).le.trans h.fst
  have hn := (linked_along (H.start.away_goes h.fst).livesTo h.snd.livesTo hl
    (H.start.away_goes ht).livesTo K.start.run).event
  rw [Sky.atTime_self] at hn
  exact K.vertex.gap.asymm (by rw [← hn]; exact H.outside ht)

theorem unique_away {w} (J : Cast n p g b w) (he : u.1 = w.1)
    (hs : Mix g b u v s) (ht : Mix g b w v t) :
    s = t ∧ Linked u w := by
  wlog hle : s ≤ t generalizing s t u w
  · have h := this J H he.symm ht hs (le_of_not_ge hle)
    exact ⟨h.1.symm, h.2.symm⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨rfl, H.unique_away J he hs.fst ht.fst (hs.eq.trans ht.eq.symm)⟩
  obtain ⟨a, ha, hh⟩ := H.strict hs.fst hs.snd.livesTo hs.eq ht.snd hlt (hs.transverse H K)
  rw [← ht.eq] at hh
  exact (H.not_seen J he ha ht.fst hh).elim

end Mix

/-- Home emission reading points of an away ray. -/
def chirp (g : Fabric) (b : Bool) (u : Sky) (x : V 3) (t : ℝ) :=
  emit (shrink (!b) g) radius 1 x (away g b u t).1

namespace Cast
variable (H : Cast n p g b u)
include H
variable (D : Deck n p g (!b) x)
include D

omit [ArenaAPI] in
theorem recv (ht : t ≤ (seat g b u).t) :
    (away g b u t).1 ∈ (sheet g (!b)).recvRegion radius 1 ∧
      sp (away g b u t).1 ≠ x := by
  refine ⟨⟨shell_eq_disk ▸ (H.start.away_goes ht).finish, by norm_num⟩, ?_⟩
  rintro rfl
  exact D.rail.vertex.gap.asymm (H.outside ht)

def answer (g : Fabric) (b : Bool) (u : Sky) (x : V 3) (t : ℝ) : Cue :=
  (chirp g b u x t, aim (shrink (!b) g) radius 1 x (away g b u t).1)

theorem answer_hit (ht : t ≤ (seat g b u).t) :
    Cast n p g (!b) (fromCue x (answer g b u x t)) ∧
    Mix g b u (fromCue x (answer g b u x t)) t := by
  have hi := (H.ha _).incidence (.inl rfl) D.rail (H.recv D ht).1
  refine ⟨D.cast hi.unit, ht, ?_, ?_⟩
  · unfold goes Sky.ThroughTo
    rw [← shell_eq_disk]
    exact hi.through
  · exact (tx_sp (away g b u t).1).symm.trans (congrArg (tx t) hi.pos.symm)

theorem answer_diff (ht : t ≤ (seat g b u).t) :
    DifferentiableWithinAt ℝ (answer g b u x) (Iic (seat g b u).t) t := by
  have hp := (H.ha _).emit_cd 1 (fun _ _ => ((H.cd5 _).of_le (by decide)).contDiffAt)
    (.inl rfl) D.rail (H.recv D ht).1 (H.recv D ht).2
  have h := (d_event (H.start.away_goes ht).livesTo).differentiableAt
  exact (hp.differentiableWithinAt (by decide)).comp t (f := fun t => (x, (away g b u t).1))
    ((differentiableAt_const x).prodMk h).differentiableWithinAt
    (fun _ ht => ⟨trivial, (H.recv D ht).1⟩)

theorem chirp_strict : StrictMonoOn (chirp g b u x) (Iic (seat g b u).t) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun t ht => (H.answer_diff D ht).continuousWithinAt.fst)
  intro t ht
  have hn := mem_interior_iff_mem_nhds.mp ht
  have ht := interior_subset ht
  have hc := ((H.answer_diff D ht).differentiableAt hn).hasDerivAt
  obtain ⟨K, h⟩ := H.answer_hit D ht
  have hu := (H.start.away_goes ht).livesTo
  have hv := h.snd.livesTo
  have eq := rayPairing (t := id) (u := fun r => fromCue x (answer g b u x r)) hv
    (dCue hc x) differentiableAt_id ((d_event hu).congr_of_eventuallyEq
      ((eventually_mem_set.mpr hn).mono fun _ hr => (H.answer_hit D hr).2.eq.symm))
  dsimp only [id_eq] at eq
  rw [dotProduct_smul, smul_eq_mul] at eq
  have hp := cov_heading hv.finish.1.sliced hv.finish.2 hu.finish.2 h.eq.symm
    (fun hl => h.transverse H K hl.symm)
  rw [hc.leftPartD.deriv]
  exact pos_of_mul_pos_left (hp.trans_eq eq) K.cov_pos.le

end Cast

theorem Mix.emit_time (H : Cast n p g b u) (K : Cast n p g (!b) v) (h : Mix g b u v t) :
    chirp g b u (sp v.1) t = v.t := by
  rw [chirp, h.eq]
  exact (K.ha _).emit_eq (.inl rfl) K.rail (fore h.snd (h.later H K).le)

theorem Mix.unique_home {w} (H : Cast n p g b u) (K : Cast n p g (!b) v) (J : Cast n p g (!b) w)
    (he : v.1 = w.1) (hs : Mix g b u v s) (ht : Mix g b u w t) :
    s = t ∧ Linked v w := by
  have e : v.t = w.t := congrFun he 0
  obtain rfl := (H.chirp_strict K.toDeck).injOn hs.fst ht.fst
    (by rw [hs.emit_time H K, e, he, ht.emit_time H J])
  exact ⟨rfl, K.unique_home hs.snd ht.snd he (hs.eq.symm.trans ht.eq) (hs.later H K).ne'⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight
