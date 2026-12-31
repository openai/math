module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.StrongAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharFlight

/-!
# Following individual legs

Converting scalar matches and fees to bicharacteristics, and conversely.
We track actual and projective phases separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Act

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix

open SmoothBranching.Extensions

variable {a : Act}

structure Arc (a : Act) (s : ℝ) (e : Phase) (t : ℝ) (d : Phase) : Prop where
  through : Through a.g Player.inner s e t
  wave : ray a.g s e t = d

structure Reach (a : Act) (s : ℝ) (e : Phase) (t : ℝ) (d : Phase) : Prop where
  lives : Lives a.g s e t
  wave : pRay a.g s e t = normed d

section

variable {s t u : ℝ} {e d c : Phase}

namespace Arc

variable (h : a.Arc s e t d)
include h

theorem lives : Lives a.g s e t := h.through.lives

theorem reach : a.Reach s e t d :=
  ⟨h.lives, by rw [pRay, h.wave]⟩

theorem symm : a.Arc t d s e := by
  rw [← h.wave]; exact ⟨h.through.rev, h.lives.back⟩

theorem trans (h' : a.Arc t d u c) : a.Arc s e u c := by
  rw [← h.wave] at h'
  have l := h.through.trans h'.through
  exact ⟨l, (h.lives.comp l.lives).symm.trans h'.wave⟩

theorem scale {f : ℝ} (hf : 0 < f) : a.Arc s (rescale f e) t (rescale f d) :=
  ⟨(through_rescale hf).mpr h.through, by rw [ray_rescale hf, h.wave]⟩

end Arc

namespace Reach

variable (h : a.Reach s e t d)
include h

theorem change {c} (hc : normed d = normed c) : a.Reach s e t c :=
  ⟨h.lives, h.wave.trans hc⟩

theorem symm : a.Reach t d s e :=
  ⟨lives_normed.mp (by rw [← h.wave]; exact h.lives.p_rev),
    (pRay_normed ..).symm.trans (by rw [← h.wave]; exact h.lives.p_back)⟩

theorem trans (h' : a.Reach t d u c) : a.Reach s e u c := by
  have l := (h.lives.p_iff (u := u)).mp (by rw [h.wave]; exact lives_normed.mpr h'.lives)
  refine ⟨l, ?_⟩
  rw [← h.lives.p_comp l, h.wave, pRay_normed, h'.wave]

theorem change' {b} (hb : normed e = normed b) : a.Reach s b t d :=
  (h.symm.change hb).symm

theorem same (h' : a.Reach s e t c) : normed d = normed c :=
  h.wave.symm.trans h'.wave

theorem space : (ray a.g s e t).1 = d.1 := by
  rw [← pRay_fst, h.wave, normed_fst]

end Reach

theorem reach (h : Lives a.g s e t) : a.Reach s e t (ray a.g s e t) := ⟨h, rfl⟩
theorem arc (h : Through a.g Player.inner s e t) : a.Arc s e t (ray a.g s e t) := ⟨h, rfl⟩

end

/-- Two normed-equal phases differ by positive scaling. -/
theorem scales {d e : Phase} (h : normed d = normed e) : ∃ k > 0, e = rescale k d := by
  obtain ⟨l, hl, hd⟩ := exists_rescale d
  obtain ⟨r, hr, he⟩ := exists_rescale e
  refine ⟨_, mul_pos (inv_pos.mpr hr) hl, ?_⟩
  rw [rescale_mul, ← hd, h, he, ← rescale_mul, inv_mul_cancel₀ hr.ne', rescale_one]

section

open Bichar.Cut

def loud (c : Cut) (e : Hb.Phase) (f : ℝ) : Phase := rescale f (c.ofChart e)

variable {g : Met} {s t : ℝ} {c d : Cut} {e : Hb.Phase}

theorem sound {z : Phase} (h : c.Valid z) : loud c (c.chart z) (c.omega z) = z := by
  rw [loud, h.ofChart, ← rescale_mul, mul_inv_cancel₀ h.pos.ne', rescale_one]

private theorem leg_ray {L : Ends → ℝ} {q : Ends}
    (h : Flies g s t c d (launch L q)) (hl : LegAt (flight g s t c d) L q) :
    ray g s (c.ofChart (launch L q)) t = loud d (land L q) (lu L q)⁻¹ := by
  rw [h.leg_freq hl rfl, inv_inv, ← hl.eq]
  exact (sound h.finish).symm

end

def span (a : Act) (t : Tick) := Icc (a.p.stamp t) (a.p.stamp t.succ)

abbrev Visit (a : Act) (s : ℝ) (e : Phase) (t : Tick) (q : Ends) : Prop :=
  a.Reach s e (a.p.stamp t) (a.p.start t q)

def finish (a : Act) (t : Tick) (q : Ends) : Phase :=
  (a.p.cut t .past).ofChart (land (a.p.E t) q)

/-- Lightweight safety certificate. -/
structure Stock (a : Act) (t : Tick) (q : Ends) : Prop where
  h : a.Basic
  leg : a.s.Leg t
  box : ‖q‖ ≤ a.s.box

variable {s u : ℝ} {e : Phase} {t : Tick} {q r : Ends}

theorem Visit.touch {B} (v : a.Visit s e t q) (h : a.X.Fits B t q) :
    Touch a.p a.g B s e t := ⟨v.lives, q, h.1, h.2, v.wave⟩

namespace Stock

variable (k : a.Stock t q)
include k

theorem valid : (a.p.cut t .future).Valid (a.p.start t q) :=
  (k.h.player.charts k.leg _ |>.there _).valid

theorem sim : LegAt (a.p.flight a.g t) (a.p.E t) q :=
  k.h.player.leg k.leg k.box

theorem pos : 0 < lu (a.p.E t) q := k.sim.pos

theorem through : Through a.g Player.inner (a.p.stamp t) (a.p.start t q) (a.p.stamp t.succ) :=
  k.h.player.through k.leg k.box

theorem fly : a.Arc (a.p.stamp t) (a.p.start t q)
    (a.p.stamp t.succ) (rescale (lu (a.p.E t) q)⁻¹ (a.finish t q)) :=
  ⟨k.through, leg_ray (k.h.player.flies k.leg k.box) k.sim⟩

theorem fly' {f} (hf : 0 < f) : a.Arc (a.p.stamp t) (rescale f (a.p.start t q))
    (a.p.stamp t.succ) (rescale (f / lu (a.p.E t) q) (a.finish t q)) := by
  rw [div_eq_mul_inv, rescale_mul]
  exact k.fly.scale hf

theorem reach : a.Reach (a.p.stamp t) (a.p.start t q) (a.p.stamp t.succ) (a.finish t q) :=
  k.fly.reach.change (normed_rescale (inv_pos.mpr k.pos) _)

theorem visit : a.Visit (a.p.stamp t) (a.p.start t q) t q :=
  k.reach.trans k.reach.symm

theorem right : a.Visit s e t q ↔ a.Reach s e (a.p.stamp t.succ) (a.finish t q) :=
  ⟨fun h => h.trans k.reach, fun h => h.trans k.reach.symm⟩

theorem sub (hu : u ∈ a.span t) :
    Through a.g Player.inner (a.p.stamp t) (a.p.start t q) u :=
  k.through.sub (Icc_subset_uIcc hu)

theorem state (hu : u ∈ a.span t) :
    a.Reach (a.p.stamp t) (a.p.start t q) u (a.p.state a.g t u q) :=
  ⟨(k.sub hu).lives, (normed_normed _).symm⟩

theorem along (v : a.Visit s e t q) (hu : u ∈ a.span t) :
    pRay a.g s e u = a.p.state a.g t u q :=
  (v.trans (k.state hu)).wave.trans (normed_normed _)

end Stock

namespace Basic

variable (h : a.Basic)
include h

theorem stock (ht : a.s.Leg t) (hq : ‖q‖ ≤ a.s.box) : a.Stock t q :=
  ⟨h, ht, hq⟩

theorem transition (ht : a.s.Corner t) : Transition (a.X.T t) (a.lo t) (a.hi t) := by
  refine ⟨h.lo_global ht, h.hi_global ht, fun p => ?_⟩
  rw [← h.jump_space ht]
  exact ((h.hi_global ht).there _).eq

theorem stitch (ht : a.s.Corner t) (hq : ‖q‖ ≤ a.s.box)
    (left : a.Visit s e (a.s.incoming t) q) (right : a.Visit s e (a.s.outgoing t) r) :
    a.X.Stitch t q r := by
  have l := (h.stock (h.lo_leg ht) hq).right.mp left
  unfold Visit at right
  rw [h.lo_stamp ht] at l
  rw [h.hi_stamp ht] at right
  obtain ⟨k, -, hk⟩ := scales (l.same right)
  exact ((h.transition ht).decode hk).1

end Basic

theorem Fine.visit_iff (h : a.Fine) (ht : a.s.Corner t)
    (hq : a.X.Fits a.s.box (a.s.incoming t) q) (hm : a.X.Stitch t q r) :
    a.Visit s e (a.s.incoming t) q ↔ a.Visit s e (a.s.outgoing t) r := by
  rw [(h.stock (h.lo_leg ht) hq.1).right]
  unfold Visit
  rw [h.lo_stamp ht, h.hi_stamp ht]
  have he : normed (a.p.start _ r) = normed (a.finish _ q) :=
    (congrArg normed ((h.transition ht).ofChart hm)).trans
      (normed_rescale (h.jump_pos <| max_le hq.2 ((norm_snd_le q).trans hq.1)) _)
  exact ⟨fun v => v.change he.symm, fun v => v.change he⟩

/-! ## Regularity -/

theorem inner_arena : Player.inner ⊆ Player.arena := by
  intro z hz
  exact lt_trans (b := (0.114 : ℝ)) hz (by norm_num)

theorem Basic.cd_ray (h : a.Basic) (k : Through a.g Player.inner s e u) :
    ContDiffAt ℝ 5 (fun z => ray a.g s z u) e :=
  cd_phase (k.lives.cd (by decide) (by decide)
    (fun _ ht => (h.player.cd _ (inner_arena (k.mem _ ht))).of_le (by decide)))

theorem tends_ofChart {ι : Type*} {l : Filter ι} {ci : ι → Cut} {c : Cut} {d : Hb.Phase} {m}
    (hd : c.There d.1)
    (h : ∀ x, TendsCAt (m+1) l (fun i => (ci i).coord) c.coord x)
    (g : ∀ p, TendsCAt (m+1) l (fun i => (ci i).space) c.space p) :
    TendsCAt m l (fun i => (ci i).ofChart) c.ofChart d := by
  have k : Cut.Tends (m+1) l (fun i _ => ci i) (fun _ => c) (0 : ℝ) (c.space d.1) :=
    ⟨(h _).snd', (g _).snd'⟩
  exact ((tendsCAt_fixed (c := (0 : ℝ))).prodMk tendsCAt_id).andThen (k.ofChart hd)

theorem Basic.cd_ofChart (h : a.Basic) (ht : a.s.Leg t) (i) (d : Hb.Phase) :
    ContDiffAt ℝ 5 (a.p.cut t i).ofChart d :=
  (tends_ofChart (l := pure ()) (m := 5) ((h.player.charts ht i).there d.1)
    (fun x => (h.coord ht i x).tendsCAt) (fun p => (h.space ht i p).tendsCAt)).contDiffAt

theorem Stock.cd_start (k : a.Stock t q) : ContDiffAt ℝ 5 (a.p.start t) q :=
  (k.h.cd_ofChart k.leg _ _).comp q
    (tends_launch ((k.h.player.cd_E k.leg k.box).tendsCAt (l := pure ()))
      k.pos.ne' (by decide)).contDiffAt

theorem Stock.cd_state (k : a.Stock t q) (hu : u ∈ a.span t) :
    ContDiffAt ℝ 5 (a.p.state a.g t u) q :=
  (cd_normed (k.sub hu).lives.finish.2).comp q ((k.h.cd_ray (k.sub hu)).comp q k.cd_start)

/-- Decode leg ends from a phase arriving at its start. -/
def parse (a : Act) (t : Tick) : Phase → Ends :=
  joint (a.p.flight a.g t) ∘ (a.p.cut t .future).chart

def pick (a : Act) (t : Tick) (s : ℝ) : Phase → Ends :=
  fun z => a.parse t (ray a.g s z (a.p.stamp t))

theorem parse_same {z} (h : normed e = normed z) (a : Act) (t : Tick) :
    a.parse t e = a.parse t z := by
  obtain ⟨_, hp, rfl⟩ := scales h
  unfold parse
  rw [Function.comp_apply, Function.comp_apply, Cut.chart_rescale _ hp.ne']

namespace Stock

variable (k : a.Stock t q)
include k

theorem decode (he : normed (a.p.start t q) = normed e) :
    (a.p.cut t .future).Valid e ∧
      (a.p.cut t .future).chart e = launch (a.p.E t) q := by
  obtain ⟨_, hp, rfl⟩ := scales he
  refine ⟨(Cut.valid_rescale hp).mpr k.valid, ?_⟩
  rw [Cut.chart_rescale _ hp.ne']
  exact ((k.h.player.charts k.leg _).there _).chart

theorem parse_eq (he : normed (a.p.start t q) = normed e) : a.parse t e = q := by
  rw [parse, Function.comp_apply, (k.decode he).2]
  exact k.sim.joint_eq

theorem cd_parse (he : normed (a.p.start t q) = normed e) : ContDiffAt ℝ 1 (a.parse t) e := by
  obtain ⟨v, ev⟩ := k.decode he
  exact (show ContDiffAt ℝ 1 (joint (a.p.flight a.g t)) _ from
    ev.symm ▸ cd_joint k.sim.cd_map).comp e v.cd_chart

theorem pick_eq (v : a.Visit s e t q) : a.pick t s e = q :=
  k.parse_eq v.wave.symm

theorem cd_pick (v : a.Visit s e t q) : ContDiffAt ℝ 1 (a.pick t s) e :=
  (k.cd_parse v.wave.symm).comp e (cd_phase v.lives.cd1)

theorem eventually_parse (he : normed (a.p.start t q) = normed e) :
    ∀ᶠ z in 𝓝 e, normed z = normed (a.p.start t (a.parse t z)) := by
  obtain ⟨v, ev⟩ := k.decode he
  filter_upwards [v.eventually, v.cd_chart.continuousAt.eventually (ev.symm ▸ k.sim.left)]
    with z vz ez
  rw [Player.start, parse, Function.comp_apply, ez, vz.ofChart]
  exact (normed_rescale (inv_pos.mpr vz.pos) _).symm

theorem eventually_visit (v : a.Visit s e t q) :
    ∀ᶠ z in 𝓝 e, a.Visit s z t (a.pick t s z) := by
  filter_upwards [v.lives.eventually_phase, (cd_phase v.lives.cd1).continuousAt.eventually
    (k.eventually_parse v.wave.symm)] with z l ez
  exact ⟨l, ez⟩

theorem eventually_pick (v : a.Visit s e t q) (hq : ‖q‖ < a.s.box) :
    ∀ᶠ z in 𝓝 e, a.Stock t (a.pick t s z) ∧ a.Visit s z t (a.pick t s z) := by
  rw [← k.pick_eq v] at hq
  filter_upwards [k.eventually_visit v,
      (k.cd_pick v).continuousAt.norm.eventually (gt_mem_nhds hq)]
    with z vz hz
  exact ⟨k.h.stock k.leg (le_of_lt hz), vz⟩

end Stock

section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {z : Z} {d : Z → Phase}

/-- Physical-space counterpart of `slip`. -/
def flux (d : Z → Phase) (z v : Z) : ℝ :=
  (d z).2 ⬝ᵥ fderiv ℝ (fun y => (d y).1) z v

theorem flux_eq (hd : DifferentiableAt ℝ d z) (v) :
    flux d z v = taut (d z) (fderiv ℝ d z v) := by
  rw [flux, hd.hasFDerivAt.fst.fderiv]; rfl

theorem flux_zero (hd : DifferentiableAt ℝ d z) {v}
    (h : (fderiv ℝ d z v).1 = 0) : flux d z v = 0 := by
  rw [flux_eq hd, taut, h, dotProduct_zero]

theorem flux_scale {f : Z → Phase}
    (he : ∀ᶠ y in 𝓝 z, (d y).1 = (f y).1) {x : ℝ} (hs : d z = rescale x (f z)) (v) :
    flux d z v = x * flux f z v := by
  rw [flux, flux, (EventuallyEq.fderiv_eq (𝕜 := ℝ)
        (f₁ := fun y => (d y).1) (f := fun y => (f y).1) he),
      hs, rescale_snd, smul_dotProduct, smul_eq_mul]

theorem flux_ray {g : Met} (h : Lives g s (d z) u)
    (hd : DifferentiableAt ℝ d z) (v) :
    flux (fun y => ray g s (d y) u) z v = flux d z v := by
  have hder := (phaseD_deriv h.cd1).comp z hd.hasFDerivAt
  unfold Function.comp at hder
  rw [flux_eq hder.differentiableAt, hder.fderiv, flux_eq hd]
  exact h.taut_ray _

theorem flux_reach {f : Z → Phase} (hd : DifferentiableAt ℝ d z)
    (he : ∀ᶠ y in 𝓝 z, a.Reach s (d y) u (f y)) :
    ∃ x > 0, ∀ v, flux f z v = x * flux d z v := by
  have hz := he.self_of_nhds
  obtain ⟨x, hx, hs⟩ := scales hz.wave
  refine ⟨x, hx, fun v => ?_⟩
  rw [← flux_ray hz.lives hd]
  exact flux_scale (he.mono fun _ h => h.space.symm) hs v

theorem flux_slip {c : Cut} {p : Z → Hb.Phase} (hc : c.There (p z).1)
    (hp : DifferentiableAt ℝ (fun y => (p y).1) z) (v) :
    flux (c.ofChart ∘ p) z v = slip p z v := by
  change (c.ofChart (p z)).2 ⬝ᵥ fderiv ℝ (c.space ∘ (fun y => (p y).1)) z v = _
  rw [fderiv_comp z (hc.space.differentiableAt (by decide)) hp,
    ContinuousLinearMap.comp_apply, hc.ofChart_dot]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Act
