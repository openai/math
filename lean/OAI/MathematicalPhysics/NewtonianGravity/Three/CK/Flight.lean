module

public import OAI.MathematicalPhysics.NewtonianGravity.Book
import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.PassComposition
import OAI.MathematicalPhysics.NewtonianGravity.Three.SlotOps

/-!
# CK: physical flights

Preparing for perturbation theory (`Book.Good.prepared`); then
applying it for the arm estimates.

## Bounds for prefixes

* We use the bounds on the nominal trail for every prefix. The
  locator windows are larger than we need for the probes, so we
  retain small movement after composition (in particular on yaw).
  This lets us use the full lift, and slot estimates at its output.
* To check the residual, use both the trail's own error (via
  `Fly.difference`) and the slot error.
* Finally we need the inverse derivative. Essentially, the
  locator chart still has room around each of our probe inputs, so
  we can use `Fly.rollback` and the inverse lift itself.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC Asymptotics Two Final CE
open scoped Topology FastNormed FastCore

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {ι κ V : Type}

section
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Stage

variable {w : Stage E} (h : w.Ready)
include h

lemma Ready.slot (out t) :
    SlotSpec w.k w.u w.I w.t.p.W w.t.p.W (w.t.l.move out t) (w.t.p.realize out t) :=
  (h.kit.physical.choose_spec.slot out t).weaken (h.cost_le t)

lemma Ready.slots {K} (hk : Dim.Bounded w.I K) (out : Side) :
    ∀ᶠ n in atTop, ∀ t, Slot.Good w.I K (scaleL n ^ (-w.u)) (scaleL n ^ w.u)
      (w.t.p.W n) (w.t.p.W n) (w.t.l.move out t n) (w.t.p.realize out t n) :=
  eventually_all.mpr fun t => (h.slot out t).good hk

end Stage

namespace Book

variable (b : Book E ι V)

/-- A nominal arrow with control on the operating chart. -/
private def ControlledAt (a : ι → Arr D.d) : Prop :=
  ∀ᶠ i in b.l, Controlled (b.g i) (a i) (b.chart i) 0 1 (b.price 10 i)

abbrev result (i) := (b.s i).result

abbrev loc (j : ι → ℕ) (i) := (b.s i).loc (j i)
abbrev before (j : ι → ℕ) (i : ι) (z : Ω D V) : D.Args :=
  ((b.shift i z).1, (b.s i).lift (b.loc j i) (b.shift i z))

private abbrev PointIdx (j : ι → ℕ) : Prop := ∀ᶠ i in b.l, j i ≤ b.m i
private abbrev StepIdx (j : ι → ℕ) : Prop := ∀ᶠ i in b.l, j i < b.m i

namespace Good

variable {b} (h : b.Good) {a : ι → Arr D.d} {j : ι → ℕ}
include h

private lemma trail : ∀ᶠ i in b.l,
    (b.s i).trail.On (b.lab.track b.out (b.n i)) (b.chart i)
      0 1 (b.price 10 i) (b.L (-10) i) := by
  filter_upwards [h.route, h.pivot] with i r hp
  exact r.control _ hp

private lemma result_ok : b.ControlledAt b.result := by
  filter_upwards [h.route, h.pivot] with i r hp
  exact r.result _ hp

private lemma loc_ok (hj : b.PointIdx j) : b.ControlledAt (b.loc j) := by
  filter_upwards [h.trail, hj] with i t hj
  exact t.control _ hj

section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {x : ι → Y → Loc D.d}

private lemma chart_near (hx : b.Fits x) : ∀ᶠ p in near b.l 0 1,
    ‖b.coord p.1 (x p.1 p.2)‖ ≤ 1 / 2 :=
  (hx.near_vanish (by powers h)).norm.eventually (ge_mem_nhds (by norm_num))

private lemma chart_ball (hx : b.Fits x) : ∀ᶠ p in near b.l 0 1,
    b.coord p.1 (x p.1 p.2) ∈ Metric.ball 0 1 := by
  filter_upwards [h.chart_near hx] with p hp
  rw [Metric.mem_ball, dist_zero_right]
  exact hp.trans_lt (by norm_num)

private lemma regular (hc : b.ControlledAt a) (hx : b.Fits x) :
    ∀ᶠ p in near b.l 0 1, (a p.1).Reg (b.g p.1) (b.g p.1) (x p.1 p.2) := by
  filter_upwards [tendsto_fst_near.eventually hc, h.chart_ball hx] with p hc hp
  simpa only [chart_coord] using hc.regular _ hp

omit h [NormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma wide_read (hc : b.ControlledAt a) :
    AEst b.l 0 1 (fun i => readout (b.g i) (a i) ∘ b.chart i) (b.price 10) :=
  .from_unit_bound (hc.mono fun _ c => c.bound)

private lemma read (hc : b.ControlledAt a) (hx : b.Fits x) :
    AEst b.l 0 1 (fun i z => readout (b.g i) (a i) (x i z)) (b.L b.u) := by
  have hr := (wide_read hc).comp_vanish hx (by powers h)
  simp only [Function.comp_apply, chart_coord] at hr
  exact hr.mono (by powers h)

private lemma motion (hc : b.ControlledAt a) (hx : b.Fits x) :
    AMov b.l 0 1 (fun i z => readout (b.g i) (a i) (x i z)) (b.L (-b.u)) := by
  have hr := (wide_read hc).comp_motion hx (by powers h)
  simp only [Function.comp_apply, chart_coord] at hr
  exact hr.mono (by powers h)

end

private lemma fly (hc : b.ControlledAt a) : Fly b.l b.n b.I b.u a b.g b.g b.shift :=
  ⟨h.high, b.w.u_pos, h.loss, fun i => (b.s i).shift_lam, h.shift_air, h.regular hc h.fits,
    h.read hc h.fits, (h.motion hc h.fits).snd.snd.mono (by powers h)⟩

lemma final_lift : Fly b.l b.n b.I b.u b.result b.g b.g b.shift :=
  h.fly h.result_ok

private lemma loc_lift (hj : b.PointIdx j) :
    Fly b.l b.n b.I b.u (b.loc j) b.g b.g b.shift :=
  h.fly (h.loc_ok hj)

private lemma q_est (hj : b.PointIdx j) :
    AEst b.l 0 1 (fun i => (b.s i).q (j i)) (b.L 0.01) :=
  (probe.fst.mono (by powers h)).prodMk ((h.loc_lift hj).lift.mono (by powers h))

end Good
end Book

/-! ## Inverse derivative bound

As in `extract_inverse`, feed in a small displacement
at the output of q. `rollback` then lets us apply the inverse lift
and control the inverse itself on such perturbations. -/

namespace Scene

omit [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (s : Scene E V) {z : Ω D V} {j : ℕ}

private lemma width_ne : s.width ≠ 0 :=
  (Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _).ne'

private lemma decode_q (h : LiftOK s.I (s.loc j) s.g s.g (s.shift z)) :
    s.decode j (s.q j z) = z := by
  refine Prod.ext rfl ?_
  change s.width⁻¹ •
    (fullLift s.I (s.loc j)⁻¹ s.g ((s.shift z).1, s.lift (s.loc j) (s.shift z)) -
      (s.source z.1).2) = z.2
  rw [h.fullLift_inv]
  simp only [shift, add_sub_cancel_left, inv_smul_smul₀ s.width_ne]

private lemma shift_decode (z : Ω D V) (j) :
    s.shift (s.decode j z) = ((s.args z).1, s.lift (s.loc j)⁻¹ (s.args z)) := by
  simp only [shift, decode, smul_inv_smul₀ s.width_ne, add_sub_cancel]; rfl

private lemma q_decode (h : LiftOK s.I (s.loc j)⁻¹ s.g s.g (s.args z)) :
    s.q j (s.decode j z) = z := by
  rw [q, shift_decode]
  exact Prod.ext rfl (by simpa only [inv_inv] using! h.fullLift_inv)

end Scene

namespace Book

variable (b : Book E ι V)

/-- Perturb at the output of q. -/
private def shake (j : ι → ℕ) (i : ι) (z : Ω D V × Ω D V) :=
  (b.s i).q (j i) z.1 + micro b.n b.u i • z.2

private abbrev shaken (j : ι → ℕ) (i) (z) := (b.s i).args (b.shake j i z)

namespace Good

variable {b} (h : b.Good) {j : ι → ℕ}
include h

private lemma shake_diff (j : ι → ℕ) :
    AEst b.l 0 1 (fun i z => b.shake j i z - (b.s i).q (j i) z.1) (micro b.n b.u) :=
  (((weight _).smul probe.snd).mono (by powers h)).congr
    (.of_forall fun _ => add_sub_cancel_left ..)

private lemma source_diff (j : ι → ℕ) :
    AEst b.l 0 1 (fun i z => b.source i (b.shake j i z).1 - b.source i z.1.1) (micro b.n b.u) :=
  (h.source_est.mov.comp_sub (b := fun _ => fun z : Ω D V × Ω D V => z.1.1)
    probe.fst.fst.mov (h.shake_diff j).fst (by powers h)).mono (by powers h)

variable [CompleteSpace V]

private lemma rollback (hj : b.PointIdx j) :
    Fly b.l b.n b.I b.u (fun i => (b.loc j i)⁻¹) b.g b.g (b.shaken j) := by
  have hc := h.loc_ok hj
  refine (h.loc_lift hj).first.rollback
    (probe.fst.post (h.spot_offset.mono (by powers h)))
    (h.regular (x := b.wide) hc h.fits_wide) (h.read hc h.fits_wide).mov ?_
    (fun i _ => (b.s i).source_lam _)
  exact (h.source_diff j).fst.prodMk (h.shake_diff j).snd

private lemma decoded (hj : b.PointIdx j) :
    AEst b.l 0 1 (fun i z => (b.s i).decode (j i) (b.shake j i z)) (b.X 11) := by
  have hp := probe (l := b.l) (X := Ω D V × Ω D V)
  have hs : AEst b.l 0 1 (fun i z => b.source i (b.shake j i z).1) 1 :=
    (hp.fst.fst.post h.source_est).sub_in ((h.source_diff j).mono (by powers h))
  have hd := (h.rollback hj).lift.sub (hs.snd.mono (by powers h))
  have hv : AEst b.l 0 1 (fun i z => (b.shake j i z).1) 1 :=
    hp.fst.fst.sub_in ((h.shake_diff j).fst.mono (by powers h))
  exact (hv.mono (by powers h)).prodMk
    (((weight (fun i => (b.X (-10) i)⁻¹)).smul hd).mono (by powers h))

private lemma inverse (hj : b.StepIdx j) :
    AEst b.l 0 1 (fun i => (b.s i).B (j i)) (b.L 0.01) ∧
    ∀ᶠ p in near b.l 0 1, ∀ v, fderiv ℝ ((b.s p.1).q (j p.1 + 1)) p.2
      ((b.s p.1).B (j p.1) p.2 v) = v := by
  let j' := fun i => j i + 1
  have hj' : b.PointIdx j' := hj
  obtain ⟨hd, hr⟩ := extract_inverse (r := micro b.n b.u)
    (d := fun i => (b.s i).decode (j' i)) (by powers h) (h.q_est hj') (h.decoded hj')
    ((h.loc_lift hj').ok.mono fun _ hp => Scene.decode_q _ hp)
    ((h.rollback hj').ok.mono fun _ hp => Scene.q_decode _ hp)
  exact ⟨hd.mono (by powers h), hr⟩

end Good

/-! ## One step of the trail

Two contributions to the residual in the equation for q:
slot error and trail error. In between, the lift of `jump`:
go along the prefix and then apply the isolated step. -/

private abbrev tag (j : ι → ℕ) (i) := (b.s i).tag (j i)
private abbrev move (j : ι → ℕ) (i) := (b.s i).move (j i)
private abbrev iso (j : ι → ℕ) (i) := (b.move j i).iso
private abbrev slot (j : ι → ℕ) (i) := (b.s i).slot (j i)
private abbrev jump (j : ι → ℕ) (i) := b.iso j i * b.loc j i

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma physical (j : ι → ℕ) (i) (z) :
    (b.before j i z).1 =
      D.physical (b.n i) (b.before j i z).1.w (b.before j i z).1.e := by
  unfold before shift Scene.shift
  rw [Scene.source_fst]
  rfl

namespace Good

variable {b} (h : b.Good) {j : ι → ℕ}
include h

private lemma field (j : ι → ℕ) :
    AEst b.l 0 1 (fun i z => (b.before j i z).1.1) (b.L (-1)) := by
  have hw : AEst b.l 0 1 (fun i (_ : Ω D V) => (scaleL (b.n i))⁻¹) (b.L (-1)) :=
    (weight _).mono (by powers h)
  refine (hw.prodMk (((hw.smul (fixed (1 : OAI.MathematicalPhysics.NewtonianGravity.V D.d →L[ℝ]
    OAI.MathematicalPhysics.NewtonianGravity.V D.d))).mono (by powers h)).prodMk
    hw)).congr (.of_forall fun p => ?_)
  rw [b.physical]
  rfl

private lemma before_air (hj : b.PointIdx j) : Air b.l b.I (b.before j) :=
  (h.loc_lift hj).after

private lemma before_loc (hj : b.PointIdx j) : ∀ᶠ p in near b.l 0 1,
    (b.before j p.1 p.2).loc b.I = (b.loc j p.1).eval (b.spot p.1 p.2) :=
  (h.loc_lift hj).ok.mono fun _ hp => hp.loc_fullLift

private lemma before_motion (hj : b.PointIdx j) :
    AMov b.l 0 1 (fun i z => (b.before j i z).loc b.I) (b.L (-b.u)) := by
  have ha := h.spot_prm.mov.add (.const pos1 b.ref)
  have hr := h.motion (h.loc_ok hj) h.fits
  refine ((ha.mono (by powers h)).prodMk hr.fst).congr ?_
  filter_upwards [h.before_loc hj] with p hp
  rw [hp, sub_add_cancel]
  rfl

private lemma dom (hj : b.StepIdx j) :
    ∀ᶠ p in near b.l 0 1, (b.before j p.1 p.2).loc b.I ∈ (b.move j p.1).dom := by
  filter_upwards [tendsto_fst_near.eventually h.trail,
    tendsto_fst_near.eventually hj, h.chart_ball h.fits,
    h.before_loc (j := j) (hj.mono fun _ => le_of_lt)] with p t hj hc he
  rw [he]
  simpa only [chart_coord] using! (t.step _ hj).reaches _ hc

private lemma uses (hj : b.StepIdx j) :
    ∃ K, Dim.Bounded b.I K ∧
      ∀ᶠ p in near b.l 0 1, (b.s p.1).UseSlot K (j p.1) (b.before j p.1 p.2) := by
  obtain ⟨K, hk, he⟩ := (h.before_air (j := j) (hj.mono fun _ => le_of_lt)).stays
  refine ⟨K, hk, ?_⟩
  filter_upwards [he, h.dom hj, (h.field j).near_norm_le (n := b.n) (b := -b.u) (by powers h)]
    with p he hd hf
  exact ⟨he, hf, Metric.self_subset_thickening (Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _)
    _ hd⟩

private lemma iso_ok (hj : b.StepIdx j) :
    ∀ᶠ p in near b.l 0 1,
      LiftOK b.I (b.iso j p.1) (b.g p.1) (b.g p.1) (b.before j p.1 p.2) := by
  obtain ⟨_, hk, hu⟩ := h.uses hj
  filter_upwards [hu, tendsto_fst_near.eventually
    (h.large.eventually (h.ready.slots hk b.out))] with p hu hs
  exact ((hs (b.tag j p.1)).point hu).cmp_valid

private lemma slot_error [CompleteSpace V] (hj : b.StepIdx j) :
    AEst b.l 0 1 (fun i z =>
      (b.slot j i).F (b.before j i z) -
      (b.s i).lift (b.iso j i) (b.before j i z)) (b.L (b.u - 3)) := by
  obtain ⟨K, hk, hu⟩ := h.uses hj
  have hc := (tendsto_center_near pos1).eventually hu
  have hj₀ : b.PointIdx j := hj.mono fun _ => le_of_lt
  apply AEst.ultra
  intro u hul
  obtain ⟨t, ht⟩ : ∃ t, ∀ᶠ i in (u : Filter ι), t = b.tag j i :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun i => ⟨_, rfl⟩)
  have test : Slot.Test b.u b.I K (b.lab.move b.out t) u b.n 0 1 (b.before j) := by
    refine ⟨h.large.mono_left hul, ?_, (h.before_air hj₀).est.filter_mono hul,
      ((h.field j).mono (by powers h)).filter_mono hul,
      (h.before_motion hj₀).filter_mono hul⟩
    filter_upwards [ht, hc.filter_mono hul] with i e he
    exact e.symm ▸ he
  refine ((h.ready.slot _ t).error hk test (.of_forall fun i => b.physical j i)).congr ?_
  filter_upwards [tendsto_fst_near.eventually ht] with p e
  rw [e]
  rfl

private lemma jump_read (hj : b.StepIdx j) :
    AEst b.l 0 1 (fun i z =>
      readout (b.g i) (b.jump j i) (b.spot i z) -
      readout (b.g i) ((b.s i).loc (j i + 1)) (b.spot i z)) (b.L (-10)) := by
  have he : AEst b.l 0 1 (fun i x =>
      readout (b.g i) ((b.s i).loc (j i + 1)) (b.chart i x) -
      readout (b.g i) (b.jump j i) (b.chart i x)) (b.L (-10)) := by
    apply AEst.from_unit_bound
    filter_upwards [hj, h.trail] with i hj ht
    exact (ht.step _ hj).error
  simpa only [chart_coord, neg_sub] using (he.comp_vanish h.fits (by powers h)).neg

private lemma through_error (hj : b.StepIdx j) :
    AEst b.l 0 1 (fun i z =>
      (b.s i).lift (b.iso j i) (b.before j i z) -
      (b.s i).lift ((b.s i).loc (j i + 1)) (b.shift i z)) (b.L (-10)) := by
  have ok := h.iso_ok hj
  have o := (h.loc_lift (j := j) (hj.mono fun _ => le_of_lt)).ok
  have jump_ok : ∀ᶠ p in near b.l 0 1,
      LiftOK b.I (b.jump j p.1) (b.g p.1) (b.g p.1) (b.shift p.1 p.2) := by
    filter_upwards [ok, o] with p ok o
    exact ok.mul o
  refine ((h.loc_lift (j := fun i => j i + 1) hj).difference jump_ok
    (h.jump_read hj) (by powers h)).congr ?_
  filter_upwards [ok, o] with p ok o
  exact congrArg (· - _) (ok.fullLift_mul o).symm

private lemma err [CompleteSpace V] (hj : b.StepIdx j) :
    AEst b.l 0 1 (fun i z =>
      (b.s i).f (j i) ((b.s i).q (j i) z) - (b.s i).q (j i + 1) z) (b.L (-2.99)) := by
  have h1 := (h.slot_error hj).mono (v := b.L (-2.99)) (by powers h)
  exact ((AEst.zero pos1).prodMk (h1.add ((h.through_error hj).mono (by powers h)))).congr
    (.of_forall fun _ => Prod.ext (sub_self _) (sub_add_sub_cancel ..).symm)

end Good

/-! ## Preflight -/

private abbrev points := b.pull (Perturb.points b.l b.m) Prod.fst
private abbrev steps := b.pull (Perturb.steps b.l b.m) Prod.fst

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma point_idx : b.points.PointIdx Prod.snd := by
  change ∀ᶠ a in Perturb.points b.l b.m, a.2 ≤ b.m a.1
  exact wide_mem.mono fun _ e => Nat.lt_succ_iff.mp e

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma step_idx : b.steps.StepIdx Prod.snd := by
  change ∀ᶠ a in Perturb.steps b.l b.m, a.2 < b.m a.1
  exact wide_mem

omit [NormedSpace ℝ V] in
lemma spread {l : Filter ι} {S : ι → Set κ}
    {P : (ι × κ) × V → Prop} (h : ∀ᶠ p in near (OAI.MathematicalPhysics.NewtonianGravity.wide l S) 0
      1, P p) :
    ∀ᶠ p in near l 0 1, ∀ j ∈ S p.1, P ((p.1, j), p.2) := by
  obtain ⟨c, hc, h⟩ := eventually_near.mp h
  exact eventually_near.mpr ⟨c, hc, (eventually_wide.mp h).mono fun _ e v hv j hj => e j hj v hv⟩

namespace Good

variable {b} (h : b.Good)
include h

private lemma points : b.points.Good := h.pull wide_fst
private lemma steps : b.steps.Good := h.pull wide_fst

lemma length : (fun i => (b.m i : ℝ)) =O[b.l] b.L 0.01 := by
  have hm : (fun i => (b.m i : ℝ)) =O[b.l] b.L b.k.tiny :=
    .of_bound' (h.route.mono fun _ r =>
      (Real.norm_of_nonneg (Nat.cast_nonneg _)).le.trans (r.short.trans (le_abs_self _)))
  exact hm.trans (by powers h)

private lemma env :
    ∃ K₁ K₂ K₃, Dim.Bounded b.I K₁ ∧ Dim.Bounded b.I K₂ ∧ Dim.Bounded b.I K₃ ∧
      ∀ᶠ a in near b.l 0 1, (b.s a.1).Local K₁ K₂ K₃ a.2 := by
  obtain ⟨K₁, h₁, i⟩ := h.ingress.air.stays
  obtain ⟨K₂, h₂, s⟩ := h.shift_air.stays
  obtain ⟨K₃, h₃, u⟩ := h.steps.uses b.step_idx
  refine ⟨_, _, _, h₁, h₂, h₃, ?_⟩
  have tp := (probe (l := b.l) (X := Ω D V)).fst.tendsto pos1
  have loc := h.points.loc_lift b.point_idx
  filter_upwards [tendsto_fst_near.eventually h.route, tp.eventually h.near_dist,
    tp.eventually i, tp.eventually h.ingress.ok, tp.eventually h.ingress.clock_bound,
    tendsto_fst_near.eventually h.pivot, h.chart_near h.fits,
    s, h.final_lift.ok, h.final_lift.clock_bound,
    spread (S := fun i => Set.Iio (b.m i + 1)) (loc.ok.and loc.clock_bound),
    spread (S := fun i => Set.Iio (b.m i)) u]
    with p r d ie io ic pv ch se ro rc lo sl
  exact ⟨r, d, ⟨io, ie, ic⟩, ⟨_, _, pv, ch, (b.chart_coord ..).symm⟩, ⟨ro, se, rc⟩,
    (fun j hj =>
      let pair := lo j (Nat.lt_succ_iff.mpr hj)
      ⟨pair.1, se, pair.2⟩), sl⟩

variable [CompleteSpace V]

/-- Perturbation data on our physical probes. All prefixes at
once (`points`, `steps` using wide filters). -/
lemma prepared : Scene.Prepared b.I b.l b.s := by
  have inv := h.steps.inverse b.step_idx
  refine ⟨h.env, ⟨pos1, ?_, ?_, ?_, (h.points.q_est b.point_idx).mov, h.steps.err b.step_idx,
    inv.1, inv.2⟩⟩
  · powers h
  · exact (h.length.mul (isBigO_refl (fun i => b.L 0.01 i * b.L (-2.99) i) _)).trans_isLittleO
      (by powers h)
  · powers h

end Good
end Book
end

/-!
## Flights

Run perturbation theory to calculate the physical endpoint.
This gives both our exact claims (passages and symmetries)
and analytic error estimates compared to the nominal endpoint.

Finally we prove the preflight contract for prediction, including a
Lipschitz estimate (a simple specialization of the probe bounds).
-/

abbrev Stage.port (w : Stage E) :=
  Arms.station w.t.S w.k w.t.p w.t.P w.t.u w.rom

namespace Scene

variable (s : Scene E V)

abbrev initial (v) := s.w.arms.start s.c s.w.port s.n s.i.2 s.out (s.y v)
abbrev finalState (v) := s.w.arms.stop s.c s.w.t.p s.n s.i.2 s.out
  ((s.y v).1, s.w.go s.c s.out s.i (s.y v))

abbrev state (v) (j) := s.w.t.p.emb s.n (s.stepInput v j)

/-- The conditions needed along the chain itself. -/
structure Log (K : D.Env) (v : V) : Prop where
  route : s.w.r.Route s.w.t s.w.rom s.c s.out s.i
  ingress : LiftOK s.I s.ingress s.ingressGauge s.g (s.fine v)
  entry : LiftOK s.I s.trail.start s.g s.g (s.source v)
  exit : LiftOK s.I s.stop⁻¹ s.g s.g (s.stepInput v s.m)
  slot (j) (hj : j < s.m) : s.UseSlot K j (s.stepInput v j)

abbrev Slots (K : D.Env) :=
  ∀ t, Slot.Good s.I K (scaleL s.n ^ (-s.w.u)) (scaleL s.n ^ s.w.u)
    (s.w.t.p.W s.n) (s.w.t.p.W s.n) (s.l.move s.out t s.n)
    (s.w.t.p.realize s.out t s.n)

private lemma step_succ (v : V) (j : ℕ) :
    s.stepInput v (j + 1) = (s.slot j).out (s.stepInput v j) := by
  simp only [stepInput, actual, Paving.chain]
  rfl

namespace Log

variable {s} {v : V} {K : D.Env} (h : s.Log K v)
include h

private lemma first : s.initial v = s.state v 0 := by
  have r := h.route.start
  have lift : LiftOK s.I (s.w.r.start s.w.t s.w.rom s.c s.out s.i) s.g s.g (s.source v) :=
    r ▸ h.entry
  change _ = s.w.t.p.emb s.n ((s.source v).1, s.lift s.trail.start (s.source v))
  rw [show s.trail.start = _ from r]
  unfold initial
  cases e : s.c with
  | steer =>
    rw [e, s.source_steer e] at lift
    rw [s.source_steer e]
    exact congrArg (fun b => s.w.t.p.emb s.n ((s.fine v).1, b))
      (lift.fullLift_mul h.ingress)
  | deliver =>
    rw [s.source_deliver e]
    rfl

omit h in
private lemma stop (x : D.Box) :
    s.w.arms.stop s.c s.w.t.p s.n s.i.2 s.out ((s.y v).1, x) =
      s.w.t.p.emb s.n ((s.source v).1, s.lift s.stop ((s.source v).1, x)) := by
  rw [s.source_fst]
  unfold Scene.stop
  cases s.c with
  | steer => rfl
  | deliver =>
    exact congrArg (fun b => s.w.t.p.emb s.n ((s.raw v).1, b))
      (fullLift_one s.I s.g ((s.raw v).1, x)).symm

private lemma last : s.finalState v = s.state v s.m := by
  rw [finalState, stop]
  refine congrArg (fun b => s.w.t.p.emb s.n ((s.source v).1, b)) ?_
  simpa only [inv_inv] using! h.exit.fullLift_inv

lemma pass (hs : s.Slots K) (hw : s.w.Ready) :
    D.Pass s.I ((s.y v).1.1.mass s.I) (scaleL s.n)⁻¹ (scaleL s.n ^ s.k.A)
      s.out (s.initial v) (s.finalState v) := by
  let := hw.strong
  rw [h.first, h.last]
  refine (Dim.Pass.iterate (a := scaleL s.n ^ s.w.u) h.route.pos.ne' (s.state v) ?_).mono ?_
  · intro j hj
    rw [state, state, s.step_succ]
    have f : (s.stepInput v j).1 = (s.raw v).1 := s.source_fst v
    have hp : Slot.Phys (s.stepInput v j).1 := by
      rw [f]
      exact ⟨inv_pos_of_pos (pow_pos zero_lt_two _), rfl⟩
    have e := ((hs (s.tag j)).point (h.slot j hj)).pass hp
    rw [f] at e
    exact e
  · have hL : 1 ≤ scaleL s.n := one_le_pow₀ one_le_two
    refine (mul_le_mul_of_nonneg_right h.route.short (Real.rpow_nonneg (by positivity) _)).trans ?_
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hL (show s.w.k.tiny + s.w.u ≤ s.w.k.A by cost)

end Log

/-- Same scene, different inputs. -/
abbrev changeInput (y' : V → D.WArgs) : Scene E V := { s with y := y' }

namespace Log

variable {s} {v : V} {K : D.Env} (h : s.Log K v)
variable (g : D.Symmetry) (hg : g.Diag) (y' : V → D.WArgs)
variable (hd : y' v = g.coords (s.y v))
include h hg hd

private lemma source_diag :
    (s.changeInput y').source v = g.vargs (s.source v) := by
  have hr : (s.changeInput y').raw v = g.vargs (s.raw v) := by
    change Arms.args s.n (y' v) = _
    rw [hd]
    exact Prod.ext (g.inputs_phys hg ..).symm rfl
  cases e : s.c with
  | steer =>
    rw [s.source_steer e, (s.changeInput y').source_steer e]
    have hf : (s.changeInput y').fine v = g.vargs (s.fine v) := by
      unfold fine
      rw [hr]
      rfl
    rw [hf]
    exact Prod.ext rfl (h.ingress.fullLift_symmetry g)
  | deliver =>
    rw [s.source_deliver e, (s.changeInput y').source_deliver e, hr]

lemma diag (hs : s.Slots K) (hy : (s.changeInput y').Log K v) :
    s.w.go s.c s.out s.i (y' v) = g.vbox (s.w.go s.c s.out s.i (s.y v)) := by
  let t := s.changeInput y'
  have line (j : ℕ) (hj : j ≤ s.m) :
      t.stepInput v j = g.vargs (s.stepInput v j) := by
    induction j with
    | zero =>
      change ((t.source v).1, s.lift s.trail.start (t.source v)) = _
      rw [h.source_diag g hg y' hd]
      exact Prod.ext rfl (h.entry.fullLift_symmetry g)
    | succ j ih =>
      have v' : Slot.Valid s.I K (scaleL s.n ^ (-s.w.u)) (s.move j)
          (g.vargs (s.stepInput v j)) := by
        rw [← ih (Nat.le_of_succ_le hj)]
        exact hy.slot j hj
      rw [t.step_succ, s.step_succ, ih (Nat.le_of_succ_le hj)]
      exact Prod.ext rfl ((hs (s.tag j)).equivariant g (h.slot j hj) v').1
  change s.lift s.stop⁻¹ (t.stepInput v s.m) = _
  rw [line s.m le_rfl]
  exact h.exit.fullLift_symmetry g

end Log
end Scene

namespace Book

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (b : Book E ι V)

abbrev endMap (i) := (b.s i).ending

abbrev nominal (i) (v) := (b.s i).lift (b.result i) (b.source i v)

private abbrev corrections :=
  Perturb.correct 1 (b.L (-2.99)) (fun i => (b.s i).q) (fun i => (b.s i).f)
    (fun i => (b.s i).B)

namespace Good

variable [CompleteSpace V] {b} (h : b.Good)
include h

private lemma size :
    AEst (Perturb.points b.l b.m) 0 1 (fun p z => b.corrections p.1 p.2 z - z)
      (fun p => b.L (-2.9) p.1) := by
  have e : (fun i => (b.m i : ℝ) * (b.L 0.01 i * b.L (-2.99) i)) =O[b.l] b.L (-2.9) :=
    (h.length.mul (isBigO_refl _ _)).trans (by powers h)
  exact h.prepared.control.correct_est.mono (e.comp_tendsto wide_fst)

private lemma returns :
    Tendsto (fun a => (a.1.1, b.corrections a.1.1 a.1.2 a.2))
      (near (Perturb.points b.l b.m) 0 1) (near b.l 0 1) := by
  have hw : b.L (-2.9) =o[b.l] (1 : ι → ℝ) := by powers h
  have top : Tendsto (Prod.fst ∘ Prod.fst) (near (Perturb.points b.l b.m)
      (fun _ => (0 : Ω D V)) 1) b.l := wide_fst.comp tendsto_fst_near
  refine tendsto_near_iff.mpr ⟨top, pos1, ?_⟩
  have d := h.size.near.isBigO.trans_isLittleO (hw.comp_tendsto top)
  simpa only [sub_add_sub_cancel] using! d.add littleO_near

/-- The perturbation corrections now express actual trajectories in terms
of nominal prefixes. Read off the pointwise validity along the corrected
paths and evaluate the resulting endpoint. -/
private lemma flight :
    ∃ K, Dim.Bounded b.I K ∧ ∀ᶠ p in near b.l 0 1,
      (b.s p.1).Log K p.2 ∧
      b.go p.1 p.2 = b.endMap p.1 (b.corrections p.1 (b.m p.1) (p.2, 0)) := by
  obtain ⟨_, _, K, _, _, hk, he⟩ := h.prepared.env
  have all := spread (S := fun i => Set.Iio (b.m i + 1))
    ((h.returns.eventually he).and h.prepared.control.readout)
  refine ⟨K, hk, ?_⟩
  filter_upwards [((probe.prodMk (.zero pos1)).tendsto pos1).eventually (he.and all)]
    with p ⟨hc, hp⟩
  obtain ⟨hl, hr⟩ := hp (b.m p.1) (Nat.lt_succ_self _)
  obtain ⟨ok, eq⟩ := hl.finish p.2 hr
  refine ⟨⟨hc.route, hc.ingress.ok, ?_, ok, ?_⟩, eq⟩
  · rw [← Scene.shift_zero]
    exact (hc.loc _ (Nat.zero_le _)).ok
  · intro j hj
    obtain ⟨hk, read⟩ := hp j (Nat.lt_succ_of_lt hj)
    rw [(b.s p.1).stepInput_eq read]
    exact hk.slot _ hj

lemma logged : ∃ K, Dim.Bounded b.I K ∧ ∀ᶠ i in b.l, (b.s i).Log K 0 := by
  obtain ⟨K, hk, he⟩ := h.flight
  exact ⟨_, hk, (tendsto_center_near pos1).eventually (he.mono fun _ => And.left)⟩

/-- The output of the physical chain after unhitching the endpoint,
compared to the nominal lift on unperturbed inputs. -/
lemma stable :
    AEst b.l 0 1 (fun i v => b.go i v - b.nominal i v) (b.L (-2.5)) := by
  have ht : Tendsto (fun i => (i, b.m i)) b.l (Perturb.points b.l b.m) :=
    fun _ he => (eventually_wide.mp he).mono fun _ e => e _ (Nat.lt_succ_self _)
  have d := h.size.reindex ht
  have er : AEst b.l 0 1 b.endMap (b.L b.u) := h.final_lift.lift
  have hh := er.mov.comp_sub (a := fun i => b.corrections i (b.m i))
    (b := fun _ x => x) probe.mov d (by powers h)
  obtain ⟨_, _, he⟩ := h.flight
  refine ((probe.prodMk (.zero pos1)).post (hh.mono (by powers h))).congr ?_
  filter_upwards [he] with p hp
  rw [hp.2]
  unfold nominal endMap Scene.ending
  rw [Scene.shift_zero]

omit [CompleteSpace V] in
lemma nominal_lift : Fly b.l b.n b.I b.u b.result b.g b.g b.source := by
  have e : b.source = fun i v => b.shift i (v, 0) :=
    funext fun i => funext fun _ => ((b.s i).shift_zero _).symm
  have f := h.final_lift
  have air := h.source_air
  have w := (probe (l := b.l) (X := V)).prodMk (.zero (F := D.Box) pos1)
  rw [e] at air ⊢
  exact ⟨h.high, b.w.u_pos, h.loss, fun i v => f.lam i _, air,
    (w.tendsto pos1).eventually f.reg, w.post f.read,
    f.yaw.comp (f := fun _ v => (v, 0)) w.mov⟩

lemma output : AEst b.l 0 1 b.go (b.L b.u) :=
  h.nominal_lift.lift.sub_in (h.stable.mono (by powers h))

end Good

variable {b}

lemma Good.bound [CompleteSpace V] (h : b.Good) :
    ∀ᶠ i in b.l, ‖b.y i 0‖ ≤ b.L 100 i ∧ ‖b.go i 0‖ ≤ b.L 100 i :=
  (tendsto_center_near pos1).eventually ((h.input.near_norm_le (by powers h)).and
    (h.output.near_norm_le (by powers h)))

/-! ## Lipschitz bound -/

section

variable {b : Book E ι D.WArgs}

lemma Anchor.lip {x} (h : b.Anchor x) (hx : b.y = fun i v => x i + b.L (-1) i • v) :
    ∀ᶠ i in b.l, ∀ y, dist (x i) y ≤ b.L (-100) i →
      dist (b.w.go b.c b.out (b.row i) (x i)) (b.w.go b.c b.out (b.row i) y) ≤
        b.L (100 - 1) i * dist (x i) y := by
  have good : b.Good := by
    apply h.small
    rw [hx]
    exact (((weight (b.L (-1))).smul probe).mono (by powers h)).congr
      (.of_forall fun _ => add_sub_cancel_left ..)
  have est : AEst b.l x (b.L (-1)) (fun i => b.w.go b.c b.out (b.row i)) (b.L b.u) := by
    apply AEst.of_rescale (by powers h)
    have hh := good.output
    unfold go at hh
    rwa [hx] at hh
  obtain ⟨d, hd, C, hC, hl⟩ := est.mov.lip
  let := h.ready.strong
  have fits : ∀ᶠ i in b.l, b.L (-100) i < d * b.L (-1) i := by rates h.high [hd]
  have mult : ∀ᶠ i in b.l, C * |b.L b.u i| / b.L (-1) i ≤ b.L (100 - 1) i := by
    rates h.high [hC]
  filter_upwards [hl, fits, mult] with i hi hf hm
  intro y hy
  have r := hy.trans_lt hf
  exact (hi _ (Metric.mem_ball_self (dist_nonneg.trans_lt r)) _ (by
    rw [Metric.mem_ball, dist_comm]; exact r)).trans
    (mul_le_mul_of_nonneg_right hm dist_nonneg)

end
end Book

/-! ## Uniform output for extended inputs -/

namespace Stage

variable {w : Stage E} {K : D.Env}

private lemma extend {c : Arm} {i x} (h : w.Point K c i x) : w.Extended K c i x :=
  ⟨x, h, by rw [dist_self]; exact Real.rpow_nonneg (by unfold scaleL; positivity) _⟩

namespace Ready

open scoped Book

variable (hw : w.Ready) (hk : Dim.Bounded w.I K) {c : Arm} (out : Side)
include hw hk

private lemma demo (l : Filter ι) (i : ι → Row D) (y : ι → D.WArgs)
    (ht : Tendsto (fun j => (i j).1) l atTop) (he : ∀ᶠ j in l, w.Extended K c (i j) (y j)) :
    Scene.Prepared w.I l (fun j => w.demo c out (i j) (y j)) ∧
    ∃ K', Dim.Bounded w.I K' ∧ ∀ᶠ j in l, (w.demo c out (i j) (y j)).Log K' 0 ∧
      ‖y j‖ ≤ scaleL (i j).1 ^ (100 : ℝ) ∧
      ‖w.go c out (i j) (y j)‖ ≤ scaleL (i j).1 ^ (100 : ℝ) := by
  obtain ⟨x, hx⟩ := Filter.skolem.mp he
  let b : Book E ι ℝ := ⟨w, c, out, l, i, fun j _ => y j, fun j => Book.pivotOf c (x j)⟩
  have h : b.Anchor x := ⟨⟨hw, ht⟩, fun _ => rfl, K, hk, hx.mono fun _ => And.left⟩
  have ha : (fun j => y j - x j) =O[l] b.L (-100) :=
    .of_bound' (hx.mono fun _ e =>
      ((dist_eq_norm ..).symm.trans (dist_comm ..)).le.trans (e.2.trans (le_abs_self _)))
  have g := h.small (.const pos1 (ha.trans (by powers h)))
  obtain ⟨_, hk', e⟩ := g.logged
  exact ⟨g.prepared, _, hk', e.and g.bound⟩

variable (c)

private lemma summary :
    ∃ K', Dim.Bounded w.I K' ∧ ∀ᶠ n in atTop,
      ∀ s x, w.Extended K c (n, s) x →
      (w.demo c out (n, s) x).Log K' 0 ∧
      ‖x‖ ≤ scaleL n ^ (100 : ℝ) ∧ ‖w.go c out (n, s) x‖ ≤ scaleL n ^ (100 : ℝ) := by
  let S (n : ℕ) : Set (Setting D × D.WArgs) := {p | w.Extended K c (n, p.1) p.2}
  obtain ⟨_, hk', h⟩ := (hw.demo hk out (wide atTop S)
    (fun p => (p.1, p.2.1)) (fun p => p.2.2) wide_fst (c := c) wide_mem).2
  exact ⟨_, hk', (eventually_wide.mp h).mono fun _ e s x => e (s, x)⟩

lemma correct :
    ∀ᶠ n in atTop, ∀ s, w.arms.Correct w.t.S w.k K c n s out w.t.p w.port := by
  obtain ⟨_, hk', e⟩ := hw.summary hk c out
  filter_upwards [e, hw.slots hk' out] with n h hs
  intro s
  constructor
  · intro x hx
    exact (h s x (extend hx)).1.pass hs hw
  · intro g hg x hx hy
    exact (h s x (extend hx)).1.diag g hg (fun _ => g.coords x) rfl hs
      (h s _ (extend hy)).1

private lemma lip :
    ∀ᶠ n in atTop, ∀ s x y, w.Point K c (n, s) x → dist x y ≤ scaleL n ^ (-100 : ℝ) →
      dist (w.go c out (n, s) x) (w.go c out (n, s) y) ≤
        scaleL n ^ (100 - 1 : ℝ) * dist x y := by
  let S (n : ℕ) : Set (Setting D × D.WArgs) := {p | w.Point K c (n, p.1) p.2}
  let x (i : ℕ × Setting D × D.WArgs) := i.2.2
  let b : Book E _ D.WArgs :=
    ⟨w, c, out, wide atTop S, fun i => (i.1, i.2.1),
      fun i v => x i + (scaleL i.1 ^ (-1 : ℝ)) • v, fun i => Book.pivotOf c (x i)⟩
  have h : b.Anchor x := ⟨⟨hw, wide_fst⟩, fun _ => rfl, K, hk, wide_mem⟩
  exact (eventually_wide.mp (h.lip rfl)).mono fun _ e s x y hx => e (s, x) hx y

lemma preflight : w.Preflight K c out := by
  obtain ⟨_, _, h⟩ := hw.summary hk c out
  exact {
    input := h.mono fun _ e s x hx => (e s x hx).2.1
    output := h.mono fun _ e s x hx => (e s x (extend hx)).2.2
    lip := hw.lip hk c out
    prepared := fun l i y ht he => (hw.demo hk out l i y ht he).1
  }

end Ready
end Stage

theorem preflight : Preflight :=
  fun _ hw _ hk c out => hw.preflight hk c out

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
