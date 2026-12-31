module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel.Torus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lining the compact core

After preparing the taper we call in the tube theorem. The result
is our actual compact evolution, extending the exterior cap. Here we

* undo the time cutoff;
* verify crudest bounds (with those for generator tests later in this file);
* track defects, including checking carefully that where the scale
  is positive even at arbitrarily low polynomial cost, there is no
  contamination from the seam beyond scri.

This first leaves changing chart (lifting the bottom), exterior seam,
and comparing to the probe for the purposes of the Exit argument. At the end of the file
we also supply lemmas for low-order testing and sparse-integral
comparison (the estimate from crossings). As documented below, the
curve-vs-tube lemma only requires a tangent tracking hypothesis on
the uncut slab; application to specific calibration curves is later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel.Package

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll PolyFamily Ultra.Auction

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## The continuation -/

def plinth : Set (V 4) :=
  {x | x 0 ∈ Ico 0 0.25 ∧ R x < 0.271}

variable [Request] [Design] [Scene] [Package]
attribute [local instance] setup

def extension : Hy (P → V 4 → Split) :=
  Classical.epsilon (α := Hy (P → V 4 → Split)) Tube.Through

variable [Tube.Continuation] [DivAPI] [SlabAPI]

theorem through : Tube.Through extension :=
  letI := ready
  Classical.epsilon_spec (α := Hy (P → V 4 → Split)) Tube.Continuation.solve

def switch [UIdx] := D.star - 1.8 * nick

def S [UIdx] (p : P) (x : V 4) : Split :=
  if x 0 < switch then J p x else extension p x

def Here (x : Hy (V 4)) : Prop := Ev (x ∈ plinth)

def Hem (x : Hy (V 4)) := Ev (x 0 < switch)
def Warp (x : Hy (V 4)) := Ev (switch ≤ x 0)

variable {x y : Hy (V 4)}

omit [Request] [Design] [Scene] [Package] [SlabAPI] [DivAPI] [Tube.Continuation] in
lemma open_at {x : V 4} (g : x ∈ plinth) (p : 0 < x 0) : ∀ᶠ y in 𝓝 x, y ∈ plinth :=
  let c : Continuous R := continuous_rad.comp continuous_sp
  (((continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds p g.1.2)).and
    (c.continuousAt.eventually (gt_mem_nhds g.2))).mono fun _ v => ⟨⟨v.1.1.le, v.1.2⟩, v.2⟩

omit [SlabAPI] [DivAPI] [Tube.Continuation] in section

lemma span : Hem x ∨ Warp x :=
  ev_or.mp (.of_forall (lt_or_ge _ _))

lemma switch_first [UIdx] : D.first < switch := by
  unfold Deck.first switch
  linarith [show 0 < nick from tick_pos]

lemma Hem.agrees (a : Hem x) : Ev (∀ᶠ y in 𝓝 x, ∀ p, S p y = J p y) :=
  a.mono fun v => ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds v)).mono fun _ t _ => ite_eq_left t

omit [Request] [Design] [Scene] [Package] in
lemma Here.slab (g : Here x) : Ev (x ∈ slab) :=
  g.mono fun v => ⟨⟨v.1.1, v.1.2.le⟩, v.2.le.trans (by norm_num)⟩

omit [Request] [Design] [Scene] [Package] in
lemma Here.loc (g : Here x) : Local x :=
  filter_all _ => ⟨¡g.slab, (¡g).2.trans (by norm_num)⟩

lemma Hem.short (a : Hem x) (g : Here x) : Ev (x ∈ D.short) :=
  filter_all _ => ⟨¡g.slab, le_trans (¡a).le (by unfold switch; linarith [show 0 < nick from tick_pos])⟩

lemma Hem.cuff (a : Hem x) (g : Here x) : Ev (x ∈ cuff) :=
  (a.short g).mono fun v => .inl v

lemma Hem.eq (a : Hem x) (p : Hy P) : Ev (S p =ᶠ[𝓝 x] J p) :=
  a.agrees.mono fun e => e.mono fun _ v => v p

lemma Warp.slab (b : Warp x) (g : Here x) : Ev (x ∈ Tube.slab) :=
  filter_all _ => ⟨switch_first.le.trans ¡b, (¡g).1.2.le⟩

end

lemma overlap : Ev (∀ x, x ∈ plinth → D.first ≤ x 0 → ∀ p, S p x = extension p x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun g => ev_imp.mpr fun t => ev_forall.mpr fun p => ?_
  rcases span (x := x) with a|b
  · have g : Here x := g
    have c : Early x := filter_all _ =>
      ⟨¡t, le_trans (¡a).le (by unfold switch; linarith [show 0 < nick from tick_pos])⟩
    let : Tube.Pick := ⟨p⟩
    filter_upwards [through.atPick.exactThrough, g.loc.wake_eq (.inr c) p, a.eq p, g, t, a] with _ f e s g t a
    have u : x ∈ Tube.known := ⟨⟨t, g.1.2.le⟩, .inr (a.le.trans (by
      change D.star - _ ≤ D.star - 1.75 * nick
      linarith [show 0 < nick from tick_pos]))⟩
    exact s.eq_of_nhds.trans (e.eq_of_nhds.symm.trans (f.matchesHistory u).symm)

  · exact b.mono fun t => ite_eq_right t.not_gt

lemma Warp.agrees (b : Warp x) (g : Here x) : Ev (∀ᶠ y in 𝓝 x, ∀ p, S p y = extension p y) := by
  filter_upwards [overlap, slab_times, b, g] with _ n t b g
  have u := switch_first.trans_le b
  filter_upwards [open_at g (t.1.trans_lt u),
    (continuous_apply 0).continuousAt.eventually (lt_mem_nhds u)] with y v w
  exact n y v w.le

lemma Warp.eq (b : Warp x) (g : Here x) (p : Hy P) : Ev (S p =ᶠ[𝓝 x] extension p) :=
  (b.agrees g).mono fun e => e.mono fun _ v => v p

lemma Here.around (g : Here x) : Ev (Around x S) := by
  rcases span (x := x) with a|b
  · exact filter_all _ => (¡(around_J (a.cuff g))).congr ¡a.agrees
  · exact filter_all _ => Around.congr (.of_forall fun y p => (¡through.family).cts p y) ¡(b.agrees g)

lemma Here.cd (g : Here x) (p : Hy P) : Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (S p) y) :=
  g.around.mono fun c => c.cd p

def curlback (u : Split × Frm Split) := u.1.raw (ofPartials u.2).da

def shade (u : Split) : Raw := hold u

def field [UIdx] (p : P) := raw (S p)

def proxy [UIdx] (p : P) := shade ∘ S p

omit [Request] [Design] [Scene] [Package] [DivAPI] [Tube.Continuation] [SlabAPI] in section

theorem shade_lin : IsLinearMap ℝ shade := by
  unfold shade hold; poly_fam

private lemma curls : Graded curlback := by
  intro X T g h
  unfold curlback; poly_fam; exact h

theorem raw_eq {u v : V 4 → Split} {x} (e : u =ᶠ[𝓝 x] v) : raw u x = raw v x := by
  unfold raw splitD
  rw [e.eq_of_nhds, show parts u x = parts v x from funext fun _ => e.pd_eq]

end

lemma Here.around_field (g : Here x) : Ev (Around x field) :=
  let d : ContDiff ℝ ∞ curlback := by poly_fam
  g.around.mono fun z => z.mono fun _ w p =>
  ((w p).prodMk (.pi fun _ => ((w p).fderiv_right (by simp)).clm_apply tendsCAt_fixed)).post d.contDiffAt

lemma Here.around_proxy (g : Here x) : Ev (Around x proxy) :=
  g.around.mono fun z => z.mono fun _ w p =>
  (w p).post (shade_lin.mk' _).toContinuousLinearMap.contDiff.contDiffAt

omit [Tube.Continuation] [DivAPI] in section

theorem recover {p : Hy P} (s : Ev (x ∈ cuff)) (e : Ev (S p =ᶠ[𝓝 x] J p)) :
    Ev (field p =ᶠ[𝓝 x] H p) :=
  filter_all _ =>
    ((¡e).eventuallyEq_nhds.and ((¡(around_J s)).cd p)).mono fun _ v =>
    (raw_eq v.1).trans (prep_raw v.2)

lemma Hem.recovers (a : Hem x) (g : Here x) (p : Hy P) :
    Ev (field p =ᶠ[𝓝 x] H p) :=
  recover (a.cuff g) (a.eq p)

lemma Hem.true (a : Hem x) (g : Here x) (p : Hy P) :
    Ev (∀ᶠ y in 𝓝 x, TrueAt (m ^ 2) (field p) y) :=
  filter_all _ =>
    ((¡(H_short (a.short g) p)).and (¡(a.recovers g p)).eventuallyEq_nhds).mono fun _ v =>
    v.1.congr v.2

end

/-! ## Lightness and cheapness -/

def diff [UIdx] (p : P) := S p - refS p

lemma Warp.diff_eq (b : Warp x) (g : Here x) (p : Hy P) :
    Ev (diff p =ᶠ[𝓝 x] extension p - light p) :=
  filter_all _ => (¡(b.eq g p)).sub (¡(g.loc.light_eq p)).symm

lemma Warp.light_diff (b : Warp x) (g : Here x) (p : Hy P) : Light (diff p) x := by
  let : Tube.Pick := ⟨p⟩
  let u : Fx Split := extension p - light p
  have w : Tube.ThroughBounds u := through.atPick.bounds
  refine Light.congr (u := u) ⟨⟨crash_ne, ?_, ?_⟩, ?_⟩ (b.diff_eq g p)
  · exact fun k => w.all.fine.mono fun t => t.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  · intro l
    refine (w.all.est l x (b.slab g)).trans ?_
    change h ^ _ ≲[loss] _
    unfold crash
    simp only [TiltAt.prod_map_const]
    aprice [hThin]
  · obtain ⟨i, v, d⟩ := w.low x (b.slab g)
    change ‖(u x).I‖ ≲[loss] h ^ _ at i
    change ‖(u x).U‖ ≲[loss] h ^ _ at v
    change ‖(u x).b‖ ≲[loss] h ^ _ at d
    change max ‖(u x).I‖ (max ‖(u x).U‖ ‖(u x).b‖) ≺ 1
    aprice [hThin, i, v, d]

lemma Here.light_diff (g : Here x) (p : Hy P) : Light (diff p) x := by
  rcases span (x := x) with a|b
  · exact (drift_light (a.cuff g) p).congr ((a.eq p).mono fun t => t.sub .rfl)
  · exact b.light_diff g p

lemma Here.tilt (g : Here x) (p : Hy P) : TiltAt loss 1 crash (S p) x :=
  ((g.light_diff p).tilt.add ((ref_tilt g.slab p).mono_rate (fun i => by unfold crash; aprice [small, hThin]))).congr
    (.of_forall ((sub_add_cancel _ _).symm.eventuallyEq))

lemma Here.jet (g : Here x) (p : Hy P) : TiltAt poly 1 1 (S p) x :=
  ((g.tilt p).mono_budget (Budget.subpow_le_poly ..)).mono_rate fun i => by
    change (h ^ 2)⁻¹ ≲[poly] 1; aprice [hThin, hHuge.same_poly]

lemma Here.field_jet (g : Here x) (p : Hy P) : AllJetAt poly 1 (field p) x :=
  TiltAt.unit_iff.mp <| curls.tilt ((g.jet p).prodMk (.pi (g.jet p).nz fun i =>
     ((g.jet p).pd i).mono (by change 1 * 1 ≲[poly] 1; rw [mul_one])))

lemma Here.proxy_jet (g : Here x) (p : Hy P) : AllJetAt poly 1 (proxy p) x :=
  TiltAt.unit_iff.mp ((g.jet p).map (shade_lin.mk' _).toContinuousLinearMap)

omit [Request] [Design] [Scene] [Package] [Tube.Continuation] [DivAPI] [SlabAPI] in
lemma shade_of (u : Raw) : shade u.toSplit = u := by rfl

lemma Here.proxy_near (g : Here x) (p : Hy P) {z : V 4} (n : Near (𝓝 z) x) :
    Near (𝓝 (b.W z)) (proxy p x) :=
  (f_near p g.slab n).trans_dist (near_zero_iff.mpr (by
    simp only [dist_eq_norm']
    exact (g.light_diff p).low))

omit [Tube.Continuation] [DivAPI] [SlabAPI] in
theorem field_cof [UIdx] (p : P) (x : V 4) : (field p x).cof = (proxy p x).cof :=
  Split.raw_cof ..

lemma Here.fine (g : Here x) (p : Hy P) : Ev (FineAt (field p) x) := by
  obtain ⟨z, s, n⟩ := SlabAPI.compact_slab.exists_near g.slab
  have c := (g.proxy_near p n).map_nhds cof_c.continuousAt
  have t : Ev (Thread (proxy p x).cof 0) := c.tendsto (thread_open.mem_nhds (W_true s).thread)
  exact filter_all _ =>
    ⟨((¡g.around_field).cd p).self_of_nhds, (field_cof ..).symm ▸ ¡t⟩

/-! ## Unsplit equation residual -/

omit [Tube.Continuation] [DivAPI] [SlabAPI] in section

theorem soot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Fx E} {s : Hy (Set (V 4))}
    (a : Tube.Negl s u) (t : Ev (x ∈ s)) (cd : Ev (ContDiffAt ℝ ∞ u x)) : Ash u x := by
  refine fun n => ⟨crash_ne, fun _ => cd.mono fun c => c.of_le (WithTop.coe_le_coe.mpr le_top), fun l => ?_⟩
  refine (a l _ t (n : ℝ)).trans ?_
  change h ^ (_ : ℝ) ≲[loss] _
  unfold crash
  simp only [TiltAt.prod_map_const, Real.rpow_natCast]
  aprice [hThin]

theorem minute {E : Type} [Norm E] {e : Hy E} (t : Tube.Tiny e) :
    ‖e‖ ≺[poly] 1 := by
  refine hHuge.strict_poly_iff.mpr fun d sd => ?_
  obtain ⟨r, er⟩ := std_zero_iff.mp sd
  have b : ‖e‖ ≲[loss] h ^ (r + 1) := t _
  have u : Ev (h⁻¹ ^ r * |‖e‖| < |1|) := by aprice [hThin, b]
  exact filter_all _ => by rw [¡er]; exact ¡u

end

-- Capture a parameter as the selected family. Keeps some comparisons
-- of fields by definitional equality from unfolding too far.

omit [Tube.Continuation] [SlabAPI] [DivAPI] in
private lemma at_pick (W : Hy P → Prop) (h : ∀ [Tube.Pick], W (@Tube.Pick.param _ _)) (p : Hy P) : W (@p) :=
  @h ⟨p⟩

lemma Here.t_ash (g : Here x) (p : Hy P) : Ash (Tube.T (S p)) x := by
  rcases span (x := x) with a|b
  · exact (T_ash (a.cuff g) p).congr ((a.eq p).mono fun v => T_congr v)
  · have r := at_pick (fun p => Tube.Negl Tube.slab (Tube.T (extension p) - tollgate p))
      through.atPick.residual (@p)
    have a : Ash (Tube.T (extension p) - tollgate p) x :=
      soot r (b.slab g)
        (filter_all _ =>
          ((T_family ¡through.family).cts p _).contDiffAt.sub ((¡tollgate_family).cts p _).contDiffAt)
    exact (a.add (target_ash g.loc p)).congr ((b.eq g p).mono fun e =>
      (T_congr e).trans ((sub_add_cancel _ _).symm.eventuallyEq))

lemma Here.uns_ash (g : Here x) (p : Hy P) : Ash (uns (field p)) x :=
  (g.t_ash p).uns (g.tilt p) (g.cd p)

lemma Here.uns_tiny (g : Here x) (p : Hy P) : ‖unsplitAt (field p) x 0‖ ≺[poly] 1 :=
  minute (tiny (g.uns_ash p) [])

/-! ## Protected side

Agreement with known history: exact through the outer zone, and
accurate up to negligible errors even in a broader strip. In
particular we can read off the true scale in this strip.
-/

def Shelled (x : Hy (V 4)) : Prop :=
  Ev (x ∈ slab ∧ D.side x ≤ 6)

namespace Shelled

omit [Tube.Continuation] [DivAPI] in section

lemma low (s : Shelled x) : Low x := low_side s

lemma early (s : Shelled x) : Ev (x ∈ D.early) :=
  s.low.fore.mono fun u => load.early u

lemma J_scale (s : Shelled x) (p : Hy P) : Ev ((J p x).I.Ω = D.defining x) :=
  filter_all _ => by
    change (H p x).I.Ω = _
    rw [(¡(s.low.H p)).eq_of_nhds]
    exact ((¡load.fine).self_of_nhdsSet x ¡s.low.fore).2

end

end Shelled

lemma Here.side_eq (g : Here x) (u : Ev (D.side x < 1)) (p : Hy P) :
    Ev (S p =ᶠ[𝓝 x] J p) := by
  rcases span (x := x) with a|b
  · exact a.eq p
  · let : Tube.Pick := ⟨p⟩
    have v := g.loc.bank.mpr (u.mono fun t => t.le.trans (by norm_num))
    filter_upwards [g.loc.wake_eq (.inl v) p, b.eq g p, g, b, u, g.loc.coast_eq, through.atPick.exactThrough]
      with _ w e g b u c t
    refine e.trans (EventuallyEq.trans ?_ w)
    have n : coast x < 1 := by rw [c.eq_of_nhds]; exact u
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (Ioo_mem_nhds (switch_first.trans_le b) g.1.2),
       coast_Fine.cd.continuous.continuousAt.eventually (gt_mem_nhds n)]

    exact fun _ h i => t.matchesHistory ⟨⟨h.1.le, h.2.le⟩, .inl i.le⟩

lemma Here.wide (g : Here x) (u : Ev (D.side x ≤ 4)) (p : Hy P) :
    ‖S p x - J p x‖ ≺[poly] 1 := by
  rcases span (x := x) with a|b
  · have e := (a.eq p).mono fun v => v.eq_of_nhds
    have z : Ev (‖S p x - J p x‖=0) := filter_all _ => by rw [¡e, sub_self, norm_zero]
    aprice [z]
  · have v := g.loc.bank.mpr (u.mono fun t => t.trans (by norm_num))
    have m := at_pick (fun p => ‖extension p x - wake p x‖ ≺[poly] 1) (by
      intro k
      have t : Ev (x ∈ Tube.sector 4 1.25) :=
        filter_all _ => ⟨¡(b.slab g), .inl ((¡g.loc.coast_eq).eq_of_nhds.trans_le ¡u)⟩
      exact minute (through.atPick.agrees [] x t)) (@p)
    have z : Ev (‖S p x - J p x‖=‖extension p x - wake p x‖) :=
      filter_all _ => by rw [(¡(b.eq g p)).eq_of_nhds, (¡(g.loc.wake_eq (.inl v) p)).eq_of_nhds]
    exact fun h => m (h.trans (poly.of_bound (.of_ev_eq z)))

def sun [UIdx] (p : P) (x : V 4) := (field p x).I.Ω

lemma Here.sun_wide (g : Here x) (u : Ev (D.side x ≤ 4)) (p : Hy P) :
    sun p x - D.defining x ≺[poly] 1 := by
  have s : Shelled x := g.slab.and (u.mono fun w => w.trans (by norm_num))
  have e : Ev (|sun p x - D.defining x| ≤‖S p x - J p x‖) :=
    filter_all _ => by
      rw [← ¡(s.J_scale p)]
      exact (le_max_left _ _).trans (le_max_left _ _)
  aprice [e, g.wide u p]

/-! ## Scale is truly positive only in the physical part

If a point of the past cone has nontrivial residual target,
it must be in the protected side and its flat-model scale can't be
robustly positive. We show this puts even the vertex in the broader
strip, and rules out robust positivity there too.
-/

def Day (y : Hy ℝ) : Prop :=
  Ev (0 < y) ∧ 1 ≲[poly] y

namespace Day

omit [Package] [Tube.Continuation] [DivAPI] [SlabAPI] in section

lemma mono {x y : Hy ℝ} (a : Day x) (e : Ev (x ≤ y)) : Day y :=
  ⟨filter_all _ => (¡a.1).trans_le ¡e, by aprice [a.1, a.2, e]⟩

lemma half {x : Hy ℝ} (a : Day x) : Day (x / 2) :=
  ⟨a.1.mono fun v => half_pos v, by aprice [a.1, a.2]⟩

lemma shift {x y : Hy ℝ} (a : Day x) (e : x - y ≺[poly] 1) : Day y :=
  a.half.mono (by
    have c : Ev (x - y < x / 2) := by aprice [a.1, a.2, e]
    exact c.mono fun t => by linarith)

end
end Day

omit [Tube.Continuation] [DivAPI] in section

lemma Shelled.omega (s : Shelled x) (d : Day (D.q x)) : Day (D.omg x) :=
  d.half.half.mono (filter_all _ => by
    have l := (load.good.geometry.early ¡s.early).p.1
    rw [show D.omg x = 2 * D.p x * D.q x by unfold Deck.omg Deck.p Deck.q; ring]
    linarith [mul_le_mul_of_nonneg_right l.le (¡d.1).le])

lemma Shelled.robust (s : Shelled x) (d : Day (D.defining x)) : Day (D.q x) := by
  have o : Day (D.omg x) := by
    by_cases u : Ev (D.omg x ≤ 0.01)
    · exact d.mono (filter_all _ => by rw [Deck.defining, load.good.geometry.factor_small ¡u, one_mul])
    · have a : Day 0.01 := ⟨.of_forall (by norm_num), by aprice []⟩
      exact a.mono ((ev_not.mpr u).mono fun v => le_of_not_ge v)
  exact o.mono (filter_all _ => by
    have l := (load.good.geometry.early ¡s.early).p
    apply le_of_mul_le_mul_left _ (show 0 < 2 * D.p x by linarith [l.1])
    rw [show 2 * D.p x * D.q x = D.omg x by unfold Deck.omg Deck.p Deck.q; ring]
    exact mul_le_of_le_one_left (¡o.1).le (by linarith [l.2]))

section
variable {x y : V 4}

omit [Request] [Design] [Scene] [Package] [SlabAPI] in
lemma cone_rad (c : ‖sp x - sp y‖ ≤ 0.0005 * (x 0 - y 0)) :
    |R x - R y| ≤ 0.001 * (x 0 - y 0) := by
  refine (abs_rad_sub_rad_le ..).trans ((rad_le _).trans ?_)
  have : √(↑(3 : ℕ)) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans ?_
  linarith

omit [Request] [Design] [Scene] [Package] [SlabAPI] in
private lemma graph (a : ℝ) {d : ℝ} (u : 0 ≤ d) (b : R x ≤ R y + d) :
    √(R x ^ 2 + a ^ 2) ≤ √(R y ^ 2 + a ^ 2) + d := by
  have l : R y ≤ √(R y ^ 2 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a])
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  linarith [Real.sq_sqrt (show 0 ≤ R y ^ 2 + a ^ 2 by positivity),
    mul_le_mul_of_nonneg_right l u, pow_le_pow_left₀ (show 0 ≤ R x from rad_nonneg _) b 2]

lemma cone_q (s : y ∈ slab) (c : ‖sp x - sp y‖ ≤ 0.0005 * (x 0 - y 0)) :
    D.q x ≤ D.q y := by
  let d := 0.001 * (x 0 - y 0)
  have r := cone_rad c
  have u : 0 ≤ d := (abs_nonneg _).trans r
  have b : R x ≤ R y + d := by unfold d; linarith [(abs_le.mp r).2]

  have t : 0.6 * (x 0 - y 0) ≤ D.lapse (R x) * (x 0 - y 0) :=
    mul_le_mul_of_nonneg_right (load.good.geometry.lapse _).1.le (by unfold d at u; linarith)
  have l := mul_le_mul_of_nonneg_right (graph D.a u b)
     (show 0 ≤ 1 - 4 * y 0 by linarith [s.1.2])
  have h := mul_le_mul_of_nonneg_right (graph D.ε u b) s.1.1
  have i : R y ≤ R x + d := by unfold d; linarith [(abs_le.mp r).1]
  unfold Deck.q Deck.T
  unfold d at u l h i
  unfold Deck.lapse Deck.top Deck.bottom at t ⊢
  linarith only [t, l, h, i, u]

lemma cone_strip (g : x ∈ slab) (j : y ∈ slab) (c : ‖sp x - sp y‖ ≤ 0.0005 * (x 0 - y 0))
    (u : D.side y ≤ 2) (v : D.q y ≤ 0.0001) :
    D.side x ≤ 4 := by
  have a := ((load.good.geometry.base_slab x).mp g).1.2
  have b : R x ≤ √(R x ^ 2 + D.ε ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg D.ε])
  have s := (load.good.geometry.side_le (show (2 : ℝ) ∈ Icc 0 6 by constructor <;> norm_num) y).mp u
  apply (load.good.geometry.side_le (show (4 : ℝ) ∈ Icc 0 6 by constructor <;> norm_num) x).mpr
  unfold Deck.gate Deck.phase at s ⊢
  unfold Deck.q at v
  unfold Deck.top at a
  linarith [load.good.eps.2, (abs_le.mp (cone_rad c)).1, g.1.2, j.1.1]

end

lemma Here.cone (g : Here x) (c : Ev (y ∈ Tube.pastCone x)) : Local y :=
  filter_all _ => by
    obtain ⟨t, r⟩ := ¡c
    have a : 0 ≤ y 0 := (¡slab_times).1.trans t.1
    have b : R y < 0.272 := by linarith [(abs_le.mp (cone_rad r)).1, (¡g).2, (¡g).1.2]
    exact ⟨⟨⟨a, t.2⟩, b.le.trans (by norm_num)⟩, b⟩

end

variable {p : Hy P}

lemma Here.cone_day (g : Here x) (c : Ev (y ∈ Tube.pastCone x)) (d : Day (sun p x))
    (u : Ev (D.side y ≤ 2)) : Day (D.q y) := by
  have j := (g.cone c).left
  by_cases v : Ev (D.q y ≤ 0.0001)
  · have a : Ev (D.side x ≤ 4) := filter_all _ => cone_strip ¡g.slab ¡j (¡c).2 ¡u ¡v
    have s : Shelled x := g.slab.and (a.mono fun t => t.trans (by norm_num))
    exact (s.robust (d.shift (g.sun_wide a p))).mono (filter_all _ => cone_q ¡j (¡c).2)
  · have t : Day 0.0001 := ⟨.of_forall (by norm_num), by aprice []⟩
    exact t.mono ((ev_not.mpr v).mono fun h => le_of_not_ge h)

def Lit (x : Hy (V 4)) (p : Hy P) := Ev (∀ y ∈ Tube.pastCone x, tollgate p y = 0)

lemma Here.lit (g : Here x) (d : Day (sun p x)) : Lit x p := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun c => ?_
  have l := g.cone c
  by_cases u : Ev (D.side y ≤ 2)
  · have s : Shelled y := l.left.and (u.mono fun t => t.trans (by norm_num))
    have v := s.omega (g.cone_day c d u)
    have b := l.bank.mpr (u.mono fun t => t.trans (by norm_num))
    exact filter_all _ => by
      rw [tollgate, (¡(l.wakeT (.inl b) p)).eq_of_nhds,
        (¡(T_side s p v.1 v.2)).eq_of_nhds, Pi.zero_apply, smul_zero]

  · have b : Ev (2 ≤ coast y) := filter_all _ => by
      rw [(¡l.coast_eq).eq_of_nhds]
      exact le_of_not_ge ¡(ev_not.mpr u)
    exact (radar_off b p).mono fun e => e.eq_of_nhds

lemma Here.uns_exact (g : Here x) (l : Lit x p) : Ev (unsplitAt (field p) x 0 = 0) := by
  rcases span (x := x) with a|b
  · exact (a.true g p).mono fun t => t.self_of_nhds.exact.eqn
  · let : Tube.Pick := ⟨p⟩
    have u : Ev (Tube.T (extension p) x = 0) := filter_all _ =>
      (¡through.atPick.exactThrough).vacuum _ ¡(b.slab g) ¡l
    exact filter_all _ => by
      rw [field, ← show uns (raw (S p)) x = unsplitAt _ _ _ from rfl,
        T_uns (¡(g.cd p)).self_of_nhds, (T_congr ¡(b.eq g p)).eq_of_nhds, ¡u]
      simp [fromT, toDiv_zero, toUnsplit_zero]

/-! ## Parallel norm

The tractor norm propagates by the first equation. In the exact case
we use a vertical segment on which we have just proved exactness of
the equation. In general, cheap coefficients times negligible residuals
still give negligible variation.
-/

omit [Request] [Design] [Scene] [Package] [Tube.Continuation] [SlabAPI] [DivAPI] in section
open scoped VRing

def bar (u : V 4 → Raw) (x : V 4) := (u x).I.dot (u x).I

private def dotL : Tcr →L[ℝ] Tcr →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
   (LinearMap.mk₂ ℝ Tcr.dot (by intros; vring) (by intros; vring) (by intros; vring) (by intros; vring)))

private lemma par_eq (a : TAlg) (i j : Tcr) :
    2 * dotL i (j + a.act i) = dotL i j + dotL j i := by
  change 2 * i.dot _ = i.dot j + j.dot i
  vring

def motion (u : V 4 → Raw) (x : V 4) :=
  2 * (u x).I.dot ((unsplitAt u x 0).1 0)

lemma moves {u : V 4 → Raw} {t : ℝ} {y : V 3} (c : ContDiffAt ℝ ∞ u (tx t y)) :
    HasDerivAt (fun s => bar u (tx s y)) (motion u (tx t y)) t := by
  let i := fun x => (u x).I
  have d := hasDerivAt_tx_left (f := i) (c.fst.differentiableAt (by decide))
  rw [show motion u (tx t y) = _ from par_eq ((u (tx t y)).A 0) (i (tx t y)) (pd 0 i (tx t y))]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := dotL) (fun _ => d) (fun _ => d)

lemma bar_moves {u : V 4 → Raw} {x : V 4} (n : 0 ≤ x 0)
     (c : ∀ t ∈ Icc 0 (x 0), ContDiffAt ℝ ∞ u (tx t (sp x))) :
    ∃ t ∈ Icc 0 (x 0), bar u x = bar u (tx 0 (sp x)) + motion u (tx t (sp x)) * x 0 := by
  rcases n.eq_or_lt with e|l
  · exact ⟨0, ⟨le_rfl, n⟩, by rw [e, tx_sp, ← e, mul_zero, add_zero]⟩
  obtain ⟨t, h, k⟩ := exists_hasDerivAt_eq_slope
    (fun z => bar u (tx z (sp x))) (fun z => motion u (tx z (sp x))) l
    (fun z m => (moves (c z m)).continuousAt.continuousWithinAt)
    (fun z m => moves (c z (Ioo_subset_Icc_self m)))
  rw [tx_sp, sub_zero, eq_div_iff l.ne'] at k
  exact ⟨t, Ioo_subset_Icc_self h, by rw [k, add_sub_cancel]⟩

end

omit [Request] [Design] [Scene] [Package] [Tube.Continuation] [SlabAPI] [DivAPI] in
lemma Here.down (g : Here x) {t : Hy ℝ} (m : Ev (t ∈ Icc 0 (x 0))) : Here (tx t (sp x)) :=
  filter_all _ => by
    have r : R (tx t (sp x)) = R x := by rw [R, sp_tx, R]
    exact ⟨⟨(¡m).1, (¡m).2.trans_lt (¡g).1.2⟩, r.trans_lt (¡g).2⟩

lemma Here.read (g : Here x) (p : Hy P) :
    Ev (∃ t : ℝ, t ∈ Icc 0 (x 0) ∧ bar (field p) x = m ^ 2 + motion (field p) (tx t (sp x)) * x 0) := by
  have c : Ev (∀ t ∈ Icc 0 (x 0), ContDiffAt ℝ ∞ (field p) (tx t (sp x))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun m => ((g.down m).fine p).mono fun f => f.cd
  have a : Hem (tx 0 (sp x)) := filter_all _ => by
    exact (¡slab_times).1.trans_lt switch_first
  have z := a.true (g.down (g.mono fun t => ⟨le_rfl, t.1.1⟩)) p
  exact (filter_all _ => by
    obtain ⟨t, i, e⟩ := bar_moves (¡g).1.1 ¡c
    exact ⟨t, i, by rw [e, bar, (¡z).self_of_nhds.exact.normEq]⟩)

lemma Here.motion_tiny (g : Here x) (p : Hy P) : motion (field p) x ≺[poly] 1 := by
  have e : Ev (|motion (field p) x| ≤
     2 * (‖dotL‖*jnorm 0 (field p) x*‖unsplitAt (field p) x 0‖)) := by
   refine .of_forall ?_
   intro
   rw [motion, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
   refine mul_le_mul_of_nonneg_left ((dotL.le_opNorm₂ _ _).trans ?_) (by norm_num)
   have l : ‖(field p x).I‖ ≤ jnorm 0 (field p) x :=
      le_trans (le_max_left ..) (norm_le_jnorm 0 (field p) x)
   exact mul_le_mul (mul_le_mul_of_nonneg_left l (norm_nonneg dotL))
     ((norm_le_pi_norm _ _).trans (le_max_left _ _))
     (norm_nonneg _) (mul_nonneg (norm_nonneg dotL) ((norm_nonneg _).trans l))
  aprice [e, (g.field_jet p 0).bound, g.uns_tiny p]

lemma Here.bar_tiny [Sparse] (g : Here x) (p : Hy P) : bar (field p) x ≺[poly] 1 := by
  obtain ⟨t, e⟩ := ev_exists.mp (g.read p)
  have v : Ev (0 ≤ x 0 ∧ x 0 < 0.25) := g.mono fun t => t.1
  have mt : Tube.Tiny (m ^ 2) := by
    intro r
    obtain ⟨n, o⟩ := exists_nat_gt r
    refine Tube.Size.mono ?_ o.le
    change ‖m ^ 2‖ ≲[loss] h ^ (n : ℝ)
    rw [show (fun [UIdx] => h ^ (n : ℝ)) = (fun [UIdx] => h ^ n) from by simp]
    aprice [Lambda n]
  aprice [minute mt, e.right, (g.down e.left).motion_tiny p, v]

omit [Tube.Continuation] [SlabAPI] [DivAPI] in
lemma Lit.down (l : Lit x p) {t : Hy ℝ} (i : Ev (t ∈ Icc 0 (x 0))) :
    Lit (tx t (sp x)) p := by
  unfold Lit
  filter_upwards [l, i] with _ a b y c
  refine a y ⟨c.1, ?_⟩
  have d := c.2
  rw [sp_tx, tx_zero] at d
  linarith [b.2]

lemma Here.motion_zero (g : Here x) (l : Lit x p) : Ev (motion (field p) x = 0) :=
  (g.uns_exact l).mono fun e => by
    rw [motion, e]
    change 2 * dotL _ 0 = _
    rw [map_zero, mul_zero]

lemma Here.true (g : Here x) (d : Day (sun p x)) : Ev (TrueAt (m ^ 2) (field p) x) := by
  obtain ⟨t, e⟩ := ev_exists.mp (g.read p)
  have l := g.lit d
  filter_upwards [g.fine p, g.uns_exact l, e, (g.down e.left).motion_zero (l.down e.left)]
     with _ f u e z
  refine ⟨f, f.thread.det, ?_, u⟩
  change bar _ _ = _
  rw [e.2, z, zero_mul, add_zero]

lemma Here.vacuum (g : Here x) (d : Day (sun p x)) : Ev (∀ᶠ y in 𝓝 x, TrueAt (m ^ 2) (field p) y) := by
  rcases span (x := x) with a|b
  · exact a.true g p
  have t : Ev (∀ y ∈ plinth, sun p x / 2 ≤ sun p y → TrueAt (m ^ 2) (field p) y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun (j : Here y) => ev_imp.mpr fun e => j.true (d.half.mono e)
  filter_upwards [g, b, slab_times, g.fine p, d.1, t] with _ g b k f d t
  have c : ContinuousAt (sun p) x := f.cd.continuousAt.fst.fst
  filter_upwards [open_at g ((k.1.trans_lt switch_first).trans_le b), c.eventually (lt_mem_nhds (half_lt_self d))]
     with y a w
  exact t y a w.le

/-! ## Low-order tests

At late times, for comparison with the probe, we needn't resolve
anything within the narrowest tube. We have a coarse estimate on
the mild connection to one derivative, and on all slots
undifferentiated. Outside two tubes of width `h^.001`, we have
a substantial gain on two derivatives of everything.
-/

def spike [UIdx] := h ^ (0.001 : ℝ)

/-- Longitudes in a fixed window suffice. -/
def whisker [UIdx] : Set (V 4) :=
  {z ∈ D.mast radius | |z 1| ≤4 ∧ ‖Tube.transverse z‖ ≤ spike}

def Miss [UIdx] (p : P) (x : V 4) : Prop :=
  ∀ s, ∀ z ∈ whisker, F p s z ≠ x

omit [Tube.Continuation] [DivAPI] in section

omit [SlabAPI] [Package] in
lemma pin : Ev (0 < spike) ∧ spike ≺[loss] 1 := by
  unfold spike
  exact ⟨.of_forall (Real.rpow_pos_of_pos h_pos _), by aprice [hThin]⟩

omit [SlabAPI] in
lemma pin_radius : Ev (spike < radius) := by aprice [pin, optics.radius.1]

omit [SlabAPI] in
lemma away [Tube.Pick] (g : Here x) (b : Warp x) (m : Ev (Miss Tube.param x)) :
    Ev (Tube.Away 0.001 x) := by
  filter_upwards [pin_radius, g, b.slab g, optics.pair, m] with _ l g t a m s
  rintro ⟨z, r, k, e⟩
  have c := (a Tube.param).chart s
  obtain ⟨n, q⟩ := (existsUnique_add_zsmul_mem_Ico
      (show 0 < 2 * Real.pi by positivity) (z 1) (-4)).exists
  let y := z + Tube.deck n
  have d : Tube.transverse y = Tube.transverse z := by
    ext i
    fin_cases i <;> simp [Tube.transverse, sp, y, Tube.deck]
  have w : ‖Tube.transverse y‖ < spike := by rw [d]; exact r
  have u : y ∈ Tube.disc radius := w.trans l
  have k' : x = F Tube.param s y := by
    apply lat_unique k
    · rw [c.turn]; exact e
    · have v := le_trans (norm_le_rad _) g.2.le
      linarith [c.bound u]
  rw [k', Tube.slab, Tube.slabTo, mem_ofPred_eq, c.time] at t
  refine m s y ⟨mast t u, ?_, w.le⟩ k'.symm
  simp [y, Tube.deck]
  rw [zsmul_eq_mul] at q
  rw [mul_comm (2 * Real.pi)]
  exact abs_le.mpr ⟨q.1, by linarith [q.2, Real.pi_le_four]⟩

omit [SlabAPI] in
lemma side_miss (u : Ev (D.side x < 6)) (p : Hy P) : Ev (Miss p x) := by
  filter_upwards [optics.pair, u] with _ a b s z r e
  exact b.not_ge (e ▸ ((a p).chart s).side r.1)

end

def shuffle [UIdx] (p : P) := S p - Raw.toSplit ∘ probe p

def win [UIdx] := h ^ (0.05 : ℝ)

omit [Package] [SlabAPI] [Tube.Continuation] [DivAPI] in
theorem profit : Ev (0 < win) ∧ win ≺[loss] 1 := by
  unfold win
  exact ⟨.of_forall (Real.rpow_pos_of_pos h_pos _), by aprice [hThin]⟩

omit [SlabAPI] [Tube.Continuation] [DivAPI] in
lemma Here.small_shuffle (g : Here x) (p : Hy P) :
    JetAt loss 2 win (shuffle p - diff p) x := by
  have u := sortie.tilt_f p x g.slab
  refine (((u.jet (q := nick⁻¹) (fun _ => .refl _) (by aprice [small]) 2).mono ?_).map
     (promote_lin.mk' _).toContinuousLinearMap).congr ?_
  · unfold nick peelPower win
    aprice [hThin]
  · exact .of_forall (.of_forall fun y => by
      change (S p y - Raw.toSplit _) - (S p y - Raw.toSplit _) = Raw.toSplit (f p y - probe p y)
      rw [sub_sub_sub_cancel_left, promote_lin.map_sub])

lemma Here.coarse (g : Here x) (p : Hy P) :
    JetAt loss 0 1 (shuffle p) x := by
  have q : JetAt loss 0 1 (diff p) x :=
    ((g.light_diff p).tilt.jet (q := (h ^ 2)⁻¹) (fun _ => .refl _) (by aprice [hThin]) 0).mono
       (by rw [show (fun [UIdx] => 1 * ((h ^ 2)⁻¹) ^ 0) = fun [UIdx] => 1 from by simp])
  exact ((((g.small_shuffle p).mono (by aprice [profit])).of_le
    (.of_forall (by intro; decide))).add q).congr (.of_forall (sub_add_cancel _ _).symm.eventuallyEq)

lemma Here.precise (g : Here x) (b : Warp x) (m : Ev (Miss p x)) :
    JetAt loss 2 win (shuffle p) x := by
  let : Tube.Pick := ⟨p⟩
  let u : Fx Split := extension p - light p
  have w : Tube.ThroughBounds u := through.atPick.bounds
  have d : JetAt loss 2 win u x := by
    refine JetAt.of_std_pds (k := 2) (w.all.fine.mono fun c => c.cd.contDiffAt.of_le (by decide)) fun l i => ?_
    refine (w.away l x ((b.slab g).and (away g b m))).mono ?_
    have : (l.length : ℝ) ≤ 2 := by exact_mod_cast i
    linarith
  exact ((g.small_shuffle p).add (d.congr (b.diff_eq g p))).congr
    (.of_forall (sub_add_cancel _ _).symm.eventuallyEq)

omit [Request] [Design] [Scene] [Package] [SlabAPI] [Tube.Continuation] [DivAPI] in
lemma lin_U : IsLinearMap ℝ Split.U := by poly_fam

lemma Here.coarse_U (g : Here x) (b : Warp x) (p : Hy P) :
    JetAt loss 1 1 (Split.U ∘ shuffle p) x := by
  let : Tube.Pick := ⟨p⟩
  let u : Fx Split := extension p - light p
  have w : Tube.ThroughBounds u := through.atPick.bounds
  have y := b.slab g
  let L := (lin_U.mk' _).toContinuousLinearMap
  have cd := w.all.fine
  have d : JetAt loss 1 1 (L ∘ u) x := by
    refine JetAt.of_std_pds (k := 1)
      (cd.mono fun c => (L.contDiff.comp c.cd).contDiffAt.of_le (by decide)) fun l i => ?_
    suffices t : Tube.Size 0 (pds l (L ∘ u) x) by
      simp only [Tube.Size, Real.rpow_zero] at t
      exact t
    match l with
    | [] => exact (w.low _ y).2.1.mono (by norm_num)
    | [j] =>
      refine Tube.Size.congr (w.first x j y).2 ?_
      exact cd.mono fun c => by
        rw [pds_cons, pds_nil, pd_comp L.differentiableAt (c.cd.differentiable (by simp) x), L.fderiv]
        rfl
    | _ :: _ :: _ => simp at i
  have a : JetAt loss 1 1 (shuffle p - diff p) x :=
    ((g.small_shuffle p).mono (by aprice [profit])).of_le (.of_forall (by intro; decide))
  exact ((a.map L).add d).congr ((b.diff_eq g p).mono fun e => e.mono fun y h => by
    change L (shuffle p y) = L (shuffle p y - diff p y) + L ((extension p - light p) y)
    rw [map_sub, h, sub_add_cancel])

/-! ## Tests along a crossing

We isolate the estimate behind integrating through a tube: intersections
of an almost-calibration curve and a tube are confined to a bounded
number of short intervals. The blowup argument takes two nearby
intersections. If their separation is large relative to the tube width,
the ordinary limit gives forbidden tangency.
-/

omit [Tube.Continuation] [SlabAPI] [DivAPI] in section

abbrev Path := ℝ → V 4
abbrev Spot := ℝ × V 4
abbrev Map := V 4 →L[ℝ] V 4

omit [Request] [Design] [Scene] [Package] in section

open AffineMap in
lemma twine_mean {g : V 4 → V 4} {q : Path} {a b : Spot}
     (dg : ∀ z ∈ segment ℝ a.2 b.2, DifferentiableAt ℝ g z)
     (dq : ∀ t ∈ segment ℝ a.1 b.1, DifferentiableAt ℝ q t)
     (ha : g a.2 = q a.1) (hb : g b.2 = q b.1) (i : Fin 4) (r : ℝ) :
    ∃ t z, t ∈ segment ℝ a.1 b.1 ∧ z ∈ segment ℝ a.2 b.2 ∧
      fderiv ℝ g z (r • (b.2 - a.2)) i = ((r • (b.1 - a.1)) • deriv q t) i := by
  let u (s : ℝ) := lineMap a.1 b.1 s
  let v (s : ℝ) := lineMap a.2 b.2 s
  let h (s : ℝ) := (g (v s) - q (u s)) i
  let d (s : ℝ) := (fderiv ℝ g (v s) (b.2 - a.2) - (b.1 - a.1) • deriv q (u s)) i

  have H (s : ℝ) (l : s ∈ Icc 0 1) : HasDerivAt h (d s) s :=
    hasDerivAt_pi.mp
      (((dg _ (lineMap_mem_segment _ _ _ l)).hasFDerivAt.comp_hasDerivAt s hasDerivAt_lineMap).sub
       ((dq _ (lineMap_mem_segment _ _ _ l)).hasDerivAt.scomp s hasDerivAt_lineMap)) i
  obtain ⟨s, w, e⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun s m => (H s m).continuousAt.continuousWithinAt)
    (by simp [h, u, v, ha, hb]) (fun s m => H s (Ioo_subset_Icc_self m))
  have l := Ioo_subset_Icc_self w
  refine ⟨u s, v s, lineMap_mem_segment _ _ _ l, lineMap_mem_segment _ _ _ l, ?_⟩
  unfold d at e
  rw [Pi.sub_apply, sub_eq_zero] at e
  rw [map_smul, smul_assoc, Pi.smul_apply, e]
  rfl

lemma twine_std {g : Fx (V 4)} {q : Hy Path} {a b : Hy Spot} {L : Map} {v : V 4} {e : Spot} {r : Hy ℝ}
    (dg : ∀ z : Hy (V 4), Ev (z ∈ segment ℝ a.2 b.2) →
      Ev (DifferentiableAt ℝ g z) ∧ Near (𝓝 L) (fderiv ℝ g z))
    (dq : ∀ t : Hy ℝ, Ev (t ∈ segment ℝ a.1 b.1) →
      Ev (DifferentiableAt ℝ q t) ∧ Near (𝓝 v) (deriv q t))
    (ha : Ev (g a.2 = q a.1)) (hb : Ev (g b.2 = q b.1))
    (n : Near (𝓝 e) (r • (b - a))) :
    L e.2 = e.1 • v := by
  ext i

  have G : Ev (∀ z ∈ segment ℝ a.2 b.2, DifferentiableAt ℝ g z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun m => (dg z m).1
  have Q : Ev (∀ t ∈ segment ℝ a.1 b.1, DifferentiableAt ℝ q t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun m => (dq t m).1
  obtain ⟨t, h⟩ := ev_exists.mp <| (filter_all _ => twine_mean (a := a) (b := b) ¡G ¡Q ¡ha ¡hb i r)
  obtain ⟨z, k⟩ := ev_exists.mp h
  exact (((dg z k.right.left).2.clm_apply n.snd).apply i).eq_of_eq
    ((n.fst.smul (dq t k.left).2).apply i) k.right.right

private def panes (L : Map) : Matrix4 :=
  Matrix.of fun j i => L (Pi.single i 1) j

private lemma panes_cont : Continuous panes := by
  unfold panes
  fun_prop

private lemma panes_mul (L : Map) (x : V 4) : panes L *ᵥ x = L x := by
  have e : jacmat L 0 = panes L := by
    unfold jacmat pd
    rw [L.fderiv]; rfl
  rw [← e, jacmat_mulVec, L.fderiv]

def narrow : V 4 →L[ℝ] V 2 where
  toFun := Tube.transverse
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_sp.comp continuous_sp

lemma limit_ne {x : Hy ℝ} {c : ℝ} (n : Near (𝓝 c) x) (b : 1 ≲ x) : c ≠ 0 :=
  fun e => (near_zero_iff.mp (e ▸ n)) b

private lemma fails {g : Fx (V 4)} {z w : Hy (V 4)} {v : V 4} {k : ℝ} {L : Map} {e : Spot}
    (l : Near (𝓝 L) (fderiv ℝ g z))
    (m : 1 ≲ (jacmat g z).det) (n : Near (𝓝 (k • v)) w)
    (bad : 1 ≲ ‖narrow ((jacmat g z)⁻¹ *ᵥ w)‖)
    (zero : narrow e.2 = 0)
    (eqn : L e.2 = e.1 • v) : e = 0 := by
  let J := panes L
  have j : Near (𝓝 J) (jacmat g z) := l.map_nhds panes_cont.continuousAt
  have d : J.det ≠ 0 := limit_ne (j.map_nhds continuousAt_id.matrix_det) m
  have r : narrow (J⁻¹ *ᵥ (k • v)) ≠ 0 :=
    norm_ne_zero_iff.mp (limit_ne
     ((((j.prodMk n).map_nhds
        ((continuousAt_fst.matrix_inv d).matrix_mulVec continuousAt_snd)).map_nhds
        narrow.continuous.continuousAt).norm) bad)
  rw [mulVec_smul, map_smul, smul_ne_zero_iff] at r
  have h : e.2 = e.1 • (J⁻¹ *ᵥ v) := by
    rw [← mulVec_smul, ← eqn, ← panes_mul]
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d), one_mulVec]
  rw [h, map_smul] at zero
  have z := (smul_eq_zero.mp zero).resolve_right r.2
  exact Prod.ext z (h.trans (by rw [z, zero_smul]; rfl))

end

omit [Request] [Design] [Scene] [Package] in
lemma near_chord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y z : Hy E} {a : E}
    (nx : Near (𝓝 a) x) (ny : Near (𝓝 a) y) (m : Ev (z ∈ segment ℝ x y)) : Near (𝓝 a) z := by
  refine Metric.tendsto_nhds.mpr fun ε h => ?_
  filter_upwards [m, nx.mem (Metric.ball_mem_nhds a h), ny.mem (Metric.ball_mem_nhds a h)]
    with _ k l r using (convex_ball a ε).segment_subset l r k

lemma mast_convex [UIdx] : Convex ℝ (D.mast radius) := by
  have v := (convex_ball (0 : V 2) radius).linear_preimage narrow.toLinearMap
  rw [show Metric.ball 0 radius={x : V 2|‖x‖<radius} by ext; simp] at v
  exact v.inter ((convex_Icc ..).linear_preimage (LinearMap.proj 0))

lemma span_drifts {s : Bool} {z w : Hy (V 4)} {L : Map} {a : V 4}
    (mz : Ev (z ∈ D.mast radius)) (mw : Ev (w ∈ D.mast radius))
    (nz : Near (𝓝 a) z) (nw : Near (𝓝 a) w)
    (l : Near (𝓝 L) (fderiv ℝ (F p s) z)) :
    Near (𝓝 L) (fderiv ℝ (F p s) w) := by
  have h : PairAt .base 0 ‖z - w‖ (fderiv ℝ (F p s)) (fderiv ℝ (F p s)) z w :=
    PairAt.of_segment (fun x m =>
     ((optics.costs p).steady s x (filter_all _ => mast_convex.segment_subset ¡mz ¡mw ¡m)).fderiv.low.of_le
      (.of_forall (by intro; decide))) (.refl _)
  have u : ‖z - w‖ ≺ 1 := near_zero_iff.mp (by simpa using (nz.sub nw).norm)
  apply l.trans_dist
  apply near_zero_iff.mpr
  simp only [dist_eq_norm]
  aprice [Budget.bound_base.mp h.val, u]

/-- Tracking hypothesis on a compact parameter interval. -/
def Tracks (I : Set ℝ) (q : Hy Path) : Prop :=
  ∀ t ∈ I, ∃ (v : V 4) (k : ℝ), ∀ u : Hy ℝ, Ev (u ∈ I) → Near (𝓝 t) u →
    Ev (DifferentiableAt ℝ q u) ∧ Near (𝓝 v) (deriv q u) ∧
    (cap b.W).Ω (q u) ≺ 1 ∧
    Near (𝓝 (k • v)) (Coord.gradUp (cap b.W).g (cap b.W).Ω (q u))

def hits [UIdx] (p : P) (s : Bool) (I : Set ℝ) (q : Path) : Set Spot :=
  {a | a.1 ∈ I ∧ a.2 ∈ whisker ∧ F p s a.2 = q a.1}

variable {s : Bool} {I : Set ℝ} {q : Hy Path}

lemma linearize {a b : Hy Spot} {c e : Spot} {r : Hy ℝ}
    (tr : Tracks I q) (cv : Convex ℝ I) (t : c.1 ∈ I)
    (ha : Ev (a ∈ hits p s I q)) (hb : Ev (b ∈ hits p s I q))
    (na : Near (𝓝 c) a) (nb : Near (𝓝 c) b)
    (n : Near (𝓝 e) (r • (b - a))) (zero : narrow e.2 = 0) : e = 0 := by
  obtain ⟨v, k, w⟩ := tr _ t
  have ma := ha.right.left.left
  have mb := hb.right.left.left
  obtain ⟨C, _, h⟩ := ((optics.costs p).steady s _ ma).fderiv.val
  simp only [abs_one, mul_one, abs_norm] at h
  obtain ⟨L, l⟩ := exists_near_of_norm_le h

  obtain ⟨_, _, o, g⟩ := w _ ha.left na.fst
  let u := cap Package.b.W
  have o' : u.Ω (F p s a.2) ≺ 1 :=
    near_zero_iff.mp ((near_zero_iff.mpr o).congr (ha.right.right.mono fun e => congrArg _ e.symm))
  have d := (optics.costs p).scrape s _ ma (by aprice [ha.right.left.right.right, pin]) o'
  refine fails l ((optics.costs p).det s _ ma)
    (g.congr (ha.right.right.mono fun e => congrArg _ e.symm)) d zero ?_
  refine twine_std ?_ ?_ ha.right.right hb.right.right n
  · intro z m
    have mz := (show Ev (z ∈ D.mast radius) from filter_all _ => mast_convex.segment_subset ¡ma ¡mb ¡m)
    exact ⟨(((optics.costs p).steady s _ mz).low.cd.mono fun d => d.differentiableAt (by decide)),
      span_drifts ma mz na.snd (near_chord na.snd nb.snd m) l⟩
  · intro z m
    obtain ⟨d, r, _⟩ := w z (filter_all _ => cv.segment_subset ¡ha.left ¡hb.left ¡m)
      (near_chord na.fst nb.fst m)
    exact ⟨d, r⟩

def lag [UIdx] := h ^ (0.0005 : ℝ)
omit [Package] in
lemma lagging : Ev (0 < lag) ∧ lag ≺[loss] 1 ∧ spike ≺ lag := by
  unfold lag spike
  exact ⟨.of_forall (Real.rpow_pos_of_pos h_pos _), by aprice [hThin], by aprice [hThin]⟩

lemma local_diameter {a b : Hy Spot} {c : Spot}
    (tr : Tracks I q) (cv : Convex ℝ I) (cl : IsClosed I)
    (ha : Ev (a ∈ hits p s I q)) (hb : Ev (b ∈ hits p s I q))
    (na : Near (𝓝 c) a) (nb : Near (𝓝 c) b) : Ev (‖b - a‖ ≤ lag) := by
  by_contra u
  have h : Ev (lag < ‖b - a‖) := (ev_not.mpr u).mono fun v => lt_of_not_ge v
  let r : Hy ℝ := ‖b - a‖⁻¹
  obtain ⟨e, w, n⟩ := (isCompact_sphere (0 : Spot) 1).exists_near (x := r • (b - a)) (filter_all _ => by
    change ‖b - a‖⁻¹ • (b - a) ∈ _
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ ((¡lagging.1).trans ¡h).ne'])
  have v : Ev (‖narrow ((r • (b - a)).2)‖ ≤ ‖b - a‖⁻¹ * (spike + spike)) :=
    filter_all _ => by
      change ‖narrow (‖b - a‖⁻¹ • (b.2 - a.2))‖ ≤ _
      rw [map_smul, map_sub, norm_smul, norm_inv, norm_norm]
      gcongr
      exact (norm_sub_le ..).trans (add_le_add ¡hb.right.left.right.right ¡ha.right.left.right.right)

  have z : narrow e.2 = 0 :=
    norm_eq_zero.mp (((n.snd.map_nhds narrow.continuous.continuousAt).norm).unique
      (near_zero_iff.mpr (by aprice [h, v, lagging])))
  have E := linearize tr cv (na.fst.closed cl ha.left) ha hb na nb n z
  simp [E] at w

open MeasureTheory

def SparseSet (T : Hy (Set ℝ)) : Prop :=
  ∃ C : ℝ, Ev (∃ J, T ⊆ J ∧ IsCompact J ∧ volume.real J ≤ C * lag)

omit [Package] in section

variable {S T : Hy (Set ℝ)}

lemma SparseSet.mono (h : SparseSet T) (l : Ev (S⊆T)) : SparseSet S := by
  obtain ⟨c, w⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [w, l] with _ e i
  obtain ⟨J, m, j⟩ := e
  exact ⟨J, i.trans m, j⟩

lemma SparseSet.empty : SparseSet ∅ :=
  ⟨0, .of_forall ⟨∅, .rfl, isCompact_empty, by simp⟩⟩

lemma SparseSet.union (h : SparseSet S) (l : SparseSet T) : SparseSet (S∪T) := by
  obtain ⟨c, e⟩ := h
  obtain ⟨d, f⟩ := l
  refine ⟨c + d, ?_⟩
  filter_upwards [e, f] with _ h l
  obtain ⟨J, u, j, r⟩ := h
  obtain ⟨K, v, k, t⟩ := l
  refine ⟨J∪K, union_subset_union u v, j.union k, ?_⟩
  rw [add_mul]
  exact (measureReal_union_le ..).trans (add_le_add r t)

lemma SparseSet.of_diam (h : Ev (∀ a ∈ T, ∀ b ∈ T, ‖b - a‖ ≤ lag)) : SparseSet T := by
  refine ⟨2, ?_⟩
  filter_upwards [lagging.1, h] with _ r d

  rcases Set.eq_empty_or_nonempty T with e|⟨a, m⟩
  · exact ⟨∅, by rw [e], isCompact_empty, by simp; positivity⟩
  · refine ⟨Icc (a - lag) (a + lag), ?_, isCompact_Icc, ?_⟩
    · intro b n
      have := abs_le.mp (d a m b n)
      constructor <;> linarith
    · rw [Real.volume_real_Icc]
      exact max_le (by linarith) (by linarith)

end

lemma sparse_hits (tr : Tracks I q) (cv : Convex ℝ I) (cl : IsClosed I) {K : Set Spot}
    (h : IsCompact K) :
    SparseSet (Prod.fst '' (K ∩ hits p s I q)) := by
  refine h.induction_on ?_ ?_ ?_ ?_
  · simp only [empty_inter, image_empty]; exact .empty
  · exact fun _ _ e h => h.mono (.of_forall (fun m => image_mono (inter_subset_inter_left _ e) m))
  · intro J K j k
    simp only [union_inter_distrib_right, image_union]
    exact j.union k
  · intro c _
    obtain ⟨U, u, v⟩ := exists_set_of_near (l := 𝓝 (c, c))
      (fun y => y.1 ∈ hits p s I q → y.2 ∈ hits p s I q → ‖y.2 - y.1‖ ≤ lag)
      (fun _ n => ev_imp.mpr fun l => ev_imp.mpr fun r => local_diameter tr cv cl l r n.fst n.snd)
    rw [nhds_prod_eq] at u
    obtain ⟨A, ma, B, mb, i⟩ := mem_prod_iff.mp u
    refine ⟨A∩B, mem_nhdsWithin_of_mem_nhds (inter_mem ma mb), .of_diam ?_⟩

    filter_upwards [v] with _ w
    rintro _ ⟨a, ⟨ma, l⟩, rfl⟩ _ ⟨b, ⟨mb, r⟩, rfl⟩
    exact le_trans (le_max_left ..) (w (a, b) (i ⟨ma.1, mb.2⟩) l r)

lemma whisker_bound [SlabAPI] : Ev (whisker ⊆ Metric.closedBall 0 4) := by
  have n : Ev (nick < 1) := by aprice [small]
  filter_upwards [n] with _ n z m
  obtain ⟨⟨w, l, r⟩, a, _⟩ := m
  have h (i : Fin 2) : ‖Tube.transverse z i‖ ≤ 4 :=
    (norm_le_pi_norm _ _).trans ((show ‖Tube.transverse z‖ < _ from w).le.trans
      (optics.radius.2.trans (by norm_num)))
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  · exact abs_le.mpr ⟨by change - 4 ≤ z 0; linarith [load.good.geometry.peel.star.1], r.trans (by norm_num)⟩
  · exact a
  · exact h 0
  · exact h 1

lemma Tracks.sparse [SlabAPI] (tr : Tracks I q) (cv : Convex ℝ I) (h : IsCompact I) (p : Hy P) :
    SparseSet {t ∈ I| ¬Miss p (q t)} := by
  have W (s : Bool) : SparseSet (Prod.fst '' hits p s I q) := by
    refine (sparse_hits (p := p) (s := s) tr cv h.isClosed
      (h.prod (isCompact_closedBall 0 4))).mono ?_
    filter_upwards [whisker_bound] with _ w
    exact image_mono (fun a m => ⟨⟨m.1, w m.2.1⟩, m⟩)
  refine ((W true).union (W false)).mono ?_
  apply Ev.of_forall
  rintro _ t ⟨m, n⟩
  unfold Miss at n
  push Not at n
  obtain ⟨s, z, u, v⟩ := n
  have e : t ∈ Prod.fst '' hits p s I q := ⟨(t, z), ⟨m, u, v⟩, rfl⟩
  cases s
  · exact .inr e
  · exact .inl e

end

omit [Package] [Tube.Continuation] [DivAPI] [SlabAPI] in section
open MeasureTheory

omit [Request] [Design] [Scene] in
lemma split_integral {a b : ℝ} {J : Set ℝ} (c : IsCompact J)
    {A B : ℝ} (nA : 0 ≤ A) (nB : 0 ≤ B) {f : ℝ → ℝ}
    (hi : ∀ t ∈ uIcc a b, |f t| ≤ A)
    (lo : ∀ t ∈ uIcc a b \ J, |f t| ≤ B) :
    ‖∫ t in a..b, f t‖ ≤ A * volume.real J + B * volume.real (uIoc a b) := by
  rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  by_cases i : IntegrableOn f (uIoc a b)
  swap
  · rw [integral_undef i, norm_zero]
    positivity
  let K := uIoc a b ∩ J
  have m : MeasurableSet K := measurableSet_uIoc.inter c.measurableSet
  have l : volume (uIoc a b) < ⊤ := (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top
  have e := setIntegral_sdiff m i inter_subset_left
  refine le_trans (norm_le_norm_add_norm_sub (∫ t in K, f t) _) ?_
  rw [norm_sub_rev, ← e]
  apply add_le_add
  · have k : K ⊆ J := inter_subset_right
    refine (norm_setIntegral_le_of_norm_le_const
      (measure_mono k |>.trans_lt c.measure_lt_top)
      (fun t h => hi t (uIoc_subset_uIcc h.1))).trans ?_
    exact mul_le_mul_of_nonneg_left (measureReal_mono k c.measure_lt_top.ne) nA
  · refine (norm_setIntegral_le_of_norm_le_const
       ((measure_mono sdiff_subset).trans_lt l)
       (fun t (h : t ∈ uIoc a b \ K) => lo t ⟨uIoc_subset_uIcc h.1, fun j => h.2 ⟨h.1, j⟩⟩)).trans ?_

    exact mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset l.ne) nB

variable {a b : ℝ}
variable {φ : Hy (ℝ → ℝ)} {ok : Hy (ℝ → Prop)}
variable (sp : SparseSet {t ∈ uIcc a b|¬ok t})
variable (hi : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → φ t ≲[loss] 1)
include sp hi

lemma SparseSet.do_integral (u : Budget) {p : Hy ℝ}
    (lo : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → Ev (ok t) → φ t ≲[u] p) :
    ∃ A B : Hy ℝ, A ≺[loss] 1 ∧ B ≲[u] p ∧
     Ev (|∫ t in a..b, φ t| ≤ A + B) := by
  obtain ⟨c, e⟩ := sp
  obtain ⟨J, j⟩ := ev_exists.mp e
  obtain ⟨C, r, t, w⟩ := loss.uniform (fun x => x ∈ uIcc a b) φ (fun _ => 1) hi
  simp only [abs_one, mul_one] at w
  obtain ⟨D, s, v, x⟩ := u.uniform (fun x => x ∈ uIcc a b ∧ ok x) φ (fun _ => p)
    (fun _ m => lo _ m.left m.right)
  refine ⟨C * (c * lag), D*|p| *volume.real (uIoc a b), ?_, ?_, ?_⟩
  · aprice [loss.bound_one.mpr r, lagging]
  · aprice [u.bound_one.mpr s]

  · filter_upwards [t, w, v, x, j] with _ t w v x j
    exact (split_integral j.2.1 t.le (by positivity) w
      (fun y m => x y ⟨m.1, by_contra fun n => m.2 (j.1 ⟨m.1, n⟩)⟩)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left j.2.2 t.le) _)

lemma SparseSet.bounded_integral
    (lo : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → Ev (ok t) → φ t ≲ 1) :
    (∫ t in a..b, φ t) ≲ 1 := by
  obtain ⟨A, B, e, d, w⟩ := sp.do_integral hi .base (p := 1)
    (fun t m o => Budget.bound_base.mpr (lo t m o))
  aprice [e, d, w]

lemma SparseSet.tiny_integral
    (lo : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → Ev (ok t) → φ t ≲[loss] win) :
    (∫ t in a..b, φ t) ≺[loss] 1 := by
  obtain ⟨A, B, e, d, w⟩ := sp.do_integral hi loss lo
  aprice [e, d, w, profit]
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel.Package
