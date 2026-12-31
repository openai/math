module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Base.ParaSection
public import OAI.MathematicalPhysics.NewtonianGravity.Two.BaseSpec
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# The peeled arc and the wind

With a cut and band as in `ParaSection`, we now follow the motion to
infinity or around a wind, first for the full (unreduced) labels,
then for the reduced ports.

The decoder includes coverage for probes, as well as asymptotic information.
Here these manifest themselves in our peeled coordinates. We also show
uniform parabolic asymptotics: to test these at some late time we may
uniformly correspond the observation with a small p on the arc.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Base.Patch

open Set Filter Triple
open scoped FastNormed Topology

variable {A : Patch} {c r w p q t : ℝ} {x : Label}

/-! ### Starting down the arc -/

structure On (A : Patch) (c : ℝ) (x : Label) (p : ℝ) : Prop where
  mem : p ∈ Icc 0 c
  pos : 0 < A.D x p

lemma On.right (hp : A.On c x p) (hq : q ∈ Icc p c) : A.On c x q := by
  have hn := hp.mem.1.trans hq.1
  exact ⟨⟨hn, hq.2⟩, hp.pos.trans_le ((A.strictMono_D x).monotoneOn hp.mem.1 hn hq.1)⟩

namespace Fit

variable (h : A.Fit c x)
include h

lemma strong_on (hp : A.On c x p) : A.Strong (A.seed x p) :=
  h.strong _ hp.mem hp.pos

lemma remote_on (hp : A.On c x p) : Remote A.s x.m (A.out p x) := by
  rw [← A.arc_mass x p]
  exact (h.strong_on hp).laws.remote

lemma tracks {I : Set ℝ} (hi : ∀ p ∈ I, A.On c x p) :
    Osc.Tracks A.P A.osc.R A.osc.safe x.m (-x.h) I (A.arc x) :=
  ⟨A.arc_params x, fun _ hp => (h.strong_on (hi _ hp)).energy,
    fun _ hp => (h.strong_on (hi _ hp)).safe, fun _ hp => (h.strong_on (hi _ hp)).solves⟩

lemma segment (hp : A.On c x p) :
    Pass x.m x.h (A.out c x) (A.out p x) (A.elapsed c x p) ∧
      ContinuousOn (A.elapsed c x) (Icc p c) ∧ StrictAntiOn (A.elapsed c x) (Icc p c) := by
  obtain ⟨a, b, d⟩ := A.osc.pass hp.mem.2 (h.tracks (fun _ => hp.right))
  rw [neg_neg] at a
  exact ⟨a, b.sub continuousOn_const,
    fun _ h₁ _ h₂ hlt => sub_lt_sub_right (d h₁ h₂ hlt) _⟩

omit h in
lemma elapsed_cut : A.elapsed c x c = 0 := sub_self _

lemma elapsed_lt (hp : A.On c x p) (hq : A.On c x q) (hlt : p < q) :
    A.elapsed c x q < A.elapsed c x p :=
  (h.segment hp).2.2 ⟨le_rfl, hp.mem.2⟩ ⟨hlt.le, hq.mem.2⟩ hlt

lemma elapsed_pos (hp : A.On c x p) (hlt : p < c) : 0 < A.elapsed c x p :=
  elapsed_cut ▸ h.elapsed_lt hp (hp.right ⟨hlt.le, le_rfl⟩) hlt

lemma on_of_pass (hp : A.On c x p) (ht : t ∈ Icc 0 (A.elapsed c x p)) {y : RPt 3}
    (pass : Pass x.m x.h (A.out c x) y t) :
    ∃ q, A.On c x q ∧ A.elapsed c x q = t ∧ y = A.out q x := by
  rw [← elapsed_cut (A := A) (c := c) (x := x)] at ht
  obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc' hp.mem.2 (h.segment hp).2.1 ht
  exact ⟨q, hp.right hq, rfl, pass.unique (h.segment (hp.right hq)).1 h.mass⟩

lemma continuous_elapsed (hp : A.On c x p) :
    ContinuousAt (fun y => A.elapsed c y p) x :=
  (h.continuous_clock (h.strong_on hp)).sub (h.continuous_clock h.cut)

/-! ### To infinity -/

omit h in
lemma on_escape (hw : A.End x w) (hp : p ∈ Ioc w c) : A.On c x p := by
  have hn := hw.nonneg.trans hp.1.le
  exact ⟨⟨hn, hp.2⟩, hw.zero.symm.trans_lt (A.strictMono_D x hw.nonneg hn hp.1)⟩

public lemma escape (hw : A.End x w) :
    Escape A.s x.m x.h (A.out c x) .future w
      (Osc.rays (A.peel.toEnd (A.seed x w)).z) ∧
      Tendsto (A.elapsed c x) (𝓝[>] w) atTop := by
  have lt := h.end_lt hw
  have tip := h.end_tip hw
  have lim : Tendsto (fun p => A.P.D (A.arc x p)) (𝓝[>] w) (𝓝 0) := by
    have u := ((A.continuous_D x).tendsto w).mono_left (nhdsWithin_le_nhds (s := Ioi w))
    have l := u.div_const 2
    have r := u.const_mul 2
    rw [hw.zero, zero_div] at l
    rw [hw.zero, mul_zero] at r
    have ev := (eventually_mem_set.mpr (Ioc_mem_nhdsGT lt)).mono
      (fun p hp => h.strong_on (on_escape hw hp))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l r
      (ev.mono fun _ hp => (div_le_iff₀' zero_lt_two).mpr hp.comparable.2)
      (ev.mono fun _ hp => hp.comparable.1)
  obtain ⟨e, t⟩ := A.osc.escape hw.nonneg lt (h.tracks fun _ => on_escape hw) tip.θ tip.t tip.z lim
  rw [neg_neg] at e
  refine ⟨e, tendsto_atTop.2 fun T => ?_⟩
  exact (t.eventually (eventually_ge_atTop (T + A.clock x c))).mono
    fun _ hp => le_sub_iff_add_le.mpr hp

lemma escape_zero (hb : x.b = 0) :
    Escape A.s x.m x.h (A.out c x) .future 0 (finalRays x.2.2) := by
  have hw := h.seam_end hb
  have he := (h.escape hw).1
  rw [(h.end_tip hw).zero rfl] at he
  exact he

lemma late (hw : A.End x w) (T : ℝ) : ∃ p, A.On c x p ∧ T < A.elapsed c x p :=
  (((eventually_mem_set.mpr (Ioc_mem_nhdsGT (h.end_lt hw))).mono
    (fun _ => on_escape hw)).and ((h.escape hw).2.eventually (eventually_gt_atTop T))).exists

/-! ### Uniform parabolic asymptotics -/

lemma seam_on (hb : x.b = 0) (hp : A.On c x p) :
    0 < p ∧ |A.P.D (A.arc x p) - p^2/2| ≤ p^3 := by
  have d := h.seam_D hb p
  have pos : 0 < p := by est [hp.pos, hp.mem.1, d]
  have close : |A.P.D (A.arc x p) - A.D x p| ≤ √(A.D x p) ^ 3 := (h.strong_on hp).close
  rw [d] at close
  have l : √(p^2/2) ≤ p := by
    calc
      _ ≤ √(p^2) := Real.sqrt_le_sqrt (by est)
      _ = _ := Real.sqrt_sq pos.le
  exact ⟨pos, close.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) l _)⟩

end Fit

lemma Wide.uniform (h : A.Wide c r) (hx : x ∈ A.domain r) (hb : x.b = 0)
    {α : Type} {l : Filter α} {f : α → FullPort}
    (hf : Tendsto f l (𝓝 x.2.2)) (hz : ∀ᶠ i in l, (f i).2.2.1 = 0) :
    UniformPara A.s x.m x.h (l.map (fun i => A.out c (x.m, x.h, f i))) .future := by
  intro R ε hε
  have fx := h.fit hx
  have e := A.osc.para_estimate x.m R ε fx.mass hε
  obtain ⟨d, hd, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min hd fx.pos)
  have pm : p ∈ Ioc 0 c := ⟨hp, (lt_min_iff.mp hp').2.le⟩
  let T := max 0 (A.elapsed c x p) + 1
  have gt : A.elapsed c x p < T := (le_max_right ..).trans_lt (lt_add_one _)
  have nonneg : 0 ≤ T := (le_max_left ..).trans (lt_add_one _).le
  have ht : Tendsto (fun i => (x.m, x.h, f i)) l (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hf)
  have lim := fx.continuous_elapsed (Fit.on_escape (fx.seam_end hb) pm)
  refine ⟨T, eventually_map.mpr ?_⟩
  filter_upwards [hz, ht.eventually (lim.eventually (gt_mem_nhds gt)),
    ht.eventually (h.eventually_fit hx)] with i hi ti fi t tl y hy pass
  obtain ⟨p', on', later⟩ := fi.late (fi.seam_end hi) t
  obtain ⟨q, hq, eq, ey⟩ := fi.on_of_pass on' ⟨nonneg.trans tl, later.le⟩ pass
  have qp : q ≤ p := le_of_not_gt fun hlt =>
    (fi.elapsed_lt (Fit.on_escape (fi.seam_end hi) pm) hq hlt).not_ge
      (ti.le.trans (tl.trans_eq eq.symm))
  have qc := fi.seam_on hi hq
  have qd := qp.trans_lt (lt_min_iff.mp hp').1
  exact he ⟨qc.1, qd⟩ _ (fi.strong_on hq).safe
    (A.arc_mass ..) (congrArg Prod.snd (A.arc_params ..)) qc.2 y hy ey

/-! ### Wind -/

lemma Fit.on_turn (h : A.Fit c x) (hb : 0 < x.b) : A.On c x 0 :=
  ⟨⟨le_rfl, h.pos.le⟩, h.returning hb _⟩

lemma Fit.shear_turn (h : A.Fit c x) :
    ∃ t, A.P.rev (A.P.shear (A.seed x 0)) = (A.seed (A.other x) 0).add 0 t := by
  refine ⟨_, Peel.Point.ext rfl (neg_zero) ?_ rfl rfl (zero_add _).symm rfl⟩
  change -(-phase x + A.P.angle x.m (-x.h) (A.action x)) =
    - -(phase x - Wind.phase (A.par x) x.b) + 0
  rw [h.angle_eq, add_zero, neg_neg, neg_add, neg_neg, sub_eq_add_neg]

lemma other_mem (hx : x ∈ A.domain r) : A.other x ∈ A.domain r :=
  (A.window r).rev (reset_mem hx _)

namespace Wide

variable (h : A.Wide c r)
include h

lemma turn (hx : x ∈ A.domain r) (hb : 0 < x.b) :
    revR 3 (A.out 0 x) = A.out 0 (A.other x) := by
  have fx := h.fit hx
  have fy := h.fit (other_mem hx)
  obtain ⟨t, ht⟩ := fx.shear_turn
  have s := fx.strong_on (fx.on_turn hb)
  rw [out, arc, ← s.laws.rev, ← s.turn rfl, ht]
  exact (fy.strong_on (fy.on_turn hb)).decode_shift _

lemma wind (hx : x ∈ A.domain r) (hb : 0 < x.b) :
    Pass x.m x.h (A.out c x) (revR 3 (A.out c (A.other x))) (A.duration c x) := by
  have fx := h.fit hx
  have fy := h.fit (other_mem hx)
  have q := ((pass_rev_iff fx.mass).mpr (fy.segment (fy.on_turn hb)).1).symm
  rw [neg_neg, ← h.turn hx hb, revR_revR] at q
  exact (fx.segment (fx.on_turn hb)).1.trans q fx.mass

lemma duration_gt (hx : x ∈ A.domain r) (hb : 0 < x.b) :
    A.elapsed c x 0 < A.duration c x := by
  have fy := h.fit (other_mem hx)
  exact lt_add_of_pos_right _ (fy.elapsed_pos (fy.on_turn hb) fy.pos)

lemma duration_pos (hx : x ∈ A.domain r) (hb : 0 < x.b) :
    0 < A.duration c x :=
  let f := h.fit hx
  (f.elapsed_pos (f.on_turn hb) f.pos).trans (h.duration_gt hx hb)

lemma continuous_duration (hx : x ∈ A.domain r) (hb : 0 < x.b) :
    ContinuousAt (A.duration c) x :=
  have fx := h.fit hx
  have fy := h.fit (other_mem hx)
  have p : ContinuousAt A.back x :=
    continuous_whole.continuousAt.comp
      (continuous_foot.continuousAt.prodMk
        (continuous_phase.continuousAt.sub (fx.continuous_phase hb)))
  have q : ContinuousAt A.other x :=
    p.fst.prodMk (p.snd.fst.prodMk (revF.continuous.continuousAt.comp p.snd.snd))
  (fx.continuous_elapsed (fx.on_turn hb)).add
    ((fy.continuous_elapsed (fy.on_turn hb)).comp q)

lemma tends_duration (hx : x ∈ A.domain r) (hb : x.b = 0) :
    Tendsto (A.duration c) (𝓝[{y | 0 < y.b}] x) atTop := by
  refine tendsto_atTop.2 fun T => ?_
  have fx := h.fit hx
  obtain ⟨p, hp, ht⟩ := fx.late (fx.seam_end hb) T
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(fx.continuous_elapsed hp).eventually (lt_mem_nhds ht),
    (A.window r).isOpen.eventually_mem hx] with y hy ym yb
  have fy := h.fit ym
  have zero := fy.on_turn yb
  have yp := zero.right hp.mem
  exact hy.le.trans ((fy.elapsed_lt zero yp (fx.seam_on hb hp).1).trans
    (h.duration_gt ym yb)).le

lemma remote (hx : x ∈ A.domain r) (ht : 0 ≤ t)
    (hd : 0 < x.b → t ≤ A.duration c x) {y : RPt 3}
    (pass : Pass x.m x.h (A.out c x) y t) :
    Remote A.s x.m y := by
  have fx := h.fit hx
  have early (p) (hp : A.On c x p) (pt : t ≤ A.elapsed c x p) : Remote A.s x.m y := by
    obtain ⟨q, hq, _, rfl⟩ := fx.on_of_pass hp ⟨ht, pt⟩ pass
    exact fx.remote_on hq
  rcases le_or_gt x.b 0 with hb | hb
  · obtain ⟨w, hw⟩ := fx.end_exists hb
    obtain ⟨p, hp, pt⟩ := fx.late hw t
    exact early _ hp pt.le
  rcases le_or_gt t (A.elapsed c x 0) with te | te
  · exact early _ (fx.on_turn hb) te
  · have q := (pass_rev_iff fx.mass).mpr ((h.wind hx hb).symm.trans pass fx.mass)
    rw [revR_revR, neg_add, neg_neg, ← sub_eq_add_neg] at q
    have u := h.fit (other_mem hx)
    have le : A.duration c x - t ≤ A.elapsed c (A.other x) 0 := by
      rw [duration]; est [te]
    obtain ⟨p, hp, _, ey⟩ :=
      u.on_of_pass (u.on_turn hb) ⟨sub_nonneg.mpr (hd hb), le⟩ q
    rw [← remote_rev_iff, ey]
    exact u.remote_on hp

lemma radius_bound (m : M) :
    ∃ B : ℝ, ∀ x ∈ A.domain r, x.m = m →
      ‖(position A.s m (A.out c x)).1‖ ≤ B := by
  obtain ⟨C, hC⟩ := A.osc.radius
  refine ⟨C + A.P.κ m / (c^2 / 8), fun x hx hm => ?_⟩
  subst m
  have f := h.fit hx
  have d := hC _ f.cut.safe
  change |‖(position A.s (A.arc x c).m (A.out c x)).1‖ -
    A.P.κ (A.arc x c).m / A.P.D (A.arc x c)| ≤ C at d
  rw [A.arc_mass] at d
  have u : A.D x c ≤ 2 * A.P.D (A.arc x c) := f.cut.comparable.2
  exact (sub_le_iff_le_add.mp (abs_le.mp d).2).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_left (A.s.kappa_pos f.mass).le
      (by est [f.pos]) (by est [u, f.bound])))

end Wide

/-! ### Coverage of probes -/

lemma Strong.fixed {e : Osc.X} (he : A.Strong e)
    (hz : (A.peel.C e).z = 0) {g} (hg : g ∈ Osc.reflections)
    (hge : A.Strong (e.mapZ g)) :
    g e.z = e.z := by
  have same : (A.peel.C e).mapZ g = A.peel.C e :=
    Peel.Point.ext rfl rfl rfl rfl
      (show g (A.peel.C e).z = _ by rw [hz, map_zero]) rfl rfl
  have eq : e.mapZ g = e :=
    hge.left.symm.trans ((congrArg _ ((he.sym g hg).trans same)).trans he.left)
  exact congrArg Peel.Point.z eq

lemma Wide.angular_zero (h : A.Wide c r) (hx : x ∈ A.domain r) (hp : A.On c x p)
    (hz : (A.arc x p).z = 0) :
    x.z = 0 := by
  have e := (h.fit hx).strong_on hp
  have u : Osc.equator x.z = x.z :=
    e.fixed hz equator_mem ((h.fit ((A.window r).eqr hx)).strong_on ⟨hp.mem, hp.pos⟩)
  have v : Osc.meridian x.z = x.z :=
    e.fixed hz meridian_mem ((h.fit ((A.window r).mer hx)).strong_on ⟨hp.mem, hp.pos⟩)
  have eq : -x.z = x.z :=
    (congrArg Osc.equator v).trans u
  have t : (2 : ℝ) • x.z = 0 := (two_smul _ _).trans (neg_eq_iff_add_eq_zero.mp eq)
  exact (smul_eq_zero.mp t).resolve_left two_ne_zero

lemma Wide.coverage (h : A.Wide c r) :
    ∀ᶠ v in A.P.good, ∃ x ∈ A.domain r, ∃ p, A.On c x p ∧ p < c ∧
      x.m = v.m ∧ x.h = -v.h ∧ A.out p x = A.osc.decode v ∧
      (v.z = 0 → x.z = 0) := by
  have cp := (h.fit (A.base_mem h.radius 0)).pos
  let f (e : Osc.X) : Label :=
    (e.m, -e.h, e.z.1, e.z.2, e.L - binaryAction A.s e.m (-e.h) 0, -e.θ)
  have t : Tendsto (fun e => foot (f e)) A.P.near (𝓝 A.base) := by
    have hh : Tendsto (fun e => -e.h) A.P.near (𝓝 A.h₀) :=
      neg_neg A.h₀ ▸ A.P.tendsto_h.neg
    have ht := A.P.tendsto_L.sub (A.tendsto_action A.P.tendsto_m hh)
    rw [sub_self] at ht
    exact A.P.tendsto_m.prodMk_nhds (hh.prodMk_nhds (A.P.tendsto_z.prodMk_nhds ht))
  have ev : ∀ᶠ e in A.P.good, f e ∈ A.domain r ∧ e.p < c ∧ 0 ≤ e.p ∧ 0 < A.P.D e := by
    filter_upwards [(t.mono_left A.P.good_le_near).eventually (Metric.ball_mem_nhds _ h.radius),
      (A.P.tendsto_p.mono_left A.P.good_le_near).eventually (gt_mem_nhds cp), A.P.good_mem]
      with e he hp hd using ⟨⟨he, trivial⟩, hp, hd⟩
  filter_upwards [A.peel.inverse.tendsto.eventually ev, A.peel.inverse.right] with v hev hv
  generalize A.peel.invC v = e at hev hv
  obtain ⟨mem, lt, nonneg, d⟩ := hev
  have es : (A.seed (f e) e.p).add 0 e.t = e :=
    Peel.Point.ext rfl rfl ((add_zero _).trans (neg_neg _)) (add_sub_cancel _ _) rfl
      (zero_add _) (neg_neg _)
  have onp : A.On c (f e) e.p := by
    rw [← es] at d
    exact ⟨⟨nonneg, lt.le⟩, d⟩
  have st := (h.fit mem).strong_on onp
  rw [← es] at hv
  refine ⟨_, mem, _, onp, lt, ?_⟩
  rw [← hv]
  refine ⟨?_, ?_, (st.decode_shift _).symm, ?_⟩
  · rw [st.shift]
    exact (A.arc_mass _ _).symm
  · rw [st.shift]
    exact (neg_eq_iff_eq_neg.mpr st.energy).symm
  · rw [st.shift]
    exact h.angular_zero mem onp

lemma Wide.detect_probe (h : A.Wide c r) :
    ∀ᶠ v in Probe.filter 3 A.s A.m₀ A.h₀ 0,
      ∃ b β t : ℝ, (A.m₀, A.h₀, 0, 0, b, β) ∈ A.domain r ∧ 0 < t ∧
        (0 < b → t < A.duration c (A.m₀, A.h₀, 0, 0, b, β)) ∧
        Pass A.m₀ A.h₀ (A.out c (A.m₀, A.h₀, 0, 0, b, β))
          (A.s.ord A.m₀ (Probe.pt 3 v)) t := by
  obtain ⟨f, tf, hf⟩ := A.osc.coverage
  rw [neg_neg] at tf hf
  filter_upwards [tf.eventually h.coverage, hf] with v cov hv
  obtain ⟨x, mem, p, hp, lt, xm, xh, e, hz⟩ := cov
  obtain ⟨m, h₀, z, d⟩ := hv
  rw [m] at xm
  rw [h₀, neg_neg] at xh
  have eq : (A.m₀, A.h₀, 0, 0, x.b, phase x) = x :=
    Prod.ext xm.symm (Prod.ext xh.symm
      (congrArg (fun u => (u.1, u.2, x.b, phase x)) (hz z).symm))
  have fx := h.fit mem
  refine ⟨x.b, phase x, A.elapsed c x p, ?_⟩
  rw [eq, ← d, ← e]
  refine ⟨mem, fx.elapsed_pos hp lt, fun hb => ?_, ?_⟩
  · have u := fx.on_turn hb
    have le := (fx.segment u).2.2.antitoneOn u.mem hp.mem hp.mem.1
    exact le.trans_lt (h.duration_gt mem hb)
  · rw [← xm, ← xh]
    exact (fx.segment hp).1

/-! ## Reduced ports -/

open Geographic
open scoped Real ContDiff

namespace Sound

variable (hs : A.Sound c r) {d : ℕ} {m : M} {h : ℝ} {u : ℝ × Port d}
  {j b β : ℝ} {z : Center d}

lemma safe_phase (hu : (A.raw c r).Safe d m h (j, z, b, β)) (β' : ℝ) :
    (A.raw c r).Safe d m h (j, z, b, β') :=
  ⟨hu.ok, reset_mem hu.mem β'⟩

include hs

lemma periodic (hx : x ∈ A.domain r) (dir : Side) (i : ℤ) :
    (A.raw c r).sectionPt dir (reset x (phase x + 2*π*i)) =
      (A.raw c r).sectionPt dir x := by
  cases dir with
  | future => exact (hs.fit hx).periodic i
  | past =>
    have hp := (hs.fit (hs.valid.window.rev hx)).periodic (-i)
    change A.out c (reset _ (-phase x + _)) = _ at hp
    rw [Int.cast_neg, mul_neg, ← neg_add] at hp
    exact congrArg (revR 3) hp

lemma seam : hs.valid.harbor.IsSeam := by
  constructor
  · intro d m h u (hu : (A.raw c r).Safe ..)
    exact (hs.fit hu.mem).neg
  · intro d m h u (hu : (A.raw c r).Safe ..)
    exact (hs.fit hu.mem).par_pos
  · exact safe_phase
  · intro d m h j z b β (hu : (A.raw c r).Safe ..) dir i
    have p := congrArg (mapR (down d)) (hs.periodic hu.mem dir i)
    exact p
  · intro d m h j z b β (hu : (A.raw c r).Safe ..) hb
    have hm : m.Pos := (hs.fit hu.mem).mass
    apply (pass_map_iff hm (norm_up hu.ok.hd)).mp
    change Pass m h (mapR (up d) ((A.raw c r).shore d .future m h (j, z, b, β)))
      (mapR (up d) ((A.raw c r).shore d .past m h
        (j, z, b, β - Wind.phase (hs.valid.harbor.par m h) b))) _
    rw [hs.valid.up_shore hu, hs.valid.up_shore (safe_phase hu _)]
    have q := hs.wind hu.mem hb
    exact q
  · intro d m h u (hu : (A.raw c r).Safe ..) hb
    exact hs.duration_pos hu.mem hb
  · intro d m h u (hu : (A.raw c r).Safe ..) hb
    exact (hs.continuous_duration hu.mem hb).comp (f := liftLabel)
      (smooth_lift (u := (m, h, u)) (n := ∞) hu.ok).continuousAt
  · intro d m h u (hu : (A.raw c r).Safe ..) hb
    have t := (smooth_lift (u := (m, h, u)) (n := ∞) hu.ok).continuousAt
    have q := (hs.tends_duration hu.mem hb).comp (t.continuousWithinAt.tendsto_nhdsWithin
      (s := {x : Vars (Port d) | 0 < x.2.2.2.2.1}) (t := {y : Label | 0 < y.b}) (fun _ h => h))
    exact q

lemma full_uniform (hx : x ∈ A.domain r) (hb : x.b = 0)
    {α : Type} {l : Filter α} {f : α → FullPort}
    (hf : Tendsto f l (𝓝 x.2.2)) (hz : ∀ᶠ i in l, (f i).2.2.1 = 0) (dir : Side) :
    UniformPara A.s x.m x.h (l.map (fun i => (A.raw c r).sectionPt dir (x.m, x.h, f i))) dir := by
  cases dir with
  | future => exact hs.uniform hx hb hf hz
  | past =>
    have u := hs.uniform (hs.valid.window.rev hx) hb
      ((revF.continuous.tendsto _).comp hf) hz
    have q := u.rev (hs.fit hx).mass
    rw [map_map] at q
    exact q

lemma reduced_uniform (hu : (A.raw c r).Safe d m h u) (b0 : u.2.2.1 = 0)
    {α : Type} {l : Filter α} {f : α → ℝ × Port d}
    (hf : Tendsto f l (𝓝 u)) (hz : ∀ᶠ i in l, (f i).2.2.1 = 0) (dir : Side) :
    UniformPara A.s m h (l.map (fun i => (A.raw c r).shore d dir m h (f i))) dir := by
  let g i := (A.raw c r).sectionPt dir (liftLabel (m, h, f i))
  have hf' := hu.ok.analyticAt.continuousAt.tendsto.comp hf
  have U : UniformPara A.s m h (l.map g) dir := hs.full_uniform hu.mem b0 hf' hz dir
  have t := (tendsto_const_nhds (x := m)).prodMk_nhds ((tendsto_const_nhds (x := h)).prodMk_nhds hf)
  apply U.transfer (hs.fit hu.mem).mass (g := g) le_rfl 0
  filter_upwards [t.eventually ((hs.valid.isOpen d).eventually_mem hu)] with i hi
  change (A.raw c r).Safe d m h (f i) at hi
  refine ⟨up d, norm_up hu.ok.hd, 0, by simp, ?_⟩
  rw [hs.valid.up_shore hi]
  exact Pass.refl (hs.valid.section_at hi.mem dir).chart.cut.good

public lemma safe_axis (β : ℝ) : hs.valid.harbor.safe 2 A.m₀ A.h₀ (0, 0, 0, β) :=
  ⟨plane_liftable _, A.base_mem hs.radius β⟩

lemma shore_radius (m : M) :
    ∃ B : ℝ, ∀ {d h u}, (A.raw c r).Safe d m h u → ∀ dir,
      ‖(position A.s m ((A.raw c r).shore d dir m h u)).1‖ ≤ B := by
  obtain ⟨B, hB⟩ := hs.radius_bound m
  refine ⟨B, ?_⟩
  intro d h u hu dir
  rw [← norm_up hu.ok.hd]
  change ‖(mapQ (up d) (position A.s m ((A.raw c r).shore d dir m h u))).1‖ ≤ B
  rw [← position_map, hs.valid.up_shore hu]
  cases dir with
  | future => exact hB _ hu.mem rfl
  | past =>
    rw [Raw.sectionPt, Function.comp_apply, position_rev]
    exact hB _ (hs.valid.window.rev hu.mem) rfl

omit hs in
public lemma of_fixed {z : Osc.Z} (hz : Osc.equator z = z) :
    (Center.incl z.1.1, Center.incl z.2.1) = z :=
  have e {v : Pair} (hv : -v = v) : 0 = v :=
    Prod.ext (eq_zero_of_neg_eq (congrArg Prod.fst hv)).symm
      (eq_zero_of_neg_eq (congrArg Prod.snd hv)).symm
  Prod.ext (Prod.ext rfl (e (congrArg (fun p => p.1.2) hz)))
    (Prod.ext rfl (e (congrArg (fun p => p.2.2) hz)))

omit hs in
lemma plane_rays (he : Osc.equator x.z = x.z) (hf : A.Fit c x) (hw : A.End x w) :
    ∃ y, mapRays (up 2) y = Osc.rays (A.peel.toEnd (A.seed x w)).z := by
  have t := (hf.end_tip hw).equator
  rw [show (A.seed x w).mapZ Osc.equator = A.seed x w from
    Peel.Point.ext rfl rfl rfl rfl he rfl rfl] at t
  have ef := of_fixed (congrArg Peel.Point.z t.symm)
  rw [← ef]
  exact ⟨_, (full_incl _ _).symm⟩

lemma binding_future (hu : (A.raw c r).Safe d m h u) (hb : u.2.2.1 ≤ 0) :
    ∃ w y, Escape A.s m h ((A.raw c r).shore d .future m h u) .future w y ∧
      binaryAction A.s m h w = binaryAction A.s m h 0 + u.2.2.1 := by
  have hf := hs.fit hu.mem
  obtain ⟨w, hw⟩ := hf.end_exists hb
  rcases hu.ok.hd with rfl | rfl
  · have he : Osc.equator (liftLabel (m, h, u)).z = (liftLabel (m, h, u)).z := by
      change (((0, u.1), -0), (u.2.1, -0)) = _
      rw [neg_zero]
      rfl
    obtain ⟨y, ey⟩ := plane_rays he hf hw
    refine ⟨w, y, ?_, hf.end_action hw⟩
    apply Escape.of_map (up 2) (norm_up (.inl rfl))
    rw [hs.valid.up_shore hu, ey]
    exact (hf.escape hw).1
  · exact ⟨w, _, (hf.escape hw).1, hf.end_action hw⟩

public lemma isPara : hs.valid.harbor.IsPara := by
  refine ⟨hs.seam, ?_, ?_, ?_⟩
  · intro d m h j z β hu dir
    exact hs.valid.escape hu dir 0 (fun _ hx => (hs.fit hx).escape_zero)
  · intro d m h j z β hu dir
    have t : Tendsto (fun p : Center d × ℝ => (j, p.1, (0 : ℝ), p.2))
        (𝓝 (z, β)) (𝓝 (j, z, 0, β)) :=
      tendsto_const_nhds.prodMk_nhds
        (continuousAt_fst.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd))
    have q := hs.reduced_uniform hu rfl t (.of_forall fun _ => rfl) dir
    exact q
  · intro d m h u hu hb dir
    cases dir with
    | future => exact hs.binding_future hu hb
    | past =>
      obtain ⟨w, y, e, act⟩ := hs.binding_future (hs.valid.harbor.safe_rev hu) hb
      have e' := e.rev
      have eq := hs.valid.harbor.shore_rev hu .past
      change (A.raw c r).shore d .future _ _ _ = _ at eq
      rw [eq, revR_revR] at e'
      exact ⟨w, _, e', act⟩

public lemma probe : hs.valid.harbor.ParaProbe A.m₀ A.h₀ := by
  constructor
  · obtain ⟨B, hB⟩ := hs.shore_radius A.m₀
    exact ⟨B, fun _ hu dir => hB hu dir⟩
  · rw [← Probe.filter_three_eq_two]
    filter_upwards [hs.detect_probe] with v hv
    obtain ⟨b, β, t, hm, ht, hd, hp⟩ := hv
    have hu : (A.raw c r).Safe 2 A.m₀ A.h₀ (0, 0, b, β) :=
      ⟨plane_liftable _, hm⟩
    exact ⟨b, β, t, hu, ht, hd, hs.valid.probe hu hp⟩
  · intro u (hu : (A.raw c r).Safe ..) t ht hd y hp
    exact hs.valid.remote hu hp (fun _ => hs.remote hu.mem ht hd)

end Sound

end OAI.MathematicalPhysics.NewtonianGravity.Two.Base.Patch
