module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Relay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Signal transmission and local plans ([V] I6.3)

Realize wire weights by contact control, then substitute out the two
link entries in each edge. For a small parameter t the links are
`t⁻³ • links g` (`g` the desired weights), the wiring `−t²` times
identity. We replace the links with zero and the wiring
with the result of finite path summation (`paths`). This converges to
`-(links g)²`, precisely realizing the intended point-to-point circuit
from the first to last nodes of each triple.
This gives `transmit`. Finally `synthesize` completes the design.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512

public section
noncomputable section

open Set Filter Topology
open scoped Accelerate FastAdditive

open Kernel

/-! ### Path polynomial -/

variable {I : Type} [Fintype I]

private def links (g : I → ℝ) : Wiring (Pin I) (Pin I) :=
  ContinuousLinearMap.pi fun x =>
    ![0, ContinuousLinearMap.proj (x.1, 0),
      -g x.1 • ContinuousLinearMap.proj (x.1, 1)] x.2

section
variable (g : I → ℝ)

private lemma link0 (v) (i) : links g v (i, 0) = 0 := rfl
private lemma link1 (v) (i) : links g v (i, 1) = v (i, 0) := rfl
private lemma link2 (v) (i) : links g v (i, 2) = -g i * v (i, 1) := rfl

private lemma three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

private lemma link_off {x y : Pin I} (h : ¬ link x y) : links g (unit y) x = 0 := by
  obtain ⟨i, k⟩ := x
  rcases three k with rfl | rfl | rfl
  · exact link0 ..
  · exact unit_ne (by rintro rfl; exact h ⟨rfl, rfl⟩)
  · rw [link2, unit_ne, mul_zero]
    rintro rfl; exact h ⟨rfl, rfl⟩

private lemma square (v : Vec (Pin I)) :
    gather (fun i => (i, 2)) (diagonal g (pull (fun i => (i, 0)) v)) =
      -(links g (links g v)) := by
  classical
  rw [gather, cols_apply]
  funext ⟨i, k⟩
  rcases three k with rfl | rfl | rfl <;>
    simp [unit_apply, link0, link1, link2, diagonal_apply, pull]

private lemma links_nil (v) :
    links g (links g (links g v)) = 0 := by
  funext ⟨i, k⟩
  rcases three k with rfl | rfl | rfl <;>
    simp only [link0, link1, link2, mul_zero, Pi.zero_apply]

private def paths (t : ℝ) : Wiring (Pin I) (Pin I) :=
  -(t^2 • ContinuousLinearMap.id ℝ _) + t • links g - (links g).comp (links g)

open ContinuousLinearMap

/-- Substitute out the links. Identity to apply `Net.Cut.success`. -/
private lemma subst_paths {t : ℝ} (ht : t ≠ 0) {d : Pin I → ℝ}
    (hd : ∀ i, d i = -(t^2)) (v) :
    paths g t (v - ((t^3)⁻¹ • links g) (diagonal d v)) = diagonal d v := by
  rw [show diagonal d v = -(t^2 • v) from funext fun i => by
    rw [diagonal_apply, hd, neg_mul]; rfl]
  have h : (t^3)⁻¹ * t^2 = t⁻¹ := by field_simp
  have k : t⁻¹ * t^2 = t := by field_simp
  rw [smul_apply, map_neg, map_smul, smul_neg, smul_smul, h, sub_neg_eq_add, map_add, map_smul]
  simp only [paths, sub_apply, add_apply, neg_apply, smul_apply, id_apply, comp_apply,
    links_nil, sub_zero, smul_add, smul_neg, smul_smul, k, inv_mul_cancel₀ ht, one_smul]
  abel

private lemma cv_paths {t : ℋ ℝ} (ht : Cv t 0) :
    Cv (paths g t) (paths g 0) :=
  (((ht.pow 2).smul cv_const).neg.add (ht.smul cv_const)).sub cv_const

end

variable {c : Source.Config} {s : Station c} {R : ℝ}
variable {p q : Tap}

/-- Wiring at limiting taps, links removed. -/
private lemma paths_zero_success [c.Ready] (hs : Base s R) {r : Pin I → Tap}
    {g : I → ℝ} (h : Relay s R r g) :
    (panel s mute r r).Success (paths g 0) := by
  apply (hs.index_change h.row.placed h.row.placed h.clean
    (fun i => (i, 0)) (fun i => (i, 2)) noSkip _ (F' := diagonal g) _).mpr h.edges.success
  · intro i j
    simp [mute, link, noSkip]
  · intro v
    simp [square, paths]

/-! ### Cutting after link tuning -/

private def Beam (s : Station c) (p q : Tap) (a : ℝ) : Prop :=
  ¬ s.Contact p.port q.port ∧ radio s 0 q p = a

private def Tuned (s : Station c) (r : Pin I → Tap) (g : I → ℝ) (a : ℝ) : Prop :=
  ∀ x y, link x y → Beam s (r y) (r x) (a * links g (unit y) x)

section
variable {r : Pin I → Tap} {g : I → ℝ} {a : ℝ}

private lemma tuned_cut (h : Tuned s r g a) :
    Net.Cut (panel s Eq r r) (panel s mute r r) (a • links g) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    apply matrix_ext
    intro y
    funext x
    rw [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, entry, entry]
    by_cases l : link x y
    · have ne : x ≠ y := by rintro rfl; exact Nat.succ_ne_self _ l.2.symm
      rw [relayed, relayed, ite_eq_right (fun e => ne e.2), ite_eq_left ⟨rfl, .inr l⟩, zero_add]
      exact (h x y l).2
    · rw [link_off g l, mul_zero, add_zero]
      rw [show mute x y = (x = y) by simp [mute, l]]
  · intro k hk
    simp only [panel, relayed, hk.ne', false_and, ite_false]

private lemma tuned_clean (row : Row s R r)
    (hc : ∀ x y, Clean s (mute x y) (r x) (r y)) (h : Tuned s r g a)
    (x y) : Clean s (x = y) (r x) (r y) := by
  refine ⟨row.distinct, fun ne => ?_, (hc x y).later⟩
  by_cases l : link x y
  · exact (h x y l).1
  · exact (hc x y).clear (by simp [mute, ne, l])

private lemma tuned (ab : ∀ i, Beam s (r (i, 0)) (r (i, 1)) a)
    (bc : ∀ i, Beam s (r (i, 1)) (r (i, 2)) (a * -g i)) :
    Tuned s r g a := by
  rintro ⟨i, k⟩ ⟨j, l⟩ ⟨e, h⟩
  change i = j at e
  subst j
  change k.val = l.val + 1 at h
  rcases three l with rfl | rfl | rfl
  · have : k = 1 := Fin.ext h
    subst k
    rw [link1, unit_self, mul_one]
    exact ab i
  · have : k = 2 := Fin.ext h
    subst k
    rw [link2, unit_self, mul_one]
    exact bc i
  · omega

end

/-! ### Tuning by contact -/

variable [c.Ready]

namespace Base

variable (hs : Base s R)
include hs

/-- Adjust emitter to keep contact with shifted receiver. -/
private lemma follow (hp : Placed s R p) (hq : Placed s R q) (h : Before s p.1 q.1)
    (hc : s.Contact p.port q.port) {v : ℋ Tap} (hv : Slide q v) :
    ∃ u : ℋ Tap, Slide p u ∧ Ev (s.Contact u.port v.port) := by
  have b := (hs.ping hp.mem hq.mem h hp.good.d hq.good.d).mp hc
  have cv : Cv v.2.d (bounce s p.1 q.1 p.2.d) := b.symm ▸ hv.cv.snd_nhds.fst_nhds
  obtain ⟨z, hz, hb⟩ := hs.reply hp.mem hq.mem h hp.good.d cv (hv.good.mono fun h => h.d)
  refine ⟨p.aim z, ⟨cv_aim hp.good hz, Ev.all rfl,
    hb.mono fun h => bend_good hp.good h.1⟩, ?_⟩
  evt [hb, hv.good, hv.same] with hb g e
  change s.Contact (p.1, z) (v.1, v.2.d)
  rw [e]
  exact (hs.ping hp.mem hq.mem h hb.1 g.d).mpr hb.2

/-- Further infinitesimal change to emitter: prescribe any entry
on this link. -/
private lemma fire (hp : Placed s R p) (hq : Placed s R q) (h : Before s p.1 q.1)
    (hc : s.Contact p.port q.port) {v : ℋ Tap} (hv : Slide q v) (a : ℋ ℝ) :
    ∃ u : ℋ Tap, Slide p u ∧ Ev (Beam s u v a) := by
  obtain ⟨r, hr, hc⟩ := hs.follow hp hq h hc hv
  have mr := hs.placed hp hr.cv hr.good
  have mv := hs.placed hq hv.cv hv.good
  have bef := hs.before_persist h hp.mem hq.mem hr.cv.fst_nhds hv.cv.fst_nhds
  obtain ⟨ε, hε, pos⟩ := exists_pos_cv_zero
  have ex : Ev (∃ d : Detector, dist d r.2 < ε ∧ d.Good ∧ Beam s (r.1, d) v a) := by
    evt [mr, mv, bef, hc, pos]
    obtain ⟨d, hd, gd, clean, eq⟩ := hs.system.contact mr.good mv.good
      mr.ordinary.2 mv.ordinary.1 bef hc _ (Metric.ball_mem_nhds r.2 pos) a
    refine ⟨d, hd, gd, clean, ?_⟩
    rw [raw]
    exact eq
  obtain ⟨d, hd⟩ := Ev.exists_iff.mp ex
  have cd : Cv d p.2 :=
    cv_of_dist_lt hr.cv.snd_nhds (hd.mono fun h => (dist_comm _ _).trans_lt h.1) hε
  exact ⟨(fun [Cur] => (r.1, d)), ⟨hr.cv.fst_nhds.prodMk_nhds cd, hr.same, hd.mono fun h => h.2.1⟩,
    hd.mono fun h => h.2.2⟩

/-- Tune the links with arbitrary overall factor. Within each triple,
tune the second link first. -/
private lemma tune {r : Pin I → Tap} {g : I → ℝ}
    (h : Relay s R r g) (a : ℋ ℝ) :
    ∃ u : ℋ (Pin I → Tap), (∀ x, Slide (r x) (u x)) ∧ Ev (Tuned s u g a) := by
  have p := h.row.placed
  have end_ (i) : Slide (r (i, 2)) (r (i, 2)) :=
    ⟨cv_const, Ev.all rfl, Ev.all (p _).good⟩
  choose b hb bc using fun i => hs.fire (p _) (p _) (h.triple i).second
    (h.triple i).bc (end_ i) (a * -g i)
  choose f hf ab using fun i => hs.fire (p _) (p _) (h.triple i).first
    (h.triple i).ab (hb i) a
  let u : ℋ (Pin I → Tap) := fun x => ![f x.1, b x.1, r (x.1, 2)] x.2
  refine ⟨u, ?_, ?_⟩
  · rintro ⟨i, k⟩
    rcases three k with rfl | rfl | rfl
    · exact hf i
    · exact hb i
    · exact end_ i
  · evt [Ev.forall_finite.mpr ab, Ev.forall_finite.mpr bc] with hab hbc
    exact tuned (r := u) hab hbc

end Base

/-! ### Self echoes -/

namespace Base

variable (hs : Base s R)
include hs

lemma fills (hp : Placed s R p) : ∃ f, Fills s p f := by
  have h := hp.good.d
  have angle : ang (X.tail p.center) ≠ -ang (X.tail p.center) := by
    rw [Tap.center, X.tail_cons, ang_of_mem h]
    exact Ne.symm (mt neg_eq_self.mp (ne_zero_of_mem_shell h))
  have ho := hp.ordinary
  have eq : Port.onAxis (p.axis s) p.center = p.port := by
    rw [Tap.center, Port.onAxis, X.cons_zero, X.tail_cons, hs.axis_pos hp]
    rfl
  rw [← eq] at ho
  obtain ⟨g, hg⟩ := hs.system.short (x := p.center) (y := p.center) rfl
    (hs.axis_good hp) angle ho.2 ho.1
  refine ⟨g ∘ Prod.swap, ?_⟩
  exact ((continuous_swap.tendsto (p.center, p.center)).eventually hg).mono fun z hz =>
    ⟨hz.1.comp z (contDiffAt_snd.prodMk contDiffAt_fst), fun h => (hz.2 h).symm⟩

end Base

namespace Slide

variable {u : ℋ Tap} (h : Slide p u)
include h

omit [c.Ready] in
private lemma fills {f : Patch} (hf : Fills s p f) : Ev (Fills s u f) := by
  have cv : Cv u.center p.center :=
    (X.contDiff_cons (n := 0)).continuous.continuousAt.tendsto.comp
      ((Tap.cv_time h.cv).prodMk_nhds h.cv.snd_nhds.fst_nhds)
  have e := Cv.ev (cv.prodMk_nhds cv) (eventually_eventually_nhds.mpr hf)
  evt [e, h.same] with e same
  unfold Fills
  rw [show u.axis s = p.axis s from congrArg _ same]
  exact e

omit [c.Ready] in
private lemma cv_pilot {f : Patch} (hf : Fills s p f) :
    Cv (pilot u f) (pilot p f) := by
  let addr (z : X 3 × X 3) := (X.cons p.time z.1, X.cons p.time z.2)
  have reg : CAt ⊤ (f ∘ addr) (p.2.d, p.2.d) :=
    (show CAt ⊤ f (p.center, p.center) from (Eventually.self_of_nhds hf).1).comp
      (f := addr) _ ((StageRay.c_cons contDiffAt_const contDiffAt_fst).prodMk
        (StageRay.c_cons contDiffAt_const contDiffAt_snd))
  have hd := h.cv.snd_nhds
  have cv := sound_cv hd hd (CvJet.fixed reg (hd.fst_nhds.prodMk_nhds hd.fst_nhds))
  refine Cv.congr_ev cv ?_
  evt [h.same] with e
  rw [pilot, show u.time = p.time from congrFun e _]
  rfl

end Slide

/-- Can prescribe any infinitesimal negative gain. -/
private lemma set_gain {a k : ℋ ℝ} {k₀ : ℝ} (ha : Cv a 0) (neg : Ev (a < 0)) (hk : Cv k k₀) :
    Ev (∃ g < 0, gain k g = a) := by
  have mo : StrictMono (gain k₀) := by
    apply strictMono_of_deriv_pos
    intro g
    rw [(gain_deriv _ _).deriv, gain_exp_eq]
    exact Real.exp_pos _
  have lt : (-1 : ℝ) < 0 := by norm_num
  have lo := (cv_gain hk cv_const).eventually_lt ha ((mo lt).trans_eq (gain_zero _))
  evt [lo, neg]
  obtain ⟨g, hg, h⟩ := intermediate_value_Ioo lt.le
    (fun g _ => (gain_deriv k g).continuousAt.continuousWithinAt)
    ⟨lo, neg.trans_eq (gain_zero _).symm⟩
  exact ⟨g, hg.2, h⟩

/-! ### Local plans -/

/-- Apply path calculation to successful endpoint design. -/
theorem transmit (hs : Base s R) {r : Pin I → Tap} {g : I → ℝ}
    (h : Relay s R r g) :
    ∃ (p : Pin I → Tap), ∃ h g, LocalPlan s R p h g := by
  obtain ⟨t, ht, pos⟩ := exists_pos_cv_zero
  choose f hf using fun x => hs.fills (h.row.placed x)
  obtain ⟨u, hu, tuned⟩ := hs.tune h ((t^3)⁻¹)
  have cv := fun x => (hu x).cv
  have row := hs.row h.row cv (fun x => (hu x).good)
  have hc := Ev.forall_finite.mpr fun x => Ev.forall_finite.mpr fun y =>
    hs.clean (h.row.placed x) (h.row.placed y) (h.clean x y) (cv x) (cv y)
  have fills := Ev.forall_finite.mpr fun x => (hu x).fills (hf x)
  have converge := hs.panel_approaches h.row.placed h.row.placed h.clean cv cv
  have success := (paths_zero_success hs h).open converge (cv_paths g ht)
  have strength := Ev.forall_finite.mpr fun x =>
    set_gain (a := -(t^2)) (by simpa using! (ht.pow 2).neg)
      (pos.mono fun h => neg_lt_zero.mpr (pow_pos h _)) ((hu x).cv_pilot (hf x))
  apply Ev.const_iff.mp
  evt [pos, row, hc, fills, tuned, success, strength]
  choose a neg gain using strength
  exact ⟨_, _, a, row, tuned_clean row hc tuned, fills, neg,
    (tuned_cut tuned).success (subst_paths g pos.ne' gain) success⟩

/-- Final bearing change (avoid coincident past labels). -/
theorem refineBearing (hs : Base s R) {p : I → Tap} {f : I → Patch} {g : I → ℝ}
    (hp : LocalPlan s R p f g) :
    ∃ q, LocalPlan s R q f g ∧ Paint s q := by
  obtain ⟨q, hq, paint⟩ := hs.coat hp.row
  have cv := fun x => (hq x).cv
  have row := hs.row hp.row cv fun x => (hq x).good
  have hc := Ev.forall_finite.mpr fun x => Ev.forall_finite.mpr fun y =>
    hs.clean (hp.row.placed x) (hp.row.placed y) (hp.clean x y) (cv x) (cv y)
  have fills := Ev.forall_finite.mpr fun x => (hq x).fills (hp.fills x)
  have success := hp.success.open
    (hs.panel_approaches hp.row.placed hp.row.placed hp.clean cv cv)
    (cv_diagonal (g := fun x => gain (pilot (q x) (f x)) (g x))
      (fun x => cv_gain ((hq x).cv_pilot (hp.fills x)) cv_const))
  apply Ev.const_iff.mp
  evt [row, hc, fills, success, paint]
  exact ⟨_, ⟨row, hc, fills, hp.sign, success⟩, paint⟩

theorem finPlan (hs : Base s R) {p : I → Tap} {f : I → Patch} {g : I → ℝ}
    (hp : LocalPlan s R p f g) :
    ∃ (n : ℕ) (p : Fin n → Tap), ∃ h g, LocalPlan s R p h g := by
  let e := (Fintype.equivFin I).symm
  have he (i j) : (i = j) = (e i = e j) := propext e.injective.eq_iff.symm
  refine ⟨_, p ∘ e, f ∘ e, g ∘ e, hp.row.restrict e e.injective, ?_,
    fun i => hp.fills (e i), fun i => hp.sign (e i), ?_⟩
  · intro i j
    rw [he]
    exact hp.clean _ _
  · exact (hs.index_change hp.row.placed hp.row.placed hp.clean e e Eq he
      (diagonal_reindex e (fun i => gain (pilot (p i) (f i)) (g i)))).mp hp.success

/-- Controller synthesis. -/
theorem synthesize (hs : Base s R) (hp : s.PBH R) :
    ∃ (t : Station c), Base t R ∧ t.v = s.v ∧
      ∃ (n : ℕ) (p : Fin n → Tap), ∃ h g, LocalPlan t R p h g ∧ Paint t p := by
  obtain ⟨s, hs, hv, I, J, _, _, p, q, h⟩ := detect hs hp
  obtain ⟨s, hs, hv', _, _, _, _, _, _, _, h⟩ := cancel hs h
  obtain ⟨_, _, _, _, _, h⟩ := splitEdges hs h
  obtain ⟨_, h⟩ := addMiddle hs h
  obtain ⟨s, hs, hv'', _, _, _, _, h⟩ := refineWires hs h
  refine ⟨s, hs, hv''.trans (hv'.trans hv), ?_⟩
  obtain ⟨_, _, _, h⟩ := transmit hs h
  obtain ⟨n, _, _, _, h⟩ := finPlan hs h
  obtain ⟨_, h, hp⟩ := refineBearing hs h
  exact ⟨n, _, _, _, h, hp⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
