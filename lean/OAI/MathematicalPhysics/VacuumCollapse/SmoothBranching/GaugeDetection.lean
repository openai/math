module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Dual criterion

To have asymptotic bounds solving a system, it suffices to rule out
bounded dual witnesses asymptotically annihilating the operator.

This is usual functional analysis on Banach spaces. We work with
gauges throughout, without any reflexivity or Hilbert hypotheses.
We also include helpers for this application of the criterion: Banach
products and lifting gauge estimates to complexification.
The operators here have no derivative loss; for the spectral lemma
(Hm3) we will first reduce the seam equation to such a system.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

section
namespace Gauge

open Ultra Filter

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

section Ordinary

variable {p : Gauge E} {q : Gauge F}

lemma Valid.exists_dual (hp : p.Valid) {x : E} (hx : p.mem x) :
    ∃ m : E →ₗ[ℝ] ℝ, (∀ y c, p y c → |m y| ≤ c) ∧ m x = p.norm x := by
  obtain ⟨g, hg, hx'⟩ := exists_dual_vector'' ℝ (E := hp.Space) (⟨x, hx⟩ : hp.Space)
  obtain ⟨m, hm⟩ := LinearMap.exists_extend (p := hp.dom) g.toLinearMap
  have hm' (x : hp.Space) : m x.val = g x := LinearMap.congr_fun hm x
  refine ⟨m, ?_, (hm' ⟨x, hx⟩).trans hx'⟩
  intro y c hy
  let z : hp.Space := ⟨y, _, hy⟩
  change ‖m z.val‖ ≤ c
  rw [hm']
  simpa using (g.le_of_opNorm_le_of_le hg (show ‖z‖ ≤ c from hp.norm_le hy))

structure Probe (p : Gauge E) (q : Gauge F) (L : E →ₗ[ℝ] F) (C : ℝ)
    (m : F →ₗ[ℝ] ℝ) : Prop where
  bound : ∀ y c, q y c → |m y| ≤ c
  kills : ∀ x c, p x c → C * |m (L x)| ≤ c

def Tested (p : Gauge E) (q : Gauge F) (L : E →ₗ[ℝ] F) (C : ℝ) : Prop :=
  ∀ m, Probe p q L C m → ∀ y, q y 1 → m y < 1/2

lemma Tested.approx {L : E →ₗ[ℝ] F} {C : ℝ}
    (ht : Tested p q L C) (hp : p.Valid) (hq : q.Valid) (hC : 0 ≤ C)
    {r : ℝ} (hr : 0 < r) {y : F} (hy : q y r) :
    ∃ x, p x (C * (r/2)) ∧ q (y - L x) (r/2) := by
  -- Gauge of the output of (C * L, id).
  let f : E × F →ₗ[ℝ] F := (C • L).coprod LinearMap.id
  let g := (p.prod q).push f
  have hg : g.Valid :=
    (hp.prod hq).push (fun _ _ _ _ => map_add f _ _) (fun _ _ _ => map_smul f ..)
  have inj {y c} (hy : q y c) : g y c :=
    (show f (0, y) = y by simp [f]) ▸
      (hp.prod hq).push_apply f (x := (0, y)) ⟨hp.zero_of_nonneg (hq.nonneg hy), hy⟩
  have gy : g.mem y := ⟨_, inj hy⟩
  obtain ⟨m, hm, eq⟩ := hg.exists_dual gy
  have pm : Probe p q L C m := by
    refine ⟨fun y c hy => hm y c (inj hy), ?_⟩
    intro x c hx
    have h := hm _ _ ((hp.prod hq).push_apply f (x := (x, 0))
      ⟨hx, hq.zero_of_nonneg (hp.nonneg hx)⟩)
    change |m (C • L x + 0)| ≤ _ at h
    rwa [add_zero, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hC] at h
  have hgy : g.norm y < r/2 := by
    have h := ht m pm (r⁻¹ • y) (by simpa [abs_of_pos hr, hr.ne'] using hq.smul r⁻¹ hy)
    rwa [map_smul, smul_eq_mul, eq, inv_mul_lt_iff₀ hr, mul_one_div] at h
  obtain ⟨⟨x, z⟩, hx, hxz⟩ := hg.self gy _ hgy
  change C • L x + z = y at hx
  refine ⟨C • x, by simpa [abs_of_nonneg hC] using hp.smul C hxz.1, ?_⟩
  rw [map_smul, ← hx, add_sub_cancel_left]
  exact hxz.2

/-- Cost of lifting finite targets under a map of gauges. -/
def Surjects (p : Gauge E) (q : Gauge F) (L : E →ₗ[ℝ] F) (C : ℝ) : Prop :=
  ∀ y r, q y r → ∃ x, p x (C*r) ∧ L x = y

lemma Tested.surjects {L : E →ₗ[ℝ] F} {C : ℝ}
    (ht : Tested p q L C) (hp : p.Valid) (hq : q.Valid)
    (hc : p.Complete) (hs : q.Separated)
    (hL : (p.op q).mem L) (hC : 0 ≤ C) :
    Surjects p q L C := by
  intro y r hy
  rcases (hq.nonneg hy).eq_or_lt with hr|hr
  · subst r
    exact ⟨0, by rw [mul_zero]; exact hp.zero, (map_zero L).trans (hs hy).symm⟩
  let T (n : ℕ) := {x : hp.Space // q (y - L x.val) (r * (1/2)^n)}
  have step n (x : T n) : ∃ z : T (n+1), dist x.val z.val ≤ C * (r/2) * (1/2)^n := by
    obtain ⟨d, hd, h⟩ := ht.approx hp hq hC (by positivity) x.2
    let v : hp.Space := ⟨d, _, hd⟩
    refine ⟨⟨x.1 + v, ?_⟩, ?_⟩
    · rwa [Valid.Space.val_add, map_add, ← sub_sub, pow_succ, ← mul_assoc, mul_one_div]
    · change dist _ (_ + v) ≤ _
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
      exact (hp.norm_le hd).trans_eq (by ring)
  let x : ∀ n, T n := Nat.rec ⟨0, by simpa⟩ fun n x => (step n x).choose
  have geo (n) : dist (x n).1 (x (n+1)).1 ≤ _ := (step n (x n)).choose_spec
  let := hp.completeSpace hc
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ one_half_lt_one geo)
  refine ⟨u.val, hp.mono u.ball ?_, sub_eq_zero.mp (hs (hq.tendsto_unique
    (f := fun n => L (x n).1.val) (l := atTop) ?_ ?_))⟩
  · rw [← dist_zero_left]
    exact (dist_le_of_le_geometric_of_tendsto₀ _ _ one_half_lt_one geo hu).trans_eq (by ring)
  · intro ε hε
    obtain ⟨M, hM⟩ := hL
    obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε M
    filter_upwards [hp.tendsto_iff.mp hu δ hδ] with n hx
    rw [← map_sub]
    exact hq.mono (hM.2 hx) h.le
  · intro ε hε
    have hz : Filter.Tendsto (fun n : ℕ => r * (1/2)^n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        one_half_lt_one).const_mul r
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
    rw [← neg_sub]
    exact hq.neg (hq.mono (x n).2 hn.le)

end Ordinary
variable {b : Budget} {p : Hy (Gauge E)} {q : Hy (Gauge F)} {L : Hy (E →ₗ[ℝ] F)}

def Lifts (b : Budget) (p : Hy (Gauge E)) (q : Hy (Gauge F)) (L : Hy (E →ₗ[ℝ] F)) : Prop :=
  ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (Surjects p q L C)

theorem Lifts.lift {R} [GRel R b] (h : Lifts b p q L) {y : Hy F} {r : Hy ℝ}
    (hy : GBound R q y r) :
    ∃ x : Hy E, GBound R p x r ∧ Ev (L x = y) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨t, hy, ht⟩ := hy
  have : Ev (∃ x, p x (C*t) ∧ L x = y) := by
    filter_upwards [h, hy] with i hi hy
    exact hi y t hy
  obtain ⟨x, hx⟩ := ev_exists.mp this
  refine ⟨x, ⟨_, (ev_and.mp hx).1, ?_⟩, (ev_and.mp hx).2⟩
  simpa only [one_mul] using GRel.mul_right hC ht

theorem lifts_of_dual (hp : EvValid p) (hq : EvValid q)
    (hc : Ev p.Complete) (hs : Ev q.Separated)
    (hL : Ev ((p.op q).mem L))
    (ht : ∀ m : Hy (F →ₗ[ℝ] ℝ),
      Ev (∀ y c, q y c → |m y| ≤ c) →
      (∀ x : Hy E, x ≲g[b, p] 1 → m (L x) ≺₀[b] 1) →
      ∀ y : Hy F, y ≲g[b, q] 1 → m y ≺₀[b] 1) :
    Lifts b p q L := by
  have bad (C : Hy ℝ) (h : Ev (0 ≤ C ∧ ¬Tested p q L C)) : C ≲[b] 1 := by
    obtain ⟨hC, h⟩ := ev_and.mp h
    unfold Tested at h
    push Not at h
    obtain ⟨m, hm⟩ := ev_exists.mp h
    obtain ⟨hm, hy⟩ := ev_and.mp hm
    obtain ⟨y, hy⟩ := ev_exists.mp hy
    by_contra hlu
    have kills (x : Hy E) (hx : x ≲g[b, p] 1) : m (L x) ≺₀[b] 1 := by
      obtain ⟨t, hx, ht⟩ := hx
      have hm' : C * m (L x) ≲[b] t := by
        apply b.of_at (b.const 1)
        filter_upwards [hC, hm, hx] with i hC hm hx
        rw [abs_mul, abs_of_nonneg hC, one_mul]
        exact (hm.kills _ _ hx).trans (le_abs_self _)
      refine .inr fun h => hlu ?_
      simpa only [mul_one] using ((Budget.Bound.refl C).mul h).trans (hm'.trans ht)
    obtain ⟨D, hD, _, hug⟩ := (ht m (hm.mono fun h => h.bound) kills y
      (.of_ball (ev_and.mp hy).1)).out
    apply hD
    apply b.of_at (b.const 2)
    filter_upwards [hug, hy] with i hug hy
    rw [abs_one, mul_one] at hug
    rw [abs_one]
    exact (div_le_iff₀' zero_lt_two).mp (hy.2.trans
      ((le_abs_self _).trans (hug.trans (le_abs_self _))))
  obtain ⟨C, hC, hpos, he⟩ := b.uniform (fun x => 0 ≤ x ∧ ¬Tested p q L x)
    id (fun _ => 1) bad
  refine ⟨2*C, b.bound_one.mpr (b.mul (b.const _) hC), ?_⟩
  filter_upwards [hp.ev, hq.ev, hc, hs, hL, hpos, he] with i hp hq hc hs hL hpos he
  have hpos' := mul_nonneg zero_le_two hpos.le
  refine Tested.surjects ?_ hp hq hc hs hL hpos'
  by_contra hn
  have h := he _ ⟨hpos', hn⟩
  rw [id_eq, abs_of_nonneg hpos', abs_one, mul_one, two_mul] at h
  exact h.not_gt (lt_add_of_pos_left _ hpos)

end Gauge
end

section
namespace Gauge

open Ultra Filter

lemma Valid.complete_prod {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {p : Gauge E} {q : Gauge F}
    (hp : p.Valid) (hq : q.Valid) (he : p.Complete) (hf : q.Complete) :
    (p.prod q).Complete := by
  intro f hm h
  obtain ⟨x, ⟨r, hx⟩, hxt⟩ := he (fun n => (f n).1)
    (fun n => let ⟨_, h⟩ := hm n; ⟨_, h.1⟩)
    (fun _ p => let ⟨_, h⟩ := h _ p; ⟨_, fun i hi j hj => (h i hi j hj).1⟩)
  obtain ⟨y, ⟨s, hy⟩, hyt⟩ := hf (fun n => (f n).2)
    (fun n => let ⟨_, h⟩ := hm n; ⟨_, h.2⟩)
    (fun _ p => let ⟨_, h⟩ := h _ p; ⟨_, fun i hi j hj => (h i hi j hj).2⟩)
  exact ⟨(x, y), ⟨max r s, hp.mono hx (le_max_left ..), hq.mono hy (le_max_right ..)⟩,
    fun _ he => (hxt _ he).and (hyt _ he)⟩

lemma complete_ofNorm_banach {E : Type*} [SeminormedAddCommGroup E] [CompleteSpace E] :
    (ofNorm (E := E)).Complete := by
  intro f _ h
  have : CauchySeq f := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, h⟩ := h _ (half_pos hε)
    exact ⟨N, fun i hi j hj => by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (h i hi j hj) (half_lt_self hε)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete this
  refine ⟨x, ⟨‖x‖, le_rfl⟩, fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with n hn
  rw [dist_eq_norm] at hn
  exact hn.le

end Gauge
end

namespace Ultra.EvValid
open scoped FilterAll

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {p : Hy (Gauge E)} {q : Hy (Gauge F)}
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {r s : Hy ℝ} {x : Hy (Cx E)}

lemma cx (hp : EvValid p) : EvValid p.cx := hp.ev.mono fun h => h.cx

lemma cx_re (hp : EvValid p) (hx : GBound R p.cx x r) :
    GBound R p x.re r := hx.map (hp.ev.mono fun h _ => h.cx_re)

lemma cx_im (hp : EvValid p) (hx : GBound R p.cx x r) :
    GBound R p x.im r := hx.map (hp.ev.mono fun h _ => h.cx_im)

lemma cx_single (hp : EvValid p) {u : Hy E} (hu : GBound R p u r) :
    GBound R p.cx (Cx.single u) r := hu.map (hp.ev.mono fun h _ => h.cx_single.mpr)

lemma cx_op (hp : EvValid p) (hq : EvValid q) (f : Hy (E →ₗ[ℝ] F))
    (hf : GBound R (p.op q) f r) : GBound R (p.cx.op q.cx) (Cx.map f) r :=
  hf.map (filter_all _ => fun _ => ((¡hp).cx_op ¡hq f).mpr)

variable [br : GRel R b]
include br

lemma cx_pair (hp : EvValid p) {u v : Hy E}
    (hu : GBound R p u r) (hv : GBound R p v r) :
    GBound R p.cx (Cx.pair u v) r :=
  let ⟨_, hu, h⟩ := hu
  let ⟨_, hv, h'⟩ := hv
  ⟨_, filter_all _ => (¡hp).cx_pair ¡hu ¡hv, GRel.add h h'⟩

lemma cx_iff (hp : EvValid p) :
    GBound R p.cx x r ↔ GBound R p x.re r ∧ GBound R p x.im r :=
  ⟨fun h => ⟨hp.cx_re h, hp.cx_im h⟩, fun h => (hp.cx_pair h.1 h.2).congr
    (.of_forall (Cx.ext_pair (by simp) (by simp)))⟩

lemma cx_smul (hp : EvValid p) {z : Hy ℂ} (hz : ‖z‖ ≲[b] s) (hx : GBound R p.cx x r) :
    GBound R p.cx (z • x) (s*r) :=
  let ⟨_, hx, h⟩ := hx
  ⟨_, filter_all _ => (¡hp).cx_smul z ¡hx, GRel.mul_right hz h⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.cx_apply (hx : GBound R p.cx x r)
    {w : Hy ℂ} (hw : ‖w‖ ≲[b] s) : GBound R p (x w) (r*s) :=
  let ⟨_, hx, h⟩ := hx
  ⟨_, filter_all _ => Gauge.cx_apply ¡hx w, GRel.mul_left h hw⟩

lemma op_poly (hp : EvValid p) (hq : EvValid q) (f : Hy (E →ₗ[ℝ] F))
    (h : ∀ x : Hy E, x ≲g[b, p] 1 → GBound R q (f x) r) :
    GBound R (p.op q) f r :=
  hp.op_of_unit hq (.of_forall fun _ _ _ => map_smul f ..)
    (fun x hx => h x (.of_ball hx))

end Ultra.EvValid

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
