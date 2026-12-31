module

import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Moderate
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Large
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Packet


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open Function (uncurry)
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

/-!
## One-dimensional ticket

Apply ticket to the restriction to one coordinate line. Use the leaf
gradient potential to put the restricted equation in the exact
one-dimensional form.
-/

section Ticket

open Realm Packet

variable {R : Realm X ι} {T : Tube X}

theorem Fiber.HasTicket.stable {p : Packet R}
    {w : T.Weight} {n} {f : Fiber p p.b T}
    (tk : f.HasTicket w n) (h : p.Here p.b)
    (hT : T ∈ R.tubes) (hn : p.Framed (p.b + 1) n) :
    f.Stable w n := by
  intro x r fr hx eq M small
  obtain ⟨a, fa, e⟩ := h.leaf_potential (fr.sub (hn.free_act hx.free)) eq
  obtain ⟨i, k, line, z, ticket⟩ := tk
  let η := f.center - z • axis i
  let θ (y : 𝓡) := η + y • axis i
  have θ_eq y : f.center + (y - z) • axis i = θ y := by
    rw [sub_smul]
    unfold θ η
    abel
  simp only [θ_eq] at ticket
  have circle y : θ y ∈ f.circle := by rw [← θ_eq]; exact f.shift f.mem line.slot _
  -- Restriction to the longitude line.
  let u b t y := f.ev t (θ y) b
  let v x t y := f.ve t (θ y) x
  have du b t y : deriv (u b t) y = u (R.d i b) t y :=
    (R.deriv_axis ..).deriv
  have dv x t y : deriv (v x t) y = v (vec (R.d i) x) t y := by
    apply HasDerivAt.deriv
    exact hasDerivAt_pi.mpr fun j => R.deriv_axis i _ η (x j) y
  have ni b : NearlyInternalOn (uncurry (u b)) (T.I ×ˢ univ) :=
    (R.tests _ hT _ (eval_mem b)).comp
      (NearlyInternalOn.id.fst.prod
        ((NearlyInternalOn.const η).add (NearlyInternalOn.id.snd.smul (.const _))))
      (fun _ hp => ⟨hp.1, trivial⟩)
  have ur b : Ribbon T.I (u b) :=
    ⟨fun _ _ => R.regular_axis _ _ _ _, fun _ _ => R.periodic_axis _ _ _ _, ni b⟩
  have vr x : Ribbon T.I (v x) := .pi fun _ => ur _
  -- Apply ticket.
  suffices ∀ t ∈ T.I, ∀ y, ‖v x t y‖ ≤ p.C * M * w.w t by
    have ec : θ z = f.center := by rw [← θ_eq, sub_self, zero_smul, add_zero]
    intro t ht
    rw [← ec]
    exact (this t ht z).trans (by trop [h.valid.price, small.nonneg, w.pos _ ht])
  refine ticket _ _ _ _ (vr x) (vr (vec R.P x)) (vr r) (ur a)
    (fun t ht y => R.ve_prim hT ht _ _) ?_ ?_ M
    (fun t ht _ => small _ ht _)
  · intro t ht y
    have test := congrArg (f.ev t (θ y)) hx.sol
    rw [div_apply, map_sum, map_zero] at test
    rw [dv, dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) test
    refine Eq.trans ?_ (congrFun (line.ve_grad h hT (hx.free j) ht (circle y)) j).symm
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ve_apply, vec_apply]
    ring
  · intro t ht y
    rw [du]
    unfold u
    rw [← line.ve_grad h hT fa ht (circle y), e, Frame.act_apply, map_sub, map_add,
      ve_mulVec, ve_mulVec]
    exact add_sub_cancel _ _

end Ticket

/-!
## Exact triangular reduction

For every slot we need the child single-slot diagonal **problem** (including
the whole child act, i.e. Gram plus skew-primitive term), with unknown in
the detail and residual curl-free. We show here how to combine the
solutions / estimates into the full problem at the top of the stack.

At a fast slot first recycle lower-slot candidates through the
`lift`. A triangular system results, solved starting from the fast
slot, then solving for its mean.
-/

section Triangle

open Realm Stack

variable {R : Realm X ι} {p : Packet R} {s : Stack R} {q : ℕ}

theorem ClosedFor.sub_left {D : Vec R.Op} {y} (hy : ClosedFor D y) (x) :
    ClosedFor D (x - y) ↔ ClosedFor D x :=
  ⟨fun h => by simpa using h.add hy, fun h => h.sub hy⟩

namespace Packet

def Constraint (p : Packet R) (l : ℕ) (a b : Vec R.A) :=
  ∀ i ∈ Ico p.b l, div (p.D i) (vec (p.proj i) a) = 0 ∧ ClosedFor (p.D i) (vec (p.proj i) b)

/-- System through the slots below l (with a restricted to such slots).
The gradient variable is left implicit. -/
def System (p : Packet R) (s : Stack R) (l : ℕ) (r a : Vec R.A) :=
  R.freeV l a ∧ p.Constraint l a (r - (s.N l).act a)

theorem proj_cut {i} (hi : i < q) (a) :
    vec (p.proj i) (vec (R.cut q) a) = vec (p.proj i) a := by
  funext j
  rw [vec_apply, vec_apply, vec_apply, proj, part]
  split <;> simp only [LinearMap.sub_apply, R.cut_cut, min_eq_left (show i + 1 ≤ q from hi),
    min_eq_left hi.le]

theorem constraint_step (hq : p.b ≤ q) (a b) :
    p.Constraint (q + 1) a b ↔
      p.Constraint q (vec (R.cut q) a) (vec (R.cut q) b) ∧
      div (p.D q) (vec (p.proj q) a) = 0 ∧ ClosedFor (p.D q) (vec (p.proj q) b) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, h q ⟨hq, q.lt_succ_self⟩⟩
    rw [proj_cut hi.2, proj_cut hi.2]
    exact h i ⟨hi.1, hi.2.trans q.lt_succ_self⟩
  · rintro ⟨h, k⟩ i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi.2) with lt | rfl
    · have m := h i ⟨hi.1, lt⟩
      rwa [proj_cut lt, proj_cut lt] at m
    · exact k

theorem leaf (h : p.Layer s p.b)
    {r} (hr : R.freeV (p.b + 1) r) (a) :
    p.System s (p.b + 1) r a ↔
      p.Z p.b a ∧ ClosedFor (p.D p.b) (r - (s.N (p.b + 1)).act a) := by
  rw [System, constraint_step le_rfl]
  constructor
  · rintro ⟨ha, _, div, cl⟩
    rw [proj_leafV ha] at div
    rw [proj_leafV (hr.sub (h.child.free_act ha))] at cl
    exact ⟨⟨proj_leafV ha, div⟩, cl⟩
  · rintro ⟨ha, cl⟩
    rw [ha.proj, proj_leafV (hr.sub (h.child.free_act ha.free))]
    exact ⟨ha.free, fun _ hi => (not_lt_of_ge hi.1 hi.2).elim, ha.sol, cl⟩

theorem cut_free {x} (hx : R.freeV q x) : vec (R.cut q) x = x :=
  funext fun i => R.cut_free (hx i)

theorem free_cut (y) : R.freeV q (vec (R.cut q) y) :=
  fun i => R.free_cut q (y i)

theorem Layer.cut_lift (h : p.Layer s q) {x} (hx : R.freeV q x) :
    vec (R.cut q) (s.lift q x) = x := by
  rw [lift, map_sub, cut_free hx, h.mean_corr hx, sub_zero]

/-- Exact fast-slot triangle. Write the unknown uniquely as

* a mean-zero part z,
* plus the lift of an arbitrary lower-slot vector x.

The equation for z is just the diagonal slot equation with the original forcing;
the one for x uses the corrected mean forcing. -/
theorem Layer.triangle (h : p.Layer s q) (fast : p.b < q)
    {r} (hr : R.freeV (q + 1) r) {x} (hx : R.freeV q x)
    {z} (hz : R.freeV (q + 1) z) (mz : vec (R.cut q) z = 0) :
    p.System s (q + 1) r (z + s.lift q x) ↔
      p.System s q (vec (R.cut q) (r - (s.N (q + 1)).act z)) x ∧
      p.Z q z ∧ ClosedFor (p.D q) (r - (s.N (q + 1)).act z) := by
  let r' := r - (s.N (q + 1)).act z
  have fr : R.freeV (q + 1) r' := hr.sub (h.child.free_act hz)
  have fp := h.parent.free_act hx
  have fa := hz.add (h.free_lift (hx.mono q.le_succ))
  -- Mean x; oscillation z minus solenoidal correction
  have ma : vec (R.cut q) (z + s.lift q x) = x := by
    rw [map_add, mz, h.cut_lift hx, zero_add]
  have pa : vec (p.proj q) (z + s.lift q x) = z - s.corr q x := by
    rw [proj_fastV fast fa, ma, lift]
    abel
  -- Gradient variable: mean follows parent system with corrected forcing;
  -- oscillation is that of r' minus a closed correction
  let b := r' - ((s.N q).act x + s.edge q x)
  have eq : r - (s.N (q + 1)).act (z + s.lift q x) = b := by
    rw [map_add, h.act_lift, ← sub_sub]
  have fb : R.freeV (q + 1) b := eq ▸ hr.sub (h.child.free_act fa)
  have mb : vec (R.cut q) b = vec (R.cut q) r' - (s.N q).act x := by
    simp only [b, map_sub, map_add, cut_free fp, h.mean_edge hx, add_zero]
  have pb : vec (p.proj q) b = vec (p.proj q) r' - s.edge q x := by
    rw [proj_fastV fast fb, mb, proj_fastV fast fr]
    dsimp only [b]
    abel
  have ze : p.Z q z ↔ div (p.D q) z = 0 :=
    ⟨Z.sol, fun hz' => ⟨by rw [proj_fastV fast hz, mz, sub_zero], hz'⟩⟩
  have ce : ClosedFor (p.D q) (vec (p.proj q) r') ↔ ClosedFor (p.D q) r' := by
    simpa using (h.here.closed_remainder fr).sub_left r'
  rw [System, and_iff_right fa, eq, constraint_step fast.le, ma, mb, pa, pb,
    map_sub _ z, h.corr_sol fast hx, sub_zero, (h.edge_closed fast hx).sub_left, ce,
    System, and_iff_right hx, ze]

theorem free_top (x : Vec R.A) : R.freeV R.n x := fun _ => R.free_n _

theorem Stage.solve_full (h : p.Stage s)
    (solve : ∀ q ∈ p.slots, p.SlotSolver q (s.N (q + 1)).act)
    (r) : ∃ a b, p.Solves s r a b := by
  suffices ∀ l ∈ Ioc p.b R.n, ∀ r, R.freeV l r → ∃ a, p.System s l r a by
    obtain ⟨a, _, ha⟩ := this _ ⟨h.valid.b_lt, le_rfl⟩ r (free_top r)
    exact ⟨a, _, fun q hq => (ha q hq).1, fun q hq => (ha q hq).2, add_sub_cancel ..⟩
  rintro l ⟨lo, hi⟩
  induction l, lo using Nat.le_induction with
  | base =>
    intro y hy
    have mem : p.b ∈ p.slots := ⟨le_rfl, hi⟩
    obtain ⟨z, hz⟩ := solve _ mem y hy
    exact ⟨z, (leaf (h.layer mem) hy z).mpr hz⟩
  | @succ q fast ih =>
    intro y hy
    have mem : q ∈ p.slots := ⟨(show p.b < q from fast).le, hi⟩
    obtain ⟨z, hz, eq⟩ := solve _ mem y hy
    obtain ⟨x, hx⟩ := ih (q.le_succ.trans hi) _ (free_cut (y - (s.N (q + 1)).act z))
    have mz : vec (R.cut q) z = 0 := by
      simpa using (proj_fastV fast hz.free).symm.trans hz.proj
    exact ⟨_, ((h.layer mem).triangle fast hy hx.1 hz.free mz).mpr ⟨hx, hz, eq⟩⟩

variable {T : Tube X} {w : T.Weight}

theorem Layer.cost_lift (h : p.Layer s q) (hT : T ∈ R.tubes)
    {x : Vec R.A} {M} (hx : w.Cost x M) :
    w.Cost (s.lift q x) (p.C ^ 8 * M) := by
  refine (hx.mono (by trop [hx.nonneg, h.price] : M ≤ p.C ^ 8 * M)).sub ?_
  intro t ht θ
  rw [mul_assoc]
  exact h.at_corr (hx _ ht θ) (hx.prim hT _ ht θ)

theorem cost_of_stable {n : Frame R}
    (stable : ∀ f : Fiber p q T, f.Stable w n)
    {r a} (fr : R.freeV (q + 1) r) (ha : p.Z q a)
    (eq : ClosedFor (p.D q) (r - n.act a)) {M} (hr : w.Cost r M) :
    w.Cost a (p.C ^ 10000 * M) :=
  fun t ht θ => stable ⟨θ⟩ a r fr ha eq M hr t ht

theorem through_stable (h : p.Stage s) (hT : T ∈ R.tubes)
    (stable : ∀ q ∈ p.slots, ∀ f : Fiber p q T, f.Stable w (s.N (q + 1))) :
    ∀ l ∈ Ioc p.b R.n, ∀ r, R.freeV l r → ∀ a, p.System s l r a →
      ∀ M, w.Cost r M → w.Cost a ((p.C ^ 20000) ^ l * M) := by
  have hp := h.valid.price
  have fee l : 1 ≤ (p.C ^ 20000) ^ (l : ℕ) := one_le_pow₀ (one_le_pow₀ hp.le)
  rintro l ⟨lo, hi⟩
  induction l, lo using Nat.le_induction with
  | base =>
    intro r fr a sys M hr
    have mem : p.b ∈ p.slots := ⟨le_rfl, hi⟩
    obtain ⟨ha, eq⟩ := (leaf (h.layer mem) fr a).mp sys
    apply (cost_of_stable (stable _ mem) fr ha eq hr).mono
    rw [pow_succ _ p.b]
    trop [hp, fee p.b, hr.nonneg]
  | @succ q fast ih =>
    intro r fr a sys M hr
    have mem : q ∈ p.slots := ⟨(show p.b < q from fast).le, hi⟩
    have hq := h.layer mem
    let x := vec (R.cut q) a
    let z := a - s.lift q x
    have fx : R.freeV q x := free_cut _
    have fz := sys.1.sub (hq.free_lift (fx.mono q.le_succ))
    have mz : vec (R.cut q) z = 0 := by
      unfold z
      rw [map_sub, hq.cut_lift fx, sub_self]
    have e : a = z + s.lift q x := (sub_add_cancel ..).symm
    rw [e] at sys ⊢
    obtain ⟨low, hz, eq⟩ := (hq.triangle fast fr fx fz mz).mp sys
    have cz := cost_of_stable (stable q mem) fr hz eq hr
    have ca := hq.child.cost_act hp hT cz
    have cr := ((hr.mono ?_).sub ca).cut q
    have cx := ih (q.le_succ.trans hi) _ (free_cut _) x low _ cr
    rw [pow_succ]
    refine (cz.mono ?_).add ((hq.cost_lift hT cx).mono ?_)
    all_goals trop [hp, fee q, hr.nonneg]

theorem Stage.stable_full (h : p.Stage s) (hT : T ∈ R.tubes)
    (stable : ∀ q ∈ p.slots, ∀ f : Fiber p q T, f.Stable w (s.N (q + 1))) :
    p.Stable s w := by
  intro r a b sol M hr
  have e : b = r - (s.N R.n).act a := by rw [← sol.eq]; abel
  have top : R.n ∈ Ioc p.b R.n := ⟨h.valid.b_lt, le_rfl⟩
  have sys : p.System s R.n r a :=
    ⟨free_top _, by rw [← e]; exact fun q hq => ⟨sol.sol q hq, sol.grad q hq⟩⟩
  have ca := through_stable h hT stable R.n top r (free_top _) a sys M hr
  have hp := h.valid.price
  have fee := pow_le_pow_right₀ (one_le_pow₀ hp.le (n := 20000)) h.valid.slot_cap
  rw [e, Packet.price]
  have act := (h.nodes _ ⟨top.1.le, le_rfl⟩).cost_act hp hT ca
  refine ⟨ca.mono ?_, (hr.mono ?_).sub (act.mono ?_)⟩
  all_goals trop [hp, fee, hr.nonneg, one_le_pow₀ (one_le_pow₀ hp.le (n := 20000)) (n := R.n)]

end Packet

end Triangle

/-!
## Assembly
-/

namespace Packet

variable {R : Realm X ι} {p : Packet R} {s : Stack R} {q : ℕ}

/-- Both results (solvability and stability) on one slot. -/
def OK (p : Packet R) (s : Stack R) (q : ℕ) :=
  p.SlotSolver q (s.N (q + 1)).act ∧
    ∀ T ∈ R.tubes, ∀ w : T.Weight, ∀ f : Fiber p q T, f.Stable w (s.N (q + 1))

theorem ok_of_gain [CompleteSpace R.A] (h : p.Layer s q) (g : p.SlotSolver q (s.N q).gram)
    (gain : ∀ T ∈ R.tubes, ∀ f : Fiber p q T,
      f.Gain univ p.C⁻¹ (s.N q) (s.N (q + 1)).act) :
    p.OK s q :=
  ⟨g.perturb h.price h.parent.succ (fun _ => h.child.free_act)
    ⟨by trop [h.price], by trop [h.price]⟩ gain,
    fun T hT w f => (gain T hT f).stable h.price w⟩

theorem RX.ok [CompleteSpace R.A] (rx : p.RX s) (hs : p.Stage s)
    (hq : q ∈ p.slots) : p.OK s q := by
  have h := hs.layer hq
  have g := rx.gramSolver hs hq
  rcases hq.1.lt_or_eq with fast | e
  · exact ok_of_gain h g fun T hT f => (rx.fast q ⟨fast, hq.2⟩ T hT f).gain h fast hT
  subst q
  rcases rx.leaf with blank | ⟨γ, hg, ⟨recip, large⟩ | ⟨_, moderate⟩⟩
  · exact ok_of_gain h g fun _ => Fiber.blank_gain blank h
  · exact ⟨Fiber.large_solver h.here h.child hg recip large, fun T hT w f =>
      (large T hT f).stable h.here h.child hg hT Fiber.early_univ w⟩
  · exact ⟨Fiber.moderate_solver h hg g moderate, fun T hT w f =>
      (moderate T hT f).stable h hg hT Fiber.early_univ w⟩

variable (p)

/-- Principal stability along a tube (RR). -/
public theorem rr (hs : p.Stage s) {T} (hT : T ∈ R.tubes)
    {w : T.Weight} (rr : p.RR s w) : p.Stable s w := by
  apply hs.stable_full hT
  intro q hq f
  have h := hs.layer hq
  rcases hq.1.lt_or_eq with fast | e
  · rcases rr.fast q ⟨fast, hq.2⟩ f with weak | slim
    · exact weak.stable h.here hT h.child w
    · exact (slim.gain h fast hT).stable h.price w
  subst q
  rcases rr.leaf f with ticket | weak | ⟨_, early, γ, hg, large | ⟨_, moderate⟩⟩
  · exact ticket.stable h.here hT h.child
  · exact weak.stable h.here hT h.child w
  · exact large.stable h.here h.child hg hT early w
  · exact moderate.stable h hg hT early w

/-- Principal inversion and stability (RX). -/
public theorem rx [CompleteSpace R.A] (hs : p.Stage s) (rx : p.RX s) :
    (∀ r, ∃ a b, p.Solves s r a b) ∧
    (∀ T ∈ R.tubes, ∀ w : T.Weight, p.Stable s w) :=
  ⟨hs.solve_full (fun _ hq => (rx.ok hs hq).1),
    fun T hT w => hs.stable_full hT (fun _ hq => (rx.ok hs hq).2 T hT w)⟩

/-- Single fast weak slot stability. -/
public theorem weak (hp : p.Valid) {q} (hq : q ∈ Ioo p.b R.n) {n}
    (hn : p.Framed (q + 1) n) {T} (hT : T ∈ R.tubes)
    (weak : ∀ f : Fiber p q T, f.Weak n) (w : T.Weight) : p.WeakStable q n w := by
  intro a r fa fr mz sol eq M cost
  have hz : p.Z q a := ⟨by rw [proj_fastV hq.1 fa, mz, sub_zero], sol⟩
  have h : p.Here q := ⟨hp, hq.1.le, hq.2⟩
  refine (cost_of_stable (fun f => (weak f).stable h hT hn w) fr hz eq cost).mono ?_
  unfold price
  trop [hp.price, cost.nonneg]

end Packet

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
