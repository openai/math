module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.List

/-!
# Polylogarithmic iteration

At the basis is a robustness lemma: we specify regions of allowed states and
require each step to land inside the next region with a guard. This lets us
deterministically iterate on bounded-length words with rounding after each step.
`RunsV.iter` derives evaluation of exact trajectories using stability.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

open Metric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]

variable {n : α → ℕ} {r K : α → ℝ}

namespace RunsV

/-- Iterating an invariant on discrete states. The step need only produce *some*
valid next state: we apply it on a fiber context to get a uniform choice. -/
private theorem iter_safe {T : Type} [Encode T] (s : α → ℕ → T → Prop)
    (hn : Runs .nc C n) (hp : Polylog C.l C.n n)
    (hb : ∃ k : ℕ, ∀ᶠ a in C.l, ∀ i ≤ n a, ∀ y, s a i y →
        (code y).size ≤ (C.n a + 2) ^ k)
    {x : α → T} (hx : Runs .nc C x) (hs : ∀ᶠ a in C.l, s a 0 (x a))
    (hstep : ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
      ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < n (p b)) →
      ∀ ⦃y⦄, Runs .nc D y → (∀ᶠ b in D.l, s (p b) (i b) (y b)) →
        ∃ z, Runs .nc D z ∧ ∀ᶠ b in D.l, s (p b) (i b + 1) (z b)) :
    ∃ z, Runs .nc C z ∧ ∀ᶠ a in C.l, s a (n a) (z a) := by
  obtain ⟨k, hb⟩ := hb
  let O := C.over n hn.small
  let F := O.fiber fun ai => s ai.1 ai.2
  have small : F.Small Prod.snd :=
    ⟨k, O.eventually_fiber.mpr <| C.eventually_over.mpr <|
      hb.mono fun a ha i hi => ha i hi.le⟩
  have ext := (Ext.fiber O _).trans (Ext.more small)
  have ext' := (Ext.over hn.small).trans ext
  have lo : ∀ᶠ ai in O.l, ai.2 < n ai.1 :=
    C.eventually_over.mpr (Eventually.of_forall fun _ _ => id)
  have inv : ∀ᶠ b in F.l, s b.1.1 b.1.2 b.2 :=
    O.eventually_fiber.mpr (Eventually.of_forall fun _ _ => id)
  obtain ⟨z, hz, succ⟩ := hstep ext' ((Runs.index hn.small).lift ext)
    (ext.tendsto.eventually lo) Runs.extra inv
  change Filter.Eventually _ F.l at succ
  have unif := C.eventually_over.mp (O.eventually_fiber.mp succ)
  let w (a : α) : ℕ → T := Nat.rec (x a) fun i y => z ((a, i), y)
  have hw : ∀ᶠ a in C.l, ∀ i ≤ n a, s a i (w a i) := by
    filter_upwards [hs, unif] with a ha h i hi
    induction i with
    | zero => exact ha
    | succ i ih => exact h i hi _ (ih (Nat.le_of_succ_le hi))
  refine ⟨_, Runs.iter w hn hp ?_ hx ?_, hw.mono fun _ h => h _ le_rfl⟩
  · exact ⟨k, (hb.and hw).mono fun _ h i hi => h.1 i hi _ (h.2 i hi)⟩
  · intro β D p e i hi hin hr
    have eO : Ext O D (fun b => (p b, i b)) := e.of_over hi hin
    have eF : Ext F D (fun b => ((p b, i b), w (p b) (i b))) :=
      Ext.of_on (Ext.of_pull eO) (((e.tendsto.eventually hw).and hin).mono
        fun _ h => h.1 _ h.2.le)
    exact hz.lift (eF.of_more hr)

private theorem size_dyadic {w : RWord} {D N : ℕ} (hw : w.Dyadic (Coord.d X) D)
    (hD : (0 : ℝ) < D)
    (hb : Coord.forwardOp X * ‖NC.unword X w‖ * D ≤ N) :
    (code w).size ≤ 2 * (Coord.d X * (2 * max (N.size+1) D.size + 1)) := by
  rw [← hw.1]
  refine size_code_list_le fun p hp => ?_
  have hv := hw.2 p hp
  have hu : p.1.natAbs ≤ N := by
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
    have h := Coord.forward_norm_le (NC.unword X w) ⟨i, hw.1 ▸ hi⟩
    rw [Coord.unword_apply] at h
    dsimp only at h
    rw [List.getElem?_eq_getElem hi, he, Option.getD_some, hv, Real.norm_eq_abs, abs_div,
        abs_of_pos hD, div_le_iff₀ hD] at h
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact_mod_cast h.trans hb
  refine (size_code_pair p.1 p.2).trans (Nat.mul_le_mul_left _ <| max_le_max ?_ ?_)
  · exact (size_code_int _).trans (Nat.add_le_add_right (Nat.size_le_size hu) _)
  · rw [hv]; exact le_rfl

private theorem small_dyadic (hE : GoodDim m C E) (j k : ℕ) :
    ∃ d : ℕ, ∀ᶠ a in C.l, ∀ w : RWord,
      w.Dyadic (Coord.d (E a)) (C.denom j a) → ‖NC.unword (E a) w‖ ≤ C.mag k a →
      (code w).size ≤ (C.n a + 2)^d := by
  have h0 (k) : ∀ᶠ a in C.l, 0 ≤ C.mag k a :=
    Eventually.of_forall fun _ => (C.mag_pos ..).le
  obtain ⟨l, hl⟩ := (hE.forward.mul (.mag k) (h0 k)).mul (.mag j) (h0 j)
  have p (k) : C.Poly (fun a => (C.denom k a).size) := (Runs.denom (m := m) k).small
  obtain ⟨d, hd⟩ := (IsPoly.const 2).mul (hE.poly.mul
    ((IsPoly.const 2).mul ((p l).succ.max (p j))).succ)
  refine ⟨d, (hd.and hl).mono fun a h w hw hb => (size_dyadic hw ?_ ?_).trans h.1⟩
  · rw [C.cast_denom]; exact C.mag_pos ..
  · rw [C.cast_denom, C.cast_denom]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (Coord.forwardOp_nonneg _)) (C.mag_pos ..).le).trans h.2

/-- Iterating a robust invariant. It suffices to be able to enter each next region
with a guard, given a computable point of the current region, as well as to enter
the initial region with a guard. Produces *some* computable point of the final region.
For instance it could be defined by an accuracy requirement; the intermediate
regions could encode the required progress of a refinement algorithm. -/
theorem iter_robust (s : ∀ a, ℕ → Set (E a))
    (hE : GoodDim .nc C E) (hn : Runs .nc C n) (hp : Polylog C.l C.n n)
    (hb : ∃ k, ∀ᶠ a in C.l, ∀ i ≤ n a, ∀ x ∈ s a i, ‖x‖ ≤ C.mag k a)
    (hr : Guarded C r) {x : ∀ a, E a}
    (hx : RunsV .nc C x) (hs : ∀ᶠ a in C.l, closedBall (x a) (r a) ⊆ s a 0)
    (hstep : ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
      ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < n (p b)) →
      ∀ ⦃y⦄, RunsV .nc D y → (∀ᶠ b in D.l, y b ∈ s (p b) (i b)) →
        ∃ z, RunsV .nc D z ∧ ∀ᶠ b in D.l, closedBall (z b) (r (p b)) ⊆ s (p b) (i b + 1)) :
    ∃ z, RunsV .nc C z ∧ ∀ᶠ a in C.l, z a ∈ s a (n a) := by
  -- Choose one rounding precision; all contexts see it.
  obtain ⟨k, hk⟩ := hr
  obtain ⟨j, hj⟩ := hE.backward.guard k
  let safe (a : α) (i : ℕ) (w : RWord) :=
    w.Dyadic (Coord.d (E a)) (C.denom j a) ∧ NC.unword (E a) w ∈ s a i
  have round {β : Type u} {D : Ctx β} {p} (e : Ext C D p) (i : β → ℕ)
      {y} (hy : RunsV .nc D y)
      (hc : ∀ᶠ b in D.l, closedBall (y b) (r (p b)) ⊆ s (p b) (i b)) :
      ∃ w, Runs .nc D w ∧ ∀ᶠ b in D.l, safe (p b) (i b) (w b) := by
    obtain ⟨w, hw, he⟩ := hy.dyadic_word (hE.lift e) j
    refine ⟨w, hw, ?_⟩
    filter_upwards [he, hc, e.tendsto.eventually (hj.and hk)] with b h sub err
    have den : C.denom j (p b) = D.denom j b := by unfold Ctx.denom; rw [e.n]
    have eps : C.eps j (p b) = D.eps j b := by unfold Ctx.eps Ctx.mag; rw [e.n]
    exact ⟨den.symm ▸ h.1, sub (mem_closedBall'.mpr
      ((eps.symm ▸ h.2).trans (err.1.trans err.2)))⟩
  obtain ⟨w, hw, he⟩ := round (.refl C) (fun _ => 0) hx hs
  refine (iter_safe safe hn hp ?_ hw he ?_).elim fun v hv =>
    ⟨_, unword hv.1, hv.2.mono fun _ h => h.2⟩
  · obtain ⟨l, hl⟩ := hb
    obtain ⟨d, hd⟩ := small_dyadic hE j l
    exact ⟨d, (hl.and hd).mono fun a h i hi _ hw => h.2 _ hw.1 (h.1 i hi _ hw.2)⟩
  · intro β D p e i hi hin v hv ha
    obtain ⟨y, hy, hs⟩ := hstep e hi hin (unword hv) (ha.mono fun _ h => h.2)
    exact round e _ hy hs

/-- Variant of `iter` allowing one extra operand available to the steps. -/
theorem iter_aux (x : ∀ a, ℕ → E a) (f : ∀ a, ℕ → E a → E a)
    (hE : GoodDim m C E) (hn : Runs m C n) (hp : Polylog C.l C.n n)
    (hx : RunsV m C (fun a => x a 0))
    (hb : ∃ k, ∀ᶠ a in C.l, ∀ i ≤ n a, ‖x a i‖ ≤ C.mag k a)
    (hr : Guarded C r) (hK : Moderate C K)
    (h : ∀ᶠ a in C.l, ∀ i < n a, ∀ y ∈ ball (x a i) (r a),
      dist (f a i y) (x a (i+1)) ≤ K a * dist y (x a i))
    {T : Type v} [Encode T] {t : α → T} (ht : Runs m C t)
    (hstep : ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
      Runs .nc D (fun b => t (p b)) →
      ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < n (p b)) →
      ∀ ⦃y⦄, RunsV .nc D y → (∀ᶠ b in D.l, y b ∈ ball (x (p b) (i b)) (r (p b))) →
        RunsV .nc D (fun b => f (p b) (i b) (y b))) :
    RunsV m C (fun a => x a (n a)) := by
  refine of_approx fun k => ?_
  let L a := 1 + max (K a) 0
  have L1 a : 1 ≤ L a := le_add_of_nonneg_right (le_max_right ..)
  have hL : Moderate C L := (Moderate.const 1).add (hK.max (.const 0))
  obtain ⟨l, hl⟩ := (hr.min (.eps k)).exists_lt
  obtain ⟨j, hj⟩ := (hL.pow hp.poly
    (Eventually.of_forall fun a => zero_le_one.trans (L1 a))).guard l
  -- error radius after i steps
  let R a (i : ℕ) := L a ^ i * C.eps j a
  have hR : ∀ᶠ a in C.l, ∀ i ≤ n a, R a i < r a ∧ R a i < C.eps k a :=
    (hj.and hl).mono fun a ha i hi => lt_min_iff.mp (((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (L1 a) hi) (C.eps_pos ..).le).trans ha.1).trans_lt ha.2)
  let s a i := closedBall (x a i) (R a i)
  let δ := C.eps (j+1)
  have grows (a) (i) : δ a + max (K a) 0 * R a i ≤ R a (i+1) := by
    have hδ : δ a ≤ R a i := (C.eps_anti (Nat.le_succ _) a).trans
      (le_mul_of_one_le_left (C.eps_pos ..).le (one_le_pow₀ (L1 a)))
    dsimp only [R, L]
    rw [pow_succ', mul_assoc, add_mul, one_mul]
    exact add_le_add_left hδ _
  -- supply the initial approximation, lengths and auxiliary operand for NC
  obtain ⟨w, hw, he⟩ := hx (j+1)
  let v a := (w a, n a, Coord.d (E a), t a)
  have hv : Runs m C v := hw.pair (hn.pair (hE.runs.pair ht))
  let B := C.more v hv.small
  have hv' : Runs .nc B v := Runs.extra
  have hE' : GoodDim .nc B E :=
    ⟨hv'.snd.snd.fst, hE.poly, hE.forward, hE.backward⟩
  have gd : Guarded B δ := Guarded.eps _
  suffices ∃ z, RunsV .nc B z ∧ ∀ᶠ a in B.l, z a ∈ s a (n a) by
    obtain ⟨z, hz, hs⟩ := this
    exact ⟨z, supply hv hz, (hR.and hs).mono fun a ha =>
      (mem_closedBall'.mp ha.2).trans (ha.1 _ le_rfl).2.le⟩
  refine iter_robust s hE' hv'.snd.fst hp ?_ gd (unword hv'.fst) ?_ ?_
  · obtain ⟨d, hd⟩ := hb
    obtain ⟨d', hd'⟩ := (Moderate.const (C := C) 1).add (.mag d)
    refine ⟨d', ((hd.and hd').and hR).mono fun a ha i hi y hy => ?_⟩
    have e1 := (mem_closedBall.mp hy).trans ((ha.2 i hi).2.le.trans (C.eps_le_one ..))
    rw [← dist_zero_right]
    exact (dist_triangle y (x a i) 0).trans
      ((add_le_add e1 ((dist_zero_right _).trans_le (ha.1.1 i hi))).trans ha.1.2)
  · refine he.mono fun a ha => closedBall_subset_closedBall' ?_
    dsimp only [R]
    rw [pow_zero, one_mul, dist_comm]
    exact (add_le_add le_rfl ha).trans (C.eps_add_self ..)
  · intro β D p e i hi hin y hy hs
    have e' := (Ext.more hv.small).trans e
    have close : ∀ᶠ b in D.l, y b ∈ ball (x (p b) (i b)) (r (p b)) :=
      ((hs.and hin).and (e'.tendsto.eventually hR)).mono fun _ h =>
        (mem_closedBall.mp h.1.1).trans_lt (h.2 _ h.1.2.le).1
    refine ⟨_, hstep e' (hv'.snd.snd.snd.lift e) hi hin hy close, ?_⟩
    filter_upwards [e'.tendsto.eventually h, hin, hs, close] with b stab hib hsb hb
    exact closedBall_subset_closedBall' ((add_le_add le_rfl ((stab _ hib _ hb).trans
      (mul_le_mul (le_max_left ..) (mem_closedBall.mp hsb)
        dist_nonneg (le_max_right ..)))).trans (grows ..))

/-- Polylogarithmic iteration of NC steps on a moderately bounded trajectory.
The steps can be evaluated on guarded neighborhoods of the exact states.
We require that `f` carries each exact state to the next, with a moderate
stability bound (combined in `h`). -/
theorem iter (x : ∀ a, ℕ → E a) (f : ∀ a, ℕ → E a → E a)
    (hE : GoodDim m C E) (hn : Runs m C n) (hp : Polylog C.l C.n n)
    (hx : RunsV m C (fun a => x a 0))
    (hb : ∃ k, ∀ᶠ a in C.l, ∀ i ≤ n a, ‖x a i‖ ≤ C.mag k a)
    (hr : Guarded C r) (hK : Moderate C K)
    (h : ∀ᶠ a in C.l, ∀ i < n a, ∀ y ∈ ball (x a i) (r a),
      dist (f a i y) (x a (i+1)) ≤ K a * dist y (x a i))
    (hstep : ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
      ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < n (p b)) →
      ∀ ⦃y⦄, RunsV .nc D y → (∀ᶠ b in D.l, y b ∈ ball (x (p b) (i b)) (r (p b))) →
        RunsV .nc D (fun b => f (p b) (i b) (y b))) :
    RunsV m C (fun a => x a (n a)) :=
  iter_aux x f hE hn hp hx hb hr hK h (Runs.const ())
    (by intro _ _ _ he _; exact fun i hi => hstep he hi)

end RunsV

theorem RunsR.iter (x : α → ℕ → X) (f : α → ℕ → X → X)
    (hn : Runs m C n) (hp : Polylog C.l C.n n)
    (hx : RunsR m C (fun a => x a 0))
    (hb : ∃ k, ∀ᶠ a in C.l, ∀ i ≤ n a, ‖x a i‖ ≤ C.mag k a)
    (hr : Guarded C r) (hK : Moderate C K)
    (h : ∀ᶠ a in C.l, ∀ i < n a, ∀ y ∈ ball (x a i) (r a),
      dist (f a i y) (x a (i+1)) ≤ K a * dist y (x a i))
    (hstep : ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
      ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < n (p b)) →
      ∀ ⦃y⦄, RunsR .nc D y → (∀ᶠ b in D.l, y b ∈ ball (x (p b) (i b)) (r (p b))) →
        RunsR .nc D (fun b => f (p b) (i b) (y b))) :
    RunsR m C (fun a => x a (n a)) :=
  RunsV.iter x f (.const _) hn hp hx hb hr hK h hstep

end OAI.MathematicalPhysics.NewtonianGravity.NC
