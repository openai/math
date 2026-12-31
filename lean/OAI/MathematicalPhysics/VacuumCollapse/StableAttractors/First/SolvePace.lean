module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Asymptotic gear bounds

Uniform algebra for O, o, UO, Uo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

public section
noncomputable section

open Filter

open scoped FastAdditive

/-! ## Uniform constants by saturation -/

lemma cv_of_ev_le {x : ℋ ℝ} (nn : Ev (0 ≤ x)) (h : ∀ ε : ℝ, 0 < ε → Ev (x ≤ ε)) : Cv x 0 :=
  tendsto_order.mpr ⟨fun _ hb => nn.mono fun a => hb.trans_le a, fun _ hb =>
    (h _ (half_pos hb)).mono fun a => a.trans_lt (half_lt_self hb)⟩

/-- If we can find an arbitrarily small positive parameter, we can take
an infinitesimal one. -/
lemma Gear.exists_tiny (p : ℋ (ℝ → Prop))
    (h : ∀ ε : ℝ, 0 < ε → Ev (∃ t : ℝ, 0 < t ∧ t ≤ ε ∧ p t)) :
    ∃ t : ℋ ℝ, Cv t 0 ∧ Ev (0 < t) ∧ Ev (p t) := by
  obtain ⟨_, c, a⟩ := Spillover.tiny (fun ε => ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧ p t) h
  simp only [Ev.exists_iff, Ev.and_iff] at a
  obtain ⟨t, pt, l, a⟩ := a
  exact ⟨t, squeeze_zero' (pt.mono le_of_lt) l c, pt, a⟩

/-- Tends to infinity. -/
@[expose] def Huge (c : ℋ ℝ) := ∀ r : ℝ, Ev (r ≤ c)

section

variable {c : ℋ ℝ}

lemma Huge.tendsto (h : Huge c) : Tendsto @c curU atTop :=
  tendsto_atTop.mpr h

lemma Huge.pos (h : Huge c) : Ev (0 < c) :=
  h.tendsto.eventually (eventually_gt_atTop 0)

lemma Huge.mono {x y : ℋ ℝ} (h : Huge x) (l : Ev (x ≤ y)) : Huge y :=
  fun r => ((h r).and l).mono fun h => h.1.trans h.2

lemma Huge.inv_cv (h : Huge c) : Cv c⁻¹ 0 :=
  h.tendsto.inv_tendsto_atTop

lemma Huge.tiny (h : Huge c) {r : ℝ} (hr : 0 < r) : Ev (1 / c ≤ r) := by
  simp only [one_div]
  exact h.inv_cv.eventually (ge_mem_nhds hr)

lemma huge_inv (h : Cv c 0) (hp : Ev (0 < c)) : Huge c⁻¹ :=
  tendsto_atTop.mp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h, hp⟩))

lemma huge_index : Huge ↑Cur.n :=
  tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp follows_n)

end

/-- To find a standard positive constant, it suffices that any huge one
(arbitrarily slowly diverging) will do. Handy to promote big-O estimates
to eventual bounds with a uniform constant. -/
lemma uniform_cost {P : ℋ (ℝ → Prop)} (h : ∀ c : ℋ ℝ, Huge c → Ev (P c)) :
    ∃ r > (0 : ℝ), Ev (P r) := by
  have a : ∀ᶠ r in atTop, Ev (P r) := Spillover.standard fun _ c => h _ (tendsto_atTop.mp c)
  exact ((eventually_gt_atTop 0).and a).exists

namespace Gear

/-! ## Algebra -/

variable {F G : Type} [Gear F] [Gear G] {T B : Bool} {s t : ℝ}

section level

variable {k : ℕ} {r q : ℝ} {f g : F} {v : G} {u : F × G}

lemma Level.fst (h : Level T k s u r) : Level T k s u.1 r := by
  cases T
  · exact ⟨h.1.fst, h.2.fst⟩
  · exact Bd.fst h

lemma Level.snd (h : Level T k s u r) : Level T k s u.2 r := by
  cases T
  · exact ⟨h.1.snd, h.2.snd⟩
  · exact Bd.snd h

lemma Level.prod (h : Level T k s f r) (l : Level T k s v r) : Level T k s (f, v) r := by
  cases T
  · exact ⟨h.1.prod l.1, h.2.prod l.2⟩
  · exact Bd.prod h l

lemma Level.has (h : Level T k s f r) : Has k s f := by cases T <;> exact h.1

variable [AddCommGroup F] [Module ℝ F] [Lawful F]

lemma Level.nonneg (h : Level T k s f r) : 0 ≤ r := by
  cases T
  · exact h.2.nonneg
  · exact Bd.nonneg h

lemma level_zero : Level T k s (0 : F) 0 := by
  cases T
  · exact ⟨has_zero, ub_zero⟩
  · exact bd_zero

lemma Level.mono (h : Level T k s f r) (l : r ≤ q) : Level T k s f q := by
  cases T
  · exact ⟨h.1, h.2.mono l⟩
  · exact Bd.mono h l

lemma Level.lower (h : Level T k s f r) (l : t ≤ s) : Level T k t f r := by
  cases T
  · exact ⟨h.1.lower l, h.2.lower l⟩
  · exact Bd.lower h l

lemma Level.add (h : Level T k s f r) (l : Level T k s g q) : Level T k s (f + g) (r + q) := by
  cases T
  · exact ⟨h.1.add l.1, h.2.add l.2⟩
  · exact Bd.add h l

lemma Level.sub (h : Level T k s f r) (l : Level T k s g q) : Level T k s (f - g) (r + q) := by
  cases T
  · exact ⟨h.1.sub l.1, h.2.sub l.2⟩
  · exact Bd.sub h l

lemma Level.neg (h : Level T k s f r) : Level T k s (-f) r := by
  cases T
  · exact ⟨h.1.neg, h.2.neg⟩
  · exact Bd.neg h

lemma Level.smul (h : Level T k s f r) (a : ℝ) : Level T k s (a • f) (|a| * r) := by
  cases T
  · exact ⟨h.1.smul a, h.2.smul a⟩
  · exact Bd.smul h a

lemma Level.patch (h : Level T k s f r) (i : ℤ) : Level T k s (scale (2 ^ i) f) r := by
  cases T
  · exact ⟨h.1.patch i, h.2.patch i⟩
  · exact Bd.patch h i

lemma Level.uloc (h : Level T k s f r) (hk : 0 < k) : Level false k s f r := by
  cases T
  · exact h
  · exact ⟨h.1, Bd.ub h hk⟩

end level

variable {k : ℋ ℕ} {r q : ℋ ℝ} {f g : ℋ F} {u : ℋ (F × G)}

lemma Pace.big (h : Pace T B k s f r) : Pace T true k s f r := by
  cases B
  · exact ⟨1, one_pos, h 1 one_pos⟩
  · exact h

lemma Pace.unit (h : Pace T false k s f r) : Ev (Level T k s f r) := by
  simpa only [one_mul] using h 1 one_pos

lemma pace_big (h : Ev (Level T k s f r)) : Pace T true k s f r :=
  ⟨1, one_pos, by simpa only [one_mul] using h⟩

lemma Pace.any (h : Pace T false k s f r) : Pace T B k s f r := by
  cases B
  · exact h
  · exact h.big

lemma Pace.has (h : Pace T B k s f r) : Ev (Has k s f) := by
  obtain ⟨_, _, a⟩ := h.big
  exact a.mono (fun h => h.has)

lemma Pace.map (h : Pace T B k s f r)
    {T' : Bool} {k' : ℋ ℕ} {v : ℋ G}
    (l : ∀ M : ℝ, 0 < M → Ev (Level T k s f (M * r)) → Ev (Level T' k' t v (M * q))) :
    Pace T' B k' t v q := by
  cases B
  · exact fun M hm => l M hm (h M hm)
  · obtain ⟨M, m, a⟩ := h
    exact ⟨M, m, l M m a⟩

lemma Pace.fst (h : Pace T B k s u r) : Pace T B k s u.1 r :=
  h.map fun _ _ a => a.mono fun b => b.fst

lemma Pace.snd (h : Pace T B k s u r) : Pace T B k s u.2 r :=
  h.map fun _ _ a => a.mono fun b => b.snd

lemma Pace.congr (h : Pace T B k s f r) (e : Ev (f = g)) : Pace T B k s g r := by
  refine h.map fun _ _ a => ?_
  evt [a, e]
  rwa [← e]

lemma Pace.rcongr (h : Pace T B k s f r) (e : Ev (r = q)) : Pace T B k s f q := by
  refine h.map fun _ _ a => ?_
  evt [a, e]
  rwa [← e]

lemma big_norm (h : Ev (Has k s f)) : O k s f (norm k s f) :=
  pace_big (h.mono fun a => a.bd)

variable [AddCommGroup F] [Module ℝ F] [Lawful F]

lemma Pace.nn (h : Pace T B k s f r) : Ev (0 ≤ r) := by
  obtain ⟨_, m, a⟩ := h.big
  exact a.mono fun b => nonneg_of_mul_nonneg_right b.nonneg m

lemma Pace.mono (h : Pace T B k s f r) (l : Ev (r ≤ q)) : Pace T B k s f q := by
  refine h.map fun _ m a => ?_
  evt [a, l]
  exact a.mono (mul_le_mul_of_nonneg_left l m.le)

lemma Pace.lower (h : Pace T B k s f r) (l : t ≤ s) : Pace T B k t f r :=
  h.map fun _ _ a => a.mono fun b => b.lower l

lemma Pace.neg (h : Pace T B k s f r) : Pace T B k s (-f) r :=
  h.map fun _ _ a => a.mono fun b => b.neg

lemma Pace.patch (h : Pace T B k s f r) (i : ℋ ℤ) : Pace T B k s (scale (2 ^ i) f) r :=
  h.map fun _ _ a => a.mono fun b => b.patch i

lemma pace_zero (hr : Ev (0 ≤ r)) : Pace T B k s (0 : ℋ F) r := by
  apply Pace.any
  exact fun _ m => hr.mono fun l => level_zero.mono (mul_nonneg m.le l)

lemma Pace.uloc (h : Pace T B k s f r) (hk : Ev (0 < k)) : Pace false B k s f r := by
  refine h.map fun _ _ a => ?_
  evt [a, hk]
  exact a.uloc hk

lemma Pace.globalize (h : Pace false B k s f r) : Pace true B k s f (√k * r) := by
  refine h.map fun _ _ a => ?_
  evt [a]
  rw [mul_left_comm]
  exact a.2.bd a.1.periodic

lemma Pace.smul (h : Pace T B k s f r) (a : ℋ ℝ) :
    Pace T B k s (a • f) (|a| * r) := by
  refine h.map fun _ _ b => ?_
  evt [b]
  rw [mul_left_comm]
  exact b.smul a

lemma Pace.relax (h : Pace T B k s f r) {C : ℝ} (hc : 0 < C) (l : Ev (r ≤ C * q)) :
    Pace T B k s f q := by
  cases B
  · intro M m
    have a := h (M / C) (div_pos m hc)
    evt [a, l]
    refine a.mono ((mul_le_mul_of_nonneg_left l (div_pos m hc).le).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
  · obtain ⟨M, m, a⟩ := h
    refine ⟨M * C, mul_pos m hc, ?_⟩
    evt [a, l]
    rw [mul_assoc]
    exact a.mono (mul_le_mul_of_nonneg_left l m.le)

lemma Pace.dom (h : Pace T B k s f r) (l : ordinary.Dom r q) (hq : Ev (0 ≤ q)) :
    Pace T B k s f q := by
  obtain ⟨C, l⟩ := l
  apply h.relax (lt_of_lt_of_le one_pos (le_max_left 1 C))
  evt [l, hq]
  rw [Real.norm_eq_abs, abs_of_nonneg hq] at l
  exact (le_abs_self r).trans (l.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hq))

lemma Pace.const_smul (h : Pace T B k s f r) (a : ℝ) : Pace T B k s (a • f) r := by
  apply (h.smul a).relax (lt_of_lt_of_le one_pos (le_max_left 1 |a|))
  exact h.nn.mono fun l => mul_le_mul_of_nonneg_right (le_max_right ..) l

lemma Pace.prod [AddCommGroup G] [Module ℝ G] [Lawful G] {v : ℋ G}
    (h : Pace T B k s f r) (l : Pace T B k s v r) : Pace T B k s (f, v) r := by
  have hr := h.nn
  cases B
  · intro M m
    evt [h M m, l M m] with a b
    exact a.prod b
  · obtain ⟨M, m, a⟩ := h
    obtain ⟨N, n, b⟩ := l
    exact ⟨max M N, m.trans_le (le_max_left ..), by
      evt [a, b, hr]
      exact (a.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hr)).prod
        (b.mono (mul_le_mul_of_nonneg_right (le_max_right ..) hr))⟩

lemma Pace.add (h : Pace T B k s f r) (l : Pace T B k s g r) : Pace T B k s (f + g) r := by
  refine Pace.relax (r := 2 * r) ?_ two_pos (Ev.all le_rfl)
  refine (h.prod l).map fun _ _ a => ?_
  evt [a]
  rw [mul_left_comm, two_mul]
  exact a.fst.add a.snd

lemma Pace.sub (h : Pace T B k s f r) (l : Pace T B k s g r) : Pace T B k s (f - g) r :=
  (h.add l.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

lemma Pace.add' (h : Pace T B k s f r) (l : Pace T B k s g q) :
    Pace T B k s (f + g) (r + q) :=
  (h.mono (l.nn.mono fun hq => le_add_of_nonneg_right hq)).add
    (l.mono (h.nn.mono fun hr => le_add_of_nonneg_left hr))

lemma pace_sum {ι : Type*} {S : Finset ι} {a : ℋ (ι → F)}
    (hr : Ev (0 ≤ r)) (h : ∀ i ∈ S, Pace T B k s (a i) r) :
    Pace T B k s (∑ i ∈ S, a i) r :=
  seq_sum_induction (fun x => Pace T B k s x r) Pace.add (pace_zero hr) h

/-! ## Orders and convergence -/

lemma Pace.norm_dom (h : Pace true B k s f r) : ordinary.Dom (norm k s f) r := by
  obtain ⟨M, m, a⟩ := h.big
  refine ⟨M, ?_⟩
  evt [a]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ..)]
  exact a.2.trans (mul_le_mul_of_nonneg_left (le_abs_self r) m.le)

lemma Pace.small (h : Pace T B k s f r)
    (l : ∀ C : ℝ, 0 < C → Ev (r ≤ C * q)) : Pace T false k s f q := by
  obtain ⟨N, n, a⟩ := h.big
  intro M m
  have b := l (M / N) (div_pos m n)
  evt [a, b]
  refine a.mono ((mul_le_mul_of_nonneg_left b n.le).trans ?_)
  rw [← mul_assoc, mul_div_cancel₀ _ n.ne']

lemma Pace.tiny (h : Pace T B k s f r) (l : Cv r 0) : Pace T false k s f 1 := by
  refine h.small fun C c => ?_
  simp only [mul_one]
  exact l.eventually (ge_mem_nhds c)

lemma Pace.tiny_mul {a : ℋ ℝ} (h : Pace T B k s f (a * r)) (l : Cv a 0)
    (hr : Ev (0 ≤ r)) : Pace T false k s f r := by
  refine h.small fun C c => ?_
  have e : Ev (a ≤ C) := l.eventually (ge_mem_nhds c)
  evt [e, hr]
  exact mul_le_mul_of_nonneg_right e hr

lemma Pace.cv_smul {a : ℋ ℝ} (h : Pace T B k s f r) (l : Cv a 0) :
    Pace T false k s (a • f) r :=
  (h.smul a).tiny_mul (by simpa only [abs_zero] using l.abs) h.nn

lemma Pace.norm_cv (h : o k s f 1) : Cv (norm k s f) 0 := by
  refine cv_of_ev_le (Ev.all (norm_nonneg ..)) fun ε he => ?_
  evt [h ε he] with h
  rw [mul_one] at h
  exact h.2

lemma tiny_of_norm (h : Ev (Has k s f)) (l : Cv (norm k s f) 0) :
    o k s f 1 := (big_norm h).tiny l

omit [AddCommGroup F] [Module ℝ F] [Lawful F] in
/-- Extract a positive infinitesimal multiplier from a little-o estimate. -/
lemma Pace.factor (h : Pace T false k s f r) :
    ∃ t : ℋ ℝ, Cv t 0 ∧ Ev (0 < t) ∧ Ev (Level T k s f (t * r)) :=
  Spillover.tiny_pos (fun t => Level T k s f (t * r)) h

/-- Upgrade: if a big-O estimate on `f` implies the same rate on `v`,
a little-o estimate on `f` does too. -/
lemma Pace.upgrade {T' : Bool} {v : ℋ G} {k' : ℋ ℕ}
    [AddCommGroup G] [Module ℝ G] [Lawful G]
    (h : Pace T B k s f r)
    (l : ∀ d : ℋ ℝ, Pace T true k s f d → Pace T' true k' t v d) :
    Pace T' B k' t v r := by
  cases B
  · obtain ⟨a, c, _, e⟩ := h.factor
    exact (l _ (pace_big e)).tiny_mul c h.nn
  · exact l r h

lemma Pace.strip_cv (h : Uo k s f 1) (i : ℋ ℤ) : Cv (strip i s f) 0 := by
  refine cv_of_ev_le (Ev.all (strip_nonneg ..)) fun ε he => ?_
  evt [h ε he] with h
  rw [mul_one] at h
  exact h.2.strip_le _

lemma tiny_of_strip (h : Ev (Has k s f)) (l : ∀ i : ℋ ℤ, Cv (strip i s f) 0) :
    Uo k s f 1 := by
  intro ε e
  have a : Ev (∀ i, strip i s f ≤ ε) :=
    Ev.forall_iff.mpr fun i => (l i).eventually (ge_mem_nhds e)
  evt [a, h]
  rw [mul_one]
  exact ⟨h, (h.ub_iff_strip ε).mpr a⟩

lemma Pace.huge (h : Pace T B k s f r) {C : ℋ ℝ} (hc : Huge C) :
    Ev (Level T k s f (C * r)) := by
  obtain ⟨M, _, a⟩ := h.big
  evt [a, hc M, h.nn] with a l p
  exact a.mono (mul_le_mul_of_nonneg_right l p)

/-- Uniform bound from testing every index. -/
lemma pace_uniform {I : ℋ (Type*)} [∀ [Cur], Nonempty I]
    (x : ℋ (I → F)) (d : ℋ (I → ℝ)) (p : ℋ (I → Prop))
    (h : ∀ i : ℋ I, Ev (p i) → Pace T true k s (x i) (d i)) :
    ∃ M : ℝ, 0 < M ∧ Ev (∀ i, p i → Level T k s (x i) (M * d i)) :=
  uniform_cost fun _ hc => Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).huge hc

end Gear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
