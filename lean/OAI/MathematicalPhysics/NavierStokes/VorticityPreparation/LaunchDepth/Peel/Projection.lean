module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Action.Filtered

/-!
# Projecting a word onto a target degree i

This is a projection in a filtered sense; the output may still have
higher coefficients.

For positive target i, at each stage k > 0 use a signed dilation pattern.
It multiplies leading discrepancies by factors: in degree i by 1,
and (if k ≠ i) in degree k by 0.
We impose an overall budget (`Projector`) including the projection
of a single unit event, for each number of stages, and accumulated
multipliers.

With unlimited stages it kills degrees below i, and inputs
agreeing through degree i give outputs acting the same (if i standard).
Degree conclusions refer to standard degrees. We use induction on
standard degree, not induction on the number of stages; see
`Projector.evolution` (NI telescoping).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Peel

open Analysis.AsymptoticField Asymptotic.Hyper Action

variable {α β : Type}

section

/-! ## Syntax budget -/

variable [Scale]

structure Tight (d : Hyper ℝ) : Prop where
  slow : d.Slow
  ne : d ≠ 0
  inv : d⁻¹.Slow

theorem Tight.neg {d} (h : Tight d) : Tight (-d) :=
  ⟨h.slow.neg, neg_ne_zero.mpr h.ne, by rw [inv_neg]; exact h.inv.neg⟩

theorem Tight.mul {c d} (h : Tight c) (g : Tight d) : Tight (c * d) :=
  ⟨h.slow.mul g.slow, mul_ne_zero h.ne g.ne, by rw [mul_inv]; exact h.inv.mul g.inv⟩

theorem tight_one : Tight 1 := ⟨Hyper.slow_one, one_ne_zero, by rw [inv_one]; exact Hyper.slow_one⟩

/-- Syntax budget at standard cutoff. -/
structure Sound (A : Hyper α → Prop) (w : Excursion.Schedule α) : Prop where
  len : w.length.FiniteN
  member ⦃e⦄ : e ∈ w → Tight e.dur ∧ A e.atom

namespace Sound

variable {A : Hyper α → Prop}
variable {w v : Excursion.Schedule α}

theorem fits (h : Sound A w) : Excursion.ScheduleFits A w :=
  ⟨h.len.small, fun _ he => (h.member he).1.slow, fun _ he => (h.member he).2⟩

theorem nil : Sound A Hyper.nil :=
  ⟨by rw [Hyper.length_nil]; exact Hyper.finiteN_zero, by simp⟩

theorem pureList {e : Excursion.Event α} (ht : Tight e.dur ∧ A e.atom) : Sound A e.pureList :=
  ⟨by rw [Hyper.length_pureList]; exact Hyper.finiteN_one, by simpa⟩

theorem unit {a} (ha : A a) : Sound A a.unit := by
  rw [unit_eq]
  apply pureList
  rw [atom_event, dur_event]
  exact ⟨tight_one, ha⟩

theorem append (h : Sound A w) (k : Sound A v) : Sound A (w ++ v) :=
  ⟨by rw [Hyper.length_append]; exact h.len.add k.len,
    fun _ he => (Hyper.mem_append.mp he).elim (h.member ·) (k.member ·)⟩

theorem back (h : Sound A w) : Sound A w.back := by
  refine ⟨by rw [length_back]; exact h.len, fun e he => ?_⟩
  obtain ⟨p, hp, ha, hd⟩ := of_mem_back he
  rw [hd, ha]
  exact ⟨(h.member hp).1.neg, (h.member hp).2⟩

theorem dil (h : Sound A w) {d} (ht : Tight d) : Sound A (w.dil d) := by
  refine ⟨by rw [length_dil]; exact h.len, fun e he => ?_⟩
  obtain ⟨p, hp, ha, hd⟩ := of_mem_dil he
  rw [hd, ha]
  exact ⟨ht.mul (h.member hp).1, (h.member hp).2⟩

theorem moved {A B : Hyper ℕ → Prop} {w : Excursion.Schedule ℕ} (h : Sound A w)
    {j : Hyper ℕ} (ha : ∀ ⦃k⦄, A k → B (j + k)) : Sound B (w.moved j) := by
  unfold Hyper.moved
  refine ⟨by rw [length_recolor]; exact h.len, fun e he => ?_⟩
  obtain ⟨p, hp, ea, hd⟩ := of_mem_recolor he
  rw [hd, show e.atom = j + p.atom by rw [ea]; transfer t; rfl]
  exact ⟨(h.member hp).1, ha (h.member hp).2⟩

theorem bind_range {n : Hyper ℕ} {f : Hyper (ℕ → Excursion.Word α)}
    (hn : n.FiniteN) (h : ∀ j < n, Sound A (f j)) :
    Sound A (n.irange.bind f) := by
  refine hn.induction ?_ fun i hi ih => ?_
  · rw [show (0 : Hyper ℕ).irange.bind f = Hyper.nil by transfer t; rfl]
    exact nil
  rw [show (i + 1).irange.bind f = i.irange.bind f ++ f i by
    transfer t; simp [List.range_succ]]
  exact ih.append (h i hi)

end Sound

end

section

/-! ## Two opposite-sign dilations to realize any multiplier x at i -/

namespace RealPattern

def plus (i : ℕ) (x : ℝ) := (1 + max x 0) ^ ((i : ℝ)⁻¹)

def spread (i : ℕ) (x : ℝ) (w : Excursion.Word α) : Excursion.Word α :=
  w.dil (plus i x) ++ (w.dil (plus i (-x))).back

def moment (i : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  plus i x ^ n - plus i (-x) ^ n

theorem range (i : ℕ) (x : ℝ) :
    1 ≤ plus i x ∧ plus i x ≤ 1 + |x| := by
  rcases i.eq_zero_or_pos with rfl | hi
  · simp [plus]
  have h : 1 ≤ 1 + max x 0 := by simp
  refine ⟨Real.one_le_rpow h (by positivity), ?_⟩
  exact (Real.rpow_le_self_of_one_le h (inv_le_one_of_one_le₀ (by exact_mod_cast hi))).trans
    (add_le_add le_rfl (max_le (le_abs_self x) (abs_nonneg x)))

theorem plus_pos (i x) : 0 < plus i x :=
  zero_lt_one.trans_le (range i x).1

theorem moment_target {i} (hi : 0 < i) (x) : moment i x i = x := by
  unfold moment plus
  rw [Real.rpow_inv_natCast_pow (by positivity) hi.ne',
      Real.rpow_inv_natCast_pow (by positivity) hi.ne']
  grind

end RealPattern

def plus (i : Hyper ℕ) (x : Hyper ℝ) : Hyper ℝ :=
  ⌜RealPattern.plus ↧i ↧x⌝

def spread (i : Hyper ℕ) (x : Hyper ℝ) (w : Excursion.Schedule α) : Excursion.Schedule α :=
  w.dil (plus i x) ++ (w.dil (plus i (-x))).back

def moment (i : Hyper ℕ) (x : Hyper ℝ) (n : Hyper ℕ) : Hyper ℝ :=
  (plus i x).ipow n - (plus i (-x)).ipow n

variable {i : Hyper ℕ} {x : Hyper ℝ}

theorem moment_target (hi : 0 < i) (x) : moment i x i = x := by
  transfer j [hi]; exact RealPattern.moment_target hi _

@[simp] theorem spread_nil (i x) : spread i x
    (Hyper.nil : Excursion.Schedule α) = Hyper.nil := by simp [spread]

variable [Scale]

structure Wide (x : Hyper ℝ) : Prop where
  lower : 1 ≤ x
  slow : x.Slow

theorem Wide.pos (h : Wide x) : 0 < x := zero_lt_one.trans_le h.lower

theorem Wide.tight (h : Wide x) : Tight x :=
  ⟨h.slow, h.pos.ne', Hyper.slow_one.of_le (inv_nonneg.mpr h.pos.le)
    (inv_le_one_of_one_le₀ h.lower)⟩

theorem plus_wide (i : Hyper ℕ) (hx : x.Slow) : Wide (plus i x) := by
  obtain ⟨l, u⟩ : 1 ≤ plus i x ∧ plus i x ≤ 1 + |x| := by
    transfer j; exact RealPattern.range _ _
  exact ⟨l, (Hyper.slow_one.add hx.abs).of_le (zero_le_one.trans l) u⟩

theorem Sound.spread {A : Hyper α → Prop} {w : Excursion.Schedule α}
    (h : Sound A w) (i) (hx : x.Slow) : Sound A (spread i x w) :=
  (h.dil (plus_wide i hx).tight).append (h.dil (plus_wide i hx.neg).tight).back

theorem rep_moment (i) (hx : x.Slow) (n : ℕ) :
    (moment i x (Hyper.std n)).ProjectsTo ((plus i x).col ^ n - (plus i (-x)).col ^ n) := by
  rw [moment, Hyper.ipow_std, Hyper.ipow_std]
  exact ((plus_wide i hx).slow.moderate.represents.pow n).sub
    ((plus_wide i hx.neg).slow.moderate.represents.pow n)

variable {X I : Type} {A : Excursion.Action α X I} {L : Lens A} {w v : Excursion.Schedule α} {n : ℕ}

theorem spread_cut (i) (hx : x.Slow) (c : L.Cut n w v) :
    L.Cut n (spread i x w) (spread i x v) ∧
    ∀ t : L.Test, t.diff n (spread i x w) (spread i x v) =
      (moment i x (Hyper.std n)).col * t.diff n w v := by
  have a := plus_wide i hx
  have b := plus_wide i hx.neg
  have ca := c.dil a.pos a.slow
  have cb := c.dil b.pos b.slow
  refine ⟨ca.append cb.back, fun t => ?_⟩
  rw [spread, spread, ca.diff_append cb.back, cb.diff_back,
      c.diff_dil a.pos a.slow, c.diff_dil b.pos b.slow,
      (rep_moment i hx n).col]
  ring

end

/-! ## Projection: signed recipe at each stage -/

namespace RealPattern

/- Triple ("twice") uses two copies minus one copy scaled by r.
The choice kills at k if k ≠ i; then spread to adjust back to
multiplier 1 at i. -/
def r (i k : ℕ) := if i = k then 1 else (2 : ℝ) ^ ((k : ℝ)⁻¹)
def factor (i k : ℕ) := (2 - r i k ^ i)⁻¹

def weight (i k n : ℕ) := moment i (factor i k) n * (2 - r i k ^ n)

def segment (i n s t : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ioc s t, weight i k n

theorem lower (i k) : 1 ≤ r i k := by
  unfold r
  split
  · exact le_rfl
  exact Real.one_le_rpow (by norm_num) (by positivity)

variable {i k : ℕ}

theorem power (hk : 0 < k) (h : i ≠ k) :
    1 < r i k ∧ r i k ^ k = 2 := by
  rw [r, ite_eq_right h]
  exact ⟨Real.one_lt_rpow (by norm_num) (by positivity),
    Real.rpow_inv_natCast_pow (by norm_num) hk.ne'⟩

theorem kill (hk : 0 < k) (h : i ≠ k) : weight i k k = 0 := by
  rw [weight, (power hk h).2, sub_self, mul_zero]

theorem keep (hi : 0 < i) (hk : 0 < k) : weight i k i = 1 := by
  rw [weight, moment_target hi, factor]
  apply inv_mul_cancel₀
  by_cases e : i = k
  · rw [r, ite_eq_left e, one_pow]
    norm_num
  obtain ⟨hr, p⟩ := power hk e
  rw [← p]
  exact sub_ne_zero.mpr ((pow_right_strictMono₀ hr).injective.ne (Ne.symm e))

def twice (r : ℝ) (w : Excursion.Word α) : Excursion.Word α :=
  w ++ w ++ (w.dil r).back

def stage (i k : ℕ) (w : Excursion.Word α) : Excursion.Word α :=
  spread i (factor i k) (twice (r i k) w)

def proj (i : ℕ) : ℕ → Excursion.Word α → Excursion.Word α
  | 0 => id
  | k + 1 => stage i (k + 1) ∘ proj i k

open Word

theorem proj_nil (i t : ℕ) : proj i t ([] : Excursion.Word α) = [] := by
  induction t with
  | zero => rfl
  | succ t ih => simp [proj, ih, stage, spread, twice]

theorem proj_recolor (w : Excursion.Word α) (f : α → β) (i t) :
    (proj i t w).recolor f = proj i t (w.recolor f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [proj, Function.comp_apply, stage, spread, twice, recolor_append,
      recolor_dil, recolor_back, ih]

theorem proj_subst (w : Excursion.Word α) (f : α → Excursion.Word β) (i t) :
    (proj i t w).subst f = proj i t (w.subst f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [proj, Function.comp_apply, stage, spread, twice, subst_append, subst_back,
      subst_dil _ (plus_pos ..), subst_dil _ (zero_lt_one.trans_le (lower ..)), ih]

end RealPattern

def ratio (i k : Hyper ℕ) : Hyper ℝ := ⌜RealPattern.r ↧i ↧k⌝
def factor (i k : Hyper ℕ) : Hyper ℝ := ⌜RealPattern.factor ↧i ↧k⌝

def weight (i k n : Hyper ℕ) : Hyper ℝ :=
  moment i (factor i k) n * (2 - (ratio i k).ipow n)

def twice (r : Hyper ℝ) (w : Excursion.Schedule α) : Excursion.Schedule α :=
  w ++ w ++ (w.dil r).back

def stage (i k : Hyper ℕ) (w : Excursion.Schedule α) : Excursion.Schedule α :=
  spread i (factor i k) (twice (ratio i k) w)

def proj (i t : Hyper ℕ) (w : Excursion.Schedule α) : Excursion.Schedule α :=
  ⌜RealPattern.proj ↧i ↧t ↧w⌝

@[simp] theorem proj_base (i) (w : Excursion.Schedule α) : proj i 0 w = w := by
  transfer j; rfl

theorem proj_step (i k) (w : Excursion.Schedule α) :
    proj i (k + 1) w = stage i (k + 1) (proj i k w) := by
  transfer j; rfl

@[simp] theorem proj_nil (i k) : proj i k (Hyper.nil : Excursion.Schedule α) = Hyper.nil := by
  transfer j; exact RealPattern.proj_nil ..

theorem moved_proj (w : Excursion.Schedule ℕ) (i t l) :
    (proj i t w).moved l = proj i t (w.moved l) := by
  transfer j; exact RealPattern.proj_recolor ..

def segment (i n s t : Hyper ℕ) : Hyper ℝ :=
  ⌜RealPattern.segment ↧i ↧n ↧s ↧t⌝

theorem segment_self (i n s) : segment i n s s = 1 := by
  transfer j; simp [RealPattern.segment]

theorem segment_step (i n) {s t : Hyper ℕ} (h : s < t) :
    segment i n s t = segment i n (s + 1) t * weight i (s + 1) n := by
  transfer j [h]
  simp only [RealPattern.segment]
  rw [← Finset.prod_Ioc_consecutive _ (Nat.le_succ _) h, Nat.Ioc_succ_singleton,
    Finset.prod_singleton, mul_comm]
  rfl

variable {i k d : Hyper ℕ}

theorem segment_keep (hi : 0 < i) (s t) : segment i i s t = 1 := by
  transfer j [hi]
  exact Finset.prod_eq_one fun k hk =>
    RealPattern.keep hi ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1)

theorem segment_kill {s n t} (hs : s < n) (ht : n ≤ t) (hne : n ≠ i) :
    segment i n s t = 0 := by
  transfer j [hs, ht, hne]
  exact Finset.prod_eq_zero (Finset.mem_Ioc.mpr ⟨hs, ht⟩)
    (RealPattern.kill ((Nat.zero_le _).trans_lt hs) (Ne.symm hne))

/-! ## Projection budget -/

/-- Projecting the unit: the general projection substitutes into this. -/
def template (i k : Hyper ℕ) : Excursion.Schedule Unit :=
  proj i k (Hyper.std ()).unit

variable [Scale]

@[mk_iff] structure Step (i k : Hyper ℕ) : Prop where
  ratio_slow : (ratio i k).Slow
  factor_slow : (factor i k).Slow

theorem Step.wide (g : Step i k) : Wide (ratio i k) :=
  ⟨by transfer j; exact RealPattern.lower .., g.ratio_slow⟩

theorem step_finite (fi : i.FiniteN) (fk : k.FiniteN) : Step i k := by
  obtain ⟨i, rfl⟩ := fi
  obtain ⟨k, rfl⟩ := fk
  exact ⟨Hyper.slow_std (RealPattern.r i k), Hyper.slow_std (RealPattern.factor i k)⟩

theorem Sound.projection {A : Hyper α → Prop} {w : Excursion.Schedule α}
    (h : Sound A w) (fi : i.FiniteN) (fk : k.FiniteN) :
    Sound A (proj i k w) := by
  refine fk.induction (by simpa) fun t ht ih => ?_
  rw [proj_step]
  have g := step_finite fi (fk.mono (Hyper.hsucc_le ht))
  exact ((ih.append ih).append (ih.dil g.wide.tight).back).spread i g.factor_slow

/-- Budget for projection at a particular i. -/
@[mk_iff] structure Projector (i d : Hyper ℕ) : Prop where
  pos : 0 < i
  small : d.Small
  step : ∀ k ≤ d, Step i k
  fits : ∀ k ≤ d, Excursion.ScheduleFits (fun _ => True) (template i k)
  products : ∀ n ≤ d, ∀ s ≤ d, ∀ t ≤ d, (segment i n s t).Slow

theorem finite_projector (hi : 0 < i) (fi : i.FiniteN) (fd : d.FiniteN) :
    Projector i d := by
  refine ⟨hi, fd.small, fun k hk => step_finite fi (fd.mono hk), ?_, ?_⟩
  · intro k hk
    apply Sound.fits
    exact (Sound.unit trivial).projection fi (fd.mono hk)
  · intro n hn s hs t ht
    obtain ⟨i, rfl⟩ := fi
    obtain ⟨n, rfl⟩ := fd.mono hn
    obtain ⟨s, rfl⟩ := fd.mono hs
    obtain ⟨t, rfl⟩ := fd.mono ht
    exact Hyper.slow_std (RealPattern.segment i n s t)

theorem Projector.fit (p : Projector i d) (hk : k ≤ d)
    {A : Hyper α → Prop} {w : Excursion.Schedule α} (hw : Excursion.ScheduleFits A w) :
    Excursion.ScheduleFits A (proj i k w) := by
  let f : Hyper (Unit → Excursion.Word α) := ⌜fun _ => ↧w⌝
  rw [show proj i k w = (template i k).subst f by
    transfer j; rw [RealPattern.proj_subst, Word.subst_unit]]
  refine ScheduleFits.subst (p.fits k hk) fun b _ => ?_
  rwa [show f b = w by transfer j; rfl]

/-! ## Projection on discrepancies -/

theorem Step.rep (g : Step i k) (n : ℕ) :
    (weight i k (Hyper.std n)).ProjectsTo
      ((moment i (factor i k) (Hyper.std n)).col * (2 - (ratio i k).col ^ n)) := by
  rw [weight, Hyper.ipow_std]
  have one := (Hyper.slow_one (K := ℝ)).moderate.represents
  rw [Hyper.col_one] at one
  rw [← one_add_one_eq_two, ← one_add_one_eq_two]
  exact (rep_moment i g.factor_slow n).moderate.represents.mul
    ((one.add one).sub (g.ratio_slow.moderate.represents.pow n))

variable {X I : Type} {A : Excursion.Action α X I} {L : Lens A} {w v : Excursion.Schedule α} {n : ℕ}

theorem stage_diff (g : Step i k) (c : L.Cut n w v) (t : L.Test) :
    t.diff n (stage i k w) (stage i k v) =
      (weight i k (Hyper.std n)).col * t.diff n w v := by
  have cr := c.dil g.wide.pos g.ratio_slow
  rw [stage, stage, twice, twice,
    (spread_cut i g.factor_slow ((c.append c).append cr.back)).2,
    (c.append c).diff_append cr.back, c.diff_append c,
    cr.diff_back, c.diff_dil g.wide.pos g.ratio_slow, (g.rep n).col]
  ring

namespace Projector

open Lens

variable (p : Projector i d)
include p

theorem pair (h : L.Pair w v) (hk : k ≤ d) :
    L.Pair (proj i k w) (proj i k v) :=
  ⟨p.fit hk h.left, p.fit hk h.right, fun s => by rw [h.nil s, proj_nil]⟩

variable (big : d.Big)
include big

/-- Track the degree-n discrepancy from s to k, given agreement below n
throughout. Locally the stage formula applies; to telescope, multiply by
remaining segment. -/
theorem evolution (hk : k ≤ d) {s} (hs : s ≤ k)
    (c : ∀ j ∈ Set.Icc s k, L.Cut n (proj i j w) (proj i j v)) (t : L.Test) :
    t.diff n (proj i k w) (proj i k v) =
      (segment i (Hyper.std n) s k).col * t.diff n (proj i s w) (proj i s v) := by
  have ni : NearlyInternalOn (fun j => t.diff n (proj i j w) (proj i j v)) (Set.Icc s k) :=
    ((t.ni n).comp (by ni_hyper) (fun j hj => (c j hj).left)).sub
      ((t.ni n).comp (by ni_hyper) (fun j hj => (c j hj).right))
  have mod (j) (hj : j ≤ k) : (segment i (Hyper.std n) j k).Moderate :=
    (p.products _ (big n) _ (hj.trans hk) _ hk).moderate
  have nic : NearlyInternalOn (fun j => (segment i (Hyper.std n) j k).col) (Set.Icc s k) :=
    NearlyInternalOn.hcol (by ni_hyper) fun _ h => mod _ h.2
  have e := Hyper.telescope_eq hs (p.small.mono hk).poly (nic.mul ni) (by
    intro j sj hj
    have g := p.step _ ((Hyper.hsucc_le hj).trans hk)
    rw [proj_step i j, proj_step i j, stage_diff g (c j ⟨sj, hj.le⟩), segment_step _ _ hj,
        (mod _ (Hyper.hsucc_le hj)).col_mul (g.rep n).moderate, mul_assoc])
  rw [segment_self, Hyper.col_one, one_mul] at e
  exact e.symm

theorem preserve (c : L.Cut n w v) :
    ∀ k ≤ d, L.Cut n (proj i k w) (proj i k v) := by
  induction n with
  | zero =>
    exact fun k hk => (p.pair c.toPair hk).cut_one.mono (by omega)
  | succ n ih =>
    have g := ih (c.mono (Nat.le_succ _))
    intro k hk
    refine (g k hk).succ fun t => ?_
    rw [p.evolution big hk zero_le (fun j hj => g j (hj.2.trans hk)),
        proj_base, proj_base, c.eq t n (Nat.lt_succ_self n), mul_zero]

/-- Lift through degree n. Only if the target is reached
must we assume through-target agreement. -/
theorem rounds (h : L.Pair w v)
    (match_target : ∀ j ≤ n, Hyper.std j = i → L.Cut (j + 1) w v) :
    ∀ k ≤ d, Hyper.std n ≤ k → L.Cut (n + 1) (proj i k w) (proj i k v) := by
  induction n with
  | zero => exact fun k hk _ => (p.pair h hk).cut_one
  | succ n ih =>
    by_cases e : Hyper.std (n + 1) = i
    · exact fun k hk _ => p.preserve big (match_target _ le_rfl e) k hk
    have g := ih fun j hj => match_target j (Nat.le_succ_of_le hj)
    intro k hk hk'
    have l : Hyper.std n < Hyper.std (n + 1) := Hyper.lt_hsucc _
    have lk := l.le.trans hk'
    refine (g k hk lk).succ fun t => ?_
    rw [p.evolution big hk lk (fun j hj => g j (hj.2.trans hk) hj.1),
        segment_kill l hk' e, Hyper.col_zero, zero_mul]

theorem below (h : L.Pair w v) (hn : Hyper.std n ≤ i) :
    L.Cut n (proj i d w) (proj i d v) := by
  cases n with
  | zero => exact (p.pair h le_rfl).cut_one.mono (by omega)
  | succ n =>
    refine p.rounds big h ?_ d le_rfl (big n)
    intro j hj e
    exact absurd e ((Hyper.std_nat_strictMono (Nat.lt_succ_of_le hj)).trans_le hn).ne

/-- Projection kills all discrepancies below the target. -/
theorem central (L : Lens A) (hw : A.Fits w) (hn : Hyper.std n ≤ i) :
    L.Cut n (proj i d w) Hyper.nil := by
  simpa using p.below big (L.one hw) hn

/-- Preserve the target coefficient (on words good below the target). -/
theorem coeff (c : L.Cut n w Hyper.nil) (e : Hyper.std n = i) (t : L.Test) :
    A.coeff (proj i d w) t.x t.i n = A.coeff w t.x t.i n := by
  have h := p.evolution big le_rfl zero_le (fun j hj => p.preserve big c j hj.2) t
  rw [e, segment_keep p.pos, Hyper.col_one, one_mul, proj_base, proj_base,
      proj_nil, Test.diff, Test.diff, sub_left_inj] at h
  exact h

/-- Through-target agreement suffices for agreement through every degree after projection. -/
theorem all_cuts (j) (c : L.Cut (n + 1) w v) (e : Hyper.std n = i) :
    L.Cut j (proj i d w) (proj i d v) := by
  refine (p.rounds big c.toPair ?_ d le_rfl (big j)).mono (Nat.le_succ _)
  intro k _ hk
  rwa [Hyper.std_nat_strictMono.injective (hk.trans e.symm)]

end Projector

end VorticityPreparation.LaunchDepth.Peel

end

end OAI.MathematicalPhysics.NavierStokes
