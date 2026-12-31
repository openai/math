module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberObs
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.PPTerm.Cost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.TrialBasic
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PPTerm.CostTopology
import OAI.NumberTheory.Langlands.Obs.Metric

/-!
# Varying the window for a trial

Comparing a shorter window to the initial segment of a longer gives monotonicity;
comparing to the final segment gives an upper bound. Thus trial length depends
only on duration and is Lipschitz, with constant at most output rank.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable [RankQuotients.{0}]
variable {R : Arith} {v : Place R} {e : v.Eval}
variable {a b c d r : ℝ} {T : (e.chamber a b).toPP.Track}
variable {i : (e.chamber c d).Emb T.rankPP} (g : e.IsGrade a b c d r T i)
variable (s : Specialization v) [s.Good]

universe u w
variable {C : Ac} {V : C → Type u} {I : Type w} {X : C}
variable (F : AF C R.B) (t : PPTrial V I X)
variable (x : ∀ {Y}, V Y → Sb (R.gen (F Y))) (age : I → ℝ)

include g in
theorem IsGrade.trial :
    i (e.trial s c d F t x age) =
      t.read (S := T.pp.toRawPP.pull F)
        (fun j => T.grade (e.atSp s a b (x j)))
        (fun j => T.grade (e.mark a b (r + age j) _)) := by
  unfold Eval.trial
  exact (i.toHom.pull F).app_read_of t (fun _ => g.atSp s _) (fun _ => g.mark ..)

omit [s.Good] in
theorem redLen_trial_eq :
    e.redLen a b (s.trial a b F t x age) =
      (e.chamber a b).len (e.trial s a b F t x age) := by
  rw [← Q_trial, RankQuot.len_app]

variable [ChamberGrade] (e)

/-- Compare the shorter window to the initial segment of the longer. -/
theorem redLen_trial_mono (age' : I → ℝ) (h : width c d ≤ width a b)
    (k : ∀ j, age' j ≤ (width a b - width c d) + age j) :
    e.redLen c d (s.trial c d F t x age) ≤ e.redLen a b (s.trial a b F t x age') := by
  have endpt : (width a b - width c d) + width c d = width a b := sub_add_cancel ..
  obtain ⟨T,i,g⟩ := e.exists_grade (sub_nonneg.mpr h) endpt.le
  have hbot : T.lo = ⊥ := g.lo.trans (e.mark_eq_bot a b endpt.ge)
  rw [redLen_trial_eq, redLen_trial_eq, ← i.len_app, PP.Track.rankPP_len,
      PP.Track.length_val, hbot, PP.Mark.bot_apply, RawPP.Length.bot, sub_zero, g.trial]
  apply (e.chamber a b).strict.mono
  unfold trial PPTerm.read
  apply T.eval_le F hbot
  rintro Y (j | j)
  · exact T.grade_le hbot _
  · exact (T.grade_le hbot _).trans (e.antitone_mark a b (k j) _)

/-- Compare the shorter window to the final segment of the longer. -/
theorem redLen_trial_le_add (h : width c d ≤ width a b) :
    e.redLen a b (s.trial a b F t x age) ≤
      e.redLen c d (s.trial c d F t x age) +
      (width a b - width c d) * R.rank (R.gen (F X)) := by
  obtain ⟨T,i,g⟩ := e.exists_grade le_rfl ((zero_add _).trans_le h)
  have htop : T.hi = ⊤ := g.hi.trans (e.mark_zero a b)
  have hw : (e.chamber a b).len (T.lo (F X)) =
      (width a b - width c d) * R.rank (R.gen (F X)) := by
    have : 0 ≤ width c d := le_max_right ..
    rw [g.lo, len_mark, zero_add, max_eq_left this, max_eq_left (sub_nonneg.mpr h)]
  rw [redLen_trial_eq, redLen_trial_eq, ← i.len_app, PP.Track.rankPP_len,
      PP.Track.length_val, hw, sub_add_cancel, g.trial]
  apply (e.chamber a b).strict.mono
  simp only [zero_add, trial, PPTerm.read]
  exact T.le_eval F htop t (by rintro _ (j|j) <;> exact T.le_grade htop _)

/-- The window only matters through its width. -/
theorem redLen_trial (a b : ℝ) :
    e.redLen a b (s.trial a b F t x age) = e.trialLen s (b-a) F t x age := by
  have h : width (-(b-a)) 0 = width a b := by simp only [width, zero_sub, neg_neg]
  exact le_antisymm
    (e.redLen_trial_mono s F t x age age h.ge (by intro j; rw [h, sub_self, zero_add]))
    (e.redLen_trial_mono s F t x age age h.le (by intro j; rw [h, sub_self, zero_add]))

theorem chamber_len_trial (a b : ℝ) :
    (e.chamber a b).len (e.trial s a b F t x age) = e.trialLen s (b-a) F t x age := by
  rw [← redLen_trial_eq, redLen_trial]

omit [RankQuotients] [ChamberGrade] in
private theorem wid (d : ℝ) : width (-d) 0 = max d 0 := by simp only [width, zero_sub, neg_neg]

theorem trialLen_mono :
    Monotone (fun d => e.trialLen s d F t x age) := by
  intro d d' h
  have k : width (-d) 0 ≤ width (-d') 0 := by
    rw [wid, wid]; exact max_le_max_right _ h
  exact e.redLen_trial_mono s F t x age age k (fun _ =>
    le_add_of_nonneg_left (sub_nonneg.mpr k))

theorem abs_trialLen_sub_width_le (d d' : ℝ) :
    |e.trialLen s d F t x age - e.trialLen s d' F t x age| ≤
      |d-d'| * R.rank (R.gen (F X)) := by
  wlog h : d' ≤ d generalizing d d'
  · rw [abs_sub_comm, abs_sub_comm d]
    exact this d' d (le_of_not_ge h)
  have k : width (-d') 0 ≤ width (-d) 0 := by
    rw [wid, wid]; exact max_le_max_right _ h
  rw [abs_of_nonneg (sub_nonneg.mpr (e.trialLen_mono s F t x age h)), sub_le_iff_le_add']
  apply (e.redLen_trial_le_add s F t x age k).trans
  have u : max d 0 - max d' 0 ≤ d - d' := by
    rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg (sub_nonneg.mpr h) (le_max_right ..))
    exact (sub_add_cancel d d').symm.trans_le (add_le_add le_rfl (le_max_left ..))
  rw [wid, wid]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (u.trans (le_abs_self _))
    (R.rank_nonneg _))

theorem trialLen_sub_age_le (d : ℝ) (age' : I → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ j, age' j ≤ δ + age j) :
    e.trialLen s d F t x age - e.trialLen s d F t x age' ≤
      δ * R.rank (R.gen (F X)) := by
  let D := δ + max d 0
  have hd : 0 ≤ D := add_nonneg hδ (le_max_right ..)
  have w : width (-D) 0 - width (-d) 0 = δ := by
    rw [wid, wid, max_eq_left hd]
    exact add_sub_cancel_right ..
  have k := sub_nonneg.mp (w.symm ▸ hδ : 0 ≤ width (-D) 0 - width (-d) 0)
  rw [sub_le_iff_le_add']
  refine (e.redLen_trial_mono s F t x age age' k (by rw [w]; exact h)).trans ?_
  exact (e.redLen_trial_le_add s F t x age' k).trans (by rw [w]; exact le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

end

/-!
# Continuity of PP trial lengths for windows
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open Filter Topology

universe u w

variable [RankQuotients.{0}] [ChamberGrade] [EvalRank]
variable {R : Arith} {v : Place R} (e : v.Eval) (s : Specialization v) [s.Good]
variable {C : Ac} {V : C → Type u} {I : Type w} {X : C}
variable (F : AF C R.B) (t : PPTrial V I X)

section

variable (x y : ∀ {Y}, V Y → Sb (R.gen (F Y))) (m n : I → ℝ)

theorem dist_trial_le (a b : ℝ) :
    (e.chamber a b).len.dist (e.trial s a b F t x m) (e.trial s a b F t y n) ≤
      t.cost (fun {Y} => Sum.elim (fun j => width a b * dist (x j) (y j))
        (fun j => |m j - n j| * R.rank (R.gen (F Y)))) := by
  unfold trial
  apply RankPP.dist_read_le
  · intro Y j
    rw [← RankPP.dist_eq]
    exact (e.obs s a b).dist_sp_le (x j) (y j)
  · exact fun _ _ => e.dist_mark_le ..

theorem abs_trialLen_sub_le (d d' : ℝ) :
    |e.trialLen s d F t x m - e.trialLen s d' F t y n| ≤
      |d-d'| * R.rank (R.gen (F X)) +
        t.cost (fun {Y} => Sum.elim (fun j => max d' 0 * dist (x j) (y j))
          (fun j => |m j - n j| * R.rank (R.gen (F Y)))) := by
  refine (abs_sub_le _ (e.trialLen s d' F t x m) _).trans
    (add_le_add (e.abs_trialLen_sub_width_le ..) ?_)
  have w : max d' 0 = width (-d') 0 := by simp [width]
  rw [trialLen_eq_len_trial, trialLen_eq_len_trial, w]
  exact ((e.chamber (-d') 0).strict.mono.abs_sub_le_dist ..).trans (e.dist_trial_le ..)

end

variable {A : Type*} {e} {f : A → v.Eval} {d : A → ℝ}
variable {y : A → ∀ {Y}, V Y → Sb (R.gen (F Y))} {m : A → I → ℝ}

theorem tendsto_trialLen {l : Filter A} {d₀ : ℝ}
    {x : ∀ {Y}, V Y → Sb (R.gen (F Y))} {n : I → ℝ}
    (he : Tendsto f l (𝓝 e)) (hd : Tendsto d l (𝓝 d₀))
    (hx : ∀ ⦃Y⦄ (j : V Y), Tendsto (fun a => y a j) l (𝓝 (x j)))
    (hm : ∀ j, Tendsto (fun a => m a j) l (𝓝 (n j))) :
    Tendsto (fun a => (f a).trialLen s (d a) F t (y a) (m a)) l
      (𝓝 (e.trialLen s d₀ F t x n)) := by
  have hw : Tendsto (fun a => |d a-d₀| * R.rank (R.gen (F X))) l (𝓝 0) := by
    simpa using (hd.sub_const d₀).abs.mul_const (R.rank (R.gen (F X)))
  have hc : Tendsto (fun a => t.cost (fun {Y} =>
      Sum.elim (fun j => max d₀ 0 * dist (y a j) (x j))
        (fun j => |m a j - n j| * R.rank (R.gen (F Y))))) l (𝓝 0) := by
    conv_rhs => rw [← t.cost_zero]
    apply t.tendsto_cost
    rintro Y (j|j)
    · simpa using ((hx j).dist (tendsto_const_nhds (x := x j))).const_mul (max d₀ 0)
    · simpa using ((hm j).sub_const (n j)).abs.mul_const (R.rank (R.gen (F Y)))
  have hb := hw.add hc
  rw [add_zero] at hb
  have hf := ((continuous_eval_trialLen s d₀ F t x n).tendsto e).comp he
  apply hf.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hb
  intro a
  rw [dist_comm, Real.dist_eq]
  exact abs_trialLen_sub_le ..

theorem continuous_trialLen [TopologicalSpace A]
    (he : Continuous f) (hd : Continuous d)
    (hx : ∀ ⦃Y⦄ (j : V Y), Continuous (fun a => y a j))
    (hm : ∀ j, Continuous (fun a => m a j)) :
    Continuous (fun a => (f a).trialLen s (d a) F t (y a) (m a)) :=
  continuous_iff_continuousAt.mpr fun a =>
    tendsto_trialLen s F t (he.tendsto a) (hd.tendsto a)
      (fun _ j => (hx j).tendsto a) (fun j => (hm j).tendsto a)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

end
