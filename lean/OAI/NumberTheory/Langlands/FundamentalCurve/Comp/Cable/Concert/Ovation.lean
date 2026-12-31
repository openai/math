module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert.Downbeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Due

/-! The comparison bound. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


open Audit
variable [Venue B] {t} {F : t.Tune} {z : ℝ}

variable {ι : Type} [Fintype ι]
namespace Concert
variable (c : Concert F ι) {a : ℝ}

open _root_.MeasureTheory

abbrev hall := t.T c.d
abbrev v := c.bar.place

lemma ok : c.hall.Neutral := t.neutral c.pos.le
lemma period : Toric.Period c.v c.T := ⟨Venue.weight _,c.time⟩

lemma wish_size :
    (∫ a in 0..c.W, rk (c.wish a)) =
      c.d * rk (play F c.W) + c.m * (t.c*c.d) * c.X.fraction := by
  let f a := rk (tapeNote F c.d a)
  have h : Antitone f := fun _ _ k => rk_mono (tape_anti F c.pos.le k)
  have j : Antitone (fun a => f (a-c.m)) := fun _ _ k => h (by linarith)
  have i : (∫ a in 0..c.W, f a) = c.d * rk (play F c.W) := by
    simp [f,c.tune.tape_size c.pos.le,intervalIntegral.integral_const_mul,
      c.tune.law.integral c.pw]
  have eq := shifted c.pm h (x:=t.c*c.d)
    (fun a p => by unfold f; rw [tape_full F _ p,t.full c.pos.le])
    (W:=c.W) (fun a p => by
      unfold f; rw [c.tune.tape_short c.pos.le ((lt_sub_iff_add_lt.mpr c.last).trans_le p),rk_bot])
  simp only [wish,c.rules.target_rank c.pm c.pos.le]
  rw [intervalIntegral.integral_add h.intervalIntegrable
    ((j.intervalIntegrable.sub h.intervalIntegrable).const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub j.intervalIntegrable h.intervalIntegrable,eq,i]
  ring


abbrev heard (a) := c.bar.sp c.hall (c.wish a)
abbrev leak (a) := Toric.dueMin c.v c.T c.hall (c.heard a)
abbrev profit (a) := rk (c.heard a) - c.leak a

lemma mass_heard (a) : rk (c.heard a) = c.T*rk (c.wish a) := c.period.rk_sp _

lemma listens : Antitone c.heard :=
  fun _ _ l => c.bar.mono _ (c.X.target_anti F _ c.pos.le l)

lemma eco : Falling c.profit := by
  intro a _ b _ l
  have h := c.period.dueMin_lip c.ok (c.heard a) (c.heard b)
  rw [rdist,gap,gap,inf_of_le_left (c.listens l),inf_of_le_right (c.listens l)] at h
  unfold profit leak
  linarith only [h]

lemma eco_lo (p : a ≤ 0) : c.profit a = c.T*(t.c*c.d) ∧ c.leak a = 0 := by
  have e : c.leak a = 0 := by
    rw [leak,heard,wish,c.X.target_full F _ _ p,c.bar.top,c.period.dueMin_top c.ok]
  refine ⟨?_,e⟩
  rw [profit,e,sub_zero,c.mass_heard,wish,c.X.target_full F _ _ p,t.full c.pos.le]

lemma eco_hi (p : c.W ≤ a) : c.profit a = 0 ∧ c.leak a = 0 := by
  have h : c.heard a = ⊥ := by
    rw [heard,wish,c.X.target_short c.tune c.pm c.pos.le (c.last.trans_le p),c.bar.bot]
  rw [profit,leak,h,c.period.dueMin_bot c.ok,rk_bot]
  simp


lemma clap (pa : 0 ≤ a) (l : a+c.d ≤ c.W) :
    c.T*rk (c.cut a) - 2*c.fee a ≤ c.profit a := by
  have i := c.period.dueMin_le c.ok (c.heard a) (c.cut_bill pa l).rat
  rw [c.period.due_eq] at i
  let x := c.bar.sp c.hall (c.cut a)
  change c.leak a ≤ rdist (c.heard a) x - _ at i
  have sx : rk x = c.T*rk (c.cut a) := c.period.rk_sp _
  rw [rdist,gap,gap,inf_comm (c.heard a)] at i
  change _ - 2*(charge c.hall (c.cut a) + gap x (c.heard a)) ≤ _
  rw [gap,charge,profit]
  linarith only [i,sx]

lemma earn :
    c.d * (c.T * (rk (play F c.W) + rk c.all) - 2*c.prize) ≤
      (∫ a in 0..c.W, c.profit a) + c.d * (c.T*(t.c*c.d)) := by
  have h := (c.eco.integral.mesh c.pos.le c.n).2
  rw [(c.eco_hi le_rfl).1, (c.eco_lo le_rfl).1, intervalIntegral.integral_same,
      sub_zero,sub_zero,←Finset.mul_sum] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ c.pos.le
  rw [←c.podium]
  apply (sub_le_sub_left (mul_le_mul_of_nonneg_left c.bound (by norm_num)) _).trans
  rw [march,march,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ hj => c.clap (c.ticks hj).1 (c.ticks hj).2


lemma applause (goal : Score c.hall.Cut) (g : goal.ge = c.wish) :
    Toric.levy c.v c.T c.hall goal ≤
      c.d * (2*c.prize + c.T*(t.c*c.m*c.X.fraction-rk c.all+t.c*c.d)) := by
  have eq : (∫ a in 0..c.W, c.leak a) = ∫ a, c.leak a := by
    rw [intervalIntegral.integral_of_le c.pw]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro a n
    rcases le_or_gt a 0 with p|p
    · exact (c.eco_lo p).2
    · exact (c.eco_hi (not_le.mp (fun l => n ⟨p,l⟩)).le).2
  have h : Antitone (fun a => rk (c.heard a)) :=
    fun _ _ l => rk_mono (c.listens l)
  rw [Toric.levy,g]
  change (∫ a, c.leak a) ≤ _
  have z (a) : c.leak a = rk (c.heard a) - c.profit a := by simp [profit]
  rw [←eq]
  simp_rw [z]
  rw [intervalIntegral.integral_sub h.intervalIntegrable (c.eco.integrable le_rfl c.pw)]
  simp_rw [c.mass_heard]
  rw [intervalIntegral.integral_const_mul,c.wish_size]
  linarith only [c.earn]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert
