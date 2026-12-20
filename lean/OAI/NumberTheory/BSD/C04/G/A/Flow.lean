module

public import OAI.NumberTheory.BSD.C04.G.A.Right


@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open Real MeasureTheory Filter

open scoped Topology

/-- Finite-stage normalized rank data. -/
structure Row (D : ℕ) where
  /-- Rank of current join -/
  m : Fin (D+1) → ℝ → ℝ
  /-- Rank of intersection with test upper level -/
  t : Fin (D+1) → ℝ → ℝ → ℝ

variable {D : ℕ}

structure Row.Good (a : Row D) : Prop where
  nonneg (i z u) : 0 ≤ a.t i z u
  bound (i z u) : a.t i z u ≤ a.m i z
  anti_u (i z) : Antitone (a.t i z)
  anti_z (i u) : Antitone fun z => a.t i z u
  anti_gap (i u) : Antitone fun z => a.m i z - a.t i z u

structure Row.Flows (a : Row D) (w : Fin D → ℝ) (i : Fin D)
    (n : ℕ) (z h e : ℝ) : Prop where
  rank :
    (1-e) * steps n z h (a.m i.castSucc) ≤ a.m i.succ z + e
  test (u : ℝ) :
    (1-e) * steps n z h (fun r => a.m i.castSucc r - a.t i.castSucc r u) ≤
      a.m i.succ z + e -
        (1-e) * ∫ s in (0:ℝ)..1, a.t i.succ z (u + s * w i)

universe v
variable {ι : Type v}

/-- Finite row inequalities valid eventually at each fixed finite grid. -/
structure Flow (U : Ultrafilter ι) (w : Fin D → ℝ) (a : ι → Row D) : Prop where
  width (i) : 0 ≤ w i
  good : ∀ᶠ j in U, (a j).Good
  flows (i : Fin D) {n : ℕ} (hn : 0 < n) (z : ℝ) {h e : ℝ} (hh : 0 < h)
    (he : e ∈ Set.Ioo (0:ℝ) 1) : ∀ᶠ j in U, (a j).Flows w i n z h e
  initial (z : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ j in U, exp (-z) ≤ (a j).m 0 z + e
  final_bound (z : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in U, (a j).m (Fin.last D) z ≤ exp (-z) + e
  final_fill (z : ℝ) {u e : ℝ} (hu : u < 1) (he : 0 < e) :
    ∀ᶠ j in U, (a j).m (Fin.last D) z - (a j).t (Fin.last D) z u ≤ e

variable {U : Ultrafilter ι} {a : ι → Row D} {w : Fin D → ℝ}

def limitRow (U : Ultrafilter ι) (a : ι → Row D) : Row D where
  m i z := limUnder U fun j => (a j).m i z
  t i z u := limUnder U fun j => (a j).t i z u

theorem Row.Good.m_anti {b : Row D} (g : b.Good) (i) : Antitone (b.m i) := by
  simpa only [sub_add_cancel] using show
    Antitone (fun z => (b.m i z - b.t i z 0) + b.t i z 0) from
    (g.anti_gap i 0).add (g.anti_z i 0)

theorem Row.Good.m_nonneg {b : Row D} (g : b.Good) (i z) : 0 ≤ b.m i z :=
  (g.nonneg i z 0).trans (g.bound i z 0)

theorem tends_of_mem_Icc {f : ι → ℝ} {x y : ℝ}
    (h : ∀ᶠ j in U, f j ∈ Set.Icc x y) :
    Tendsto f U (𝓝 (limUnder U f)) := by
  obtain ⟨p, _, hp⟩ :=
    isCompact_Icc.ultrafilter_le_nhds (U.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨p, hp⟩

namespace Flow
variable (g : Flow U w a)
include g

/-- Backward coarse bound: take a single step of size one. -/
lemma bounded (i : Fin (D+1)) (z : ℝ) :
    ∃ c, ∀ᶠ j in U, (a j).m i z ≤ c := by
  induction i using Fin.reverseInduction generalizing z with
  | last => exact ⟨_, g.final_bound z zero_lt_one⟩
  | cast i ih =>
    obtain ⟨c, hc⟩ := ih (z-1)
    refine ⟨2*(c+1/2), ?_⟩
    filter_upwards [hc, g.flows i zero_lt_one (z-1) zero_lt_one
      (show (1/2:ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num, by norm_num⟩)] with j h jh
    have hb := jh.rank
    simp [steps] at hb
    linarith

lemma tendsto_m (i z) :
    Tendsto (fun j => (a j).m i z) U (𝓝 ((limitRow U a).m i z)) := by
  obtain ⟨c, hc⟩ := g.bounded i z
  apply tends_of_mem_Icc (x := 0) (y := c)
  filter_upwards [hc, g.good] with j h jh
  exact ⟨jh.m_nonneg i z, h⟩

lemma tendsto_t (i z u) :
    Tendsto (fun j => (a j).t i z u) U (𝓝 ((limitRow U a).t i z u)) := by
  obtain ⟨c, hc⟩ := g.bounded i z
  apply tends_of_mem_Icc (x := 0) (y := c)
  filter_upwards [hc, g.good] with j h jh
  exact ⟨jh.nonneg i z u, (jh.bound i z u).trans h⟩

lemma limit_good : (limitRow U a).Good where
  nonneg i z u := ge_of_tendsto (g.tendsto_t i z u) (g.good.mono fun _ h => h.nonneg ..)
  bound i z u := le_of_tendsto_of_tendsto (g.tendsto_t i z u) (g.tendsto_m ..)
    (g.good.mono fun _ h => h.bound ..)
  anti_u i z _ _ hu := le_of_tendsto_of_tendsto (g.tendsto_t ..) (g.tendsto_t ..)
    (g.good.mono fun _ h => h.anti_u i z hu)
  anti_z i u _ _ hz := le_of_tendsto_of_tendsto (g.tendsto_t ..) (g.tendsto_t ..)
    (g.good.mono fun _ h => h.anti_z i u hz)
  anti_gap i u _ _ hz := le_of_tendsto_of_tendsto
    ((g.tendsto_m ..).sub (g.tendsto_t ..)) ((g.tendsto_m ..).sub (g.tendsto_t ..))
    (g.good.mono fun _ h => h.anti_gap i u hz)

omit g in
lemma clean {x y z : ℝ}
    (h : ∀ e ∈ Set.Ioo (0:ℝ) 1, (1-e) * x ≤ y + e - (1-e)*z) :
    x ≤ y - z := by
  have idc : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ct : Tendsto (fun e => 1-e) (𝓝[>] 0) (𝓝 (1-(0:ℝ))) :=
    tendsto_const_nhds.sub idc
  have ct' : Tendsto (fun e => y + e) (𝓝[>] 0) (𝓝 (y+0)) :=
    tendsto_const_nhds.add idc
  simpa using le_of_tendsto_of_tendsto (ct.mul_const x) (ct'.sub (ct.mul_const z))
    (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) h)


lemma rank_step (i : Fin D) (z : ℝ) :
    IntegrableOn ((limitRow U a).m i.castSucc) (Set.Ioi z) ∧
      (∫ r in Set.Ioi z, (limitRow U a).m i.castSucc r) ≤ (limitRow U a).m i.succ z := by
  apply tail_le_of_steps (g.limit_good.m_anti _) (g.limit_good.m_nonneg _)
  intro n d hn hd
  rw [← sub_zero ((limitRow U a).m i.succ z)]
  apply clean
  intro e he
  rw [mul_zero, sub_zero]
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (tendsto_steps (g.tendsto_m _) n z d))
    ((g.tendsto_m ..).add tendsto_const_nhds)
  exact (g.flows i hn z hd he).mono fun _ h => h.rank


lemma rank_lower (i : Fin (D+1)) (z : ℝ) :
    exp (-z) ≤ (limitRow U a).m i z := by
  induction i using Fin.induction generalizing z with
  | zero =>
    apply le_of_forall_pos_le_add
    intro e he
    exact ge_of_tendsto ((g.tendsto_m ..).add tendsto_const_nhds) (g.initial z he)
  | succ i ih =>
    rw [← integral_exp_neg_Ioi z]
    exact (integral_mono (integrableOn_exp_neg_Ioi z) (g.rank_step i z).1 ih).trans
      (g.rank_step i z).2

/-- Forward bounds must be attained at all steps. -/
lemma rank_eq (i : Fin (D+1)) (z : ℝ) :
    (limitRow U a).m i z = exp (-z) := by
  apply le_antisymm _ (g.rank_lower i z)
  induction i using Fin.reverseInduction generalizing z with
  | last =>
    exact le_of_forall_pos_le_add (fun e he =>
      le_of_tendsto (g.tendsto_m ..) (g.final_bound z he))
  | cast i ih =>
    apply le_exp_neg_of_tail (g.limit_good.m_anti _) (fun z => (g.rank_step i z).1) _ z
    intro z
    apply le_antisymm ((g.rank_step i z).2.trans (ih z))
    rw [← integral_exp_neg_Ioi z]
    exact integral_mono (integrableOn_exp_neg_Ioi z) (g.rank_step i z).1 (g.rank_lower _)

lemma gap_step (i : Fin D) (z u : ℝ) :
    let a' := limitRow U a
    let f := fun r => a'.m i.castSucc r - a'.t i.castSucc r u
    IntegrableOn f (Set.Ioi z) ∧
      (∫ r in Set.Ioi z, f r) ≤ a'.m i.succ z -
        ∫ s in (0:ℝ)..1, a'.t i.succ z (u + s * w i) := by
  have anti {b : Row D} (hb : b.Good) :
      Antitone fun s => b.t i.succ z (u + s * w i) :=
    fun _ _ h => hb.anti_u _ _ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h (g.width i)))
  dsimp only
  apply tail_le_of_steps (g.limit_good.anti_gap _ _) (fun _ =>
    sub_nonneg.mpr (g.limit_good.bound ..))
  intro n d hn hd
  rw [le_sub_comm]
  apply interval_le_of_steps (anti g.limit_good) zero_lt_one
  intro N hN
  rw [le_sub_comm]
  apply clean
  intro e he
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (tendsto_steps
      (fun _ => (g.tendsto_m ..).sub (g.tendsto_t ..)) n z d))
    (((g.tendsto_m ..).add tendsto_const_nhds).sub
      (tendsto_const_nhds.mul (tendsto_steps (fun _ => g.tendsto_t ..) N 0 _)))
  filter_upwards [g.good, g.flows i hn z hd he] with j hj hj'
  refine (hj'.test u).trans (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr he.2.le)))
  have E := (steps_est (anti hj) 0 (show 0 ≤ (1-0 : ℝ)/N by positivity) N).1
  rw [show (0:ℝ) + N * ((1-0)/N) = 1 by field_simp; norm_num] at E
  exact E

lemma reverse_step (i : Fin D) (z u : ℝ) :
    (∫ s in (0:ℝ)..1, (limitRow U a).t i.succ z (u + s * w i)) ≤
      ∫ r in Set.Ioi z, (limitRow U a).t i.castSucc r u := by
  obtain ⟨hin, h⟩ := g.gap_step i z u
  simp only [g.rank_eq] at hin h
  rw [le_sub_comm, ← integral_exp_neg_Ioi, ← integral_sub (integrableOn_exp_neg_Ioi z) hin] at h
  simpa using h

lemma reverse : Nonempty (Reverse D w ((limitRow U a).t 0)) := by
  refine ⟨{
    t := (limitRow U a).t
    first := rfl
    nonneg := g.limit_good.nonneg
    bound := by simpa only [g.rank_eq] using g.limit_good.bound
    anti_u := g.limit_good.anti_u
    anti_z := g.limit_good.anti_z
    anti_gap := by simpa only [g.rank_eq] using g.limit_good.anti_gap
    step := g.reverse_step
    last := ?_
  }⟩
  intro z u hu
  rw [← g.rank_eq (Fin.last D) z]
  apply le_antisymm (g.limit_good.bound ..)
  apply le_of_forall_pos_le_add
  intro e he
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_of_tendsto ((g.tendsto_m ..).sub (g.tendsto_t ..)) (g.final_fill z hu he)

end Flow
end OAI.NumberTheory.BSD.C04.G.Move
