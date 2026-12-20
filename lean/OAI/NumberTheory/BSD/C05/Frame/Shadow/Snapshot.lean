module
public import OAI.NumberTheory.BSD.C05.Frame.Shadow.Board
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Matrix
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static
public import OAI.NumberTheory.BSD.C05.Var.Call.Draft
import OAI.NumberTheory.BSD.C05.Energy.Euler
import OAI.NumberTheory.BSD.C05.Flags.LatPi
import OAI.NumberTheory.BSD.C05.Flags.Grading
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.Prob.Degree.Call

/-!
# Boarding from a snapshot of a grading

Raw tags come from cell mean slope matrices. Board validity at a single
stage uses chain recovery of calls and the approximate support property
of the central flags at comparison flags and indicators.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Reflections
open Paints Variation HeckeWeil.AR ShaFiniteness
open scoped Matrix

variable {P : Paint} {C : Canvas.{1} P} {block : Bool → P.I} {ι : Type}

@[expose] public section

structure Snapshot (C : Canvas.{1} P) (block : Bool → P.I) (ι : Type) where
  whole : total C.L = 1
  Z (b : Bool) : Matrix (P.axis (block b)) ι ℝ
  d : MatrixDegree P C.L
  g : Grading C.L
  regular : d.GradingRegular g
  pos (i) : 0 < total (g.Cell i)
  p : (C.Lane → ℝ) → F g.Gr
  err : Bool → (ι → ℝ) → ℝ

namespace Snapshot

variable (s : Snapshot C block ι)

theorem mass : total s.g.Gr = 1 := s.g.total_gr.trans s.whole

def board : Board C block ι where
  unit := C.mass_eq.symm.trans s.whole
  Z := s.Z
  Slot := s.g.I
  cells := s.g.Cell
  pos := s.pos
  whole := s.mass
  raw b i := (s.d.cellMean s.g i (block b)).push (s.Z b)ᵀ
  p := s.p
  err := s.err

variable [Fintype ι]

abbrev test := s.board.test

/-- Recovery property furnished by closure. -/
def Retrace : Prop :=
  ∀ {k : ℕ}, (0 < k) → ∀ f : Fin (k+1) → C.L, Monotone f →
    f 0 = ⊥ → f (Fin.last k) = ⊤ → (∀ j, s.d.reg (f j)) → ∀ R ε : ℝ, 0 < ε →
    ∃ h : Fin (k+1) → C.Cut, Monotone h ∧ h 0 = ⊥ ∧ h (Fin.last k) = ⊤ ∧
      (∀ j, |C.r 0 (h j) - len (f j)| ≤ ε) ∧
      (∀ (j : Fin k) b v t, ‖v‖ ≤ R → |t| ≤ R →
        |C.call (h j.castSucc) (h j.succ) (s.test b v) t -
          (s.d.view (s.test b v)).callBetween (f j.castSucc) (f j.succ) t| ≤ ε)

structure Certificate : Prop where
  close : C.draft.IsClose s.d
  atomic (f) : Atomic C.w f (s.p f)
  size_eq (f) : size (s.p f) = wnorm C.w f
  compare (b v f) : wdot C.w (s.board.c b v) f ≤
    pair (s.p f) (LatPi.central (s.board.a b v)) + s.err b v * wnorm C.w f
  support (b v) (x : s.g.Gr) (hx : (s.d.graded s.regular).reg x) :
    s.test b v ⬝ₘ (s.d.graded s.regular).d x ≤
      pair (indic x) (LatPi.central (s.board.a b v)) + s.err b v

theorem test_nonneg (b v) : 0 ≤ s.test b v := P.probe_nonneg _ _

theorem c_eq (b v i) :
    s.board.c b v i = (C.g i (block b)).quad (s.Z b *ᵥ v) := by
  change ((C.g i (block b)).push (s.Z b)ᵀ).quad v = _
  simp [Herm.quad_push]

theorem a_eq (b v i) :
    s.board.a b v i = s.test b v ⬝ₘ s.d.cellMean s.g i := by
  change ((s.d.cellMean s.g i (block b)).push (s.Z b)ᵀ).quad v =
    P.probe _ (s.Z b *ᵥ v) ⬝ₘ _
  simp [Herm.quad_push, Paint.probe_dot]

end Snapshot
end

/-! ## Support bounds total call discrepancy -/

section Calls

variable {L : Type*} [RankLat L] (d : Degree L)

private theorem baseline (t : ℝ) : total L * (d.mean - t)⁺ ≤ d.call t := by
  rw [posPart_def, mul_max_of_nonneg _ _ (show 0 ≤ total L from len_nonneg ⊤),
    mul_sub, d.total_mul_mean, mul_zero, mul_comm _ t]
  exact max_le (d.le_call d.reg_top t) (d.call_nonneg t)

variable {J : Type*} [Fintype J] {M : J → Type*} [∀ i, RankLat (M i)]

private theorem calls (t : ℝ) (D : ∀ i, Degree (M i)) (u : J → ℝ) (err : ℝ)
    (hu : ∀ i, (D i).mean = u i)
    (hs : ∀ x, (Degree.pi D).reg x →
      (Degree.pi D).d x ≤ pair (indic x) (LatPi.central u) + err) :
    ∑ i, |(D i).call t - total (M i) * (u i - t)⁺| ≤ err := by
  calc
    _ = ∑ i, ((D i).call t - total (M i) * (u i - t)⁺) := by
      refine Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr ?_)
      rw [← hu]
      exact baseline _ t
    _ ≤ err := by
      rw [Finset.sum_sub_distrib, ← Degree.call_pi, sub_le_iff_le_add']
      apply Degree.call_le
      intro x hx
      refine (sub_le_sub (hs x hx) le_rfl).trans ?_
      rw [add_sub_right_comm]
      refine add_le_add ?_ le_rfl
      have e (i) : len (indic (x i)) = len (x i) := len_ind (X := F (M i)) _
      rw [LatPi.pair_central, LatPi.len_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [WProd.get_indic, e, ← sub_mul, mul_comm (total _)]
      exact mul_le_mul (le_max_left ..) (len_le_total _) (len_nonneg _) (le_max_right ..)

end Calls

/-! ## Serializing a grading by consecutive vertices -/
section

variable {L : Type*} [RankLat L] (g : Grading L)

private theorem serialize (hm : total L = 1) :
    ∃ k, 0 < k ∧ ∃ e : Fin k ≃ g.I, ∃ f : Fin (k+1) → L,
      Monotone f ∧ f 0 = ⊥ ∧ f (Fin.last k) = ⊤ ∧
      (∀ j, f j.castSucc = g.lo (e j)) ∧ (∀ j, f j.succ = g.hi (e j)) := by
  have h : (⊥ : L) ≠ ⊤ := fun e => by
    have : len (⊤ : L) = 1 := hm
    rw [← e, len_bot] at this
    exact zero_ne_one this
  obtain ⟨i,_,hi⟩ := g.exists_cross (· = ⊤) h rfl
  let k := Fintype.card g.I
  let e : Fin k ≃o g.I := Fintype.orderIsoFinOfCardEq _ rfl
  let f : Fin (k+1) → L := Fin.cons (⊥ : L) (fun j => g.hi (e j))
  have hzero : f 0 = ⊥ := Fin.cons_zero ..
  have hsucc (j) : f j.succ = g.hi (e j) := Fin.cons_succ ..
  have mono : Monotone f := by
    intro a b hab
    cases a using Fin.cases with
    | zero => rw [hzero]; exact bot_le
    | succ a =>
      cases b using Fin.cases with
      | zero => simp at hab
      | succ b =>
        rw [hsucc,hsucc]
        exact g.mono_hi (e.monotone (Fin.succ_le_succ_iff.mp hab))
  refine ⟨k, Fintype.card_pos_iff.mpr ⟨i⟩, e.toEquiv, f, mono, hzero, ?_, ?_, hsucc⟩
  · apply top_unique
    exact (show f (e.symm i).succ = ⊤ by simpa [hsucc] using hi).ge.trans (mono (Fin.le_last _))
  · intro j
    change f j.castSucc = g.lo (e j)
    apply le_antisymm
    · generalize he : j.castSucc = a
      cases a using Fin.cases with
      | zero => rw [hzero]; exact bot_le
      | succ a =>
        rw [hsucc]
        exact g.before (e.strictMono (show a.succ ≤ j.castSucc from he.ge))
    · by_cases hb : g.lo (e j) = ⊥
      · rw [hb]; exact bot_le
      obtain ⟨i,lt,eq⟩ := g.exists_prev _ hb
      obtain ⟨j',rfl⟩ := e.surjective i
      rw [← eq, ← hsucc]
      exact mono (show j' < j from e.lt_iff_lt.mp lt)

end

namespace Snapshot

variable [Fintype ι] {s : Snapshot C block ι}

/-- The calls in the original admissible cells. -/
private def rawCall (s : Snapshot C block ι) (b : Bool) (v : ι → ℝ)
    (t : ℝ) (i : s.g.I) : ℝ :=
  (s.d.view (s.test b v)).callBetween (s.g.lo i) (s.g.hi i) t

set_option backward.isDefEq.respectTransparency false in
private theorem Certificate.raw_bound (h : s.Certificate) (b v t) :
    ∑ i : s.g.I, |s.rawCall b v t i - s.board.m i * (s.board.a b v i - t)⁺| ≤ s.err b v := by
  let d := s.d.view (s.test b v)
  let D := d.cell s.regular
  have nc := s.test_nonneg b v
  have call (i) : s.rawCall b v t i = (D i).call t :=
    congrFun (d.call_interval (s.regular i).1 (s.regular i).2).symm t
  simp_rw [call]
  refine calls t D (s.board.a b v) _ ?_ ?_
  · intro i
    rw [d.mean_cell, s.d.cellMean_view nc, s.a_eq]
  · intro x hx
    have eq : Degree.pi D = (s.d.graded s.regular).view (s.test b v) :=
      (s.d.view_graded nc s.regular).symm
    rw [eq, MatrixDegree.d_view _ nc]
    exact h.support b v x hx

open Filter in
private theorem Certificate.retrace (h : s.Certificate) : s.Retrace := by
  intro k hk f hm hb ht hr R ε he
  have cont (b) : Continuous (s.test b) :=
    (P.continuous_probe _).comp (continuous_const.matrix_mulVec continuous_id)
  choose B hB using fun b =>
    (isCompact_closedBall 0 R).exists_bound_of_continuousOn (cont b).continuousOn
  obtain ⟨M,hM⟩ := Finite.exists_le B
  obtain ⟨p,hp,mp,bp,tp⟩ := h.close.recover_pair f hr hm (show (0 : Fin (k+1)) < Fin.last k from hk) hb ht
  have a := eventually_all.mpr fun j => Metric.tendsto_nhds.mp (hp j).cut.len ε he
  have b := eventually_all.mpr fun j : Fin k => h.close.approx_callBetween
    (hp j.castSucc) (hp j.succ) (.of_forall (mp (Nat.le_succ j.val))) (hm (Nat.le_succ j.val)) (max M R) he
  obtain ⟨i,hi,hi'⟩ := (a.and b).exists
  refine ⟨fun j => p j i, fun _ _ e => mp e i, congrFun bp i, congrFun tp i, ?_, ?_⟩
  · intro j
    simpa [C.draft_cut, C.len_cut, Real.dist_eq] using (hi j).le
  · intro j b v t hv ht
    rw [← C.draft_callBetween]
    exact hi' j _ (s.test_nonneg b v) ((hB b v (by simpa)).trans
      ((hM b).trans (le_max_left ..))) t (ht.trans (le_max_right ..))

set_option backward.isDefEq.respectTransparency false in
public theorem Certificate.valid (h : s.Certificate) : s.board.Valid where
  atomic := h.atomic
  size_eq := h.size_eq
  compare := h.compare
  recovery R ρ hρ := by
    obtain ⟨k,hk,e,f,hf,hb,ht,hlo,hhi⟩ := serialize s.g s.whole
    obtain ⟨ε,hε,small,small'⟩ : ∃ ε : ℝ, 0 < ε ∧ (∑ _i : s.g.I, ε) ≤ ρ ∧
        ∀ i, 2*ε < s.board.m i ∧ 2*ε ≤ ρ * s.board.m i := by
      apply Filter.Eventually.exists (f := nhdsWithin 0 (Set.Ioi 0))
      refine (show ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε from self_mem_nhdsWithin).and ?_
      apply eventually_nhdsWithin_of_eventually_nhds
      have sum : Continuous (fun ε : ℝ => ∑ _i : s.g.I, ε) := by fun_prop
      have two : Continuous (fun ε : ℝ => 2*ε) := by fun_prop
      refine (sum.continuousAt.eventually (ge_mem_nhds (by simpa))).and ?_
      rw [Filter.eventually_all]
      exact fun i =>
        (two.continuousAt.eventually (gt_mem_nhds (by simpa using! s.board.pos i))).and
        (two.continuousAt.eventually (ge_mem_nhds (by simpa using! mul_pos hρ (s.board.pos i))))
    have reg j : s.d.reg (f j) := by
      cases j using Fin.cases with
      | zero => rw [hb]; exact s.d.reg_bot
      | succ j => rw [hhi]; exact (s.regular _).2
    obtain ⟨u,hu,ub,ut,um,uc⟩ := h.retrace hk f hf hb ht reg R ε hε
    have ma (j : Fin k) :
        |C.r 0 (u j.succ) - C.r 0 (u j.castSucc) - s.board.m (e j)| ≤ 2*ε := by
      have eq : s.board.m (e j) = len (f j.succ) - len (f j.castSucc) := by
        rw [hhi,hlo]; exact total_Icc
      rw [eq, sub_sub_sub_comm, two_mul]
      exact (abs_sub _ _).trans (add_le_add (um _) (um _))
    have mp (j : Fin k) : 0 < C.r 0 (u j.succ) - C.r 0 (u j.castSucc) := by
      have := abs_lt.mp ((ma j).trans_lt (small' (e j)).1)
      linarith only [this.1]
    let D : s.board.Projection := ⟨k,e,u,hu,ub,ut,mp⟩
    refine ⟨D, ⟨?_,?_⟩⟩
    · intro i
      change |C.r 0 (u (e.symm i).succ) - C.r 0 (u (e.symm i).castSucc) - _| ≤ _
      exact le_trans (by simpa using ma (e.symm i)) (small' i).2
    · intro b v t hv ht
      have cmp (i) : |D.call i b v t - s.rawCall b v t i| ≤ ε := by
        have hi := uc (e.symm i) b v t hv ht
        rw [hlo,hhi,e.apply_symm_apply] at hi
        exact hi
      rw [add_comm _ ρ]
      refine (Finset.sum_le_sum fun i _ => abs_sub_le _ (s.rawCall b v t i) _).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add ((Finset.sum_le_sum fun i _ => cmp i).trans small) (h.raw_bound b v t)

end Snapshot

end OAI.NumberTheory.BSD.C05.Reflections
