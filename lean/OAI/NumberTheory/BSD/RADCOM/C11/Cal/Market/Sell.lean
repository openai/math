module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Defs
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Market

local notation "A" => (none,true)

variable {m : Menu} {P : Lot → Time → Prop} {K a C δ : ℝ} {l : Lot} {t : Time}

def obj (l : Lot) := l.gram true true (test 2) (test 2)

theorem Ur.bound (u : Ur m P K l t) : obj l ≤ (6*K)^2 := by
  refine le_trans (u.valid.mono fun o => ?_) (u.valid.const ((6*K)^2)).le
  have h : |l.g true (test 2) o| ≤ 6*K := by
    obtain ⟨hl, hr⟩ := abs_le.mp (u.cube 0 o)
    obtain ⟨hl', hr'⟩ := abs_le.mp (u.cube 1 o)
    obtain ⟨hl'', hr''⟩ := abs_le.mp (u.cube 2 o)
    simp only [Lot.c, coord0, coord1, coord2] at hl hr hl' hr' hl'' hr''
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [sq_abs, sq] using (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)

def feeCap (K a δ : ℝ) := max a ((6*K)^2 / δ)

theorem State.live (u : State m P K a C l t)
    (hm : m.Valid) (hb : m.Bounds C δ) (pos : 0 < δ) (s) (hs : Live s) :
    t s ≤ feeCap K a δ := by
  obtain ⟨_|r,b⟩ := s
  · refine le_trans ?_ (u.cap.trans (le_max_left ..))
    cases b; exact u.safe; exact le_rfl
  have : b = true := by simpa [Live] using hs
  subst b
  refine le_trans ?_ (le_max_right ..)
  apply (le_div_iff₀ pos).mpr
  refine (mul_le_mul_of_nonneg_left (hb.lower r) (u.nonneg _)).trans
    (le_trans ?_ u.bound)
  rw [obj, u.gram, bill]
  exact Finset.single_le_sum (f := fun s => t s * obj (m s))
    (fun s _ => mul_nonneg (u.nonneg _) ((hm.lot _).gram _ _)) (Finset.mem_univ _)

def corner (K : ℝ) (l : Lot) (r : Dir) :=
  l.avg fun o => (K - |l.c r o|)^2

theorem rounded
    (hop : m.Open P) (hm : m.Valid) (hb : m.Bounds C δ) (pos : 0 < δ)
    (ha : 0 < a) (hn : 0 ≤ C) (large : side a C ≤ K) (hK : 0 ≤ K)
    {ε} (he : 0 < ε) :
    ∃ l t, State m P K a C l t ∧ a - ε ≤ t A ∧
      ∀ r, corner K l r ≤ ε^2 + K^2 * ε := by
  obtain ⟨q, size⟩ := small m he
  have qp : 0 < (q:ℝ)^4 := by have := size.pos; positivity
  obtain ⟨l,t,⟨u,lo⟩,top⟩ :=
    best (fun l t => State m P K a C l t ∧ a - ε ≤ t A)
      (reach hop hm hb ha hn large hK he)
      (fun l _ => obj l) (fun _ _ h => h.1.bound)
      (mul_pos qp (mul_pos pos he))
  refine ⟨l,t,u,lo, fun r => ?_⟩
  let b := fun o => decide (|l.c r o| ≤ K-ε)
  obtain ⟨l',u',adds⟩ := u.step hm hop size (some r) b (by simp [b])
  let t' := l.pay t (fun o => (some r,b o)) q
  have same (i) : t' (none,i) = t (none,i) := by simp [t',Lot.pay, u.valid.const]
  have s' : State m P K a C l' t' := by
    refine ⟨u', (same _).le.trans u.cap, by simpa only [same] using u.safe, ?_⟩
    intro r'
    rw [same, adds.fourth_eq hm _ (fun _ => hm.quiet _ _ _)]
    exact u.fourth _
  have h := top l' t' ⟨s', lo.trans (same _).ge⟩
  unfold obj at h
  rw [adds.gram hm, add_lt_add_iff_left, mul_lt_mul_iff_right₀ qp] at h
  let active : l.ι → ℝ := fun o => if b o then 1 else 0
  have low : l.avg active ≤ ε := by
    refine le_of_mul_le_mul_left (le_trans ?_ h.le) pos
    rw [← Lot.avg_mul]
    refine u.valid.mono fun o => ?_
    unfold active
    cases b o
    · simpa using (hm.lot (some r,false)).gram true (test 2)
    · simpa using hb.lower r
  refine le_trans ?_ (add_le_add (u.valid.const _).le
    (mul_le_mul_of_nonneg_left low (sq_nonneg _)))
  rw [← Lot.avg_mul, ← Lot.avg_add]
  refine u.valid.mono fun o => ?_
  have gap := sub_nonneg.mpr (u.cube r o)
  by_cases ok : |l.c r o| ≤ K-ε
  · have := pow_le_pow_left₀ gap (sub_le_self _ (abs_nonneg _)) 2
    simpa [active, b, ok] using (this.trans (le_add_of_nonneg_left (sq_nonneg ε)))
  · simpa [active, b, ok] using pow_le_pow_left₀ gap (show _ ≤ ε by linarith) 2

open Filter Topology

public theorem closing : Closing where
  sell {f m P a} hf input hop ha := by
    obtain ⟨C₀,δ,pos,event⟩ := input.bounds
    let C := max C₀ 0
    have hn : 0 ≤ C := le_max_right ..
    have good : ∀ᶠ n in f, (m n).Bounds C δ :=
      event.mono fun _ h => ⟨fun _ _ _ => (h.upper ..).trans (le_max_left ..), h.lower⟩
    obtain ⟨K,large⟩ := exists_nat_gt (side a C)
    let ε (n : ℕ) := 1 / ((n:ℝ)+1)
    have lim : Tendsto ε f (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hf
    have pick (n) : ∃ l t, Ur (m n) (P n) K l t ∧
        ((m n).Bounds C δ → State (m n) (P n) K a C l t ∧ a - ε n ≤ t A ∧
          ∀ r, corner K l r ≤ ε n ^ 2 + (K:ℝ)^2 * ε n) := by
      by_cases h : (m n).Bounds C δ
      · have he : 0 < ε n := by unfold ε; positivity
        obtain ⟨l,t,s,out⟩ := rounded (hop n) (input.valid n) h pos ha hn large.le
          (Nat.cast_nonneg _) he
        exact ⟨l,t,s.toUr, fun _ => ⟨s,out⟩⟩
      · obtain ⟨l,u,_⟩ := start (hop n) (Nat.cast_nonneg K)
        exact ⟨l,0,u, fun e => (h e).elim⟩
    choose l t u ok using pick
    refine ⟨K,l,t,fun n => (u n).paid, ?_⟩
    refine {
      valid := fun n => (u n).valid
      gram := fun n => (u n).gram
      nonneg := fun n => (u n).nonneg
      cube := fun n => (u n).cube
      time := ?_
      bounded := ?_
      fourth := ?_
      corners := ?_ }
    · have below : Tendsto (fun n => a - ε n) f (𝓝 a) := by simpa using lim.const_sub a
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' below tendsto_const_nhds
        (good.mono fun n h => (ok n h).2.1)
        (good.mono fun n h => (ok n h).1.cap)
    · exact fun s hs => ⟨_, good.mono fun n h => (ok n h).1.live (input.valid n) h pos s hs⟩
    · exact fun r => ⟨bound a (slope a C), good.mono fun n h =>
        ((ok n h).1.fourth r).trans (bound_mono (ok n h).1.cap (slope_nonneg ha hn))⟩
    · intro r
      have above : Tendsto (fun n => ε n ^ 2 + (K:ℝ)^2 * ε n) f (𝓝 0) := by
        simpa using (lim.pow 2).add (lim.const_mul ((K:ℝ)^2))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds above ?_
        (good.mono fun n h => (ok n h).2.2 r)
      exact Eventually.of_forall fun n =>
        ((u n).valid.const 0).ge.trans ((u n).valid.mono fun _ => sq_nonneg _)

end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Market
