module

public import OAI.NumberTheory.Langlands.Degree.EnergyProfit
public import OAI.NumberTheory.Langlands.Degree.HNSlice

/-!
# Energy of slices: monotonicity under subdivision
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

variable {x y z : L}

variable {K : Type*} [CompleteLattice K] [Ranked K] [CutOK K]

private theorem split_congr (E : Degree K)
    (f : L → K) (hs : Function.Surjective f) (ht : f ⊤ = ⊤) (hr : ∀ x, rk (f x) = rk x)
    (hv : ∀ x, E (f x) = D x) :
    E.energy = D.energy := by
  have p : E.profit = D.profit := by
    ext t
    unfold profit
    rw [← hs.iSup_comp]
    simp [net,hv,hr]
  have l : E.loss = D.loss := by
    ext
    rw [loss,loss,p,total,total,← ht,hv,hr]
  rw [E.energy_integral,D.energy_integral,p,l]

theorem energy_zero_of_subsingleton [Subsingleton L] : D.energy = 0 := by
  have p t : D.profit t = 0 := by
    apply le_antisymm _ (D.profit_nonneg t)
    exact D.profit_le fun x => by rw [Subsingleton.elim x ⊥, D.net_bot, EReal.coe_zero]
  rw [energy_integral]
  simp [loss,p,total,Subsingleton.elim (⊤ : L) ⊥, D.bot]

theorem sliceEnergy_self (hx : D x ≠ ⊥) : D.sliceEnergy (le_refl x) = 0 := by
  let : Subsingleton (RankIcc (le_refl x)) :=
    ⟨fun a b => le_antisymm (a.upper.trans b.lower) (b.upper.trans a.lower)⟩
  rw [sliceEnergy_eq _ _ hx hx, energy_zero_of_subsingleton]

theorem sliceEnergy_all : D.sliceEnergy (bot_le (a := (⊤ : L))) = D.energy := by
  rw [sliceEnergy_eq _ _ D.bot_ne_bot D.top_ne_bot]
  symm
  refine split_congr _ _ RankIcc.val (fun x => ⟨⟨x,bot_le,le_top⟩,rfl⟩) rfl
    (fun a => ?_) (fun a => ?_)
  · rw [RankIcc.rk_eq,rk_bot,sub_zero]
  · rw [slice'_apply _ D.bot_ne_bot D.top_ne_bot,D.bot, sub_zero]

omit [CutOK L] in
theorem slice'_finite {h : x ≤ y} (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) (a : RankIcc h) :
    D.slice' h a ≠ ⊥ ↔ D a.val ≠ ⊥ := by
  rw [slice'_eq _ _ hx hy,slice_ne_bot_iff]

theorem sliceEnergy_nest (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥)
    {a b : RankIcc h} (le : a ≤ b) :
    (D.slice' h).sliceEnergy le = D.sliceEnergy (show a.val ≤ b.val from le) := by
  simp only [sliceEnergy,slice'_finite _ hx hy]
  split
  · rename_i hab
    let g : RankIcc le → RankIcc (show a.val ≤ b.val from le) :=
      fun c => ⟨c.val.val,c.lower,c.upper⟩
    symm
    refine split_congr _ _ g ?_ rfl (fun c => ?_) (fun c => ?_)
    · rintro ⟨u,l,r⟩
      exact ⟨⟨⟨u,a.lower.trans l,r.trans b.upper⟩,l,r⟩,rfl⟩
    · rw [RankIcc.rk_eq,RankIcc.rk_eq,RankIcc.rk_eq,RankIcc.rk_eq]
      rw [sub_sub_sub_cancel_right]
    · rw [slice'_apply _ hab.1 hab.2, slice'_apply _ ((D.slice'_finite hx hy _).mpr hab.1)
          ((D.slice'_finite hx hy _).mpr hab.2),
        slice'_apply _ hx hy,slice'_apply _ hx hy]
      rw [← D.coe_of_ne_bot hx,← D.coe_of_ne_bot hab.1, ← EReal.coe_sub, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg (D c.val.val), add_assoc]
      simp only [← EReal.coe_neg, ← EReal.coe_add]
      congr 2
      ring
  · rfl

theorem energy_le_split (hx : D x ≠ ⊥) :
    D.energy ≤ D.sliceEnergy (bot_le (a := x)) + D.sliceEnergy (le_top (a := x)) := by
  rw [D.sliceEnergy_eq _ D.bot_ne_bot hx, D.sliceEnergy_eq _ hx D.top_ne_bot,
    D.slice'_eq _ D.bot_ne_bot hx, D.slice'_eq _ hx D.top_ne_bot]
  refine D.energy_le_sum (D.low hx) (D.high hx) fun t => ?_
  rw [loss, loss, loss, total_slice,total_slice,RankIcc.rk_eq,RankIcc.rk_eq,rk_bot,
    RankIcc.val_top,RankIcc.val_top,D.bot, EReal.toReal_zero]
  change _ ≤ _ + (_ + (_ - (D.total - _ + _)))
  linarith [D.profit_le_low_add_high hx t,D.profit_le_low_add_high hx (-t)]

theorem subdivide (h : x ≤ y) (k : y ≤ z) :
    D.sliceEnergy (h.trans k) ≤ D.sliceEnergy h + D.sliceEnergy k := by
  rcases eq_top_or_lt_top (D.sliceEnergy h + D.sliceEnergy k) with e|e
  · rw [e]; exact le_top
  rw [ENNReal.add_lt_top,sliceEnergy_lt_top,sliceEnergy_lt_top] at e
  obtain ⟨⟨hx,hy,_⟩,_,hz,_⟩ := e
  let a : RankIcc (h.trans k) := ⟨y,h,k⟩
  have f := (D.slice' (h.trans k)).energy_le_split ((D.slice'_finite hx hz a).mpr hy)
  rw [D.sliceEnergy_nest _ hx hz,D.sliceEnergy_nest _ hx hz] at f
  rwa [D.sliceEnergy_eq _ hx hz]

variable {n m : ℕ}

/-- Cumulative costs on initial segments. -/
private def acc (C : FlagChain L n) : Fin (n+1) → ℝ≥0∞ :=
  Fin.induction 0 (fun i a => a + D.sliceEnergy (C.le i))

private theorem acc_succ (C : FlagChain L n) (i) :
    D.acc C i.succ = D.acc C i.castSucc + D.sliceEnergy (C.le i) := by
  unfold acc; rw [Fin.induction_succ]

private theorem acc_last (C : FlagChain L n) :
    D.acc C (Fin.last _) = D.gridEnergy C := by
  have aux (N) (a : Fin (N+1) → ℝ≥0∞) (c : Fin N → ℝ≥0∞) (h : a 0 = 0)
      (e : ∀ i : Fin N, a i.succ = a i.castSucc + c i) : a (Fin.last _) = ∑ i, c i := by
    induction N with
    | zero => simpa using h
    | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      have u := ih (fun i => a i.castSucc) (fun i => c i.castSucc) h
        (fun i => e i.castSucc)
      rw [← u]
      exact e (Fin.last _)
  exact aux n _ _ (by simp [acc]) (D.acc_succ C)

private theorem acc_le (C : FlagChain L n) (hc : ∀ k, D (C.cut k) ≠ ⊥)
    {i j} (h : i ≤ j) :
    D.acc C i + D.sliceEnergy (C.mono h) ≤ D.acc C j := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm h (Fin.zero_le i)
    rw [D.sliceEnergy_self (hc _),add_zero]
  | succ j ih =>
    rcases h.eq_or_lt with rfl|hlt
    · rw [D.sliceEnergy_self (hc _),add_zero]
    have k : i ≤ j.castSucc := Nat.le_of_lt_succ hlt
    rw [D.acc_succ]
    exact (add_le_add le_rfl (D.subdivide (C.mono k) (C.le j))).trans
      ((add_assoc ..).ge.trans (add_le_add (ih k) le_rfl))

theorem gridEnergy_refinement (C : FlagChain L n) (J : FlagChain L m)
    (h : range C.cut ⊆ range J.cut) :
    D.gridEnergy C ≤ D.gridEnergy J := by
  rcases eq_top_or_lt_top (D.gridEnergy J) with e|e
  · rw [e]; exact le_top
  have hj := ((D.gridEnergy_lt_top J).mp e).1
  let f k := (h (mem_range_self k)).choose
  have hf k : J.cut (f k) = C.cut k := (h (mem_range_self k)).choose_spec
  have hm : Monotone f := by
    intro i j hij
    rcases (C.mono hij).eq_or_lt with e|l
    · unfold f
      apply le_of_eq
      congr 1
      rw [e]
    · exact le_of_not_gt fun g =>
        l.not_ge (by rw [← hf,← hf]; exact J.mono g.le)
  have step (i : Fin n) :
      D.acc J (f i.castSucc) + D.sliceEnergy (C.le i) ≤ D.acc J (f i.succ) := by
    have hij : i.castSucc ≤ i.succ := Nat.le_succ _
    apply le_trans _ (D.acc_le J hj (hm hij))
    apply add_le_add le_rfl
    apply le_of_eq
    congr 1
    · exact (hf _).symm
    · exact (hf _).symm
  have mono k : D.acc C k ≤ D.acc J (f k) := by
    induction k using Fin.induction with
    | zero => simp [acc]
    | succ i ih =>
      rw [acc_succ]
      exact (add_le_add ih le_rfl).trans (step i)
  rw [← acc_last, ← acc_last]
  exact (mono _).trans ((le_self_add).trans (D.acc_le J hj (Fin.le_last _)))

theorem regular_of_grid (C : FlagChain L n) (hc : D.gridEnergy C < ⊤) (k) :
    D.Regular (C.cut k) := by
  have r : range (FlagChain.two (C.cut k)).cut ⊆ range C.cut := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,C.cut_zero⟩
    · exact ⟨k,rfl⟩
    · exact ⟨_,C.cut_last⟩
  have e := (D.gridEnergy_refinement _ _ r).trans_lt hc
  rw [gridEnergy, Fin.sum_univ_two, ENNReal.add_lt_top] at e
  exact D.regular_iff.mpr e

end Degree

end OAI.NumberTheory.Langlands
