module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Brace
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Choose
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Charge
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls

/-!
# Braced inequalities for a modification

Add the charge inequalities over cells: at interior boundaries
we have optimality; at extreme boundaries fallback on the raw call
or put.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

private theorem sum_one {γ : Type} [Fintype γ] (i : γ) {f : γ → ℝ} {M : ℝ}
    (hi : f i ≤ M) (hj : ∀ j, j ≠ i → f j ≤ 0) : ∑ j, f j ≤ M := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
  exact le_trans (add_le_of_nonpos_right
    (Finset.sum_nonpos fun j h => hj j (Finset.mem_erase.mp h).1)) hi

variable {C : Sheet} [C.Length] [C.Complete] {γ : Type} [Finite γ] [LinearOrder γ]
  {d : Deg C.Cut ℝ} {f g : C.Fil γ} {U : C.Cut} {K δ s : ℝ}

namespace Modified

local notation "r" => d.comap (Subtype.val : Iic g.base.full → _)
local notation "d'" => d.gradeFil g 0
local notation "ker" => Lace.ker f.gr g.gr (Lace.grade f g U)
local notation "ran" => Lace.ran f.gr g.gr (Lace.grade f g U)

variable [Nonempty γ] (h : Modified d f g U (2*K-δ) s) (hf : f.Chain)
  (hbot : d.deg ⊥ = 0) (hfeas : (d.comap (Subtype.val : Iic g.base.full → _)).Feasible)
include h hf hbot hfeas

private theorem br_sub
    (ha : Lace.act f.base g.base U ⊥ = ⊥) (hs : s ≤ K)
    (t) (ht : K ≤ t) {y} (hy : (d').Reg y) :
    (d').deg y - t * len y + (t + K - δ) * len (y ⊓ ker) ≤ (r).H t := by
  let := Fintype.ofFinite γ
  let := Fintype.toOrderBot γ
  have hg := h.chain.toValid
  have hk : g.stack.Split ker := Lace.ker_split hf.toValid hg
  have hy' : g.stack.Split y := hy.1
  rw [Deg.gradeFil_deg, hg.len_split hy', hg.len_split (hy'.inf hk),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [Pi.zero_apply, smul_zero, add_zero, hg.pull_inf _ hy' hk,
    Lace.pull_ker hf.toValid hg]
  refine sum_one ⊥ ?_ (fun i hi => (h.lo hf (isMin_iff_eq_bot.not.mpr hi)).sub hs ht
    (g.lo_le_pull ..) (g.pull_le_hi ..) (hy.2 i))
  rw [h.chain.first isMin_bot, hf.first isMin_bot, ha, bot_inf_eq, sup_idem,
    inf_bot_eq, sub_self, mul_zero, add_zero, hbot, sub_zero, Cut.len_bot, sub_zero]
  let Y : Iic g.base.full := ⟨_, (g.pull_le_hi ⊥ y).trans (hg.hi_le _)⟩
  exact hfeas.score_le_H t (x := Y) (hy.2 ⊥)

variable (htotal : d.deg g.base.full = 0)
include htotal

private theorem br_quot
    (ha : Lace.act f.base g.base U f.base.full = g.base.full) (hs : K - δ ≤ s)
    (t) (ht : K ≤ t) {y} (hy : (d').Reg y) :
    (d').deg y - t * (g.gr.rk - len y) +
      (t + K - δ) * (g.gr.rk - len (y ⊔ ran)) ≤ (r).put (-t) := by
  let := Fintype.ofFinite γ
  let := Fintype.toOrderTop γ
  have hg := h.chain.toValid
  have hr : g.stack.Split ran := Lace.ran_split hf.toValid hg
  have hy' : g.stack.Split y := hy.1
  have e : (d').deg y = ∑ i, (d.deg (g.pull i y) - d.deg (g.hi i)) := by
    rw [Deg.gradeFil_deg]
    simp only [Pi.zero_apply, smul_zero, add_zero, Finset.sum_sub_distrib]
    have e' := h.chain.telesc d.deg
    rw [htotal, hbot, sub_zero, Finset.sum_sub_distrib, sub_eq_zero] at e'
    rw [e']
  rw [e, Ob.rk, hg.len_split_sub hy' g.stack.split_full,
    hg.len_split_sub (hy'.sup hr) g.stack.split_full, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [hg.pull_full, hg.pull_sup, Lace.pull_ran hf.toValid hg]
  refine sum_one ⊤ ?_ (fun i hi => (h.hi (isMax_iff_eq_top.not.mpr hi)).quot hs ht
    (g.lo_le_pull ..) (g.pull_le_hi ..) (hy.2 i))
  have hle := (g.pull_le_hi ⊤ y).trans (hg.hi_le _)
  rw [h.chain.last isMax_top, hf.last isMax_top, ha, inf_idem,
    sup_eq_left.mpr (hg.lo_le _), sup_eq_right.mpr hle, sub_self, mul_zero, add_zero]
  let Y : Iic g.base.full := ⟨_, hle⟩
  rw [Deg.put, le_sub_iff_add_le]
  refine le_trans ?_ (hfeas.score_le_H (-t) (x := Y) (hy.2 ⊤))
  change _ + (d.deg g.base.full - -t * len g.base.full) ≤
    d.deg (g.pull ⊤ y) - -t * len (g.pull ⊤ y)
  exact le_of_eq (by ring)

theorem brace
    (ha : Lace.act f.base g.base U ⊥ = ⊥)
    (hb : Lace.act f.base g.base U f.base.full = g.base.full)
    (hs : s ∈ Ioo (K-δ) K) :
    Brace K δ f.gr g.gr (Lace.grade f g U) (d') (r) where
  sub := h.br_sub hf hbot hfeas ha hs.2.le
  quot := h.br_quot hf hbot hfeas htotal hb hs.1.le

end Modified

theorem modify [C.Ab] [Nonempty γ] {X : C.Ob}
    (hf : f.Chain)
    (ha : Lace.act f.base X U ⊥ = ⊥)
    (hb : Lace.act f.base X U f.base.full = X.full)
    (hr : ∀ i, d.Reg (Lace.act f.base X U (f.hi i)))
    (host : ∀ y, d.Reg y → y ≤ X.full)
    (htotal : d.deg X.full = 0)
    (he : (d.comap (Subtype.val : Iic X.full → _)).EFin)
    (hs : Strike (d.comap (Subtype.val : Iic X.full → _)))
    (hδ : 0 < δ) (hK : δ ≤ K) :
    ∃ g : C.Fil γ, g.base = X ∧ g.Chain ∧ d.Filters g ∧
      Brace K δ f.gr g.gr (Lace.grade f g U) (d.gradeFil g 0)
        (d.comap (Subtype.val : Iic X.full → _)) := by
  obtain ⟨s, hs', g, rfl, hg⟩ := exists_modified hf hr host he.top he.toLaw he.feasible hs
    (show 0 ≤ 2*K-δ by linarith) (sub_lt_self K hδ)
  exact ⟨g, rfl, hg.chain, hg.filters,
    hg.brace hf he.deg_bot he.feasible htotal ha hb hs'⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
