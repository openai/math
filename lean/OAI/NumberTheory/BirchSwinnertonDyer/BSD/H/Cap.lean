module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Dynamic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Facts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tariff

/-!
# Through-scale arithmetic cap

Pointwise bounded static tariffs, caps, and place deficits pass to the
ordered limit. Thus dynamic potential is nonnegative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' : Type}

open Scales

namespace DeskAux

lemma tendsto_bdd {ι : Type*} (l : Ultrafilter ι) {f : ι → ℝ} {a b}
    (h : ∀ᶠ i in (l : Filter ι), a ≤ f i ∧ f i ≤ b) :
    Tendsto f l (𝓝 (limUnder l f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds (l.map f)
    (le_principal_iff.mpr h)
  change Tendsto f l (𝓝 x) at hx
  rwa [hx.limUnder_eq]

def ceil (W : Config F Λ) : ℝ := (W.map fun o => o.1.kind.ceiling).sum

@[simp] lemma ceil_add (W V : Config F Λ) : ceil (W+V) = ceil W + ceil V := by
  simp [ceil]

@[simp] lemma ceil_cons (o) (W : Config F Λ) :
    ceil (o ::ₘ W) = o.1.kind.ceiling + ceil W := by
  simp [ceil]

@[simp] lemma ceil_eval (S : PState F Λ) (s) :
    ceil (S.eval s) = (S.map fun o => o.1.kind.ceiling).sum := by
  rw [ceil,PState.eval,Multiset.map_map]; rfl

@[simp] lemma ceil_pull (W : Config F Λ) (p : Λ' → Λ) : ceil (W.pull p) = ceil W := by
  rw [ceil, Config.pull, Multiset.map_map]; rfl

@[simp] lemma ceil_shift (W : Config F Λ) (u) : ceil (W.shift u) = ceil W := by
  rw [ceil, Config.shift, Multiset.map_map]; rfl

@[simp] lemma ceil_dilate (W : Config F Λ) (a) : ceil (W.dilate a) = ceil W := by
  rw [ceil, Config.dilate, Multiset.map_map]; rfl

def gapConst : Channel F → ℝ
  | none => 0
  | some u => u.bound / wf u.place

variable [Finite Λ] [Nonempty Λ]

lemma charge_le (W : Config F Λ) : W.charge ≤ ceil W := by
  classical
  rw [Config.charge, markSum_eq, ceil]
  refine Multiset.sum_map_le_sum_map _ _ (fun o _ => ?_)
  rw [Obs.charge]
  split
  · exact Scheme.ceiling_nonneg _
  · exact (le_abs_self _).trans (Scheme.charge_le _ (o.isTariff _))

lemma gap_le (W : Config F Λ) (c : Channel F) :
    price none W - price c W ≤ gapConst c * ceil W := by
  cases c with
  | none => simp [gapConst]
  | some u =>
    rw [gapConst, div_mul_eq_mul_div, mul_div_assoc]
    refine (deficit_le u W).trans (mul_le_mul_of_nonneg_left ?_ u.pos.le)
    rw [le_div_iff₀' (wf_pos _)]
    exact le_trans (by simpa using W.cap {u.place}) (charge_le W)

lemma deficit_nonneg (W : Config F Λ) (u : Submean F) : 0 ≤ deficit u W :=
  sub_nonneg.mpr (price_le_global ..)

lemma change_zero (o : Obs F Λ) (c : Channel F) (W : Config F Λ) :
    |price c (o ::ₘ W) - price c (Obs.record o.2.center o.1.sym ::ₘ W)| ≤
      o.2.size * o.1.kind.rate := by
  have h := price_move c W o.1 o.2 ⟨o.2.center,0⟩
  rw [price_collapse c W (o.1, ⟨o.2.center,0⟩) rfl] at h
  simpa [Look.moveFee] using h

lemma tariff_le (o : Obs F Λ) (W : Config F Λ) (k) :
    |o.tariff W k| ≤ |k.rate| + |o.1.kind.rate| := by
  rw [Obs.tariff]
  rcases (o.2.size).coe_nonneg.eq_or_lt with h|h
  · rw [← h,div_zero,abs_zero]; positivity
  rw [abs_div, abs_of_pos h, div_le_iff₀' h, mul_add]
  refine (abs_sub_le _ (price none (Obs.record o.2.center o.1.sym ::ₘ W)) _).trans (add_le_add ?_ ?_)
  · exact (change_zero (o.change k) none W).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.le)
  · rw [abs_sub_comm]
    exact (change_zero o none W).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.le)

end DeskAux
open DeskAux

variable [Finite Λ] [Nonempty Λ]

namespace DynObs
variable (o : DynObs F Λ) (S : PState F Λ)

lemma tendsto_tariff (k) :
    Tendsto (fun s => (o.eval s).tariff (S.eval s) k) stream (𝓝 (o.tariff S k)) :=
  tendsto_bdd lex (a := -(|k.rate| + |o.1.kind.rate|)) (b := |k.rate| + |o.1.kind.rate|)
    (.of_forall fun _ => abs_le.mp (tariff_le ..))

lemma isTariff : IsTariff (o.tariff S) :=
  .limit (d' := fun s => (o.eval s).tariff (S.eval s))
    (.of_forall fun _ => Obs.isTariff _ _) (fun _ => o.tendsto_tariff S _)

lemma upper_charge :
    UpperLim (fun s => (o.eval s).charge (S.eval s)) stream (o.charge S) := by
  rw [charge]
  split
  · rename_i h
    refine (UpperLim.const 0).of_le (.of_forall fun s => ?_)
    change (o.eval s).charge _ ≤ 0
    rw [Obs.charge, _root_.ite_eq_left]
    simp [eval,DynPose.eval,h]
  · rename_i h
    refine (Scheme.charge_usc _ (d' := fun s => (o.eval s).tariff (S.eval s))
      (.of_forall fun _ => Obs.isTariff _ _) (fun k => o.tendsto_tariff S _)).of_le ?_
    filter_upwards [(o.2.size.tendsto_eval h).eventually (eventually_gt_atTop 0)] with s hs
    rw [Obs.charge, _root_.ite_eq_right (show (o.eval s).2.size ≠ 0 from hs.ne')]
    exact le_rfl
end DynObs

namespace PState
variable (S : PState F Λ)

lemma tendsto_gap (u : Submean F) :
    Tendsto (fun s => deficit u (S.eval s)) stream (𝓝 (S.gap u)) := by
  refine tendsto_bdd lex (a := 0) (b := gapConst (some u) * (S.map fun o => o.1.kind.ceiling).sum)
    (.of_forall fun s => ⟨deficit_nonneg .., ?_⟩)
  simpa only [deficit,ceil_eval] using gap_le (S.eval s) (some u)

lemma gap_nonneg (u : Submean F) : 0 ≤ S.gap u :=
  ge_of_tendsto (S.tendsto_gap u) (.of_forall fun _ => deficit_nonneg ..)

lemma upper_charge : UpperLim (fun s => (S.eval s).charge) stream S.charge := by
  simp_rw [Config.charge, eval_def, markSum_map]
  exact UpperLim.mark_sum S (fun _ _ _ => DynObs.upper_charge ..)

lemma cap (s : Finset (FPlace F)) :
    ∑ v ∈ s, wf v * S.gap (.full v) ≤ S.charge :=
  S.upper_charge.le
    (tendsto_finsetSum s fun v _ => (S.tendsto_gap _).const_mul (wf v))
    (.of_forall fun t => (S.eval t).cap s)

lemma summable_gap : Summable (fun v => wf v * S.gap (.full v)) :=
  summable_of_sum_le (fun _ => mul_nonneg (wf_pos _).le (S.gap_nonneg _)) S.cap

lemma potential_nonneg : 0 ≤ S.potential :=
  sub_nonneg.mpr (le_of_tendsto S.summable_gap.hasSum (.of_forall S.cap))

lemma potential_le : S.potential ≤ S.charge :=
  sub_le_self _ (tsum_nonneg fun _ => mul_nonneg (wf_pos _).le (S.gap_nonneg _))

end PState

/-! ## Invariance -/
variable [Finite Λ'] [Nonempty Λ']

namespace DynObs
variable (o : DynObs F Λ) (S : PState F Λ)

/-- Tariff numerator using dynamic state evaluations directly. -/
def diff (k) (s) :=
  price none (PState.eval (o.change k ::ₘ S) s) - price none (PState.eval (o ::ₘ S) s)

lemma tends_diff (k) :
    Tendsto (fun s => o.diff S k s / o.2.size.eval s) stream (𝓝 (o.tariff S k)) := by
  simp only [diff,PState.eval_cons]
  exact o.tendsto_tariff S k

lemma tends_diff_drop (k d) :
    Tendsto (fun s => o.diff S k (drop d s) / o.2.size.eval (drop d s)) stream (𝓝 (o.tariff S k)) := by
  have sh : Short (o.diff S k) :=
    (PState.short _).map₂ (PState.short _) (fun U V => price none U - price none V)
  exact ((sh.map₂ o.short fun x z => x / z.2.size).tendsto_drop d).mpr (o.tends_diff S k)

lemma tariff_pull (p : Λ' ≃ Λ) :
    (o.pull p).tariff (S.pull p) = o.tariff S := by
  funext k
  refine tendsto_nhds_unique ((o.pull p).tends_diff _ k) ((o.tends_diff S k).congr (fun s => ?_))
  simp only [diff, show (o.pull p).change k = (o.change k).pull p from rfl,
    ← PState.pull_cons, PState.eval_pull, price_equiv]
  rfl

lemma tariff_shift (u) :
    (o.shift u).tariff (S.shift u) = o.tariff S := by
  funext k
  refine tendsto_nhds_unique ((o.shift u).tends_diff _ k) ((o.tends_diff S k).congr (fun s => ?_))
  simp only [diff, show (o.shift u).change k = (o.change k).shift u from rfl,
    ← PState.shift_cons, PState.eval_shift, price_shift]
  rfl

lemma tariff_delay (d) :
    (o.delay d).tariff (S.delay d) = o.tariff S := by
  funext k
  refine tendsto_nhds_unique ((o.delay d).tends_diff _ k) ((o.tends_diff_drop S k d).congr (fun s => ?_))
  simp only [diff, show (o.delay d).change k = (o.change k).delay d from rfl,
    ← PState.delay_cons, PState.eval_delay, show (o.delay d).2.size = o.2.size.delay d from rfl,
    Coeff.eval_delay]

lemma charge_pull (p : Λ' ≃ Λ) :
    (o.pull p).charge (S.pull p) = o.charge S := by
  rw [charge, tariff_pull]; rfl

lemma charge_shift (u) :
    (o.shift u).charge (S.shift u) = o.charge S := by
  rw [charge, tariff_shift]; rfl

lemma charge_delay (d) :
    (o.delay d).charge (S.delay d) = o.charge S := by
  rw [charge, tariff_delay, show (o.delay d).2.size = o.2.size.delay d from rfl]
  simp only [Coeff.delay_eq_zero]
  rfl
end DynObs

namespace PState
variable (S : PState F Λ)

omit [Nonempty Λ'] in
lemma gap_pull (p : Λ' ≃ Λ) : (S.pull p).gap = S.gap := by
  funext; simp only [gap,deficit,eval_pull,price_equiv]

lemma gap_shift (u) : (S.shift u).gap = S.gap := by
  funext; simp only [gap,deficit,eval_shift,price_shift]

lemma gap_delay (d) : (S.delay d).gap = S.gap := by
  funext v
  refine tendsto_nhds_unique ((S.delay d).tendsto_gap v) ?_
  simp only [eval_delay]
  exact ((S.short.map (deficit v)).tendsto_drop d).mpr (S.tendsto_gap v)

lemma charge_pull (p : Λ' ≃ Λ) : (S.pull p).charge = S.charge := by
  rw [charge, pull_def, markSum_map]
  exact markSum_congr S (fun _ _ _ => DynObs.charge_pull ..)

lemma potential_pull (p : Λ' ≃ Λ) : (S.pull p).potential = S.potential := by
  rw [potential, charge_pull, gap_pull]; rfl

lemma charge_shift (u) : (S.shift u).charge = S.charge := by
  rw [charge, shift_def, markSum_map]
  exact markSum_congr S (fun _ _ _ => DynObs.charge_shift ..)

lemma potential_shift (u) : (S.shift u).potential = S.potential := by
  rw [potential, charge_shift, gap_shift]; rfl

lemma charge_delay (d) : (S.delay d).charge = S.charge := by
  rw [charge, delay_def, markSum_map]
  exact markSum_congr S (fun _ _ _ => DynObs.charge_delay ..)

lemma potential_delay (d) : (S.delay d).potential = S.potential := by
  rw [potential, charge_delay, gap_delay]; rfl

end PState
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
