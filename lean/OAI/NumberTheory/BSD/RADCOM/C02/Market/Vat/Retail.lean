module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Temper

/-!
# Final cost function

In NA, mean of sample prices from raw rendering. In arch flavor,
ticket limit (through a free ultrafilter) at standard mesh. Pass
product formula for tickets — using cold bills _returning_ at this mesh,
and hot bills merely bounded above by the corresponding hot cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

variable {K α β : Type} [Field K] [NumberField K]
variable {D : Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+}
variable (T : TPM.Table B u)

abbrev vat : Ultrafilter ℕ := Ultrafilter.of atTop
lemma vat_large : vat.toFilter ≤ atTop := Ultrafilter.of_le _
lemma vat_pos : ∀ᶠ n in vat.toFilter, 0 < n :=
  (eventually_gt_atTop 0).filter_mono vat_large

variable [Finite α]

def retail (v : Flavor K) (x : XCfg D.S K α) : ℝ :=
  match v with
  | .cold => (T.mean .cold).avg fun s => (coldRep s).price x
  | .fin v => (T.mean (.fin v)).avg fun s => (hotRep s).price x
  | .arch σ => limUnder vat.toFilter fun n => bill T standard n (.arch σ) x

namespace Retail

variable [TPM.Buckets] [Nonempty α] {x : XCfg D.S K α}

lemma cold (hx : x.Valid) (s : TPM.Sample B u .cold) :
    retail T .cold x = (coldRep s).price x :=
  (congrArg (T.mean .cold).avg (funext fun r =>
    tendsto_nhds_unique (cold_return T hx r) (cold_return T hx s))).trans
    ((T.mean .cold).const _)

lemma lim_cold (hx : x.Valid) :
    Tendsto (fun n => bill T standard n .cold x) vat.toFilter (𝓝 (retail T .cold x)) := by
  rw [cold T hx (baseSample T)]
  exact (cold_return T hx _).mono_left vat_large

lemma hot (hx : x.Valid) {v : FinPlace K} (s : TPM.Sample B u (.fin v)) :
    (hotRep s).price x ≤ retail T .cold x := by
  rw [cold T hx (baseSample T)]
  exact hot_le_cold T hx s _

lemma fin_le (hx : x.Valid) (v : FinPlace K) :
    retail T (.fin v) x ≤ retail T .cold x :=
  (T.mean (.fin v)).le_const ((Frost.bounded _ hx).comp hotRep) (hot T hx)

lemma bill_fin {n} (hn : 0 < n) (hx : x.Valid) (v : FinPlace K) :
    bill T standard n (.fin v) x ≤ retail T (.fin v) x :=
  (T.mean (.fin v)).mono (pour_bounded T standard hn hx _)
    ((Frost.bounded _ hx).comp hotRep) (pour_hot_upper T standard hn hx)

lemma lim_arch (hx : x.Valid) (σ : Arch K) :
    Tendsto (fun n => bill T standard n (.arch σ) x)
      vat.toFilter (𝓝 (retail T (.arch σ) x)) :=
  interval_limit vat (vat_pos.mono fun _ hn =>
    ⟨bill_nn T standard hn hx _, (bill_arch_le T standard hn hx σ).trans
      (add_le_add (bill_cold_upper T standard hn hx (baseSample T)) le_rfl)⟩)

lemma arch_le (hx : x.Valid) (σ : Arch K) :
    retail T (.arch σ) x ≤ retail T .cold x + (fees standard).total x :=
  le_of_tendsto_of_tendsto (lim_arch T hx σ) ((lim_cold T hx).add_const _)
    (vat_pos.mono fun _ hn => bill_arch_le T standard hn hx σ)

lemma pf (hx : x.Valid) (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (retail T .cold x - retail T (.fin v) x) ≤
      ∑ σ, (retail T (.arch σ) x - retail T .cold x) := by
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun _ _ => (lim_cold T hx).sub_const _)
    (tendsto_finsetSum _ fun σ _ => (lim_arch T hx σ).sub (lim_cold T hx))
  filter_upwards [vat_pos] with n hn
  exact le_trans (Finset.sum_le_sum fun v _ => sub_le_sub le_rfl (bill_fin T hn hx v))
    (bill_pf T standard hn hx s)

lemma no_fee (hx : x.Valid) (e : (fees standard).total x = 0) (v : Flavor K) :
    retail T v x = retail T .cold x := by
  classical
  have h (σ : Arch K) : retail T (.arch σ) x ≤ retail T .cold x := by
    simpa [e] using arch_le T hx σ
  cases v with
  | cold => rfl
  | fin v =>
    refine le_antisymm (fin_le T hx v) ?_
    have z := (pf T hx {v}).trans (Finset.sum_nonpos (fun σ _ => sub_nonpos.mpr (h σ)))
    simpa using z
  | arch σ =>
    refine le_antisymm (h σ) ?_
    by_contra! g
    have z := (pf T hx ∅).trans_lt (Finset.sum_neg' (fun τ _ => sub_nonpos.mpr (h τ))
      ⟨σ, Finset.mem_univ _, sub_neg.mpr g⟩)
    simp at z

lemma scale_pos (hx : x.Valid) {a : ℝ} (ha : 0 < a) :
    retail T .cold (XCfg.scale a x) = a * retail T .cold x :=
  tendsto_nhds_unique_of_eventuallyEq (lim_cold T (hx.scale ha.le))
    ((lim_cold T hx).const_mul _) (vat_pos.mono fun _ hn => bill_scale T standard hn hx ha)

lemma scale (hx : x.Valid) {a : ℝ} (ha : 0 ≤ a) :
    retail T .cold (XCfg.scale a x) = a * retail T .cold x := by
  rcases ha.eq_or_lt with rfl | ha
  · have h := scale_pos T (hx.scale le_rfl) zero_lt_two
    rw [scale_scale (by norm_num) le_rfl, mul_zero] at h
    rw [zero_mul]
    linarith
  · exact scale_pos T hx ha

end Retail

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
