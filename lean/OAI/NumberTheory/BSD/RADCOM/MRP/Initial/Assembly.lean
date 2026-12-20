module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Plot
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Selection
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Cultivation
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Appending
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Trace
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Widen
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.AtCut

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical
open Filter MeasureTheory

variable {C : Sheet}

theorem piece_eval [C.Tensor] {T : Tower} (W : World T C) (c : Carrier C) (j : c.idx)
    (s F A) :
    c.piece W {j} s F A = ((c.stack W s F A).inc j).im := by
  rw [Carrier.piece, ← Arr.map_full ((c.stack W s F A).src_inc j), ← Stack.box_single]
  refine congrArg _ (funext fun i => ?_)
  simp only [Set.mem_singleton_iff]
  split
  · subst i; rfl
  · rfl

theorem ae_atCut [C.Length] [C.Complete] {X : C.Ob} {F : X.Flag}
    (hf : OAI.NumberTheory.ShaFiniteness.Simple F) (g : C.Cut → ℝ) :
    AEStronglyMeasurable (fun t => g (F.atCut t)) volume :=
  (hf.cutFunc.map (fun u : Set.Iic X.full => g u.val)).aestronglyMeasurable

namespace Tape

variable {T : Tower} [C.Tensor] [C.Length] [C.Rectangle] [C.Complete]
  {R : ℕ} {M : Plot C R} {W : World T C}
  {Λ : Type} [Fintype Λ]
  {X : C.Stack Λ} {π : Λ → Equiv.Perm (Fin R)}
  (a : Tape M W X π)

def lossFn (F : X.total.Flag) (r : Record (Pos R)) (t : ℝ) : ℝ :=
  -a.trace r (F.atCut t)

def loss (F : X.total.Flag) (r : Record (Pos R)) : ℝ :=
  ∫ t, a.lossFn F r t

def terms (F : X.total.Flag) (r : Record (Pos R)) (t : ℝ) : (a.grove r).Terms W :=
  a.term r (F.atCut t)

theorem loss_meas {F : X.total.Flag} (hf : OAI.NumberTheory.ShaFiniteness.Simple F) (r) :
    AEStronglyMeasurable (a.lossFn F r) volume :=
  ae_atCut hf (fun u => -a.trace r u)

theorem terms_finite {F : X.total.Flag} (hf : OAI.NumberTheory.ShaFiniteness.Simple F) (r) :
    (Set.range (a.terms F r)).Finite := by
  change (Set.range (a.term r ∘ F.atCut)).Finite
  rw [Set.range_comp]
  exact (simple_iff_atCut.mp hf).image _

namespace Ready

variable [T.Laws] [C.Ab] [C.Biexact] [C.ProductLength]
  [C.Linear KB] [C.Compatible KB] [W.Good]
  [TapeTerms] [Variation] [RecordLaws]
  {a} (h : a.Ready)

include h

/-- Summing over records recovers an integrable combination of centered tails. -/
theorem sum_lossFn (F : X.total.Flag) (t) :
    ∑ r, a.lossFn F r t =
      ∑ r, correction r * tailLen (cut ((a.display 4).grade r F)) t := by
  simp_rw [lossFn, Finset.sum_neg_distrib, h.sum_trace (F.atCut_le t), neg_neg,
    ← (h.laws atFour).atCut]
  change _ = ∑ r, correction r * (len (((a.display 4).grade r F).atCut t) -
    if t ≤ 0 then a.weight r else 0)
  split_ifs
  · simp_rw [mul_sub, Finset.sum_sub_distrib, h.correction_weight, sub_zero]
  · simp

variable [Appending] [Cultivation]

theorem lossFn_nonneg (F : X.total.Flag) (r t) : 0 ≤ a.lossFn F r t :=
  neg_nonneg.mpr (h.trace_nonpos r (F.atCut_le t))

theorem loss_nonneg (F : X.total.Flag) (r) : 0 ≤ a.loss F r :=
  integral_nonneg (h.lossFn_nonneg F r)

theorem integrable {F : X.total.Flag} (hf : OAI.NumberTheory.ShaFiniteness.Simple F) (r) : Integrable (a.lossFn F r) := by
  have hs : Integrable (fun t => ∑ r, a.lossFn F r t) := by
    simp_rw [h.sum_lossFn]
    exact integrable_finsetSum _ fun _ _ => (integrable_tail _).const_mul _
  apply hs.mono' (a.loss_meas hf r)
  filter_upwards with t
  rw [Real.norm_of_nonneg (h.lossFn_nonneg F r t)]
  exact Finset.single_le_sum (f := fun r => a.lossFn F r t)
    (fun _ _ => h.lossFn_nonneg ..) (Finset.mem_univ r)

theorem sum_loss {F : X.total.Flag} (hf : OAI.NumberTheory.ShaFiniteness.Simple F) :
    ∑ r, a.loss F r = ∑ r, correction r * len ((a.display 4).grade r F) := by
  unfold loss
  rw [← integral_finsetSum _ fun _ _ => h.integrable hf _]
  simp_rw [h.sum_lossFn]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, ← len_eq_cut]
  · exact fun _ _ => (integrable_tail _).const_mul _

theorem budget {F : X.total.Flag} (hf : OAI.NumberTheory.ShaFiniteness.Simple F) {δ : ℝ}
    (ha : (a.display 4).Accurate F δ) :
    ∑ r, a.loss F r ≤ δ * 2 * ((M.test 4).Z.rk * X.total.rk) := by
  rw [h.sum_loss hf]
  refine (le_abs_self _).trans (ha.covariance correction (by norm_num) ?_ ?_)
  · exact fun s => h.plot.mean (π s)
  · intro s
    rw [show stretch Bool π s = matchOf (π s) from rfl, h.plot.second]
    exact mul_le_mul_of_nonneg_right (by norm_num) h.plot.size_pos.le

omit [Variation] in
theorem slab {r} (hr : 0 < a.weight r) (F : X.total.Flag) :
    ((a.grove r).orchard W).slabTrace ((a.grove r).first W) (a.terms F r) =
      fun t => -(a.weight r)⁻¹ * a.lossFn F r t := by
  funext t
  rw [Orchard.slabTrace, map_sub, terms, h.degree r (F.atCut_le t), lossFn]
  split
  · rw [h.top_trace hr, sub_zero, neg_mul_neg]
  · rw [map_zero, sub_zero, neg_mul_neg]

theorem launch {r} (hr : 0 < a.weight r) {F : X.total.Flag} (hf : OAI.NumberTheory.ShaFiniteness.Simple F)
    {d : ℝ} (hd : a.loss F r ≤ -d * a.weight r) :
    Nonempty (((a.grove r).orchard W).Launch
      ((a.backdrop 4).stack r) ((a.display 4).grade r F) d) := by
  exact ⟨{
    stage := (a.grove r).first W
    μ := (a.weight r)⁻¹
    pos := inv_pos.mpr hr
    ev := fun u => M.sample 4 u.val
    bot := rfl
    top := rfl
    inf _ _ := rfl
    sup _ _ := rfl
    piece j := piece_eval W (M.carrier X π r) j M.axes ∅ (M.center 4)
    rank _ := rfl
    lifts := a.terms F r
    fresh t := h.fresh r (F.atCut_le t)
    finite := a.terms_finite hf r
    represents t := (h.lift_eq r (F.atCut_le t) atFour).trans
      ((h.laws atFour).atCut r F t).symm
    integrable := by
      rw [h.slab hr F]
      exact (h.integrable hf r).const_mul _
    lower := by
      rw [h.slab hr F, integral_const_mul, neg_mul, ← loss, ← neg_le_neg_iff, neg_neg,
        inv_mul_le_iff₀ hr, mul_comm]
      exact hd
  }⟩

theorem seed {F : X.total.Flag} (hf : OAI.NumberTheory.ShaFiniteness.Simple F) {r} {K γ τ : ℝ} {n : ℕ}
    (hg : ((a.display 4).result r π F).GoodWidth K γ n)
    (hl : a.loss F r ≤ (τ * Real.sqrt n) * a.weight r) :
    ((a.grove r).orchard W).Seeded C K γ n τ := by
  have hr : 0 < a.weight r := hg.pos
  let P : PermObj C {s // lanes π r s} (Fin R) :=
    ⟨(a.backdrop 4).stack r, fun s => π s, (a.display 4).grade r F⟩
  have hp : P.GoodWidth K γ n :=
    (PermObj.widen_goodWidth _ _ _ _ _ _).mp hg
  exact ⟨_, h.slope r, P, rfl, hp, h.launch hr hf (by rwa [neg_mul τ, neg_neg])⟩

end Ready
end Tape

/-- At fixed parameters: use width accuracy to pay the integrated losses. -/
theorem produce [RecordLaws] [TapeTerms] [Variation] [Appending] [Cultivation]
    {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Complete]
    [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength]
    [C.Linear KB] [C.Compatible KB] {W : World T C} [W.Good] [C.Catalytic]
    {K γ K' γ' κ ε η τ : ℝ} {m n : ℕ} (hn : 0 < n)
    (hs : Selects K γ K' γ' κ) (hw : Works Bool K ε η m n)
    (hτ : 0 < τ) (he : ε ≤ κ) (he' : ε ≤ κ * τ / 2)
    {Λ : Type} [Fintype Λ] {R : ℕ} {M : Plot C R}
    (hm : M.Valid W) (ha : (M.test 4).Approx m η)
    {P : PermObj C Λ (Fin R)} (hp : P.GoodSep K γ n)
    (hpos : ∀ s, 0 < (P.X.part s).rk) :
    ∃ G : Grove C (launchDims R), G.OK W ∧ G.work = M.work ∧
      ↑G.coords.axes ⊆ M.work ∧ (G.orchard W).Seeded C K' γ' n τ := by
  let : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp ((by decide : 0 < 2).trans_le hm.lower)
  let := C.restrictLinear ℚ KB
  obtain ⟨a, hv⟩ := hm.taped P.X P.π
  have h : a.Ready := ⟨hm, hv, hpos⟩
  have acc := hw hp hm.live ha (h.display atFour)
  let cost r := a.loss P.F r / (τ * Real.sqrt n)
  let mass := (M.test 4).Z.rk * P.X.total.rk
  have hden : 0 < τ * Real.sqrt n := by positivity
  have hc r : 0 ≤ cost r := div_nonneg (h.loss_nonneg ..) hden.le
  have hs' : ∑ r, cost r ≤ κ * mass := by
    unfold cost
    rw [← Finset.sum_div, div_le_iff₀ hden]
    have hm' : 0 < mass := mul_pos hm.size_pos hp.pos
    apply (h.budget hp.simple acc).trans
    change _ * mass ≤ _
    linear_combination (2 * mass * Real.sqrt n) * he'
  obtain ⟨r, hg, hr⟩ :=
    hs hn hp.toGoodWidth hm.size_pos (h.display atFour) acc he hc hs'
  have hl : a.loss P.F r ≤ (τ * Real.sqrt n) * a.weight r :=
    (div_le_iff₀' hden).mp hr
  exact ⟨a.grove r, h.ok hg.pos, rfl, hm.within, h.seed hp.simple hg hl⟩

public theorem initialSeed
    [Plotting] [TapeTerms] [Variation] [Appending] [Cultivation]
    [RecordLaws] [RecordEstimate] [RecordSelection] : InitialSeed where
  warm hperm hbase htri _ hwork hinf := by
    obtain ⟨K, hK, γ, hγ, halways⟩ := hperm
    obtain ⟨K', hK', γ', hγ', κ, hκ, hs⟩ := RecordSelection.selects hK hγ
    refine ⟨K', hK.trans hK', γ', hγ', fun N => ?_⟩
    let τ := (N + 1 : ℝ)⁻¹
    have hτ : 0 < τ := by unfold τ; positivity
    obtain ⟨η, hη, he⟩ := RecordEstimate.estimate Bool hK
      (show 0 < min κ (κ * τ / 2) by positivity)
    obtain ⟨m, hc⟩ := Plotting.create hbase htri hwork hinf hη
    obtain ⟨n, hn, hw, R, hR, Λ, inst, P, hp, hpos⟩ :=
      ((eventually_gt_atTop N).and ((he m).and halways)).exists
    obtain ⟨M, rfl, hm, ha⟩ := hc R hR
    exact ⟨n, hn.le, R, hR, produce (Nat.zero_lt_of_lt hn) hs hw hτ
      (min_le_left ..) (min_le_right ..) hm ha hp hpos⟩

end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
