module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Action

/-!
# Many blocks: views, grading and temperature

Compatibility of Pad tensor products with band geometry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open CAT Dance Multi
namespace World

section
variable {S : World} {I : Span}
variable {ι α β : Type} [Finite α] [Finite β]

lemma Ambient.view_multi [f : Finite ι] (x : ι → S.Ambient I α) (b : ι × α → Band) :
    (multi x).view b = Sky.multiBand b (fun i => (x i).view (b ∘ Prod.mk i)) := by
  induction ι, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single => erw [multi_one, view_perm, Sky.multiBand_one]; rfl
  | split _ _ _ e hj hk =>
    erw [multi_weave x e, view_perm, view_ten, hj, hk, Sky.multiBand_weave b _ e]
    rfl

namespace Pad

variable [f : Finite ι]

lemma view_multi (x : ι → S.Pad I α) (b : ι × α → Band) :
    (multi x).view b = Sky.multiBand b (fun i => (x i).view (b ∘ Prod.mk i)) := by
  rw [view, val_multi, Ambient.view_multi]

lemma Cool.multi {K h : ℝ} {x : ι → S.Pad I α} (hx : ∀ i, (x i).Cool K h) :
    (multi x).Cool K h := by
  induction ι, f using finite_split with
  | empty => exact cool_empty _ _ _
  | single =>
    rw [multi_one]
    exact (hx _).perm _
  | split _ _ _ e hj hk =>
    rw [multi_weave x e]
    apply Cool.perm
    exact Cool.ten (hj fun _ => hx _) (hk fun _ => hx _)

lemma Warm.multi {K h : ℝ} {x : ι → S.Pad I α} (hx : ∀ i, (x i).Warm K h) :
    (multi x).Warm K h := by
  induction ι, f using finite_split with
  | empty => exact warm_empty _ _ _
  | single =>
    rw [multi_one]
    exact (hx _).perm _
  | split _ _ _ e hj hk =>
    rw [multi_weave x e]
    apply Warm.perm
    exact Warm.ten (hj fun _ => hx _) (hk fun _ => hx _)

lemma Local.multi {x : ι → S.Pad I α} (hx : ∀ i, (x i).Local) :
    (multi x).Local := by
  induction ι, f using finite_split with
  | empty => exact local_empty ..
  | single =>
    rw [multi_one]
    exact (hx _).perm _
  | split _ _ _ e hj hk =>
    rw [multi_weave x e]
    apply Local.perm
    exact Local.ten (hj fun _ => hx _) (hk fun _ => hx _)

/-! ### Grades on many blocks -/

open Equiv

private lemma distribute_one (ι α β : Type) [Unique ι] :
    (uniqueProd (α ⊕ β) ι).symm.trans (prodSumDistrib ..) =
      sumCongr (uniqueProd ..).symm (uniqueProd ..).symm := by
  ext (a|b) <;> rfl

private lemma distribute_weave {ι J K : Type} (e : J ⊕ K ≃ ι) (α β : Type) :
    (weave e (α ⊕ β)).trans (prodSumDistrib ..) =
      (sumCongr (prodSumDistrib ..) (prodSumDistrib ..)).trans
        ((sumSumSumComm ..).trans (sumCongr (weave e α) (weave e β))) := by
  ext (⟨_, a|b⟩|⟨_, a|b⟩) <;> rfl

lemma head_multi (x : ι → S.Pad I (α ⊕ β)) :
    ((multi x).perm (prodSumDistrib ..)).head =
      multi (fun i => (x i).head) := by
  induction ι, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single =>
    rw [multi_one, multi_one, ← perm_trans, distribute_one, head_sumCongr]
  | split _ _ _ e hj hk =>
    rw [multi_weave x e, multi_weave (fun i => (x i).head) e, ← perm_trans,
      distribute_weave, perm_trans, perm_trans, head_sumCongr,
      perm_sumCongr, head_shuffle, hj, hk]

lemma tail_multi (x : ι → S.Pad I (α ⊕ β)) :
    ((multi x).perm (prodSumDistrib ..)).tail =
      multi (fun i => (x i).tail) := by
  induction ι, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single =>
    rw [multi_one, multi_one, ← perm_trans, distribute_one, tail_sumCongr]
  | split _ _ _ e hj hk =>
    rw [multi_weave x e, multi_weave (fun i => (x i).tail) e, ← perm_trans,
      distribute_weave, perm_trans, perm_trans, tail_sumCongr,
      perm_sumCongr, tail_shuffle, hj, hk]

end Pad

namespace Sky

lemma coolCost_multiBand [f : Fintype ι] (b : ι × α → Band)
    (x : ∀ i, S.Sky (Labels (b ∘ Prod.mk i))) (t : ℝ) (j : ℤ) (m : ι × α → ZMod 2) :
    (multiBand b x).coolCost t j m ^ 2 =
      ∑ i, (x i).coolCost t j (m ∘ Prod.mk i) ^ 2 := by
  induction ι, f using fintype_split with
  | empty =>
    rw [Fintype.sum_empty, coolCost, disp]
    simp only [sq_eq_zero_iff, dist_eq_zero]
    exact Subsingleton.elim ..
  | single =>
    erw [multiBand_one, coolCost_relabel, Fintype.sum_unique]
    rfl
  | split _ _ _ e hj hk =>
    erw [multiBand_weave _ _ e, coolCost_relabel, coolCost_pairBand, hj, hk,
      ← e.sum_comp, Fintype.sum_sum_type]
    rfl

lemma warmCost_multiBand [f : Fintype ι] (b : ι × α → Band)
    (x : ∀ i, S.Sky (Labels (b ∘ Prod.mk i))) (t : ℝ) (j : ℤ) (m : ι × α → ZMod 2) :
    (multiBand b x).warmCost t j m ^ 2 =
      ∑ i, (x i).warmCost t j (m ∘ Prod.mk i) ^ 2 := by
  induction ι, f using fintype_split with
  | empty =>
    rw [Fintype.sum_empty, warmCost, disp]
    simp only [sq_eq_zero_iff, dist_eq_zero]
    exact Subsingleton.elim ..
  | single =>
    erw [multiBand_one, warmCost_relabel, Fintype.sum_unique]
    rfl
  | split _ _ _ e hj hk =>
    erw [multiBand_weave _ _ e, warmCost_relabel, warmCost_pairBand, hj, hk,
      ← e.sum_comp, Fintype.sum_sum_type]
    rfl

end Sky

namespace Pad

/-! ### Tensor powers and temperature -/

variable (ι) [Finite ι] (x : S.Pad I α) (b : α → Band)
    (t : ℝ) (j : ℤ) (m : α → ZMod 2)

lemma coolCost_multi_const :
    ((multi (fun _ : ι => x)).view (b ∘ Prod.snd)).coolCost t j (m ∘ Prod.snd) =
      √(Nat.card ι) * (x.view b).coolCost t j m := by
  let := Fintype.ofFinite ι
  refine (sq_eq_sq₀ (by exact dist_nonneg)
    (by exact mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp ?_
  rw [view_multi, Sky.coolCost_multiBand]
  change ∑ _ : ι, (x.view b).coolCost t j m ^ 2 = _
  simp [mul_pow, Nat.card_eq_fintype_card]

lemma warmCost_multi_const :
    ((multi (fun _ : ι => x)).view (b ∘ Prod.snd)).warmCost t j (m ∘ Prod.snd) =
      √(Nat.card ι) * (x.view b).warmCost t j m := by
  let := Fintype.ofFinite ι
  refine (sq_eq_sq₀ (by exact dist_nonneg)
    (by exact mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp ?_
  rw [view_multi, Sky.warmCost_multiBand]
  change ∑ _ : ι, (x.view b).warmCost t j m ^ 2 = _
  simp [mul_pow, Nat.card_eq_fintype_card]

lemma cool_of_multi {x : S.Pad I α} {K h : ℝ}
    (H : ∀ ε > (0 : ℝ), ∃ (J : Type) (_ : Finite J) (_ : Nonempty J)
      (z : S.Pad I (J × α)), z.Cool K h ∧
        dist (multi (fun _ : J => x)) z ≤ ε * √(Nat.card J)) : x.Cool K h := by
  intro b j m
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨J, _, _, z, hz, hd⟩ := H (ε / 2) (by positivity)
  have : 0 < Nat.card J := Nat.card_pos
  apply le_of_mul_le_mul_left _ (show 0 < √(Nat.card J) by positivity)
  rw [← coolCost_multi_const]
  apply (Sky.coolCost_le _ (z.view _) _ _ _).trans
  have hv := (Ambient.dist_view_le (b ∘ Prod.snd)
    (multi (fun _ : J => x)).val z.val).trans hd
  apply (add_le_add (hz ..) (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [Nat.card_prod, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  exact le_of_eq (by ring)

lemma warm_of_multi {x : S.Pad I α} {K h : ℝ}
    (H : ∀ ε > (0 : ℝ), ∃ (J : Type) (_ : Finite J) (_ : Nonempty J)
      (z : S.Pad I (J × α)), z.Warm K h ∧
        dist (multi (fun _ : J => x)) z ≤ ε * √(Nat.card J)) : x.Warm K h := by
  intro b j m
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨J, _, _, z, hz, hd⟩ := H (ε / 2) (by positivity)
  have : 0 < Nat.card J := Nat.card_pos
  apply le_of_mul_le_mul_left _ (show 0 < √(Nat.card J) by positivity)
  rw [← warmCost_multi_const]
  apply (Sky.warmCost_le _ (z.view _) _ _ _).trans
  have hv := (Ambient.dist_view_le (b ∘ Prod.snd)
    (multi (fun _ : J => x)).val z.val).trans hd
  apply (add_le_add (hz ..) (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [Nat.card_prod, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  exact le_of_eq (by ring)

end Pad

namespace Pad

/-! ### Transfer from approximate powers -/

open _root_.Filter Filter

lemma len_multi [Fintype ι] {x : ι → S.Pad I α} (hx : ∀ i, (x i).Local) :
    (multi x).len = ∑ i, (x i).len := by
  apply tendsto_nhds_unique (Local.multi hx).rated_window.len_lim
  simp only [view_multi, Sky.netLen_multiBand]
  exact tendsto_finsetSum _ fun i _ => (hx i).rated_window.len_lim

private lemma len_test [Finite ι] [Nonempty ι]
    {x : S.Pad I α} {z : S.Pad I (ι × α)} {L ε : ℝ} (b : α → Band)
    (hd : dist (multi (fun _ : ι => x)) z ≤ ε * √(Nat.card ι))
    (hl : (z.view (b ∘ Prod.snd)).netLen I ≤ L * Nat.card ι) :
    (x.view b).netLen I ≤ L + √(Info.bits (Labels b)) * ε := by
  let := Fintype.ofFinite ι
  let y := multi (fun _ : ι => x)
  let c : ι × α → Band := b ∘ Prod.snd
  have h := (le_abs_self _).trans ((y.view c).abs_len_sub (z.view c))
  have hd' := (Ambient.dist_view_le c y.val z.val).trans hd
  have hb : Info.bits (Labels c) = Nat.card ι * Info.bits (Labels b) := by
    rw [Info.bits_congr (show Labels c ≃ (ι → Labels b) from (Labels.pack c).symm.toEquiv)]
    simp [Info.bits, Nat.card_fun, Real.log_pow]
  have hl' : (y.view c).netLen I = (x.view b).netLen I * Nat.card ι := by
    rw [view_multi, Sky.netLen_multiBand]
    change ∑ _ : ι, (x.view b).netLen I = _
    simp [Nat.card_eq_fintype_card, mul_comm]
  apply le_of_mul_le_mul_right _ (show 0 < (Nat.card ι : ℝ) by exact_mod_cast Nat.card_pos)
  rw [← hl', add_mul]
  exact calc
    _ = (z.view c).netLen I + ((y.view c).len - (z.view c).len) := by unfold Sky.netLen; ring
    _ ≤ L * Nat.card ι + √(Info.bits (Labels c)) * (ε * √(Nat.card ι)) :=
      add_le_add hl (h.trans (mul_le_mul_of_nonneg_left hd' (Real.sqrt_nonneg _)))
    _ = _ := by
      rw [hb, Real.sqrt_mul (by positivity)]
      linear_combination √(Info.bits (Labels b)) * ε * Real.sq_sqrt (Nat.cast_nonneg (Nat.card ι))

open Topology in
/-- Localized transfer from approximations on many copies (the multiplicity may grow).
Errors in length are handled by first testing on fixed windows. -/
lemma transfer_of_multi {x : S.Pad I α} {K h g L : ℝ}
    (H : ∀ ε > (0 : ℝ), ∃ (J : Type) (_ : Finite J) (_ : Nonempty J)
      (z : S.Pad I (J × α)), z.Cool K h ∧ z.Warm K g ∧ z.len ≤ L * Nat.card J ∧
        dist (multi (fun _ : J => x)) z ≤ ε * √(Nat.card J)) :
    x.Cool K h ∧ x.Warm K g ∧ x.len ≤ L := by
  have hc : x.Cool K h := by
    apply cool_of_multi
    intro ε he
    obtain ⟨J, _, _, z, hc, _, _, hd⟩ := H ε he
    exact ⟨J, _, inferInstance, z, hc, hd⟩
  have hw : x.Warm K g := by
    apply warm_of_multi
    intro ε he
    obtain ⟨J, _, _, z, _, hw, _, hd⟩ := H ε he
    exact ⟨J, _, inferInstance, z, hw, hd⟩
  refine ⟨hc, hw, ?_⟩
  let a := max (-h) g
  have e := (((tendsto_decay_offset (decay.total K) a).const_mul 4).mul_const
    (Nat.card α : ℝ)).const_add L
  rw [mul_zero, zero_mul, add_zero] at e
  refine le_of_tendsto_of_tendsto (local_of_rates hc hw).rated_window.len_lim e ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with n hn
  let L' := L + 4 * decay (decay.total K) (n - a) * Nat.card α
  have e' := ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul
    √(Info.bits (Labels (window α n)))).const_add L'
  rw [mul_zero, add_zero] at e'
  apply ge_of_tendsto (e'.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨J, _, _, z, hc, hw, hl, hd⟩ := H ε he
  refine len_test _ hd ?_
  change (z.view (window (J × α) n)).netLen I ≤ L' * _
  have hz := len_view_error (hc.mono le_rfl (neg_le.mp (le_max_left ..)))
    (hw.mono le_rfl (le_max_right ..)) hn le_rfl
  rw [Nat.card_prod, Nat.cast_mul] at hz
  dsimp only [L']
  linarith only [hl, (abs_le.mp hz).1]

end Pad
end

namespace Pad

variable {S : World} {I : Span} {ι α : Type} [Fintype α] [DecidableEq α]

/-- Componentwise action via the block-diagonal matrix. -/
lemma act_multi [f : Fintype ι] [d : DecidableEq ι] {g : ι → Matrix α α ℝ}
    (hg : ∀ i, (g i).det ≠ 0) (x : ι → S.Pad I α) :
    (multi x).act (multiBlock g) = multi (fun i => (x i).act (g i)) := by
  induction ι, f using fintype_split generalizing d with
  | empty => exact Subsingleton.elim ..
  | single =>
    rw [← perm_inj (Equiv.uniqueProd ..), ← act_reindex, multiBlock_unique, multi_unique,
      multi_unique]
  | split _ _ _ e hj hk =>
    classical
    rw [← perm_inj (weave e α).symm, ← act_reindex, multiBlock_weave, multi_split, multi_split,
      act_blockSum (det_multiBlock_ne (fun _ => hg _)) (det_multiBlock_ne (fun _ => hg _)),
      hj (fun _ => hg _), hk (fun _ => hg _)]

end Pad
end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
