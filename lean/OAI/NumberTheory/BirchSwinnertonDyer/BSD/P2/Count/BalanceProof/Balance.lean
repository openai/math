module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BalanceProof.Principal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute

/-!
# Additive approximation (CRT + bounded archimedean rounding)

This splits literal lists over a profile supremum, reducing by
balance to the case with both profiles nonnegative.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Count.BalanceProof

open Filter Pole NumberField

variable {F : Level} {p q : Pole}

private def approIdeal (x : F) (v : FPlace F) : Ideal (𝓞 F) where
  carrier := {a | v.abs (a * x) ≤ 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change v.abs (((a : F) + b) * x) ≤ 1
    rw [add_mul]
    exact (v.isNonarchimedean_abs ..).trans (max_le ha hb)
  smul_mem' a b hb := by
    change v.abs (((a : F) * b) * x) ≤ 1
    rw [mul_assoc, map_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (v.abs_le_one a)) hb

private lemma le_radical (x : F) (v : FPlace F) :
    v.asIdeal ≤ (approIdeal x v).radical := by
  intro a ha
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (v.abs.nonneg a)
    ((v.abs_lt_one_iff_mem _).mpr ha)
  have ht := h.mul_const (v.abs x)
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (ge_mem_nhds zero_lt_one)).exists
  refine ⟨n,?_⟩
  change v.abs (((a ^ n : 𝓞 F) : F) * x) ≤ 1
  simpa using hn

private lemma coprime_appro (x : F) {v w : FPlace F} (h : v ≠ w) :
    IsCoprime (approIdeal x v) (approIdeal x w) := by
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.radical_eq_top, eq_top_iff,
    ← v.toPrime.isMaximal.coprime_of_ne w.toPrime.isMaximal (FPlace.asIdeal_injective.ne h)]
  exact sup_le ((le_radical x v).trans (Ideal.radical_mono le_sup_left))
    ((le_radical x w).trans (Ideal.radical_mono le_sup_right))

private lemma crt (x : F) (t : FPlace F → 𝓞 F) :
    ∃ y : F, ∀ v : FPlace F, v.abs (y - t v * x) ≤ 1 := by
  let s := Place.finite ⁻¹' Function.support ((growth x).down F)
  have hs : s.Finite := ((growth x).finite_support_down F).preimage
    (fun _ _ _ _ => Place.finite.inj)
  let := hs.fintype
  obtain ⟨r,hr⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun v : s => approIdeal x v)
    (fun _ _ h => coprime_appro x (Subtype.val_injective.ne h)) (fun v => t v)
  refine ⟨r * x, fun v => ?_⟩
  rw [← sub_mul]
  by_cases hv : v ∈ s
  · exact hr ⟨v,hv⟩
  rw [map_mul]
  apply _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (v.abs_le_one (r - t v)))
  apply (Real.log_nonpos_iff (v.abs.nonneg x)).mp
  have he : (growth x).down F (.finite v) = 0 := by simpa [s] using hv
  rw [down_growth] at he
  exact he.le

private lemma weak (x : InfinitePlace F → F) :
    ∃ y : F, ∀ v : InfinitePlace F, v (y - x v) ≤ 1 := by
  obtain ⟨y,hy⟩ := (InfinitePlace.denseRange_algebraMap_pi F).exists_dist_lt
    (fun v => algebraMap F _ (x v)) zero_lt_one
  rw [dist_comm, dist_pi_lt_iff zero_lt_one] at hy
  refine ⟨y, fun v => ?_⟩
  specialize hy v
  rw [dist_eq_norm] at hy
  exact hy.le

lemma basis_repr_int (x : 𝓞 F) (i) :
    (basis F).repr (x : F) i = ((RingOfIntegers.basis F).repr x i : ℤ) :=
  integralBasis_repr_apply _ _ _

lemma arch_bound (v : InfinitePlace F) (x : F) {C : ℝ}
    (h : ∀ i, |((basis F).repr x i : ℝ)| ≤ C) :
    v x ≤ C * ∑ i, v (basis F i) := by
  nth_rw 1 [← (basis F).sum_repr x]
  rw [Finset.mul_sum]
  apply (v.1.sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  change v (_ • _) ≤ _
  rw [Rat.smul_def,map_mul,InfinitePlace.map_ratCast]
  exact mul_le_mul_of_nonneg_right (h i) (apply_nonneg _ _)

lemma arch (x : InfinitePlace F → F) :
    ∃ z : 𝓞 F, ∀ v : InfinitePlace F, v (z - x v) ≤ (∑ i, v (basis F i)) + 1 := by
  obtain ⟨y,hy⟩ := weak x
  let z := (RingOfIntegers.basis F).equivFun.symm fun i => ⌊(basis F).repr y i⌋
  have hz (i) : (basis F).repr (z : F) i = ⌊(basis F).repr y i⌋ := by
    rw [basis_repr_int, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  refine ⟨z, fun v => (v.1.sub_le _ y _).trans (add_le_add ?_ (hy v))⟩
  rw [← one_mul (∑ i, v (basis F i))]
  apply arch_bound
  intro i
  rw [map_sub,Finsupp.sub_apply,hz]
  exact_mod_cast (show |(⌊(basis F).repr y i⌋ : ℚ) - (basis F).repr y i| ≤ 1 by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (Int.fract_lt_one _).le)

@[expose] def archErr : Place F → ℝ
  | .finite _ => 1
  | .infinite v => (∑ i, v.toInfinite (basis F i)) + 1

lemma approx (x : F) (t : Place F → 𝓞 F) :
    ∃ y : F, ∀ v : Place F, ‖algebraMap F v.Completion (y - t v * x)‖ ≤ archErr v := by
  obtain ⟨y,hy⟩ := crt x (t ∘ Place.finite)
  obtain ⟨z,hz⟩ := arch (fun w => t (.infinite (IPlace.equivInfinite.symm w)) * x - y)
  refine ⟨z + y, fun v => ?_⟩
  cases v with
  | finite v =>
    rw [add_sub_assoc]
    exact (v.isNonarchimedean_abs ..).trans (max_le (v.abs_le_one _) (hy v))
  | infinite v =>
    specialize hz (IPlace.equivInfinite v)
    rw [Equiv.symm_apply_apply, sub_sub_eq_add_sub] at hz
    exact (v.norm_eq _).trans_le hz

variable {σ : Scale} {I : ℕ → Type} {x : ∀ n, I n → Qbar}

private lemma bound_split {y : ∀ n, I n → Qbar} (hx : Bound σ F p x)
    (hq : 0 ≤ q) (h : ∀ᶠ n in σ.f, ∀ i, y n i ∈ F.toIntermediateField ∧ ∀ v : AbsPlace,
        v.abs (y n i) ≤ archErr (v.res F) ∨
          p (.inl v) ≤ q (.inl v) ∧ v.abs (x n i - y n i) ≤ archErr (v.res F)) :
    Bound σ F q y where
  mem := h.mono fun _ h i => (h i).1
  outside := by
    classical
    obtain ⟨s,hs⟩ := hx.outside
    refine ⟨insert (.infinite ratInf) s, ?_⟩
    filter_upwards [hs,h] with n hs h i v hv
    simp only [Finset.mem_insert, not_or] at hv
    obtain ⟨w,hw⟩ := AbsPlace.finite_of_not_isArch hv.1 F
    have ht := (h i).2 v
    rw [hw] at ht
    rcases ht with h | ⟨_,h⟩
    · exact h
    · rw [← sub_sub_cancel (x n i) (y n i), sub_eq_add_neg]
      exact (AbsPlace.nonarch hv.1 ..).trans (max_le (hs i v hv.2) ((v.abs.map_neg _).trans_le h))
  point v ε hε := by
    let a := q (.inl v)
    have ha : 0 < a + ε/2 := add_pos_of_nonneg_of_pos (hq _) (half_pos hε)
    have hl : a + ε/2 < a + ε := by linarith
    filter_upwards [hx.point v _ (half_pos hε), σ.le_rad ha (archErr (v.res F)),
      σ.mul_rad_le hl 2, h] with n hx hb hd h i
    rcases (h i).2 v with hy | ⟨hv,hy⟩
    · exact (hy.trans hb).trans (σ.rad_mono _ hl.le)
    rw [two_mul] at hd
    rw [← sub_sub_cancel (x n i) (y n i), sub_eq_add_neg]
    apply (v.abs.add_le ..).trans
    exact (add_le_add ((hx i).trans (σ.rad_mono _ (add_le_add hv le_rfl)))
      ((v.abs.map_neg _).trans_le (hy.trans hb))).trans hd

private lemma split_nonneg (hx : Bound σ F (p ⊔ q) x) (hp : p.Valid F) (hq : q.Valid F)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
    ∃ y z, Bound σ F p y ∧ Bound σ F q z ∧ y + z = x := by
  let t (v : Place F) : 𝓞 F := if q.down F v ≤ p.down F v then 1 else 0
  choose f hf using (fun a => approx a t)
  let y n (i : I n) : Qbar := f (toLevel F (x n i))
  have hy (n i) (hm : x n i ∈ F.toIntermediateField) (v : AbsPlace) :
      q (.inl v) ≤ p (.inl v) ∧ v.abs (x n i - y n i) ≤ archErr (v.res F) ∨
        p (.inl v) ≤ q (.inl v) ∧ v.abs (y n i) ≤ archErr (v.res F) := by
    specialize hf (toLevel F (x n i)) (v.res F)
    rw [← v.abs_coe] at hf
    unfold t at hf
    rw [hp.2.down_res,hq.2.down_res] at hf
    split at hf
    · refine Or.inl ⟨by assumption, ?_⟩
      rw [v.abs.map_sub]
      simpa [coe_toLevel F hm] using hf
    · exact Or.inr ⟨le_of_not_ge (by assumption), by simpa using hf⟩
  refine ⟨y, x - y, bound_split hx hp0 ?_, bound_split hx hq0 ?_, add_sub_cancel ..⟩
  · filter_upwards [hx.mem] with n hm i
    refine ⟨(f _).property, fun v => ?_⟩
    rcases hy n i (hm i) v with h | h
    · exact Or.inr ⟨sup_le le_rfl h.1,h.2⟩
    · exact Or.inl h.2
  · filter_upwards [hx.mem] with n hm i
    refine ⟨sub_mem (hm i) (f _).property, fun v => ?_⟩
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_cancel]
    rcases hy n i (hm i) v with h | h
    · exact Or.inl h.2
    · exact Or.inr ⟨sup_le h.1 le_rfl,h.2⟩

theorem split_sup (hx : Bound σ F (p ⊔ q) x) (hp : p.Valid F) (hq : q.Valid F)
    (h : 0 ≤ (p ⊓ q).width) :
    ∃ y z, Bound σ F p y ∧ Bound σ F q z ∧ y + z = x := by
  let r := (p ⊓ q) - (p ⊓ q).width • H
  have hr : r.Valid F := (hp.inf hq).sub (Valid.H.smul _)
  have hr0 : r ≤ p ⊓ q := sub_le_self _ (smul_nonneg h H_nonneg)
  have hr' (b) (hb : p ⊓ q ≤ b) : 0 ≤ -r + b :=
    (neg_add_cancel r).symm.trans_le (add_le_add le_rfl (hr0.trans hb))
  have hb := balance_spec hr (by simp [r])
  have ht := scale (scalarBound_inv σ hb) hx
  rw [add_sup] at ht
  obtain ⟨y,z,hy,hz,e⟩ := split_nonneg ht (hr.neg.add hp) (hr.neg.add hq)
    (hr' p inf_le_left) (hr' q inf_le_right)
  have hu := scale (scalarBound σ hb) hy
  have hv := scale (scalarBound σ hb) hz
  rw [add_neg_cancel_left] at hu hv
  refine ⟨_,_,hu,hv,?_⟩
  funext n i
  simp only [Pi.add_apply, ← mul_add]
  rw [← Pi.add_apply, ← Pi.add_apply, e]
  exact mul_inv_cancel_left₀ (hb.nonzero _) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BalanceProof
