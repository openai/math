module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Space
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Component approximation, after Freudenthal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani

open Set Function Filter Topology
variable {E : Type*} [CostSpace E]

def Perp (x y : E) := x ⊓ y = 0

namespace Perp
variable {x y z : E}

lemma left (h : Perp x y) : 0 ≤ x := h ▸ inf_le_left
lemma symm (h : Perp x y) : Perp y x := (inf_comm ..).trans h
lemma right (h : Perp x y) : 0 ≤ y := h.symm.left

lemma zero (hx : 0 ≤ x) : Perp x 0 := inf_eq_right.mpr hx

lemma mono (h : Perp x y) (hz : 0 ≤ z) (hle : z ≤ y) : Perp x z := by
  exact le_antisymm ((inf_le_inf_left _ hle).trans_eq h) (le_inf h.left hz)

lemma add (h : Perp x y) (h' : Perp x z) : Perp x (y + z) := by
  refine le_antisymm (le_trans (le_inf inf_le_left ?_) (le_of_eq h'))
    (le_inf h.left (add_nonneg h.right h'.right))
  calc
    x ⊓ (y + z) ≤ (x + z) ⊓ (y + z) :=
      inf_le_inf (le_add_of_nonneg_right h'.right) le_rfl
    _ = z := by rw [← inf_add, show x ⊓ y = 0 from h, zero_add]

lemma smul (h : Perp x y) {r : ℝ} (hr : 0 ≤ r) : Perp x (r • y) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hp (m : ℕ) : Perp x ((m : ℝ) • y) := by
    induction m with
    | zero => simpa using zero h.left
    | succ m ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h
  exact (hp n).mono (smul_nonneg hr h.right) (smul_le_smul_of_nonneg_right hn.le h.right)

lemma join (h : Perp x y) : x ⊔ y = x + y := by
  rw [← inf_add_sup x y, show x ⊓ y = 0 from h, zero_add]

end Perp

variable {x y z h : E}

lemma unit {f : ℕ → E} (hf : ∀ i, 0 ≤ f i) (hne : ∃ i, f i ≠ 0) :
    ∃ h : E, 0 ≤ h ∧ cost h = 1 ∧ ∀ i, ∃ M : ℕ, f i ≤ M • h := by
  let a (i : ℕ) := ((1/2:ℝ)^i) / (1 + ‖f i‖)
  have ha (i) : 0 < a i := by unfold a; positivity
  have nn (i) : 0 ≤ a i • f i := smul_nonneg (ha i).le (hf i)
  have hs : Summable (fun i => a i • f i) := by
    apply (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).of_norm_bounded
    intro i
    rw [norm_smul, Real.norm_of_nonneg (ha i).le]
    unfold a
    field_simp
    grind
  let s := ∑' i, a i • f i
  have hl (i) : a i • f i ≤ s := hs.le_tsum i fun j _ => nn j
  have hp : 0 < s := by
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (lt_of_le_of_ne (nn i) (smul_ne_zero (ha i).ne' hi).symm) (hl i)
  have hc : 0 < cost s := by simpa using cost_strictMono hp
  refine ⟨(cost s)⁻¹ • s, smul_nonneg (by positivity) hp.le, ?_, ?_⟩
  · simp [hc.ne']
  · intro i
    obtain ⟨M, hM⟩ := exists_nat_gt ((a i)⁻¹ * cost s)
    use M
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    refine le_trans ?_ (smul_le_smul_of_nonneg_right
      ((le_mul_inv_iff₀ hc).mpr hM.le) hp.le)
    simpa [(ha i).ne'] using smul_le_smul_of_nonneg_left (hl i) (inv_nonneg.mpr (ha i).le)

lemma doubling (hh : 0 ≤ h) (hz : 0 ≤ z) :
    h ⊓ z ⊓ (h - (h ⊓ z)) = h ⊓ (z + z) - (h ⊓ z) := by
  rw [eq_sub_iff_add_eq, inf_add, sub_add_cancel, inf_comm _ h, inf_add, ← inf_assoc,
    inf_eq_left.mpr (le_add_of_nonneg_right (le_inf hh hz)), add_inf, ← inf_assoc,
    inf_eq_left.mpr (le_add_of_nonneg_left hz)]

structure Shadow (h z e : E) : Prop where
  component : Perp e (h-e)
  lower : h ⊓ z ≤ e
  perp (x : E) : Perp x z → Perp x e

lemma shadow (hh : 0 ≤ h) (hz : 0 ≤ z) : ∃ e, Shadow h z e := by
  let f (n : ℕ) := h ⊓ (n • z)
  have mono : Monotone f := fun _ _ hn => inf_le_inf le_rfl (nsmul_le_nsmul_left hz hn)
  have hc : CauchySeq f := by
    apply cauchySeq_of_cost (fun _ _ hn => .inl (mono hn))
    exact (tendsto_atTop_ciSup (fun _ _ hn => cost_mono (mono hn))
      ⟨cost h, by rintro _ ⟨i,rfl⟩; exact cost_mono inf_le_left⟩).cauchySeq
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e, ?_, ?_, ?_⟩
  · have t : Tendsto (fun n : ℕ => n+n) atTop atTop := tendsto_atTop_mono (by simp) tendsto_id
    unfold Perp
    rw [← sub_self e]
    refine tendsto_nhds_unique_of_eventuallyEq
      (he.inf_nhds (tendsto_const_nhds.sub he)) ((he.comp t).sub he) ?_
    filter_upwards with n
    simpa [f, add_smul] using doubling hh (nsmul_nonneg hz n)
  · simpa [f] using mono.ge_of_tendsto he 1
  · intro x hp
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inf_nhds he) tendsto_const_nhds ?_
    filter_upwards with n
    have p : Perp x (n • z) := by simpa [Nat.cast_smul_eq_nsmul] using hp.smul (Nat.cast_nonneg (α := ℝ) n)
    exact p.mono (le_inf hh p.right) inf_le_right

lemma truncate (hh : 0 ≤ h) :
    z⁺ - (z-h)⁺ = h ⊓ z⁺ := by
  rw [inf_comm, inf_eq_sub_posPart_sub, posPart_def z, sup_sub z 0 h, posPart_def (z-h),
    posPart_def (_ ⊔ _), sup_assoc, sup_eq_right.mpr (sub_nonpos.mpr hh)]

lemma step_le (hh : 0 ≤ h) (he : Shadow h (z-h)⁺ x) :
    x ≤ h ⊓ z⁺ := by
  have hp : Perp (h - (h ⊓ z⁺)) (z-h)⁺ := by
    rw [inf_eq_sub_posPart_sub, sub_sub_cancel]
    apply Perp.symm
    refine Perp.mono (posPart_inf_negPart_eq_zero _) (posPart_nonneg _) ?_
    rw [negPart_def, neg_sub]
    exact posPart_mono (sub_le_sub le_rfl (le_posPart _))
  have : x + (h - (h ⊓ z⁺)) ≤ h := by
    rw [← (he.perp _ hp).symm.join]
    exact sup_le (sub_nonneg.mp he.component.right) (sub_le_self _ (le_inf hh (posPart_nonneg _)))
  simpa [add_comm x, sub_add] using this

lemma sandwich (hh : 0 ≤ h) (hx : 0 ≤ x) (M : ℕ) (hle : x ≤ M • h) (e : ℕ → E)
    (he : ∀ k, Shadow h (x - k • h)⁺ (e k)) :
    x ≤ ∑ k ∈ Finset.range M, e k ∧ (∑ k ∈ Finset.range M, e k) ≤ x + h := by
  let z (k : ℕ) := x - k • h
  have step (k : ℕ) : z (k+1) = z k - h := by simp [z, add_smul, sub_add_eq_sub_sub]
  let d (k : ℕ) := h ⊓ (z k)⁺
  have sum : ∑ k ∈ Finset.range M, d k = x := by
    have s := Finset.sum_range_sub' (fun k => (z k)⁺) M
    simp_rw [step, truncate hh] at s
    simpa [d, z, hx, hle] using s
  have lower : (∑ k ∈ Finset.range M, e (k+1)) ≤ x :=
    le_trans (Finset.sum_le_sum fun k _ => step_le hh ((step k) ▸ he (k+1))) sum.le
  constructor
  · exact le_trans sum.ge (Finset.sum_le_sum fun k _ => (he k).lower)
  · calc
      _ = (∑ k ∈ Finset.range M, e (k+1)) + (e 0 - e M) := by
        rw [← Finset.sum_range_sub' e, Finset.sum_sub_distrib, add_sub_cancel]
      _ ≤ x + h := add_le_add lower ((sub_le_self _ (he M).component.left).trans
        (sub_nonneg.mp (he 0).component.right))

lemma freudenthal {x : ℕ → E} (hx : ∀ i, 0 ≤ x i) (hne : ∃ i, x i ≠ 0) :
    ∃ (h : E) (e : ℕ → E), 0 ≤ h ∧ cost h = 1 ∧ (∀ i, Perp (e i) (h-e i)) ∧
      ∀ V : Submodule ℝ E, IsClosed (V : Set E) → (∀ i, e i ∈ V) → ∀ i, x i ∈ V := by
  obtain ⟨h, hh, hc, hm⟩ := unit hx hne
  choose b hb using fun (i n k : ℕ) => shadow hh (posPart_nonneg (n • x i - k • h))
  obtain ⟨ι, hι⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  refine ⟨h, fun j => b (ι j).1 (ι j).2.1 (ι j).2.2, hh, hc, fun j => (hb ..).component, ?_⟩
  intro V hV he i
  obtain ⟨M,hM⟩ := hm i
  let approx (n : ℕ) := (n : ℝ)⁻¹ • ∑ k ∈ Finset.range (n*M), b i n k
  have bound (n : ℕ) (hn : 0 < n) : x i ≤ approx n ∧ approx n ≤ x i + (n : ℝ)⁻¹ • h := by
    obtain ⟨lo, hi⟩ := sandwich hh (nsmul_nonneg (hx i) n) (n*M)
      (by rw [mul_smul]; exact nsmul_le_nsmul_right hM n) (b i n) (hb i n)
    have pos : 0 < (n : ℝ) := by positivity
    rw [← Nat.cast_smul_eq_nsmul ℝ] at lo hi
    have nn := inv_nonneg.mpr pos.le
    constructor
    · simpa only [inv_smul_smul₀ pos.ne'] using smul_le_smul_of_nonneg_left lo nn
    · simpa only [smul_add, inv_smul_smul₀ pos.ne'] using smul_le_smul_of_nonneg_left hi nn
  have often := (eventually_gt_atTop 0).mono bound
  have t : Tendsto approx atTop (𝓝 (x i)) := by
    apply tendsto_of_cost (often.mono fun n h => .inr h.1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (often.mono fun n h => cost_mono h.1) (often.mono fun n h => cost_mono h.2)
    simpa [hc] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (cost (x i))
  apply hV.mem_of_tendsto t
  filter_upwards with n
  apply V.smul_mem
  apply V.sum_mem
  intro k _
  obtain ⟨j,hj⟩ := hι (i,n,k)
  simpa [hj] using he j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani
