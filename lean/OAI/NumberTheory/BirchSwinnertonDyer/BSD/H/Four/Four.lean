module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Four
open Filter Row
open Real (exp log)
open scoped NumberField Topology

variable {F : Type} [Field F] [NumberField F] [Places F]

/-! ### Denominator bound -/

private lemma le_total {α : Type} (f : α → ℝ) (hf : Function.HasFiniteSupport f)
    (h : ∀ i, 0 ≤ f i) (i : α) : f i ≤ ∑ᶠ j, f j := by
  classical
  let s := insert i hf.toFinset
  rw [finsum_eq_sum_of_support_subset f (s:=s)]
  · exact Finset.single_le_sum (fun j _ => h j) (by simp [s])
  · intro x hx; simpa [s] using Or.inr hx

lemma inv_abs_le (a : 𝓞 F) (ha : (a:F) ≠ 0)
    {b : ℝ} (h : ∀ σ : IPlace F, σ.abs (a:F) ≤ exp b) (v : FPlace F) :
    v.abs ((a:F)⁻¹) ≤ exp (Module.finrank ℚ F * b) := by
  cases nonempty_fintype (IPlace F)
  let f (w : Place F) := w.localDegree * log (w.abs ((a:F)⁻¹))
  have hf : Function.HasFiniteSupport f :=
    (Place.hasFiniteSupport_log_norm _).subset (Function.support_mul_subset_right _ _)
  have hp : (∑ᶠ w, f w) = 0 := Place.product_formula_log _
  rw [Place.finsum_split f hf, finsum_eq_sum_of_fintype (fun σ => f (.infinite σ))] at hp
  have hf' := (Place.hasFiniteSupport_iff f).mp hf
  have hv (w : FPlace F) : 0 ≤ log (w.abs ((a:F)⁻¹)) := by
    apply Real.log_nonneg
    rw [map_inv₀, one_le_inv₀ (w.abs.pos ha)]
    exact w.abs_le_one a
  rw [← Real.log_le_iff_le_exp (v.abs.pos (inv_ne_zero ha))]
  calc
    _ ≤ f (.finite v) := le_mul_of_one_le_left (hv v) (by
      exact_mod_cast v.localDegree_pos)
    _ ≤ ∑ᶠ w, f (.finite w) := le_total _ hf' (fun w => mul_nonneg (by positivity) (hv w)) v
    _ = ∑ σ, -f (.infinite σ) := by rw [Finset.sum_neg_distrib]; linarith only [hp]
    _ ≤ ∑ σ : IPlace F, σ.localDegree * b := Finset.sum_le_sum fun σ _ => by
      change -(σ.localDegree * log (σ.abs _)) ≤ _
      rw [map_inv₀, Real.log_inv, mul_neg, neg_neg]
      exact mul_le_mul_of_nonneg_left
        ((Real.log_le_iff_le_exp (σ.abs.pos ha)).mpr (h σ)) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      simp_rw [IPlace.localDegree_eq_mult, IPlace.toInfinite]
      rw [Equiv.sum_comp, NumberField.InfinitePlace.sum_mult_eq]

/-! ### Four-mass inequality -/

private lemma exp_sub_bound (x y : ℝ) : exp x - exp y ≤ (x - y) * exp x := by
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at e
  linarith

/-- Leading-coefficient budget with a margin for higher-order terms. -/
private def Margin (k ξ b c : ℝ) : Prop :=
  b * (ξ + (1+b)*k) * exp ((1+b)*k^2) ≤ (3 + exp (-(ξ*k))) * c

private lemma margin {ξ b c : ℝ} (hc : ξ*b/4 < c) :
    ∀ᶠ J in (atTop : Filter ℝ), Margin J⁻¹ ξ b c := by
  refine tendsto_inv_atTop_zero.eventually (show ∀ᶠ k in 𝓝 0, Margin k ξ b c from ?_)
  have h : Continuous (fun k : ℝ => (3 + exp (-(ξ*k))) * c -
      b * (ξ + (1+b)*k) * exp ((1+b)*k^2)) := by fun_prop
  filter_upwards [(h.tendsto 0).eventually (le_mem_nhds (a:=0) (by simp; linarith))]
    with k hk
  exact sub_nonneg.mp hk

private lemma mass {k ξ b c δ y z : ℝ} (hk : 0 < k) (hx : 0 ≤ ξ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : Margin k ξ b c)
    (hd : 0 ≤ δ) (hd' : δ ≤ k^2)
    (hy : 0 ≤ y) (hy' : y ≤ b * k^2) (hz : c * k^3 ≤ z) :
    exp (-(ξ*k) - y) + (2 + exp (δ+y)) ≤
    (exp (-(ξ*k)) + (2 + exp δ)) * exp z := by
  let x := ξ*k
  have hx' : 0 ≤ x := mul_nonneg hx hk.le
  let m := exp (-x) + (2 + exp δ)
  have hm0 : 0 ≤ m := by unfold m; positivity
  have hdlt : -x - y ≤ δ := by linarith only [hx', hy, hd]
  calc
    _ = m + (exp y - 1)*(exp δ - exp (-x-y)) := by
      change exp (-x-y) + _ = _
      have : exp (-x) = exp (-x-y) * exp y := by rw [← Real.exp_add, sub_add_cancel]
      unfold m
      rw [this, Real.exp_add]
      ring
    _ ≤ m + (y * exp y) * ((δ - (-x-y)) * exp δ) := by
      apply add_le_add_right
      exact mul_le_mul (by simpa using exp_sub_bound y 0) (exp_sub_bound ..)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr hdlt)) (by positivity)
    _ = m + y * (δ - (-x-y)) * exp (y+δ) := by rw [Real.exp_add]; ring
    _ ≤ m + (b*k^2) * ((ξ+(1+b)*k)*k) * exp ((1+b)*k^2) := by
      have hd'' := sub_nonneg.mpr hdlt
      gcongr
      · unfold x; linarith only [hd',hy']
      · linarith only [hd',hy']
    _ = m + (b * (ξ + (1+b)*k) * exp ((1+b)*k^2)) * k^3 := by ring
    _ ≤ m + ((3 + exp (-x)) * c) * k^3 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hm (by positivity)) _
    _ ≤ m + m * z := by
      rw [mul_assoc]
      have : 3 + exp (-x) ≤ m := by
        unfold m; linarith only [Real.one_le_exp hd]
      exact add_le_add_right (mul_le_mul this hz (by positivity) hm0) _
    _ ≤ m * exp z := by
      linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hm0]

/-! ### Single shear -/

variable {D B : Type}
open Sum
open scoped Classical

/-- Entry and archimedean test for a shear with zeroes off the diagonal except in the
first row of blocks. The pivot entry is a scalar matrix with coefficient `a`. -/
structure Lead (r : ℝ) (g : Matrix (D ⊕ B ⊕ D) (D ⊕ B ⊕ D) (𝓞 F)) (a : 𝓞 F) : Prop where
  dd (i j) : g (inl i) (inl j) = if i = j then 1 else 0
  rest (i j) : g (inr i) j = if inr i = j then 1 else 0
  pivot (i j) : g (inl i) (inr (inr j)) = if i = j then a else 0
  low (σ : IPlace F) : 1 ≤ σ.abs (a:F)
  high (σ : IPlace F) : σ.abs (a:F) ≤ exp r
  entries (σ : IPlace F) (i j) : σ.abs (g (inl i) (inr (inl j))) ≤ σ.abs (a:F)

private def slots {α : Type} (d b p : α) : D ⊕ B ⊕ D → α :=
  Sum.elim (fun _ => d) (Sum.elim (fun _ => b) (fun _ => p))

namespace Lead
variable {g : Matrix (D ⊕ B ⊕ D) (D ⊕ B ⊕ D) (𝓞 F)} {r : ℝ} {a : 𝓞 F}
variable (h : Lead r g a)

include h

lemma ne : (a:F) ≠ 0 := by
  intro he
  have := h.low (Classical.ofNonempty)
  norm_num [he] at this

variable [Fintype D]

private def slot : D ↪ D ⊕ B ⊕ D :=
  ⟨fun j => inr (inr j), fun _ _ e => inr.inj (inr.inj e)⟩

private def change (g : Matrix (D ⊕ B ⊕ D) (D ⊕ B ⊕ D) (𝓞 F)) (a : 𝓞 F)
    (i j : D ⊕ B ⊕ D) : F :=
  g j i + ∑ k, (-(g (inl k) i : F) / (a:F)) * (g j (inr (inr k)) : F)

private def gauged (g : Matrix (D ⊕ B ⊕ D) (D ⊕ B ⊕ D) (𝓞 F)) (a : 𝓞 F)
    : D ⊕ B ⊕ D → D ⊕ B ⊕ D → F
  | inl i => change g a (inl i)
  | inr (inl i) => change g a (inr (inl i))
  | inr (inr i) => fun j => g j (inr (inr i))

private lemma zeroed (i j) : change g a i (inl j) = 0 := by
  unfold change
  rw [Finset.sum_eq_single j]
  · rw [h.pivot, _root_.ite_eq_left rfl, div_mul_cancel₀ _ h.ne, add_neg_cancel]
  · intro i _ hn
    rw [h.pivot, _root_.ite_eq_right (Ne.symm hn)]
    simp
  · simp

private lemma untouched (i j) : change g a i (inr (inl j)) = g (inr (inl j)) i := by
  simp [change, h.rest]

private lemma deposited (i j) :
    change g a i (inr (inr j)) =
      (g (inr (inr j)) i : F) + -(g (inl j) i : F) / (a:F) := by
  simp [change, h.rest]

private lemma size (i j) (σ : IPlace F) :
    σ.abs (gauged g a i j) ≤ slots (σ.abs (a:F))⁻¹ 1 (σ.abs (a:F)) i := by
  have hp : 0 < σ.abs (a:F) := zero_lt_one.trans_le (h.low σ)
  have hp' := (inv_pos.mpr hp).le
  rcases i with i | (i | i)
  · change σ.abs (change g a (inl i) j) ≤ (σ.abs (a:F))⁻¹
    rcases j with j | (j | j)
    · rw [h.zeroed,map_zero]; exact hp'
    · rw [h.untouched,h.rest]
      simp
    · rw [h.deposited,h.rest,h.dd]
      rsuffices (hj | hj) : j = i ∨ j ≠ i
      · simp [hj, map_div₀, σ.abs.map_neg]
      · simp [hj]
      · exact eq_or_ne ..
  · change σ.abs (change g a (inr (inl i)) j) ≤ 1
    rcases j with j | (j | j)
    · rw [h.zeroed,map_zero]; norm_num
    · rw [h.untouched,h.rest]
      split <;> simp
    · rw [h.deposited,h.rest]
      simpa [map_div₀, σ.abs.map_neg, div_le_one hp] using h.entries σ j i
  · change σ.abs (g j (inr (inr i))) ≤ σ.abs (a:F)
    rcases j with j | j
    · rw [h.pivot]
      split <;> simp
    · rw [h.rest]
      split
      · simpa using h.low σ
      · simp

private lemma step {K d s : ℝ} (hK : 0 ≤ K) (hd : d ≤ 0) (hs : 0 < s)
    (hw : Module.finrank ℚ F * r ≤ K * s) :
    TriStep K (fun i => -(slots d 0 s i))
      (fun i (x : Unit × (D ⊕ B ⊕ D)) => (g x.2 i : F))
      (fun i x => gauged g a i x.2) := by
  intro i
  by_cases hi : ∃ j, i = inr (inr j)
  · obtain ⟨j,rfl⟩ := hi
    exact ⟨∅, 0, by simp, by simp [gauged]⟩
  have hi' : gauged g a i = change g a i ∧ slots d 0 s i ≤ 0 := by
    rcases i with i | (i | i)
    · exact ⟨rfl,hd⟩
    · exact ⟨rfl,le_refl 0⟩
    · exact (hi ⟨_,rfl⟩).elim
  obtain ⟨hy,hq⟩ := hi'
  refine ⟨Finset.univ.map slot,
    Sum.elim 0 (Sum.elim 0 fun j => -(g (inl j) i : F) / (a:F)),
    ?_, ?_⟩
  · intro k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hk
    refine ⟨neg_lt_neg (hq.trans_lt hs), fun v => ?_⟩
    change v.abs (-(g (inl j) i : F) / (a:F)) ≤ exp (K * (-(slots d 0 s i) - -s))
    rw [div_eq_mul_inv, map_mul, v.abs.map_neg]
    exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (v.abs_le_one _))
      ((inv_abs_le a h.ne h.high v).trans (Real.exp_le_exp.mpr <|
        hw.trans (mul_le_mul_of_nonneg_left (by linarith) hK)))
  · intro x
    dsimp only
    rw [hy, Finset.sum_map]
    rfl

end Lead

private lemma slots_sum [Fintype D] [Fintype B]
    (hdim : Fintype.card B = 2 * Fintype.card D)
    (d p : ℝ) :
    (∑ i : D ⊕ B ⊕ D, exp (slots d 0 p i)) =
    Fintype.card D * (exp d + (2 + exp p)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [slots, hdim]
  ring

/-- Column scores: `-ξ` on the first block, 0 otherwise. -/
def score (ξ : ℝ) : D ⊕ B ⊕ D → ℝ :=
  Sum.elim (fun _ => -ξ) (fun _ => 0)

private lemma ok [Fintype D] [Fintype B]
    {J ξ b c U t s ε : ℝ}
    (hJ : 0 < J) (hx : 0 ≤ ξ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hU : 0 < U) (ht : 0 < t)
    (hm : Margin J⁻¹ ξ b c) (hs : 0 < s) (hs' : s ≤ U * J^2) (he : s ≤ ε)
    {g : Matrix (D ⊕ B ⊕ D) (D ⊕ B ⊕ D) (𝓞 F)} {a : 𝓞 F}
    (hdim : Fintype.card B = 2 * Fintype.card D)
    (h : Lead (t * U * b) g a) :
    Gauge.OK t (Module.finrank ℚ F * U * b / s) (U*J^4) (J^2) ε
      (fun i (x : Unit × (D ⊕ B ⊕ D)) => (g x.2 i : F))
      (fun i => U * J^3 * score ξ i) (U / J * c + ε) := by
  let d := U * J^3 * -ξ
  let l (σ : IPlace F) := log (σ.abs (a:F)) / t
  refine ⟨slots d 0 s, fun i x => Lead.gauged g a i x.2, slots (-l) 0 l, ?_, ?_, ?_, ?_⟩
  · have he' := hs.le.trans he
    rintro (i|i|i) <;> simp [d,slots,score,he',abs_of_pos hs,he]
  · refine .single (h.step (by positivity) (by unfold d; simp; positivity) hs ?_)
    field_simp
    exact le_rfl
  · intro i x σ
    have hz : exp (t * l σ) = σ.abs (a:F) := by
      dsimp [l]
      rw [mul_div_cancel₀ _ ht.ne', Real.exp_log (σ.abs.pos h.ne)]
    apply (h.size i x.2 σ).trans_eq
    rcases i with i | (i | i) <;> simp [slots, Real.exp_neg, hz]
  · have hlo : 0 ≤ arch l := by
      rw [← arch_const (F:=F) 0]
      exact arch_mono (fun σ => div_nonneg (Real.log_nonneg (h.low σ)) ht.le)
    have hhi : arch l ≤ U * b := by
      rw [← arch_const (F:=F) (U * b)]
      apply arch_mono
      intro σ
      unfold l
      rw [div_le_iff₀ ht, Real.log_le_iff_le_exp (σ.abs.pos h.ne), mul_comm _ t, ← mul_assoc]
      exact h.high σ
    let y := J^2 * arch l / (U*J^4)
    let δ := s / (U*J^4)
    have dd : d / (U*J^4) = -(ξ*J⁻¹) := by unfold d; field_simp
    have m (i : D ⊕ B ⊕ D) :
        (slots d 0 s i + J^2 * arch (slots (-l) 0 l i)) / (U*J^4) =
        slots (-(ξ*J⁻¹)-y) 0 (δ+y) i := by
      rcases i with i | (i|i) <;> simp [slots,add_div,dd,y,δ,sub_eq_add_neg, neg_div]
    have n (i : D ⊕ B ⊕ D) :
        slots d 0 s i / (U*J^4) = slots (-(ξ*J⁻¹)) 0 δ i := by
      rcases i with i | (i|i) <;> simp [slots,dd,δ]
    simp_rw [m,n,slots_sum hdim]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left
      (mass (by positivity) hx hb hc hm (by unfold δ; positivity) ?_
        (by unfold y; positivity) ?_ ?_) (by positivity)
    · unfold δ
      field_simp
      exact hs'
    · unfold y
      field_simp
      exact hhi
    · have h0 := hs.le.trans he
      calc
        _ = J^2 * (U / J * c) / (U * J^4) := by field_simp
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right h0

/-! ### Gauge certificate -/

/-- Four-column archimedean charge. Blocks in order D, B (two D), D, grouped
`D + (B + D)`. Assumes Lead, i.e. a shear into the first block with pivot
on the last block dominating the rest. The pivot need not be dyadic; the
entry bounds must hold separately at all infinite places. This is a uniform
asymptotic: all shot-level parameters including U follow the quantifier on J.

`g.blank` means we take the trivial (Unit) alphabet. Feed this result to
`CapBlock.blank`. -/
lemma eventually_gCap (F : Type) [Field F] [NumberField F] [Places F]
    {ξ b c : ℝ} (hx : 0 ≤ ξ) (hb : 0 ≤ b) (hc : ξ * b / 4 < c) :
    ∀ᶠ J in (atTop : Filter ℝ),
      ∀ (U : ℝ), 0 < U → ∀ (D B : Shape Temp)
        (g : Mat (D+(B+D)) (D+(B+D)) (𝓞 F)),
        (∀ t, B.card t = 2 * D.card t) →
        (∀ᶠ t : Temp in (uTemp : Filter Temp), ∃ a, Lead (t*U*b) (g t) a) →
        GCap U J g.blank (fun _ => score ξ) (U / J * c) := by
  filter_upwards [eventually_gt_atTop 0, margin hc] with J hJ hm
  intro U hU D B g hdim hl ε he
  let s := min ε (U * J^2)
  refine ⟨Module.finrank ℚ F * U * b / s, ?_⟩
  filter_upwards [hl] with t ht
  obtain ⟨a,h⟩ := ht
  have hc0 : 0 ≤ c := le_trans (by positivity) hc.le
  exact ok (s:=s) (t:=t) hJ hx hb hc0 hU (by positivity) hm
    (by unfold s; positivity) (min_le_right ..) (min_le_left ..) (hdim t) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Four
