module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Draw

/-!
# Frame prices and valid jet portraits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Tape First Filter OAI.NumberTheory.RankCircuits Topology

/-- Arch exponent per axis. -/
def rate (E : Curve) (a : ℝ) (P : E.Point KB) (d : ℝ) :=
  a * E.height P + E.jetC * jetErr a d

namespace Page

variable {T : First} {E : Curve}

structure Datum (K : NF) (P : E.Point KB) (q : Option Nat.Primes) (D : ℝ) : Prop where
  field (m i j) : jets K P m q i j ∈ K
  integral (m i j) : IsIntegral ℤ (jets K P m q i j)
  bound (m) : E.JetRowsArch P E.jetC D (jets K P m q)

lemma exists_datum [JetRowThm] {K : NF} {P : E.Point KB} (hP : P ∈ E.rational K) (q) :
    ∃ D, Datum K P q D := by
  cases q with
  | none =>
    exact ⟨_, fun m => E.adapt_field m hP, fun _ => E.adapt_integral _ _, fun _ => E.adapt_arch ..⟩
  | some q =>
    exact ⟨_, fun _ _ _ => E.jetRows_field .., fun _ _ _ => E.jetRows_integral .., fun _ => E.jetRows_arch _ _ hP⟩

def exponent (E : Curve) (a : ℝ) (P : E.Point KB) (d D : ℝ) (m : ℕ) :=
  m * E.height P + E.jetC * (m / a * jetErr a d) + D * Real.sqrt m


lemma Datum.le {K : NF} {P : E.Point KB} {q D} (H : Datum K P q D)
    {a d : ℝ} (ha : 0 < a) (hd : d ≤ a) (σ : Arch KB)
    {m : ℕ} (i j : Fin m) (hi : Slot.mid a i ≤ d) :
    ‖σ (jets K P m q i j)‖ ≤ Real.exp (exponent E a P d D m) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast i.pos
  apply le_trans (H.bound m |>.bound (Emb.av (r := none) σ) i j)
  rw [Real.exp_le_exp, exponent, add_le_add_iff_right, add_le_add_iff_left,
    ← jetErr_scale _ a, div_mul_cancel₀ _ ha.ne']
  apply mul_le_mul_of_nonneg_left _ E.jetC_nonneg
  apply jetErr_mono (by positivity)
  · rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    rw [Slot.mid, div_le_iff₀ hm] at hi
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    gcongr


variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Page T E ι}

lemma tendsto_exponent (hp : p.Valid) (i P d D) :
    Tendsto (fun k => exponent E (p.span i) P d D (p.deg k i) / n k)
      limFilter (𝓝 (rate E (p.span i) P d)) := by
  have h := hp.tendsto i
  have hn := tendsto_n_real
  have hr : Tendsto (fun k => Real.sqrt (p.deg k i) / n k) limFilter (𝓝 0) := by
    refine (h.sqrt.div_atTop (Real.tendsto_sqrt_atTop.comp hn)).congr fun k => ?_
    rw [Function.comp_apply, Real.sqrt_div (by positivity), div_div,
      Real.mul_self_sqrt (by positivity)]
  have h' := ((h.mul_const (E.height P)).add
    (((h.div_const (p.span i)).mul_const (jetErr (p.span i) d)).const_mul E.jetC)).add
      (hr.const_mul D)
  rw [div_self (hp.pos i).ne', one_mul, mul_zero, add_zero] at h'
  refine h'.congr fun k => ?_
  unfold exponent
  ring


/-- Masked frame entries, reduced to active factors. -/
lemma slice_cases (p : Page T E ι) (q I P S k) (x y : (p.slot k).idx) :
    p.slice q I P S k x y = 0 ∨
      (x ∈ S k ∧ p.slice q I P S k x y = ∏ i ∈ I, jets T.K (P i) _ q (x.2 i) (y.2 i)) := by
  rw [slice,mask_apply]
  split
  case isFalse => exact .inl rfl
  rename_i hx
  rw [frame,Slot.prod_apply]
  split
  case isFalse => exact .inl rfl
  by_cases h : ∃ i ∉ I, x.2 i ≠ y.2 i
  · obtain ⟨i,hi,hne⟩ := h
    left
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ops,ite_eq_right hi,Matrix.one_apply_ne hne]
  push Not at h
  right
  refine ⟨hx, ?_⟩
  rw [← Finset.prod_subset (Finset.subset_univ I)]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [ops,ite_eq_left hi]
  · intro i _ hi
    rw [ops,ite_eq_right hi, h i hi, Matrix.one_apply_eq]


namespace Valid

variable [JetRowThm]

lemma small_slice (hp : p.Valid) (q I) {P} (hP : ∀ i, P i ∈ E.rational T.K)
    {d} (hd : d ≤ p.span) {S : ∀ k, Set (p.dim.idx k)}
    (hle : ∀ k x, x ∈ S k → ∀ i ∈ I, (p.slot k).ages x i ≤ d i) :
    (p.slice q I P S).Small T.K (∑ i ∈ I, rate E (p.span i) (P i) (d i)) := by
  choose D hD using fun i => exists_datum (hP i) q
  refine ⟨⟨.of_forall fun k x y => ?_, .of_forall fun k x y => ?_⟩, ?_⟩
  · rcases p.slice_cases q I P S k x y with h|⟨_,h⟩ <;> rw [h]
    · exact T.K.field.zero_mem
    · exact T.K.field.prod_mem fun i _ => (hD i).field ..
  · rcases p.slice_cases q I P S k x y with h|⟨_,h⟩ <;> rw [h]
    · exact isIntegral_zero
    · exact IsIntegral.prod _ fun i _ => (hD i).integral ..
  have ht := tendsto_finsetSum I fun i _ => tendsto_exponent hp i (P i) (d i) (D i)
  intro ε hε
  filter_upwards [ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))] with k hk σ x y
  rcases p.slice_cases q I P S k x y with h|⟨hx,h⟩ <;> rw [h]
  · simp [Real.exp_nonneg]
  rw [← Finset.sum_div, div_le_iff₀' (n_pos_real k)] at hk

  apply le_trans _ (Real.exp_le_exp.mpr hk)
  rw [map_prod, norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    fun i hi => (hD i).le (hp.pos i) (hd i) σ _ _ (hle k x hx i hi)

lemma small_full (hp : p.Valid) (q I) {P} (hP : ∀ i, P i ∈ E.rational T.K)
    (S : ∀ k, Set (p.dim.idx k)) :
    (p.slice q I P S).Small T.K (∑ i ∈ I, rate E (p.span i) (P i) (p.span i)) :=
  hp.small_slice q I hP le_rfl (fun k x _ i _ => ((p.slot k).ages_indoor hp.pos x i).2.le)

lemma small_frame (hp : p.Valid) (q I) {P} (hP : ∀ i, P i ∈ E.rational T.K) :
    (p.frame q I P).Small T.K (∑ i ∈ I, rate E (p.span i) (P i) (p.span i)) := by
  rw [← slice_univ]
  exact hp.small_full q I hP _

lemma rows_good (hp : p.Valid) {P} (hP : ∀ i, P i ∈ E.rational T.K) (U u) :
    (p.rows P U u).Good T.K := by
  rw [← p.slice_none (readsOnly_all _)]
  exact (hp.small_full _ _ hP _).good

end Valid


/-- Age-downset (without constraint on axis dependence). -/
def Desc {κ : Type} (U : Event κ) : Prop :=
  ∀ ⦃u t y⦄, t ≤ u → (u,y) ∈ U → (t,y) ∈ U

lemma desc {κ : Type} {U : Event κ} (h : IsLowerSet U) : Desc U :=
  fun u t y le hu => h (show (t,y) ≤ (u,y) from ⟨le,le_rfl⟩) hu

lemma Valid.portrait [JetRowThm] (hp : p.Valid) {P} (hP : ∀ i, P i ∈ E.rational T.K)
    {U} (hU : Desc U) (h : ℝ) :
    Portrait T.K h (p.rows P U) :=
  ⟨fun _ => hp.rows_good hP _ _,
    fun _ huv _ => .of_forall (hp.rows_le _ fun _ _ => hU huv)⟩

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
