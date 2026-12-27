module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cov
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two observations, uniform input

`info`: negative log joint-cell probability (nats). `joint`: joint entropy.
We give elementary upper bounds via list information and disagreement.
Also, the Chernoff transform of information centered above its mean
achieves a value less than one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Obs
open Real
open scoped Classical BigOperators

variable {α β : Type} [Fintype α]

lemma prob_count (P : α → Prop) [DecidablePred P] :
    (𝔼 x, if P x then (1 : ℝ) else 0) = Nat.card (Subtype P) / (Nat.card α : ℝ) := by
  simp [Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

variable (o p : Obs α)

def cell (x : α) : Finset α := {y | o x y ∧ p x y}

@[simp] lemma mem_cell (x y) : y ∈ o.cell p x ↔ o x y ∧ p x y := Finset.mem_filter.trans (by simp)

lemma cell_ne (x) : (o.cell p x).Nonempty := ⟨x, by simp [refl]⟩

lemma count_pos (x) : (0 : ℝ) < (o.cell p x).card := by
  exact_mod_cast Finset.card_pos.mpr (o.cell_ne p x)

lemma cell_eq {x y} (h : y ∈ o.cell p x) : o.cell p x = o.cell p y := by
  obtain ⟨h, g⟩ := (o.mem_cell ..).mp h
  ext
  simp only [mem_cell]
  exact ⟨fun ⟨i, j⟩ => ⟨o.trans (o.symm h) i, p.trans (p.symm g) j⟩,
    fun ⟨i, j⟩ => ⟨o.trans h i, p.trans g j⟩⟩

lemma resample (f : α → ℝ) :
    𝔼 x, 𝔼 y ∈ o.cell p x, f y = 𝔼 x, f x := by
  simp only [Finset.expect_eq_sum_div_card]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul]
  have h (x y) : x ∈ (Finset.univ : Finset α) ∧ y ∈ o.cell p x ↔ x ∈ o.cell p y ∧ y ∈ Finset.univ := by
    simp only [Finset.mem_univ, true_and, and_true, mem_cell]
    exact ⟨fun ⟨i, j⟩ => ⟨o.symm i, p.symm j⟩, fun ⟨i, j⟩ => ⟨o.symm i, p.symm j⟩⟩
  rw [Finset.sum_comm' h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr (g := fun _ => f y * ((o.cell p y).card : ℝ)⁻¹)
    rfl (fun x hx => by rw [o.cell_eq p hx]), Finset.sum_const, nsmul_eq_mul]
  field_simp [(o.count_pos p y).ne']

def info (x) := log (Nat.card α) - log (o.cell p x).card

def joint := 𝔼 x, o.info p x

lemma joint_comm : o.joint p = p.joint o := by
  simp [joint, info, cell, and_comm]

variable [FinAlphabet α]

lemma info_self (x) : o.info o x = o.entropy := by
  have e : (o.cell o x).card = Nat.card {y // o x y} := by
    simp [cell, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [info, o.card_output x, ← e, Nat.cast_mul,
    log_mul (by exact_mod_cast o.output_pos.ne') (o.count_pos o x).ne', add_sub_cancel_right]
  rfl

attribute [local instance] FinAlphabet.nonempty

lemma le_joint : p.entropy ≤ o.joint p := by
  apply Finset.le_expect Finset.univ_nonempty
  intro x _
  rw [← p.info_self x]
  apply sub_le_sub_left
  apply Real.log_le_log (o.count_pos p x)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  simp [Finset.subset_iff]

private def surprise (x) := exp (o.info p x - p.entropy)

private lemma surprise_bound (P : α → Prop) [DecidablePred P] (d : ℕ)
    (h : ∀ x, ∃ s : Finset α, s.card ≤ d ∧
      ∀ y, p x y → P y → ∃ z ∈ s, o y z) :
    𝔼 x, (if P x then o.surprise p x else 0) ≤ (d : ℝ) := by
  rw [← resample p p]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  obtain ⟨s, hs, h⟩ := h x
  calc _ ≤ 𝔼 y ∈ p.cell p x, ∑ z ∈ s, if o y z then o.surprise p y else 0 := by
          refine Finset.expect_le_expect fun y hy => ?_
          have hp : 0 ≤ o.surprise p y := (exp_pos _).le
          split
          · obtain ⟨z, hz, e⟩ := h y ((mem_cell ..).mp hy).1 ‹_›
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split <;> positivity) hz)
            exact (_root_.ite_eq_left e).ge
          · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
       _ ≤ ∑ _z ∈ s, (1 : ℝ) := by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (p.count_pos ..), one_mul, ← Finset.sum_filter]
          set F := (p.cell p x).filter fun y => o y z
          rcases Finset.eq_empty_or_nonempty F with e | hne
          · simp [e]
          have val y (hy : y ∈ F) : o.surprise p y = (p.cell p x).card / (F.card : ℝ) := by
            obtain ⟨hp, ho⟩ := Finset.mem_filter.mp hy
            have eq : F = o.cell p y := by
              unfold F
              rw [p.cell_eq p hp]
              ext w; simp only [Finset.mem_filter, mem_cell, and_self]
              exact ⟨fun ⟨h, g⟩ => ⟨o.trans ho (o.symm g), h⟩, fun ⟨h, g⟩ => ⟨g, o.trans (o.symm h) ho⟩⟩
            rw [surprise, ← p.info_self x, info, info, sub_sub_sub_cancel_left, exp_sub,
              exp_log (o.count_pos ..), exp_log (p.count_pos ..), eq]
          rw [Finset.sum_congr rfl val, Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr hne).ne')]
       _ ≤ _ := by simpa

private lemma tail_le {d : ℕ} (h : o.ListBound p d) :
    𝔼 x, exp (o.info p x - p.entropy - log d) ≤ 1 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast h.pos
  have k := surprise_bound o p (fun _ => True) d (by simpa [ListBound] using h)
  simp only [exp_sub (_ - _) _, exp_log hd, div_eq_mul_inv, ← Finset.expect_mul]
  apply (mul_inv_le_iff₀ hd).mpr
  simpa [surprise] using k

lemma joint_list {d : ℕ} (h : o.ListBound p d) :
    o.joint p - p.entropy ≤ log d := by
  have k : (𝔼 x, (o.info p x - p.entropy - log d + 1)) ≤ 1 :=
    le_trans (Finset.expect_le_expect fun _ _ => add_one_le_exp _) (tail_le o p h)
  simpa [joint, Finset.expect_add_distrib, Finset.expect_sub_distrib] using k

omit [FinAlphabet α] in
private lemma triv : o.ListBound p (Nat.card o.Output) := by
  apply listBound_of_cover _ _ _ o.out (by simp)
  exact fun _ => ⟨Finset.univ, by simp, by simp⟩

lemma joint_le : o.joint p ≤ o.entropy + p.entropy :=
  sub_le_iff_le_add.mp (joint_list o p (triv o p))

lemma joint_predict (P : α → Prop) (h : ∀ x y, ¬P x → ¬P y → p x y → o x y) (r : ℝ)
    (hr : (Nat.card (Subtype P) : ℝ) ≤ r * Nat.card α) :
    o.joint p - p.entropy ≤ 5 * √r * o.entropy := by
  by_cases hone : Nat.card o.Output = 1
  · simpa only [entropy, hone, Nat.cast_one, log_one, mul_zero] using sub_le_iff_le_add.mpr (o.joint_le p)
  have ho : 1/2 ≤ o.entropy := by
    have v : (2 : ℝ) ≤ Nat.card o.Output := by exact_mod_cast (by have := o.output_pos; omega : 2 ≤ _)
    exact le_trans (by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ)<2)])
      (log_le_log (by norm_num) v)
  let a x : ℝ := if P x then 1 else 0
  let b x := exp ((o.info p x - p.entropy - o.entropy)/2)
  have ha : (𝔼 x, a x ^ 2) ≤ r := by
    simp only [a, apply_ite (· ^ 2), one_pow, zero_pow (by decide : 2≠0), prob_count]
    exact (div_le_iff₀ (by exact_mod_cast FinAlphabet.card_pos α)).mpr hr
  have r0 := le_trans (Finset.expect_nonneg fun _ _ => sq_nonneg _) ha
  have cs (c : α → ℝ) (hc : (𝔼 x, c x ^ 2) ≤ 1) : (𝔼 x, a x * c x) ≤ √r := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt r0, ← mul_one r]
    exact le_trans (Finset.expect_mul_sq_le_sq_mul_sq ..)
      (mul_le_mul ha hc (Finset.expect_nonneg fun _ _ => sq_nonneg _) r0)
  have ca : (𝔼 x, a x) ≤ √r := by simpa using cs (fun _ => 1) (by simp)
  have cb := cs b (by
    simp [b, sq, ← exp_add]
    exact tail_le _ _ (triv _ _))
  let good x := if ¬P x then o.surprise p x else 0
  have g : (𝔼 x, good x) ≤ 1 := by
    refine (surprise_bound o p (fun x => ¬P x) 1 ?_).trans (by simp)
    intro x
    by_cases e : ∃ y, p x y ∧ ¬P y
    · obtain ⟨y, hy, hn⟩ := e
      exact ⟨{y}, by simp, fun z hz hn' => ⟨y, by simp, h _ _ hn' hn (p.trans (p.symm hz) hy)⟩⟩
    · exact ⟨∅, by simp, fun z hz hn => (e ⟨z, hz, hn⟩).elim⟩
  have v (x) : o.info p x - p.entropy + 1 ≤ good x + a x * o.entropy + (a x * b x) * 2 := by
    by_cases hx : P x
    · simp [good, hx, a, b]; linarith [add_one_le_exp ((o.info p x - p.entropy - o.entropy)/2)]
    · simpa [good, hx, a, surprise] using add_one_le_exp (o.info p x - p.entropy)
  have w := Finset.expect_le_expect (s := Finset.univ) fun x _ => v x
  simp [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at w
  unfold joint
  nlinarith [sqrt_nonneg r]

/-! ## Chernoff transform -/

def chernoff (r t : ℝ) := 𝔼 x, exp (t * (o.info p x - r))

omit [FinAlphabet α] in
lemma chernoff_nonneg (r t) : 0 ≤ o.chernoff p r t :=
  Finset.expect_nonneg fun _ _ => (exp_pos _).le

lemma exists_chernoff {r} (hr : o.joint p < r) :
    ∃ t ∈ Set.Ioc 0 1, o.chernoff p r t < 1 := by
  have hd : HasDerivAt (o.chernoff p r) (o.joint p - r) 0 := by
    have e : o.joint p - r = 𝔼 x, (o.info p x - r) := by simp [joint, Finset.expect_sub_distrib]
    rw [e]
    unfold chernoff
    simp only [Fintype.expect_eq_sum_div_card]
    apply HasDerivAt.div_const
    apply HasDerivAt.fun_sum
    intro x _
    simpa using ((hasDerivAt_id' 0).mul_const (o.info p x - r)).exp
  obtain ⟨t, h, ht⟩ := ((hd.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (sub_neg.mpr hr))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have : o.chernoff p r 0 = 1 := by simp [chernoff]
  simp [this] at h
  exact ⟨_, ht, sub_neg.mp (neg_of_mul_neg_right h (inv_nonneg_of_nonneg ht.1.le))⟩

variable [Fintype β] [FinAlphabet β]

lemma info_prod (o' p' : Obs β) (x y) :
    (o.prod o').info (p.prod p') (x, y) = o.info p x + o'.info p' y := by
  have e : (o.prod o').cell (p.prod p') (x, y) =
      o.cell p x ×ˢ o'.cell p' y := by
    ext
    simp; tauto
  unfold info
  rw [e, Finset.card_product, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    log_mul (by exact_mod_cast (FinAlphabet.card_pos α).ne')
      (by exact_mod_cast (FinAlphabet.card_pos β).ne'),
    log_mul (o.count_pos ..).ne' (o'.count_pos ..).ne']
  ring

lemma chernoff_prod (o' p' : Obs β) (r s t) :
    (o.prod o').chernoff (p.prod p') (r + s) t = o.chernoff p r t * o'.chernoff p' s t := by
  unfold chernoff
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_mul]
  refine Finset.expect_congr rfl fun _ _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun _ _ => ?_
  rw [info_prod, ← exp_add]
  congr 1; ring

lemma chernoff_blank (t) : (blank (α := α)).chernoff blank 0 t = 1 := by
  simp [chernoff, info_self]

end BSD.Obs

/-! ## Binning for a pair of observations

Common refinements modulo exponentially small disagreement.
-/

namespace BSD.Obs

def Finer {α : Type} (o p : Obs α) : Prop :=
  ∀ x y, o x y → p x y

variable {α β : Type} [FinAlphabet α] [Fintype α] [FinAlphabet β]
attribute [local instance] FinAlphabet.finite FinAlphabet.nonempty
open scoped Classical

private def Bin (o : Obs α) (f : α → β) : Prop :=
  Slice f ∧ ∀ x y, f x = f y → o x y

omit [Fintype α] in
private lemma bin_exists (o : Obs α) (h : Nat.card o.Output ∣ Nat.card β)
    (k : Nat.card β ∣ Nat.card α) : ∃ f : α → β, Bin o f := by
  obtain ⟨U, V, _, _, e, rfl⟩ := o.exists_split
  rw [((digits_iff ..).mp (((digits_full (pow_one (Nat.card U)).symm).fst).comap e)), pow_one] at h
  obtain ⟨m, h⟩ := h
  obtain ⟨n, k⟩ := k
  have kv : Nat.card V = m * n := by
    rw [Nat.card_congr e, Nat.card_prod, h, mul_assoc] at k
    exact Nat.eq_of_mul_eq_mul_left (FinAlphabet.card_pos _) k
  obtain ⟨v⟩ := Finite.card_eq.mp
    (show Nat.card V = Nat.card (Fin m × Fin n) by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, kv])
  obtain ⟨u⟩ := Finite.card_eq.mp
    (show Nat.card (U × Fin m) = Nat.card β by rw [Nat.card_prod, Nat.card_fin, h])
  let d := ((e.trans ((Equiv.refl _).prodCongr v)).trans
    (Equiv.prodAssoc ..).symm).trans (u.prodCongr (.refl _))
  refine ⟨fun x => (d x).1, ⟨Fin n, FinAlphabet.of_dvd (α := α)
    (by rw [Nat.card_fin, k]; exact dvd_mul_left ..), d, fun _ => rfl⟩, ?_⟩
  exact fun _ _ h => congrArg (@Prod.fst U (Fin m)) (u.injective h)

omit [FinAlphabet α] in
private lemma move_part (P : α → Prop) (s t : Finset α)
    (hs : ∀ x ∈ s, P x) (ht : ∀ x ∈ t, P x) (e : s.card = t.card) :
    ∃ σ : Equiv.Perm α, (∀ x, P x → P (σ x)) ∧ (∀ x, ¬P x → σ x = x) ∧
      (∀ x, x ∈ s ↔ σ x ∈ t) := by
  obtain ⟨k⟩ := Finite.card_eq.mp (show Nat.card s = Nat.card t by simpa using e)
  obtain ⟨π, h⟩ := Equiv.Perm.exists_extending_pair
    (fun x : s => (⟨x, hs x x.2⟩ : Subtype P)) (fun x => ⟨k x, ht _ (k x).2⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun _ _ h => k.injective (Subtype.ext (Subtype.mk.inj h)))
  let σ := Equiv.Perm.ofSubtype π
  refine ⟨σ, ?_, fun x => Equiv.Perm.ofSubtype_apply_of_not_mem π, ?_⟩
  · intro x hx
    rw [Equiv.Perm.ofSubtype_apply_of_mem π hx]; exact Subtype.property _
  have eq (x : s) : σ x = k x := by
    rw [Equiv.Perm.ofSubtype_apply_of_mem π (hs x x.2), h]
  intro x
  refine ⟨fun hx => by rw [eq ⟨x, hx⟩]; exact (k _).2, ?_⟩
  intro hx
  obtain ⟨y, hy⟩ := k.surjective ⟨σ x, hx⟩
  have : (y : α) = x := σ.injective (by rw [eq, hy])
  rw [← this]; exact y.2

private lemma bin_take (o : Obs α) (f : α → β) (hf : Bin o f)
    (good : Finset β) (s : Finset α) (hs : s.card * Nat.card β = Nat.card α)
    (free : ∀ y ∈ s, f y ∉ good) (same : ∀ x ∈ s, ∀ y ∈ s, o x y)
    (b : β) (hb : b ∉ good) :
    ∃ f' : α → β, Bin o f' ∧ (∀ y, f' y = b ↔ y ∈ s) ∧
      (∀ c ∈ good, ∀ y, f' y = c ↔ f y = c) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (Nat.pos_of_dvd_of_pos ⟨_, hs.symm⟩ (FinAlphabet.card_pos α))
  let t : Finset α := {y | f y = f x}
  have ht (y) : y ∈ t ↔ f y = f x := by simp [t]
  have e : s.card = t.card := by
    apply Nat.eq_of_mul_eq_mul_right (FinAlphabet.card_pos β)
    rw [hs]
    obtain ⟨V, _, v, h⟩ := hf.1
    have dh : (watch f).Digits (Nat.card β) 1 := by
      rw [funext h, watch_projection]
      exact ((digits_full (pow_one _).symm).fst).comap v
    have H := dh x
    simpa [hf.1.watch_rel, eq_comm, t, Fintype.card_subtype] using H.symm
  let P y := o x y ∧ f y ∉ good
  obtain ⟨σ, hp, id, hσ⟩ := move_part P s t
    (fun y hy => ⟨same _ hx _ hy, free _ hy⟩) (fun y hy => by
      have e := (ht y).mp hy
      exact ⟨hf.2 _ _ e.symm, by rw [e]; exact free x hx⟩) e
  have eq (y) : o y (σ y) := by
    by_cases h : P y
    · exact o.trans (o.symm h.1) (hp y h).1
    · rw [id y h]
  let k := Equiv.swap (f x) b
  refine ⟨fun y => k (f (σ y)), ⟨(Slice.equiv k).comp (hf.1.comp (Slice.equiv σ)), ?_⟩, ?_, ?_⟩
  · exact fun y z h => o.trans (eq y) (o.trans (hf.2 _ _ (k.injective h)) (o.symm (eq z)))
  · intro y
    rw [hσ, ht]
    simpa [k] using k.injective.eq_iff (a := f (σ y)) (b := f x)
  intro c hc y
  have ek : k c = c := Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; exact free x hx hc)
    (by rintro rfl; exact hb hc)
  have et : ∀ z, k z = c ↔ z = c := fun z => by nth_rw 1 [← ek]; exact k.injective.eq_iff
  rw [et]
  by_cases h : P y
  · exact iff_of_false (by rintro rfl; exact (hp y h).2 hc) (by rintro rfl; exact h.2 hc)
  · rw [id y h]

private lemma pack (o p : Obs α) (ho : Nat.card o.Output ∣ Nat.card β)
    (hp : Nat.card p.Output ∣ Nat.card β) (k : Nat.card β ∣ Nat.card α) :
    ∃ f g : α → β, Bin o f ∧ Bin p g ∧ ∀ x,
      ((o.cell p x).filter (fun y => f y ≠ g y)).card * Nat.card β < Nat.card α := by
  let := Fintype.ofFinite β
  let doable (good : Finset β) := ∃ f g : α → β, Bin o f ∧ Bin p g ∧
    (∀ c ∈ good, ∀ y, f y = c ↔ g y = c)
  have : Nonempty (Subtype doable) := by
    obtain ⟨f, hf⟩ := bin_exists o ho k
    obtain ⟨g, hg⟩ := bin_exists p hp k
    exact ⟨∅, f, g, hf, hg, by simp⟩
  obtain ⟨⟨good, f, g, hf, hg, e⟩, hmax⟩ := Finite.exists_max fun v : Subtype doable => v.1.card
  refine ⟨f, g, hf, hg, fun x => ?_⟩
  by_contra! hbad
  obtain ⟨n, hn⟩ := k
  rw [hn, mul_comm (Nat.card β)] at hbad
  obtain ⟨s, hs, he⟩ := Finset.le_card_iff_exists_subset_card.mp
    (Nat.le_of_mul_le_mul_right hbad (FinAlphabet.card_pos β))
  have hs' (y) (hy : y ∈ s) : o x y ∧ p x y ∧ f y ∉ good ∧ g y ∉ good := by
    obtain ⟨h, ne⟩ := Finset.mem_filter.mp (hs hy)
    obtain ⟨ho, hp⟩ := (mem_cell ..).mp h
    exact ⟨ho, hp, fun m => ne ((e _ m _).mp rfl).symm, fun m => ne ((e _ m _).mpr rfl)⟩
  have card : s.card * Nat.card β = Nat.card α := by rw [he, hn, mul_comm]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (Nat.pos_of_dvd_of_pos ⟨_, card.symm⟩ (FinAlphabet.card_pos α))
  have hb := (hs' y hy).2.2.1
  obtain ⟨f', hf', fs, fg⟩ := bin_take o f hf good s card
    (fun y hy => (hs' y hy).2.2.1)
    (fun _ hu _ hv => o.trans (o.symm (hs' _ hu).1) (hs' _ hv).1) _ hb
  obtain ⟨g', hg', gs, gg⟩ := bin_take p g hg good s card
    (fun y hy => (hs' y hy).2.2.2)
    (fun _ hu _ hv => p.trans (p.symm (hs' _ hu).2.1) (hs' _ hv).2.1) _ hb
  have new : doable (insert (f y) good) := by
    refine ⟨f', g', hf', hg', fun c hc z => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · rw [fs, gs]
    · rw [fg c hc, gg c hc, e c hc]
  simpa [hb] using hmax ⟨_, new⟩

open Real

/-- Refine both observations to uniform bin labels almost agreeing.
If cell probabilities among the joint cells are `p`, the lost mass from
the packing has upper bound `∑ min p (1/M)`; we use
`min 1 (1/(Mp)) ≤ (1/(Mp)) ^ t`. -/
theorem binning (o p : Obs α) (ho : Nat.card o.Output ∣ Nat.card β)
    (hp : Nat.card p.Output ∣ Nat.card β) (k : Nat.card β ∣ Nat.card α)
    (r t : ℝ) (hr : r ≤ log (Nat.card β)) (ht : t ∈ Set.Ioc 0 1) :
    ∃ f g : α → β, Slice f ∧ Slice g ∧ Finer (watch f) o ∧ Finer (watch g) p ∧
      (Nat.card {x // f x ≠ g x} : ℝ) / Nat.card α ≤ o.chernoff p r t := by
  obtain ⟨f, g, hf, hg, h⟩ := pack o p ho hp k
  refine ⟨f, g, hf.1, hg.1, fun _ _ h => hf.2 _ _ ((hf.1.watch_rel ..).mp h),
    fun _ _ h => hg.2 _ _ ((hg.1.watch_rel ..).mp h), ?_⟩
  rw [← prob_count, ← resample o p]
  refine Finset.expect_le_expect fun x _ => ?_
  rcases le_total r (o.info p x) with hi | hi
  · apply le_trans _ (one_le_exp (mul_nonneg ht.1.le (sub_nonneg.mpr hi)))
    exact Finset.expect_le (o.cell_ne ..) fun _ _ => by split <;> norm_num
  refine le_trans ?_ (exp_le_exp.mpr (show o.info p x - log (Nat.card β) ≤ _ by nlinarith [ht.2]))
  have ha : (0 : ℝ) < Nat.card α := by exact_mod_cast FinAlphabet.card_pos α
  have hb : (0 : ℝ) < Nat.card β := by exact_mod_cast FinAlphabet.card_pos β
  rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    info, exp_sub, exp_sub, exp_log ha, exp_log (o.count_pos ..), exp_log hb, div_right_comm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hb).mpr (by exact_mod_cast (h x).le))
    (by positivity)

end BSD.Obs

end OAI.NumberTheory.BirchSwinnertonDyer
