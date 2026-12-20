module

public import OAI.NumberTheory.HeckeWeil.Prism.Root.Base
public import OAI.NumberTheory.HeckeWeil.Prism.KernelAPI
public import OAI.NumberTheory.HeckeWeil.Prism.Ghz

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Prism.Insertion

open T Bell MvPolynomial MeasureTheory

local notation "PairS" => Pair Site

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable (P : Price Site T)
variable {D : Type} [CommRing D] [Algebra K D]
variable {Y I J : Type}

/-- Comparison of pairs for regularity. -/
def Below (a b : PairS) : Prop := a = b ∨ a.b < b.b

lemma Below.le {a b : PairS} (h : Below a b) : a.b ≤ b.b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.le

lemma Below.refl (a : PairS) : Below a a := .inl rfl

/-- Regular placements respect the dependency of each form
on the row coordinates. -/
def Regular (r : Y → PairS) (a : I → PairS) (A : I → Y → ℤ) : Prop :=
  ∀ i y, A i y ≠ 0 → Below (a i) (r y)

lemma Regular.join {r : Y → PairS} {a : I → PairS} {A : I → Y → ℤ}
    {b : J → PairS} {B : J → Y → ℤ} (ha : Regular r a A) (hb : Regular r b B) :
    Regular r (Sum.elim a b) (Sum.elim A B) :=
  fun
  | .inl i => ha i
  | .inr j => hb j

variable [SaleAPI] [Fintype Y] [Fintype I] [Fintype J]

lemma scalar_one (c a : PairS) :
    scalar P c (fun _ : Unit => a) =
      price (bill (fun _ : Unit => c) (tap P (X ()) a)) := by
  simp [scalar, cost, model, pipe]

lemma wire_sale (c a : PairS) :
    scalar P c (fun _ : Unit => a) =
      sale P (ghz K (u := {a.site, c.site}) (by simp)
        (fun n : ℕ => n * (a.b - c.b))) := by
  rw [scalar_one, tap, bill_bell, price_bell]
  refine sale_match (I := ℕ) (fun n => (Finsupp.single () n, n)) id
    ⟨?_, ?_, fun x _ => ⟨x, rfl⟩, ?_, ?_⟩
  · intro b i j
    change (∀ u, b = c.site → Finsupp.single () i u = Finsupp.single () j u) ∧
      (b = a.site → i = j) ↔ (b ∈ ({a.site, c.site} : Finset Site) → i = j)
    simp [or_imp, and_comm]
  · rintro ⟨(d : Unit →₀ ℕ), (n : ℕ)⟩ h
    change (X () ^ n : MvPolynomial Unit K).coeff d ≠ 0 at h
    rw [X_pow_eq_monomial, coeff_monomial] at h
    split at h
    · rename_i he; exact ⟨n, Prod.ext he rfl⟩
    · contradiction
  · intro n
    change (X () ^ n : MvPolynomial Unit K).coeff (Finsupp.single () n) = 1
    rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
  · intro n _
    change coeffFee (fun _ => c) (Finsupp.single () n) + n * a.b = n * (a.b - c.b)
    rw [coeffFee_single]; ring

/-- Two-endpoint price. -/
lemma wire [WidthRules] [Price.ScoreRules] [KernelAPI] (c d : PairS) (hd : d.b < 0) :
    scalar P c (fun _ : Unit => c + d) = (↑(∫ p, (d p)⁺ ∂bose 0) : EReal) := by
  have hd' : 0 < -d.b := neg_pos.mpr hd
  have e := KernelAPI.bose_hinge (q := 0) d.site (.inl hd')
  simp only [sub_neg_eq_add] at e
  simp_rw [Pair.apply_def]
  rw [e]
  by_cases h : d.site = 0
  · rw [h, norm_zero, zero_mul, EReal.coe_zero]
    unfold scalar
    apply le_antisymm _ (cost_nonneg P _ _ _)
    rw [← cost_empty P (fun _ : Unit => c) Empty.elim Empty.elim]
    apply cost_mono P; intro
    rw [lin_unit]
    exact (model_row P _ _ _ ()).lower (by simp [h]) (by simp [hd.le])
  have w : width {(c + d).site, c.site} = ‖d.site‖ := by simp [width_pair, dist_eq_norm_sub]
  have hw := norm_pos_iff.mpr h
  rw [wire_sale, ← w]
  apply ghz_hasSum P _ (w.symm ▸ hw)
  rw [w, KernelAPI.partition_full (div_pos hd' hw), neg_div, neg_neg]
  have hn := div_neg_of_neg_of_pos hd hw
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hn)
  simpa [mul_div_assoc, Real.exp_nat_mul] using hs

variable {P} in
lemma zsmul_has {x : Bell P D} {z : D} {p} (h : x.Has z p) (a : ℤ) :
    x.Has (a • z) p := by
  induction a using Int.induction_on with
  | zero => simpa using Has.zero
  | succ _ ih => rw [add_smul, one_smul]; exact ih.add h
  | pred _ ih => rw [sub_smul, one_smul]; exact ih.sub h

variable {P} in
lemma combo_has {x : Bell P D} {z : Y → D} {p}
    (c : Y → ℤ) (h : ∀ y, x.Has (z y) p) : x.Has (combo c z) p :=
  Has.sum _ _ fun y _ => zsmul_has (h y) _

/-- A joint list of linear taps costs no more than the separate lists. -/
lemma cost_join (r : Y → PairS) (a : I → PairS) (A : I → Y → ℤ)
    (b : J → PairS) (B : J → Y → ℤ) :
    cost P r (Sum.elim a b) (Sum.elim A B) ≤ cost P r a A + cost P r b B := by
  have h := incremental_cost r Empty.elim Empty.elim b B (tab P r a A) X
    (model_row P r a A) isEmptyElim (roots K K r)
  rw [cost_empty P, add_zero, model_addTaps, tab_price, tab_price] at h
  refine h.trans (add_le_add_right (cost_mono_reindex P ?_) _)
  rintro (e | j)
  · exact e.elim
  · exact ⟨j, rfl, rfl⟩

variable [WidthRules] [Price.ScoreRules] [KernelAPI]

lemma scalar_finite (c : PairS) (a : I → PairS) (ha : ∀ i, Below (a i) c) :
    scalar P c a < ⊤ := by
  classical
  induction h : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      rw [scalar_base P _ _ isEmptyElim]
      exact EReal.zero_lt_top
    | inr hI =>
      obtain ⟨i⟩ := hI
      have hi : scalar P c (fun _ : Unit => a i) < ⊤ := by
        rcases ha i with he | hlt
        · rw [scalar_base P _ _ (fun _ => he)]
          exact EReal.zero_lt_top
        · rw [show a i = c + (a i - c) by abel, wire P _ _ (sub_neg.mpr hlt)]
          exact EReal.coe_lt_top _
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have hrest := ih _ hlt (fun j : {j // j ≠ i} => a j) (fun j => ha j) rfl
      unfold scalar at hi hrest ⊢
      apply lt_of_le_of_lt _ (EReal.add_lt_top hi.ne hrest.ne)
      refine le_trans (cost_mono_reindex P ?_) (cost_join P _ _ _ _ _)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨.inl (), rfl, rfl⟩
      · exact ⟨.inr ⟨j, he⟩, rfl, rfl⟩

/-- Regularity guarantees finite cost. -/
lemma cost_finite {r : Y → PairS} {a : I → PairS} {A : I → Y → ℤ}
    (ha : Regular r a A) : cost P r a A < ⊤ := by
  let d (y) (i : {i // A i y ≠ 0}) := a i
  have hsum : ∑ y, scalar P (r y) (d y) < ⊤ :=
    Finset.sum_induction _ (· < ⊤) (fun _ _ hx hy => EReal.add_lt_top hx.ne hy.ne)
      EReal.zero_lt_top (fun y _ => scalar_finite P _ _ (fun i => ha _ _ i.prop))
  rw [← diagonal P] at hsum
  apply lt_of_le_of_lt _ hsum
  refine cost_mono P fun i => Has.sum _ _ fun y _ => ?_
  by_cases h : A i y = 0
  · rw [h, zero_smul]
    exact Has.zero
  · apply zsmul_has
    rw [← lin_coord y X]
    exact model_taps_of_mem ⟨⟨y, i, h⟩, rfl, rfl⟩

lemma exists_cost {r : Y → PairS} {a : I → PairS} {A : I → Y → ℤ}
    (ha : Regular r a A) : ∃ c : ℝ, cost P r a A = c :=
  ⟨_, (EReal.coe_toReal (cost_finite P ha).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (cost_nonneg P r a A)).ne').symm⟩

end OAI.NumberTheory.HeckeWeil.Prism.Insertion
