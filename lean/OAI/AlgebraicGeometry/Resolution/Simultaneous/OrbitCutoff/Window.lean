module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Tensor
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
import OAI.RingTheory.LogValuation.Localization
import Mathlib.RingTheory.Localization.Integer

/-!
# Uniform attainment on a fixed window

Induct on the list of letter slots. On the right tensor factor the
valuation for a shorter window dominates the input valuation via the
empty word. Testing marks through the degrees attaining the maxima
forces the two valuations to agree on them.

Now the cutoff for the next motion bounds its high-order coefficients
in terms of finitely many lower ones. Apply it to the right factors
of a tensor decomposition. The Gauss formula defines the valuation
for the extended window, and bounds on the finitely many lower
coefficients give a uniform bound on the degree attaining its value.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

open TensorProduct

universe u v

namespace Window

variable {k K ι X : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {σ : ι → FormalMotion A} {i : ι} {s : Set X} {m : X → LogValuation K Γ} {c : X → ι → Γ} {L : Set K}
  {W : List ι} {m₀ : LogValuation K Γ} {c₀ : ι → Γ}
  {ν₀ : LogValuation (RelativeTensor A) Γ} {B : RelativeTensor A → ℕ}

variable (σ W m₀ c₀ ν₀ B) in
/-- A window valuation with specified bounds for attainment. -/
structure HasBoundedAttainment : Prop where
  weightedValue_le (t) {w} : FitsWindow W w → weightedValue σ m₀ c₀ w t ≤ ν₀ t
  attains (t) : ∃ w, FitsWindow W w ∧ w.degree ≤ B t ∧ weightedValue σ m₀ c₀ w t = ν₀ t

lemma HasBoundedAttainment.isWindowMaximum (h : HasBoundedAttainment σ W m₀ c₀ ν₀ B) :
    IsWindowMaximum σ m₀ c₀ W ν₀ :=
  ⟨h.weightedValue_le, fun t => by
    obtain ⟨w, hw, -, heq⟩ := h.attains t
    exact ⟨w, hw, heq⟩⟩

lemma hasBoundedAttainment_nil :
    HasBoundedAttainment σ [] m₀ c₀ (m₀.comap (augmentation A).toRingHom) (fun _ => 0) := by
  have heq (t) : weightedValue σ m₀ c₀ .nil t = m₀.comap (augmentation A).toRingHom t := by
    simp [weightedValue, coeff_nil]
  exact ⟨fun t _ hw => by cases hw; exact (heq t).le,
    fun t => ⟨.nil, .nil, by simp, heq t⟩⟩

/-! ## The right factor -/

/-- On the right factor, the valuation extends to one on `K` which dominates
`m₀` on `A` and agrees with it on `L`. -/
def Compatible (L : Set K) (m₀ : LogValuation K Γ) (ν₀ : LogValuation (RelativeTensor A) Γ) :
    Prop :=
  ∃ v : LogValuation K Γ, m₀.LeOn A v ∧ Set.EqOn m₀ v L ∧
    ∀ a : A, ν₀ (1 ⊗ₜ[k] a) = v a

lemma HasBoundedAttainment.compatible [IsFractionRing A K] (h : HasBoundedAttainment σ W m₀ c₀ ν₀ B)
    (hL : L ⊆ (A : Set K)) {D : ℕ}
    (hD : ∀ a : A, (a : K) ∈ L → B (1 ⊗ₜ[k] a) ≤ D)
    (hp : RespectsMarks σ m₀ c₀ L D) : Compatible L m₀ ν₀ := by
  let vA : LogValuation A Γ := ν₀.comap Algebra.TensorProduct.includeRight.toRingHom
  have hle : m₀.comap (algebraMap A K) ≤ vA := by
    intro a
    have ha := h.weightedValue_le (1 ⊗ₜ[k] a) (fitsWindow_nil W)
    rw [weightedValue_tmul, Word.weightedValue_nil] at ha
    exact ha
  have := m₀.faithful_comap (algebraMap A K) Subtype.val_injective
  have := LogValuation.faithful_of_le hle
  let v := vA.extendFraction K
  have hm : m₀.LeOn A v :=
    LogValuation.leOn_iff_comap_le.mpr (by rwa [LogValuation.comap_extendFraction])
  have hv (a : A) : ν₀ (1 ⊗ₜ[k] a) = v a :=
    (vA.extendFraction_algebraMap K a).symm
  refine ⟨v, hm, ?_, hv⟩
  intro f hf
  let a : A := ⟨f, hL hf⟩
  refine (hm a.property).antisymm ?_
  obtain ⟨w, -, hw, heq⟩ := h.attains (1 ⊗ₜ[k] a)
  rw [← hv, ← heq, weightedValue_tmul]
  exact hp _ hf w (hw.trans (hD _ hf))

/-! ## A new letter -/

/-- Term value in the new slot, using the shorter window to value its coefficient. -/
noncomputable def slotValue (σ : ι → FormalMotion A) (i : ι) (c : Γ)
    (ν : LogValuation (RelativeTensor A) Γ) (t : RelativeTensor A) (j : ℕ) : WithBot Γ :=
  ν (taylorRight σ (.single i j) t) + ↑(j • c)

lemma sum_le_some {R : Type*} [CommRing R] (v : LogValuation R Γ) {I : Type*} {s : Finset I}
    (hs : s.Nonempty) (f : I → R) : ∃ i ∈ s, v (∑ j ∈ s, f j) ≤ v (f i) := by
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun j => v (f j)) hs
  exact ⟨i, hi, v.map_sum_le h⟩

lemma denominators [IsFractionRing A K] {I : Type*} [Finite I] (b : I → K) :
    ∃ d : A, (d : K) ≠ 0 ∧ ∃ e : I → A, ∀ i, (e i : K) = d * b i := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) b
  change ∀ i, ∃ a : A, (a : K) = ((d : A) : K) * b i at hd
  choose e he using hd
  refine ⟨d, ?_, e, he⟩
  exact_mod_cast nonZeroDivisors.ne_zero d.property

lemma taylorRight_relation {t : RelativeTensor A} {n N j : ℕ} {a : Fin n → K} {f : Fin n → A}
    (ht : t = ∑ l, a l ⊗ₜ[k] f l) (d : A) (e : Fin N → A)
    (h : ∀ l, d * ((σ i).taylor j (f l)) = ∑ r, (e r : K) * (σ i).taylor r.val (f l)) :
    (1 ⊗ₜ[k] d) * taylorRight σ (.single i j) t =
      ∑ r, (1 ⊗ₜ[k] e r) * taylorRight σ (.single i r.val) t := by
  simp only [ht, map_sum, taylorRight_tmul_single, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tmul_sum]
  congr 1
  apply Subtype.ext
  simpa using h l

/-- High terms are dominated by low terms, from a common coefficient relation
on the second factors appearing in the tensor. -/
lemma slotValue_le_of_cutoff [IsFractionRing A K] {t : RelativeTensor A} {n N j : ℕ} {a : Fin n → K}
    {f : Fin n → A}
    (ht : t = ∑ l, a l ⊗ₜ[k] f l) {v : LogValuation K Γ} (hv : ∀ g : A, ν₀ (1 ⊗ₜ[k] g) = v g)
    {c : Γ} {b : Fin (N + 1) → K} (hb : ∀ r, v (b r) + ↑(j • c) ≤ ↑(r.val • c))
    (h : ∀ l, (σ i).taylor j (f l) = ∑ r, b r * (σ i).taylor r.val (f l)) :
    ∃ r : Fin (N + 1), slotValue σ i c ν₀ t j ≤ slotValue σ i c ν₀ t r := by
  obtain ⟨d, hd, e, he⟩ := denominators (A := A) b
  obtain ⟨r, -, hr⟩ := sum_le_some ν₀ Finset.univ_nonempty
    (fun r => (1 ⊗ₜ[k] e r) * taylorRight σ (.single i r.val) t)
  rw [← taylorRight_relation (j := j) ht d e, ν₀.map_mul, ν₀.map_mul, hv, hv, he, v.map_mul,
    add_assoc, WithBot.add_le_add_iff_left (v.ne_bot hd)] at hr
  · refine ⟨r, (add_le_add hr le_rfl).trans ?_⟩
    rw [add_comm (v (b r)), add_assoc]
    exact add_le_add le_rfl (hb r)
  · intro l
    rw [h]
    simp only [he, Finset.mul_sum, mul_assoc]

/-- The letter certificate gives a uniform bound for attainment of the
one-variable Gauss value. -/
lemma exists_max_slotValue [IsFractionRing A K]
    (hcert : (σ i).HasCutoff s m (fun x => c x i) L) (t : RelativeTensor A) :
    ∃ N : ℕ, ∀ x ∈ s, ∀ ν : LogValuation (RelativeTensor A) Γ, Compatible L (m x) ν →
      ∃ r ≤ N, ∀ j, slotValue σ i (c x i) ν t j ≤ slotValue σ i (c x i) ν t r := by
  obtain ⟨n, a, f, ht⟩ := exists_sum_tmul_eq t
  obtain ⟨N, hN⟩ := hcert (fun l => f l) (fun l => (f l).property)
  refine ⟨N, ?_⟩
  rintro x hx ν ⟨v, hle, heq, hv⟩
  obtain ⟨r, hr⟩ := Finite.exists_max (fun j : Fin (N + 1) => slotValue σ i (c x i) ν t j)
  refine ⟨r, Nat.lt_succ_iff.mp r.isLt, fun j => ?_⟩
  rcases le_or_gt j N with hj | hj
  · exact hr ⟨j, Nat.lt_succ_iff.mpr hj⟩
  obtain ⟨b, hb, h⟩ := hN x hx v hle heq j hj
  obtain ⟨j', hj'⟩ := slotValue_le_of_cutoff ht hv hb h
  exact hj'.trans (hr j')

/-! ## One-variable Gauss formula -/

lemma gauss_mul {c : Γ} {F : RelativeTensor A → WithBot Γ}
    (hle : ∀ t j, slotValue σ i c ν₀ t j ≤ F t)
    (hatt : ∀ t, ∃ j, slotValue σ i c ν₀ t j = F t) (a b) :
    F (a * b) = F a + F b := by
  let g (p : ℕ × ℕ) := taylorRight σ (.single i p.1) a * taylorRight σ (.single i p.2) b
  have split (j r : ℕ) : ν₀ (g (j, r)) + ↑((j + r) • c) =
      slotValue σ i c ν₀ a j + slotValue σ i c ν₀ b r := by
    unfold g slotValue
    rw [ν₀.map_mul, add_smul, WithBot.coe_add]
    exact add_add_add_comm ..
  have conv (n : ℕ) : slotValue σ i c ν₀ (a * b) n =
      ν₀ (∑ p ∈ Finset.antidiagonal n, g p) + ↑(n • c) := by
    rw [slotValue, taylorRight_single_mul]
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn⟩ := hatt (a * b)
    have hne : (Finset.antidiagonal n).Nonempty := ⟨(n, 0), by simp⟩
    obtain ⟨⟨j, r⟩, hjr, h⟩ := sum_le_some ν₀ hne g
    obtain rfl : j + r = n := Finset.mem_antidiagonal.mp hjr
    rw [← hn, conv]
    exact (add_le_add h le_rfl).trans ((split j r).le.trans (add_le_add (hle ..) (hle ..)))
  · by_cases hbot : F a + F b = ⊥
    · rw [hbot]
      exact bot_le
    obtain ⟨ha, hb⟩ := WithBot.add_ne_bot.mp hbot
    -- Look at the sum of the two least maximizing indices.
    have lead (t) : ∃ j, slotValue σ i c ν₀ t j = F t ∧
        ∀ r < j, slotValue σ i c ν₀ t r < F t := by
      obtain ⟨j, hj, hmin⟩ :=
        wellFounded_lt.has_min {j | slotValue σ i c ν₀ t j = F t} (hatt t)
      exact ⟨j, hj, fun r hr => lt_of_le_of_ne (hle t r) (fun h => hmin r h hr)⟩
    obtain ⟨j, ej, hj⟩ := lead a
    obtain ⟨r, er, hr⟩ := lead b
    refine le_trans ?_ (hle _ (j + r))
    rw [conv, ν₀.map_sum_eq_of_lt (j := (j, r)) (by simp), split, ej, er]
    rintro ⟨u, v⟩ huv hne
    have e : u + v = j + r := Finset.mem_antidiagonal.mp huv
    apply (WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := (u + v) • c))).mp
    rw [split, e, split, ej, er]
    rcases show u < j ∨ v < r from by simp at hne; omega with hu | hv
    · exact lt_of_le_of_lt (add_le_add le_rfl (hle ..)) (WithBot.add_lt_add_right hb (hj u hu))
    · exact lt_of_le_of_lt (add_le_add (hle ..) le_rfl) (WithBot.add_lt_add_left ha (hr v hv))

lemma gauss {c : Γ} {r : RelativeTensor A → ℕ}
    (h : ∀ t j, slotValue σ i c ν₀ t j ≤ slotValue σ i c ν₀ t (r t)) :
    ∃ ν : LogValuation (RelativeTensor A) Γ, ∀ t, ν t = slotValue σ i c ν₀ t (r t) := by
  let F (t) := slotValue σ i c ν₀ t (r t)
  have mul : ∀ a b, F (a * b) = F a + F b :=
    gauss_mul h (fun t => ⟨r t, rfl⟩)
  refine ⟨{
    toFun := F
    map_zero' := by simp [F, slotValue]
    map_mul' := mul
    map_one' := ?_
    map_add' := fun a b => ?_
  }, fun _ => rfl⟩
  · have h1 : F 1 ≠ ⊥ := by
      refine ne_bot_of_le_ne_bot ?_ (h 1 0)
      simp [slotValue, taylorRight_nil]
    apply (WithBot.add_left_inj h1).mp
    rw [← mul, one_mul, add_zero]
  · refine le_trans ?_ (max_le_max (h a (r (a + b))) (h b (r (a + b))))
    simp only [F, slotValue, map_add, max_add_add_right]
    exact add_le_add (ν₀.map_add ..) le_rfl

/-! ## Window induction -/

lemma HasBoundedAttainment.cons (h : HasBoundedAttainment σ W m₀ c₀ ν₀ B)
    {r B' : RelativeTensor A → ℕ}
    (hr : ∀ t j, slotValue σ i (c₀ i) ν₀ t j ≤ slotValue σ i (c₀ i) ν₀ t (r t))
    (hB : ∀ t, B (taylorRight σ (.single i (r t)) t) + r t ≤ B' t) :
    ∃ ν, HasBoundedAttainment σ (i :: W) m₀ c₀ ν B' := by
  obtain ⟨ν, hν⟩ := gauss hr
  refine ⟨ν, ?_, ?_⟩
  · intro t _ hw
    cases hw with
    | post hv _ j =>
      rw [weightedValue_post, hν]
      exact le_trans (add_le_add (h.weightedValue_le _ hv) le_rfl) (hr t j)
  · intro t
    obtain ⟨v, hv, hd, he⟩ := h.attains (taylorRight σ (.single i (r t)) t)
    refine ⟨_, hv.post i (r t), ?_, ?_⟩
    · rw [Word.degree_post]
      exact (add_le_add hd le_rfl).trans (hB t)
    · rw [weightedValue_post, he, hν, slotValue]

lemma bounds [IsFractionRing A K] (hf : L.Finite) (hL : L ⊆ (A : Set K))
    (hc : ∀ i, (σ i).HasCutoff s m (fun x => c x i) L) (W : List ι) :
    ∃ D B, ∀ x ∈ s, RespectsMarks σ (m x) (c x) L D →
      ∃ ν, HasBoundedAttainment σ W (m x) (c x) ν B := by
  induction W with
  | nil => exact ⟨0, fun _ => 0, fun _ _ _ => ⟨_, hasBoundedAttainment_nil⟩⟩
  | cons i W ih =>
    obtain ⟨D, B, h⟩ := ih
    -- Extend the tests as far as needed for compatibility on marked values.
    obtain ⟨d, hd⟩ := ((hf.preimage Subtype.val_injective.injOn).image
      (fun a : A => B (1 ⊗ₜ[k] a))).bddAbove
    -- Uniform bound for the index in the new slot.
    choose N hN using exists_max_slotValue (hc i)
    let cost (t) (r) := B (taylorRight σ (.single i r) t) + r
    refine ⟨max D d, (fun t => (Finset.range (N t + 1)).sup (cost t)), fun x hx hp => ?_⟩
    obtain ⟨ν, hν⟩ := h x hx (hp.mono le_rfl (le_max_left ..))
    have hcompat := hν.compatible hL (fun a ha =>
      le_max_of_le_right (hd ⟨a, ha, rfl⟩)) hp
    choose r hr hmax using (fun t => hN t x hx ν hcompat)
    exact hν.cons hmax (fun t => Finset.le_sup (f := cost t)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hr t))))

end Window

/-- For each window, one degree of testing on the marks suffices for its maxima
to define a valuation. The attaining degree for each tensor is uniform in `x`. -/
public theorem exists_window_maximum {k K ι X : Type u} [Field k] [Field K] [Algebra k K]
    {A : Subalgebra k K} [IsFractionRing A K]
    {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (s : Set X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ)
    (c : X → ι → Γ) (L : Set K) (hf : L.Finite) (hL : L ⊆ (A : Set K))
    (hc : ∀ i, (σ i).HasCutoff s m (fun x => c x i) L) (W : List ι) :
    ∃ (D : ℕ) (ν : X → LogValuation (RelativeTensor A) Γ),
      (∀ x ∈ s, RespectsMarks σ (m x) (c x) L D → IsWindowMaximum σ (m x) (c x) W (ν x)) ∧
      ∀ t, ∃ B : ℕ, ∀ x ∈ s, RespectsMarks σ (m x) (c x) L D →
        ∃ w, FitsWindow W w ∧ w.degree ≤ B ∧ weightedValue σ (m x) (c x) w t = ν x t := by
  obtain ⟨D, B, h⟩ := Window.bounds hf hL hc W
  have hall (x) : ∃ ν, x ∈ s → RespectsMarks σ (m x) (c x) L D →
      Window.HasBoundedAttainment σ W (m x) (c x) ν B := by
    by_cases hx : x ∈ s ∧ RespectsMarks σ (m x) (c x) L D
    · exact (h x hx.1 hx.2).imp fun _ hv _ _ => hv
    exact ⟨(m x).comap (augmentation A).toRingHom, fun h1 h2 => (hx ⟨h1, h2⟩).elim⟩
  choose ν hν using hall
  exact ⟨D, ν, fun x hx hp => (hν x hx hp).isWindowMaximum,
    fun t => ⟨B t, fun x hx hp => (hν x hx hp).attains t⟩⟩

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
