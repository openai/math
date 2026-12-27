module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Interface

/-!
# Selection and offsets

If there are at most C orbits and at least C+1 marks, pigeonhole:
each mark must have some sufficiently successful orbit, hence one orbit
is sufficiently successful for two marks. The marks are spaced by
a torsion step ρ: from separation (j-i)ρ we recover the target τ
by a bounded multiple.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

open MeasureTheory

variable {X : Surface} {P : Projection X} {F : Level} {p : Nat.Primes}
  {d k m C : ℕ} {b : Batch X d} {x : Fin m → Above p → X.Pt} {H : ℝ}

def BatchControl (P : Projection X) (C : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ b : Batch X d, b.Regular P →
    b.roots.Finite ∧ b.roots.ncard ≤ C * d^X.g ∧
    ∀ H : ℝ, (d : ℝ) ≤ H → (∀ i, Small H (b.f i)) →
      (d : ℝ) * (∑ᶠ y : b.roots, X.ht y) ≤ C * (d : ℝ)^X.g * H

lemma avg_prob {Ω Y : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {R : Set Y} (hR : R.Finite) (E : Y → Set Ω)
    {n : ℕ} (hn : ∀ u, n ≤ Set.ncard {y ∈ R | u ∈ E y})
    {a : ℝ} (ha : R.ncard * a < n) :
    ∃ y ∈ R, a ≤ μ.real (E y) := by
  classical
  by_contra! h
  let T := hR.toFinset
  let S y := toMeasurable μ (E y)
  have hS y : MeasurableSet (S y) := measurableSet_toMeasurable ..
  let f y := (S y).indicator (fun _ => (1 : ℝ))
  have hf y : Integrable (f y) μ := (integrable_const 1).indicator (hS y)
  have hlo u : (n : ℝ) ≤ ∑ y ∈ T, f y u := by
    have he : {y ∈ R | u ∈ E y} ⊆ (↑(T.filter (u ∈ S ·)) : Set Y) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨hR.mem_toFinset.mpr hy.1, subset_toMeasurable μ _ hy.2⟩
    have hc := (hn u).trans (Set.ncard_le_ncard he)
    simp only [f, Set.indicator, Finset.sum_boole]
    rw [Set.ncard_coe_finset] at hc
    exact_mod_cast hc
  apply ha.not_ge
  calc
    (n : ℝ) = ∫ _ : Ω, (n : ℝ) ∂μ := by simp
    _ ≤ ∫ u, ∑ y ∈ T, f y u ∂μ :=
      integral_mono (integrable_const _) (integrable_finsetSum _ (fun y _ => hf y)) hlo
    _ ≤ ∑ _ ∈ T, a := by
      rw [integral_finsetSum _ (fun y _ => hf y)]
      apply Finset.sum_le_sum
      intro y hy
      dsimp [f]
      rw [integral_indicator (hS y), setIntegral_const]
      simpa [S,measureReal_def] using (h y (hR.mem_toFinset.mp hy)).le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, R.ncard_eq_toFinset_card hR]

lemma overlap {Y : Type} {R : Set Y} (hR : R.Finite) {S : Fin m → Set Y}
    (hS : ∀ i, S i ⊆ R)
    {n : ℕ} (hs : ∀ i, n ≤ (S i).ncard) (h : R.ncard < m * n) :
    ∃ i j, i < j ∧ ∃ y, y ∈ S i ∧ y ∈ S j := by
  classical
  have hf i := hR.subset (hS i)
  let T i := (hf i).toFinset
  by_contra! he
  have hd (i j) (hij : i < j) : Disjoint (T i) (T j) :=
    Finset.disjoint_left.mpr fun y hy hz =>
      he i j hij y ((hf i).mem_toFinset.mp hy) ((hf j).mem_toFinset.mp hz)
  apply h.not_ge
  calc
    _ = ∑ _ : Fin m, n := by simp
    _ ≤ ∑ i, (T i).card := Finset.sum_le_sum fun i _ =>
      (hs i).trans_eq ((S i).ncard_eq_toFinset_card (hf i))
    _ = (Finset.univ.biUnion T).card := by
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h|h
      · exact hd i j h
      · exact (hd j i h).symm
    _ ≤ R.ncard := by
      rw [R.ncard_eq_toFinset_card hR]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ y hy =>
        hR.mem_toFinset.mpr (hS i ((hf i).mem_toFinset.mp hy)))

lemma height_root (hd : 0 < d) (hb : Harvest F x b k H P)
    (hc : BatchControl P C)
    {H'} (hle : H ≤ H') (hl : (d : ℝ) ≤ H')
    {y} (hy : y ∈ b.roots) :
    d * X.ht y ≤ C * H' := by
  obtain ⟨hf,_,hbound⟩ := hc d hd b hb.regular
  let T := {z ∈ b.roots | X.ht z = X.ht y}
  have hT : T ⊆ b.roots := fun _ h => h.1
  have ht := hf.subset hT
  have hcard : d^X.g ≤ T.ncard :=
    hb.orbit hT ht ⟨y,hy,rfl⟩ fun σ hσ z hz =>
      ⟨Batch.act_mem_roots hz.1 hb.based hσ, (X.ht_act ..).trans hz.2⟩
  have hlo : (d : ℝ)^X.g * X.ht y ≤ ∑ᶠ z : b.roots, X.ht z := by
    have := hf.fintype
    calc
      _ ≤ T.ncard * X.ht y :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (X.ht_nonneg _)
      _ = ∑ z ∈ ht.toFinset, X.ht z := by
        rw [T.ncard_eq_toFinset_card ht, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun _ hz => (ht.mem_toFinset.mp hz).2.symm
      _ ≤ ∑ z ∈ hf.toFinset, X.ht z :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hz => hf.mem_toFinset.mpr (hT (ht.mem_toFinset.mp hz))) fun _ _ _ => X.ht_nonneg _
      _ = _ := by rw [finsum_eq_sum_of_fintype]; exact Finset.sum_subtype _ (fun _ => hf.mem_toFinset) _
  apply (mul_le_mul_iff_right₀ (show 0 < (d : ℝ)^X.g by positivity)).mp
  rw [mul_left_comm, ← mul_assoc _ _ H', mul_comm _ (C : ℝ)]
  exact (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)).trans
    (hbound H' hl fun i => (hb.small i).mono hle)

def success (x : Above p → X.Pt) (y : X.Pt) :=
  (Above.μ p).real {u | X.Close u (radius p) (x u) y}

lemma success_act (he : Equivariant F x) (i : Fin m)
    (σ : Gal X.K) (hσ : σ.val ∈ Gal F) (y) :
    success (x i) (X.act σ y) = success (x i) y := by
  rw [success, success, measureReal_def, measureReal_def, ← measure_preimage_smul _ σ.val]
  apply congrArg (fun S => ((Above.μ p) S).toReal)
  ext u
  change X.Close (σ.val • u : Above p) _ _ _ ↔ X.Close _ _ _ _
  rw [he σ hσ, Surface.close_act]

lemma pick_pair (hd : 0 < d) (hb : Harvest F x b k H P)
    (he : Equivariant F x) (hc : BatchControl P C) (hm : C < m)
    {a : ℝ} (ha : 0 ≤ a)
    (h : (C : ℝ) * (d : ℝ)^X.g * a < (k : ℝ)^X.g) :
    ∃ i j, i < j ∧ ∃ y ∈ b.roots, a ≤ success (x i) y ∧ a ≤ success (x j) y := by
  obtain ⟨hf,hcard,_⟩ := hc d hd b hb.regular
  let S (i : Fin m) := {y ∈ b.roots | a ≤ success (x i) y}
  have hS i : S i ⊆ b.roots := fun _ h => h.1
  have hs i : d^X.g ≤ (S i).ncard := by
    apply hb.orbit (hS i) (hf.subset (hS i))
    · have h' : (b.roots.ncard : ℝ) * a < ((k^X.g : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ha) h
      exact avg_prob (Above.μ p) hf (fun y => {u | X.Close u (radius p) (x i u) y})
        (hb.rich hf i) h'
    · exact fun σ hσ y hy => ⟨Batch.act_mem_roots hy.1 hb.based hσ,
        (success_act he i σ hσ y).symm ▸ hy.2⟩
  obtain ⟨i,j,hij,y,h₁,h₂⟩ := overlap hf hS hs
    (hcard.trans_lt ((Nat.mul_lt_mul_right (pow_pos hd _)).mpr hm))
  exact ⟨i,j,hij,y,h₁.1,h₁.2,h₂.2⟩

/-- Choose enough extra dyadic torsion for offsets. -/
def Steps (X : Surface) (m w : ℕ) : Prop :=
  ∀ (D : ℕ), (∃ n : ℕ, D = 2^n) → ∀ τ : X.Pt, D • τ = 0 →
    ∃ ρ : X.Pt, ((2^w * D : ℕ) • ρ = 0) ∧ m.factorial • ρ = τ

lemma steps (X : Surface) (m : ℕ) : ∃ w, Steps X m w := by
  obtain ⟨w,r,hr,h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_pos m).ne'
  refine ⟨w,fun D hD τ hτ => ?_⟩
  have hc : r.Coprime D := by
    obtain ⟨n,rfl⟩ := hD
    exact hr.coprime_two_right.pow_right n
  obtain ⟨a,b,he⟩ := hc.isCoprime
  obtain ⟨ρ,hρ⟩ : ∃ ρ : X.Pt, (2^w : ℕ) • ρ = a • τ :=
    GS.surjective_nsmul X.A.toGS (algebraMap X.K Qbar) (2^w) (a • τ)
  refine ⟨ρ,?_,?_⟩
  · rw [mul_comm, mul_smul, hρ, smul_comm, hτ, smul_zero]
  · have hz : (a * (r:ℤ) + b * D) • τ = τ := by rw [he, one_smul]
    rw [add_smul, mul_smul b, natCast_zsmul, hτ, smul_zero, add_zero,
      mul_comm a, mul_smul, natCast_zsmul] at hz
    rw [h, mul_comm, mul_smul, hρ]
    exact hz

variable {ρ τ : X.Pt}

def marks (m : ℕ) (ρ : X.Pt) (z : Above p → X.Pt)
    (i : Fin m) (u : Above p) :=
  z u + i.val • ρ

variable {i j : Fin m} {u : Above p} {z : Above p → X.Pt}

lemma recover (hij : i < j) (h : m.factorial • ρ = τ) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ m.factorial ∧ r • (j.val • ρ - i.val • ρ) = τ := by
  have hp : 0 < j.val-i.val := Nat.sub_pos_of_lt hij
  obtain ⟨r,hr⟩ := Nat.dvd_factorial hp (by omega : j.val-i.val ≤ m)
  rw [hr, mul_comm, mul_smul, sub_nsmul _ (show i.val ≤ j.val from hij.le), ← sub_eq_add_neg] at h
  have hrp : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ Nat.factorial_pos m)
  exact ⟨r,hrp,hr.symm ▸ Nat.le_mul_of_pos_left _ hp,h⟩

lemma marks_separate (good : X.Good p)
    {N : ℕ} (hp : ¬ p.val ∣ N) (ht : N • ρ = 0)
    (h : m.factorial • ρ = τ) (hne : τ ≠ 0)
    (hij : i ≠ j) {r : ℝ} (hr : r < 1) :
    ¬ X.Close u r (marks m ρ z i u) (marks m ρ z j u) := by
  intro hc
  have he (i : Fin m) : N • marks m ρ z i u = N • z u := by
    rw [marks, smul_add, smul_comm N i.val, ht, smul_zero, add_zero]
  have he' := good.tors_eq hp hr hc ((he i).trans (he j).symm)
  have he'' : i.val • ρ = j.val • ρ := add_left_cancel he'
  apply hne
  rcases lt_or_gt_of_ne hij with hij|hij
  · obtain ⟨_,_,_,he⟩ := recover hij h
    rw [← he, he'', sub_self, smul_zero]
  · obtain ⟨_,_,_,he⟩ := recover hij h
    rw [← he, he'', sub_self, smul_zero]

def SwitchPoint (m : ℕ) (z : Above p → X.Pt) (τ : X.Pt) (a T : ℝ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ r ≤ m.factorial ∧
    ∃ y : X.Pt, X.ht y ≤ T ∧
      a ≤ (Above.μ p).real {u | X.Close u (radius p) y (r • z u)} ∧
      a ≤ (Above.μ p).real {u | X.Close u (radius p) y (r • z u + τ)}

lemma deliver (good : X.Good p)
    (hd : 0 < d) (hb : Harvest F (marks m ρ z) b k H P)
    (he : Equivariant F (marks m ρ z)) (hc : BatchControl P C) (hm : C < m)
    {a H' T : ℝ} (ha : 0 ≤ a)
    (hr : (C : ℝ) * (d : ℝ)^X.g * a < (k : ℝ)^X.g)
    (hle : H ≤ H') (hl : (d : ℝ) ≤ H')
    (hT : (m.factorial : ℝ)^2 * (2 * (C * H')) ≤ d * T)
    (ht : X.ht ρ = 0) (h : m.factorial • ρ = τ) :
    SwitchPoint m z τ a T := by
  obtain ⟨i,j,hij,y,hy,h₁,h₂⟩ := pick_pair hd hb he hc hm ha hr
  obtain ⟨r,hrp,hrle,hr⟩ := recover hij h
  refine ⟨r,hrp,hrle,r • (y - i.val • ρ),?_,?_,?_⟩
  · have hlo := X.ht_add_le y (-(i.val • ρ))
    rw [X.ht_neg, X.ht_nsmul, ht, mul_zero, add_zero, ← sub_eq_add_neg] at hlo
    rw [X.ht_nsmul, ← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hd), mul_left_comm]
    apply le_trans _ hT
    refine mul_le_mul (by gcongr) ?_ (mul_nonneg (by positivity) (X.ht_nonneg _))
      (by positivity)
    apply (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg d)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (height_root hd hb hc hle hl hy) (by norm_num)
  · apply h₁.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro u (hu : X.Close _ _ _ _)
    have := good.sub hu.symm (.refl (i.val • ρ) hu.nonneg)
    rw [marks, add_sub_cancel_right] at this
    exact good.nsmul r this
  · apply h₂.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro u (hu : X.Close _ _ _ _)
    have := good.nsmul r (good.sub hu.symm (.refl (i.val • ρ) hu.nonneg))
    rw [marks, add_sub_assoc, smul_add, hr] at this
    exact this

end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
