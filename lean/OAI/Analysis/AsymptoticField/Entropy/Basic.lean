module

public import OAI.Analysis.AsymptoticField.Entropy.Definition
public import OAI.Analysis.AsymptoticField.Saturation
public import OAI.Analysis.AsymptoticField.Array
import OAI.Analysis.MetricEntropy.Volumetric

/-!
# Entropy algebra

Closure properties of `FewBits`, `Decodes`, `LowBits`.
-/

open OAI.Analysis.MetricEntropy
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Entropy

variable [Scale] {d e : ℝ} {m : PoolCharge}

namespace FewBits

variable {B C : ℕ → Type*} {s : (i : ℕ) → Finset (B i)} {t : (i : ℕ) → Finset (C i)}

theorem mono (hs : FewBits d s m) (h : d ≤ e) : FewBits e s m :=
  Growth.mono_scalePower hs h

theorem empty : FewBits d (fun _ => ∅ : (i : ℕ) → Finset (B i)) m := by
  have hm : m.fee 0 = 0 := by cases m <;> simp [PoolCharge.fee]
  simp only [FewBits, Finset.card_empty, hm]
  exact Growth.zero

theorem singleton (b : ∀ i, B i) (hd : 0 ≤ d) : FewBits d (fun i => {b i}) m := by
  simp only [FewBits, Finset.card_singleton]
  exact Growth.mono_scalePower (scalePower_zero.symm ▸ Growth.const _) hd

omit [Scale] in
theorem norm_log (n : ℕ) :
    ‖Real.log (1 + n)‖ = Real.log (1 + n) :=
  Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem iff_exp : FewBits d s ↔ ∀ e : ℝ, d < e →
    Ev i, (1 : ℝ) + (s i).card ≤ Real.exp (scalePower e i) := by
  rw [FewBits, growth_iff_le_scalePower]
  have h (n : ℕ) : 0 < (1 : ℝ) + n := by positivity
  simp only [PoolCharge.fee, norm_log, Real.log_le_iff_le_exp (h _)]

theorem card_lt (hs : FewBits d s) (h : d < e) :
    Ev i, ((s i).card : ℝ) < Real.exp (scalePower e i) := by
  have h' := iff_exp.mp hs e h
  internal i
  exact (lt_add_of_pos_left _ zero_lt_one).trans_le h'

theorem of_card_le (hs : FewBits d s m) (h : Ev i, (t i).card ≤ (s i).card) :
    FewBits d t m := by
  refine Growth.mono hs ?_
  internal i
  cases m with
  | bits =>
    simp only [PoolCharge.fee, norm_log]
    exact Real.log_le_log (by positivity) (by gcongr)
  | count =>
    simpa only [PoolCharge.fee, Real.norm_natCast, Nat.cast_le]

theorem image [∀ i, DecidableEq (C i)] (hs : FewBits d s m) (f : ∀ i, B i → C i) :
    FewBits d (fun i => (s i).image (f i)) m :=
  hs.of_card_le (holds_of_all fun _ => Finset.card_image_le)

theorem combine {D : ℕ → Type*} {u : (i : ℕ) → Finset (D i)} (hs : FewBits d s)
    (ht : FewBits d t)
    (h : Ev i, 1 + (u i).card ≤ (1 + (s i).card) * (1 + (t i).card)) :
    FewBits d u := by
  refine Growth.add_bound hs ht ?_
  internal i
  simp only [PoolCharge.fee, norm_log]
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem product (hs : FewBits d s) (ht : FewBits d t) :
    FewBits d (fun i => s i ×ˢ t i) := by
  apply hs.combine ht
  internal i
  rw [Finset.card_product, add_mul, mul_add (s i).card, mul_one, one_mul]
  omega

theorem union [∀ i, DecidableEq (B i)] {s' : (i : ℕ) → Finset (B i)}
    (hs : FewBits d s m) (ht : FewBits d s' m) :
    FewBits d (fun i => s i ∪ s' i) m := by
  cases m with
  | bits =>
    apply hs.combine ht
    internal i
    rw [add_mul, mul_add (s i).card, mul_one, one_mul]
    have := Finset.card_union_le (s i) (s' i)
    omega
  | count =>
    refine Growth.add_bound hs ht ?_
    internal i
    simp only [PoolCharge.fee, Real.norm_natCast]
    exact_mod_cast Finset.card_union_le _ _

theorem closed (d : ℝ) : NClosed (fun s => FewBits (B := B) d s m) := by
  unfold FewBits
  ns_closed

theorem biUnion [∀ i, DecidableEq (B i)] {ι : Type*}
    {t : ι → (i : ℕ) → Finset (B i)} (h : ∀ j, FewBits d (t j) m) (s : Finset ι) :
    FewBits d (fun i => s.biUnion (fun j => t j i)) m := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.biUnion_empty]
    exact .empty
  | insert j s _ ih =>
    simp only [Finset.biUnion_insert]
    exact (h j).union ih

/-- Countably many internal pools of the same budget fit into one such pool. -/
theorem join {ι : Type*} [Countable ι] {t : ι → (i : ℕ) → Finset (B i)}
    (h : ∀ j, FewBits d (t j) m) :
    ∃ pool : (i : ℕ) → Finset (B i), FewBits d pool m ∧ ∀ j, Ev i, t j i ⊆ pool i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact ⟨_, empty, fun j => isEmptyElim j⟩
  | inr hne =>
    have hc (j : ι) :
        NClosed (fun pool => FewBits d pool m ∧ (Ev i, t j i ⊆ pool i)) :=
      (closed d).and (by ns_closed)
    obtain ⟨pool, hp⟩ := saturation_countable hc (fun s =>
      ⟨_, fun j hj => ⟨biUnion h s, holds_of_all fun i =>
        Finset.subset_biUnion_of_mem (fun k => t k i) hj⟩⟩)
    exact ⟨pool, (hp hne.some).1, fun j => (hp j).2⟩

end FewBits

namespace Decodes

variable {X Y : Type*} {B C : ℕ → Type*} {S S' : Set X} {T : Set Y}
  {R : X → (∀ i, B i) → Prop} {U : Y → (∀ i, C i) → Prop}

theorem mono (hs : Decodes d R S m) (h : d ≤ e) : Decodes e R S m := by
  obtain ⟨s, hs, hc⟩ := hs
  exact ⟨s, hs.mono h, hc⟩

theorem subset (hs : Decodes d R S m) (h : S' ⊆ S) : Decodes d R S' m := by
  obtain ⟨s, hs, hc⟩ := hs
  exact ⟨s, hs, fun x hx => hc x (h hx)⟩

theorem empty : Decodes d R ∅ m :=
  ⟨_, .empty, fun _ hx => hx.elim⟩

/-- Reuse the pool for a second problem, with an internal postprocessing. -/
theorem map (hs : Decodes d R S m) (f : ∀ i, B i → C i)
    (h : ∀ y ∈ T, ∃ x ∈ S, ∀ b, R x b → U y (fun i => f i (b i))) : Decodes d U T m := by
  classical
  obtain ⟨s, hs, hc⟩ := hs
  refine ⟨_, hs.image f, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := h y hy
  obtain ⟨b, hb, hxb⟩ := hc x hx
  refine ⟨_, ?_, hxy b hxb⟩
  internal i
  exact Finset.mem_image_of_mem _ hb

theorem prod (hs : Decodes d R S) (ht : Decodes d U T) :
    Decodes d (fun z (bc : ∀ i, B i × C i) =>
      R z.1 (fun i => (bc i).1) ∧ U z.2 (fun i => (bc i).2)) (S ×ˢ T) := by
  obtain ⟨s, hs, h⟩ := hs
  obtain ⟨t, ht, h'⟩ := ht
  refine ⟨_, hs.product ht, fun z hz => ?_⟩
  obtain ⟨b, hb, hxb⟩ := h _ hz.1
  obtain ⟨c, hc, hyc⟩ := h' _ hz.2
  refine ⟨fun i => (b i, c i), ?_, hxb, hyc⟩
  internal i
  exact Finset.mem_product.mpr ⟨hb, hc⟩

/-- Use a common pool for countably many decoding problems. -/
theorem join {ι : Type*} [Countable ι] {S : ι → Set X} {R : ι → X → (∀ i, B i) → Prop}
    (h : ∀ j, Decodes d (R j) (S j) m) :
    ∃ pool, FewBits d pool m ∧ ∀ j x, x ∈ S j → ∃ b, (Ev i, b i ∈ pool i) ∧ R j x b := by
  choose s hs hc using h
  obtain ⟨pool, hp, hp'⟩ := FewBits.join hs
  refine ⟨pool, hp, fun j x hx => ?_⟩
  obtain ⟨b, hb, hxb⟩ := hc j x hx
  refine ⟨b, ?_, hxb⟩
  have := hp' j
  internal i
  exact this hb

theorem iUnion {ι : Type*} [Countable ι] {S : ι → Set X}
    (h : ∀ j, Decodes d R (S j) m) : Decodes d R (⋃ j, S j) m := by
  obtain ⟨pool, hp, hc⟩ := join h
  exact ⟨pool, hp, fun x hx => (Set.mem_iUnion.mp hx).elim fun j => hc j x⟩

theorem union (hs : Decodes d R S m) (ht : Decodes d R S' m) : Decodes d R (S ∪ S') m := by
  rw [Set.union_eq_iUnion]
  exact iUnion (by rintro (_ | _); exact ht; exact hs)

/-- Decode a closed relation by decoding successive finite precisions. -/
theorem of_approx (p : ℕ → X → (∀ i, B i) → Prop)
    (hc : ∀ k x, NClosed (p k x)) (hm : Antitone p)
    (hlim : ∀ x ∈ S, ∀ b, (∀ k, p k x b) → R x b)
    (h : ∀ k, Decodes d (p k) S) : Decodes d R S := by
  obtain ⟨pool, hp, hcov⟩ := join h
  refine ⟨pool, hp, fun x hx => ?_⟩
  have hc' (k : ℕ) : NClosed (fun b => (Ev i, b i ∈ pool i) ∧ p k x b) :=
    (NClosed.ev _).and (hc k x)
  obtain ⟨b, hb⟩ := saturation_antitone hc'
    (fun _ _ h b hb => ⟨hb.1, hm h x b hb.2⟩) (fun k => hcov k x hx)
  exact ⟨b, (hb 0).1, hlim x hx b (fun k => (hb k).2)⟩

end Decodes

namespace LowBits

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  {S S' : Set X} {T : Set Y}

theorem decodes (hs : LowBits d S m) : Decodes d (fun x b => Represents b x) S m := hs

theorem mono (hs : LowBits d S m) (h : d ≤ e) : LowBits e S m := hs.decodes.mono h

theorem subset (hs : LowBits d S m) (h : S' ⊆ S) : LowBits d S' m := hs.decodes.subset h

theorem empty : LowBits d (∅ : Set X) m := Decodes.empty

theorem singleton (x : X) (hd : 0 ≤ d) : LowBits d ({x} : Set X) m := by
  refine ⟨_, FewBits.singleton (reprSeq x) hd, ?_⟩
  rintro _ rfl
  exact ⟨_, holds_of_all (fun _ => Finset.mem_singleton_self _), represents_reprSeq _⟩

theorem prod (hs : LowBits d S) (ht : LowBits d T) : LowBits d (S ×ˢ T) :=
  hs.decodes.prod ht.decodes

theorem union (hs : LowBits d S m) (ht : LowBits d S' m) : LowBits d (S ∪ S') m :=
  hs.decodes.union ht

theorem iUnion {ι : Type*} [Countable ι] {S : ι → Set X}
    (h : ∀ j, LowBits d (S j) m) : LowBits d (⋃ j, S j) m :=
  Decodes.iUnion h

theorem image {f : X → Y} (hs : LowBits d S m) (hf : NearlyInternalOn f S) :
    LowBits d (f '' S) m := by
  obtain ⟨g, hg⟩ := hf
  apply hs.decodes.map g
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, fun _ => hg hx⟩

theorem range {f : X → Y} (hs : LowBits d (Set.univ : Set X) m) (hf : NearlyInternal f) :
    LowBits d (Set.range f) m := by
  rw [← Set.image_univ]
  exact hs.image hf

theorem range_count {ι : ℕ → Type} [∀ i, Fintype (ι i)] {f : Ultra ι → X}
    (hf : NearlyInternal f) (h : (fun i => (Fintype.card (ι i) : ℝ)) ≼ scalePower d) :
    LowBits d (Set.range f) .count :=
  range ⟨fun _ => Finset.univ, h, fun x _ =>
    ⟨_, holds_of_all (fun _ => Finset.mem_univ _), represents_reprSeq x⟩⟩ hf

end LowBits

namespace LowBits

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Pool through each polynomial precision suffices. -/
theorem of_precision [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [ModelNorm X X₀]
    (h : ∀ a : ℝ, Decodes d (fun x b => (b - reprSeq x) ≼ scalePower a) S) : LowBits d S := by
  apply Decodes.of_approx (fun k x b => (b - reprSeq x) ≼ scalePower (-(k : ℝ))) _ _ _ (fun _ => h _)
  · ns_closed
  · intro k l hkl x b hx
    exact Growth.mono_scalePower hx (neg_le_neg (Nat.cast_le.mpr hkl))
  · intro x _ b hb
    apply (represents_reprSeq x).congr_rapid
    intro a
    obtain ⟨k, hk⟩ := exists_nat_gt (-a)
    exact (hb k).mono_scalePower (neg_le.mp hk.le)

/-- If through each precision `S` lies close to some low-entropy set, it has low entropy. -/
theorem of_approx [ModelVectorSpace X X₀] (h : ∀ a : ℝ, ∃ T, LowBits d T ∧
    ∀ x ∈ S, ∃ y ∈ T, ‖y - x‖ ≤ Real.exp a) : LowBits d S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  apply of_precision
  intro a
  obtain ⟨T, hT, hclose⟩ := h a
  apply hT.decodes.map (fun _ => id)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hclose x hx
  exact ⟨y, hy, fun b hb => (hb.sub (represents_reprSeq x)).norm_le_exp_iff.mp hyx⟩

theorem closure [ModelVectorSpace X X₀] (hs : LowBits d S) : LowBits d (closure S) := by
  refine of_approx fun a => ⟨S, hs, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx _ (Real.exp_pos a)
  exact ⟨y, hy, by rw [← dist_eq_norm, dist_comm]; exact hxy.le⟩

end LowBits

/-! ## Finite-dimensional entropy -/

namespace FewBits

/-- A pool whose size fits into `m` polynomial-range words. -/
theorem of_words {B : ℕ → Type*} {s : (i : ℕ) → Finset (B i)}
    {z : RepresentativeSequence ℝ} {m : RepresentativeSequence ℕ}
    (hd : 0 ≤ d) (hm : (fun i => (m i : ℝ)) ≼ scalePower d)
    (hz : PolyGrowth z) (hz1 : Ev i, 1 ≤ z i)
    (h : Ev i, ((s i).card : ℝ) ≤ z i ^ m i) : FewBits d s := by
  have h₁ : (fun _ : ℕ => Real.log 2) ≼ scalePower d :=
    Growth.mono_scalePower (scalePower_zero.symm ▸ Growth.const _) hd
  have h₂ := hm.mul_scalePower (hz.log hz1)
  rw [add_zero] at h₂
  refine (h₁.add h₂).mono ?_
  internal i
  simp only [PoolCharge.fee, norm_log]
  apply le_trans _ (le_abs_self _)
  change _ ≤ Real.log 2 + m i * Real.log (z i)
  rw [← Real.log_pow, ← Real.log_mul (by norm_num)
    (pow_pos (zero_lt_one.trans_le hz1) (m i)).ne']
  exact Real.log_le_log (by positivity)
    ((add_le_add (one_le_pow₀ hz1) h).trans_eq (two_mul _).symm)

end FewBits

open Module

theorem FewBits.exists_net {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    (hd : 0 ≤ d) (h : (fun i => (finrank ℝ (E i) : ℝ)) ≼ scalePower d) (a b : ℝ) :
    ∃ pool : (i : ℕ) → Finset (E i), FewBits d pool ∧
      ∀ i (x : E i), ‖x‖ ≤ scalePower a i → ∃ y ∈ pool i, ‖x - y‖ ≤ scalePower b i := by
  choose pool hcard _ hnet using fun i =>
    exists_norm_net (Set.univ : Set (E i)) (scalePower_pos a i).le (scalePower_pos b i)
  refine ⟨pool, FewBits.of_words hd h (z := fun i => 1 + 2 * scalePower (a - b) i) ?_ ?_ ?_,
    fun i x => hnet i x (Set.mem_univ _)⟩
  · exact (PolyGrowth.const 1).add ((PolyGrowth.const 2).mul (polyGrowth_scalePower _))
  · internal i
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (scalePower_pos _ _).le)
  · internal i
    rw [scalePower_sub, Pi.div_apply, ← mul_div_assoc]
    exact hcard i

/-- Polynomially many real coordinates of moderate size have low entropy,
uniformly over all choices of norm. -/
theorem LowBits.of_finrank {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [ModelNorm X X₀] [∀ i, FiniteDimensional ℝ (X₀ i)]
    (hd : 0 ≤ d) (h : (fun i => (finrank ℝ (X₀ i) : ℝ)) ≼ scalePower d) :
    LowBits d (Set.univ : Set X) := by
  apply of_precision
  intro b
  choose t ht hnet using fun k : ℕ => FewBits.exists_net hd h k b
  obtain ⟨pool, hp, hp'⟩ := FewBits.join ht
  refine ⟨pool, hp, fun x _ => ?_⟩
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp (represents_reprSeq x).poly
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have hex : Ev i, ∃ y ∈ pool i, ‖y - reprSeq x i‖ ≤ scalePower b i := by
    have := hp' k
    internal i
    obtain ⟨y, hy, hyx⟩ := hnet k i (reprSeq x i) (ha.trans (scalePower_mono hk.le _))
    exact ⟨y, this hy, (norm_sub_rev ..).trans_le hyx⟩
  nonstandard at hex
  obtain ⟨y, hy, hyx⟩ := hex
  exact ⟨y, hy, Growth.of_le_scalePower hyx⟩

/-! ## Quantization -/

namespace LowBits

/-- One may even round all representatives to a pool by a common internal map,
not just have some representative from the pool. -/
theorem quantizer {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] (hs : LowBits d S) :
    ∃ pool, FewBits d pool ∧ ∃ f : ∀ i, X₀ i → X₀ i, ∀ ⦃x z⦄, z ∈ S → Represents x z →
      (Ev i, f i (x i) ∈ pool i) ∧ Represents (fun i => f i (x i)) z := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  obtain ⟨pool, hp, h⟩ := hs
  obtain ⟨f, hf⟩ := NClosed.selection
    (R := fun x y => (Ev i, y i ∈ pool i) ∧ Rapid (y - x)) (by ns_closed)
  refine ⟨pool, hp, f, fun x z hz hx => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h z hz
  obtain ⟨hm, hr⟩ := hf x y ⟨hy, (hyz.eq_iff hx).mp rfl⟩
  exact ⟨hm, hx.congr_rapid hr⟩

end LowBits

end Entropy

end

end OAI.Analysis.AsymptoticField
