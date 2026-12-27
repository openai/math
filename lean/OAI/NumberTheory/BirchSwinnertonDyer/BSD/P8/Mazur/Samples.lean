module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Balls

/-!
# Trace presentation of the local field

The conjugate samples through level n span the nth local field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

variable (r s : K p)

/-- Conjugate at the *inverse* label. -/
def sample (n : ℕ) (b : Deck p n) : Sky p :=
  (dial p).seat n b⁻¹ (raw (dial p) r s n)

lemma raw_sub (n : ℕ) :
    raw (dial p) r s (n+1) - (dial p).ζ (n+1) =
      (p.val : K p)⁻¹ •
        (r • raw (dial p) r s n + s • raw (dial p) r s (n-1)) := by
  rw [raw_step, add_sub_cancel_left, Algebra.smul_def ((p.val : K p)⁻¹), map_inv₀, map_natCast, div_eq_inv_mul]

lemma raw_mem (n : ℕ) :
    raw (dial p) r s n ∈ level p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [raw_base]; exact (level p 0).algebraMap_mem _
    | succ n =>
      rw [← sub_add_cancel (raw (dial p) r s (n+1)) ((dial p).ζ (n+1)), raw_sub]
      apply add_mem _ (ζ_mem p _)
      apply (level p _).smul_mem
      apply add_mem
      · exact (level p _).smul_mem (level_mono p (by omega) (ih n (by omega)))
      · exact (level p _).smul_mem (level_mono p (by omega) (ih (n-1) (by omega)))

lemma raw_sub_mem (n : ℕ) :
    raw (dial p) r s (n+1) - (dial p).ζ (n+1) ∈ level p n := by
  rw [raw_sub]
  apply (level p n).smul_mem
  exact add_mem ((level p n).smul_mem (raw_mem r s _))
    ((level p n).smul_mem (level_mono p (Nat.sub_le n 1) (raw_mem r s _)))

lemma sample_mem (n : ℕ) (b : Deck p n) :
    sample r s n b ∈ level p n :=
  seat_mem _ (raw_mem r s n)

lemma sample_zero (b : Deck p 0) :
    sample r s 0 b = algebraMap _ _ (p.val / (p.val - r - s)) := by
  rw [sample, raw_base, AlgEquiv.commutes]

lemma auto_smul (g : Gal(Sky p/K p)) (c : K p) (x : Sky p) :
    g (c • x) = c • g x := g.toLinearMap.map_smul c x

lemma sample_next (n : ℕ) (d : Deck p (n+1)) :
    sample r s (n+1) d =
      (dial p).seat (n+1) d⁻¹ ((dial p).ζ (n+1)) +
      (p.val : K p)⁻¹ •
        (r • sample r s n (drop n d) +
          s • sample r s (n-1) (down (Nat.sub_le n 1) (drop n d))) := by
  rw [← sub_eq_iff_eq_add', sample, ← map_sub,
    ← seat_drop_inv n d (raw_sub_mem r s n), raw_sub]
  rw [auto_smul, map_add, auto_smul, auto_smul,
    sample, sample, ← map_inv (down (Nat.sub_le n 1)),
    seat_down _ _ (raw_mem r s _)]

lemma sample_one (d : Deck p 1) :
    sample r s 1 d =
      (dial p).seat 1 d⁻¹ ((dial p).ζ 1) +
        ((p.val : K p)⁻¹ * (r + s)) • sample r s 0 1 := by
  rw [sample_next r s 0, ← smul_smul, add_smul, sample_zero,
    sample_zero, sample_zero]

lemma sample_two (n : ℕ) (d : Deck p (n+1+1)) :
    sample r s (n+1+1) d =
      (dial p).seat (n+1+1) d⁻¹ ((dial p).ζ (n+1+1)) +
      (p.val : K p)⁻¹ •
        (r • sample r s (n+1) (drop (n+1) d) +
          s • sample r s n (drop n (drop (n+1) d))) :=
  sample_next r s (n+1) d

lemma sample_spin (n : ℕ) (b : Deck p n) (a : A p) :
    spin p a (sample r s n b) = sample r s n (b / reduce p n a) := by
  rw [← seat_reduce a (sample_mem r s n b), sample, sample, div_eq_mul_inv, mul_inv_rev,
    inv_inv, seat_mul _ _ (raw_mem r s n)]

lemma sample_pile (n : ℕ) (b : Deck p n) :
    sample r s n b ∈ pile r s :=
  (pile_le_iff r s _).mp (le_refl _) n (up n b⁻¹)

lemma pile_le {U : Submodule (Z p) (Sky p)} (h : ∀ n b, sample r s n b ∈ U) :
    pile r s ≤ U := by
  rw [pile_le_iff]
  intro n a
  have := h n (reduce p n a)⁻¹
  rwa [sample, inv_inv, seat_reduce a (raw_mem r s n)] at this

variable {r s}

lemma sample_span_level (hn : p.val - r - s ≠ 0) (n : ℕ) (U : Submodule (K p) (Sky p))
    (h : ∀ m ≤ n, ∀ b, sample r s m b ∈ U) :
    (level p n).toSubmodule ≤ U := by
  induction n with
  | zero =>
    rintro x (hx : x ∈ level p 0)
    rw [level_zero, IntermediateField.mem_bot] at hx
    obtain ⟨c,rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one]
    apply U.smul_mem
    have := h 0 le_rfl 1
    rwa [sample_zero, Algebra.algebraMap_eq_smul_one,
      U.smul_mem_iff (div_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero) hn)] at this
  | succ n ih =>
    apply level_step n U (ih (fun m hm => h m (by omega)))
    intro b
    have := h (n+1) le_rfl b⁻¹
    rw [sample_next, inv_inv] at this
    rwa [U.add_mem_iff_left (U.smul_mem _ (U.add_mem (U.smul_mem _ (h n (by omega) _))
      (U.smul_mem _ (h (n-1) (by omega) _))))] at this

lemma sample_ext (hn : p.val - r - s ≠ 0)
    {f g : Forms p} (h : ∀ n b, f (sample r s n b) = g (sample r s n b)) :
    f = g := by
  ext x
  obtain ⟨n,hx⟩ := level_exists x
  exact sample_span_level hn n (f.eqLocus g) (fun m _ b => h m b) hx

variable {V : Type} [AddCommGroup V] [Module (K p) V]

structure Compatible (r s : K p) (x : ∀ n, Deck p n → V) : Prop where
  first : ∑ b, x 1 b = (r + s - 1) • x 0 1
  next (n : ℕ) (b : Deck p (n+1)) :
    ∑ c with drop (n+1) c = b, x (n+1+1) c =
      r • x (n+1) b + s • x n (drop n b)

lemma compatible_sample (hn : p.val - r - s ≠ 0) :
    Compatible r s (sample r s) := by
  have hp : (p.val : K p) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  constructor
  · simp only [sample_one r s, sample_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, deck_size p 0, pow_zero, one_mul, fiber_ζ_one]
    simp only [Algebra.smul_def (R := K p), ← map_mul]
    rw [← map_nsmul, ← map_one (algebraMap (K p) (Sky p)), ← map_neg, ← map_add]
    congr 1
    rw [nsmul_eq_mul, Nat.cast_sub p.property.pos, Nat.cast_one]
    field_simp
    ring
  · intro n b
    simp only [sample_two r s n,
      Finset.sum_add_distrib, fiber_ζ, zero_add]
    let x := r • sample r s (n+1) b + s • sample r s n (drop n b)
    rw [Finset.sum_congr (g := fun _ => (p.val : K p)⁻¹ • x) rfl ?_,
      Finset.sum_const, fiber_card, ← Nat.cast_smul_eq_nsmul (K p),
      smul_smul, mul_inv_cancel₀ hp, one_smul]
    · intro c hc
      rw [(Finset.mem_filter.mp hc).2]

lemma Compatible.map {W : Type} [AddCommGroup W] [Module (K p) W]
    {x : ∀ n, Deck p n → V} (h : Compatible r s x)
    (f : V →ₗ[K p] W) :
    Compatible r s (fun n b => f (x n b)) := by
  constructor
  · rw [← map_sum, h.first, map_smul]
  · intro n b
    rw [← map_sum, h.next, map_add, map_smul, map_smul]

private lemma Compatible.fiber {x : ∀ n, Deck p n → V} (h : Compatible r s x)
    (n : ℕ) (b : Deck p n) (U : Submodule (K p) V)
    (hx : ∀ m ≤ n, ∀ a, x m a ∈ U) :
    ∑ d with drop n d = b, x (n+1) d ∈ U := by
  cases n with
  | zero =>
    have : Subsingleton (Deck p 0) := by
      unfold Deck; rw [pow_zero]; infer_instance
    rw [Finset.filter_true_of_mem (fun _ _ => Subsingleton.elim _ _), h.first]
    exact U.smul_mem _ (hx _ le_rfl _)
  | succ n =>
    rw [h.next]
    exact U.add_mem (U.smul_mem _ (hx _ le_rfl _)) (U.smul_mem _ (hx n (Nat.le_succ n) _))

/-- Cumulative spanning set; at a step keep all but one child of each fibre. -/
private lemma Compatible.pack {x : ∀ n, Deck p n → V} (h : Compatible r s x)
    (n : ℕ) :
    ∃ t : Finset V, t.card ≤ Fintype.card (Deck p n) ∧
      ∀ m ≤ n, ∀ a, x m a ∈ Submodule.span (K p) (t : Set V) := by
  classical
  induction n with
  | zero =>
    refine ⟨Finset.univ.image (x 0), Finset.card_image_le.trans_eq Finset.card_univ, ?_⟩
    intro m hm
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact fun a => Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  | succ n ih =>
    obtain ⟨t,ct,ht⟩ := ih
    let e (a : Deck p n) := reduce p (n+1) (up n a)
    have de : Function.LeftInverse (drop n) e :=
      fun _ => (down_reduce ..).trans (reduce_up ..)
    let u := Finset.univ \ Finset.univ.image e
    let v := u.image (x (n+1))
    let w := t ∪ v
    refine ⟨w,?_,?_⟩
    · apply (Finset.card_union_le ..).trans
      rw [add_comm]
      refine (Nat.add_le_add Finset.card_image_le ct).trans ?_
      rw [← Finset.card_univ, ← Finset.card_image_iff.mpr de.injective.injOn]
      exact ((Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)).trans
        Finset.card_univ).le
    let U := Submodule.span (K p) (w : Set V)
    have old (m : ℕ) (hm : m ≤ n) (a) : x m a ∈ U :=
      Submodule.span_mono (show (t : Set V) ⊆ w from Finset.subset_union_left)
        (ht m hm a)
    intro m hm
    obtain rfl | hm := eq_or_lt_of_le hm
    swap
    · exact old m (by omega)
    have keep (a) (ha : a ∉ Finset.univ.image e) : x (n+1) a ∈ U :=
      Submodule.subset_span (Finset.mem_union_right t (Finset.mem_image_of_mem _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩)))
    intro a
    by_cases ha : a ∈ Finset.univ.image e
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
      have tr := h.fiber n b U old
      have hb : e b ∈ Finset.univ.filter (fun d => drop n d = b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,de b⟩
      rw [← Finset.add_sum_erase _ _ hb] at tr
      refine (U.add_mem_iff_left ?_).mp tr
      refine U.sum_mem (fun d hd => keep d ?_)
      obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hd
      rintro he
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp he
      exact ne (congrArg e ((de c).symm.trans (Finset.mem_filter.mp hd).2))
    · exact keep a ha

private lemma Compatible.section_aux {x : ∀ n, Deck p n → V}
    (h : Compatible r s x) (hn : p.val - r - s ≠ 0)
    (proj : V →ₗ[K p] Sky p) (he : ∀ n b, proj (x n b) = sample r s n b) :
    ∃ f : Sky p →ₗ[K p] V, ∀ n b, f (sample r s n b) = x n b := by
  let G (n : ℕ) := Submodule.span (K p) {v | ∃ m ≤ n, ∃ b, x m b = v}
  have mono : Monotone G :=
    fun _ _ le => Submodule.span_mono (by rintro _ ⟨m,hm,b,rfl⟩; exact ⟨m,hm.trans le,b,rfl⟩)
  let S := ⨆ n, G n
  have ker : LinearMap.ker (proj.comp S.subtype) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨v,hv⟩ (hz : proj v = 0)
    apply Subtype.ext
    change v = 0
    obtain ⟨n,hnv⟩ := (Submodule.mem_iSup_of_directed G mono.directed_le).mp hv
    obtain ⟨t,ct,ht⟩ := h.pack n
    let U := Submodule.span (K p) (t : Set V)
    have le : G n ≤ U := Submodule.span_le.mpr (by rintro _ ⟨m,hm,b,rfl⟩; exact ht m hm b)
    have : Module.Finite (K p) U := Module.Finite.span_of_finite _ t.finite_toSet
    let f := proj.comp U.subtype
    have lt := Submodule.finrank_mono (sample_span_level hn n f.range
      (fun m hm b => ⟨⟨_,ht m hm b⟩,he m b⟩))
    change Module.finrank (K p) (level p n) ≤ _ at lt
    rw [finrank_level] at lt
    have k : LinearMap.ker f = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      have b : Module.finrank (K p) U ≤ t.card := finrank_span_finset_le_card t
      have := f.finrank_range_add_finrank_ker
      omega
    have : (⟨v,le hnv⟩ : U) ∈ LinearMap.ker f := hz
    rw [k,Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective _ ker
  refine ⟨S.subtype.comp f, fun n b => ?_⟩
  have hm : x n b ∈ S :=
    le_iSup G n (Submodule.subset_span ⟨n,le_rfl,b,rfl⟩)
  rw [← he]
  exact congrArg Subtype.val (DFunLike.congr_fun hf ⟨_,hm⟩)

lemma Compatible.takes {x : ∀ n, Deck p n → V}
    (h : Compatible r s x) (hn : p.val - r - s ≠ 0) :
    ∃ f : Sky p →ₗ[K p] V, ∀ n b, f (sample r s n b) = x n b := by
  have hc : Compatible r s (fun n b => (sample r s n b,x n b)) := by
    constructor
    · apply Prod.ext
      · rw [Prod.fst_sum]; exact (compatible_sample hn).first
      · rw [Prod.snd_sum]; exact h.first
    · intro n b
      apply Prod.ext
      · rw [Prod.fst_sum]; exact (compatible_sample hn).next n b
      · rw [Prod.snd_sum]; exact h.next n b
  obtain ⟨f,hf⟩ := hc.section_aux hn (LinearMap.fst ..) (fun _ _ => rfl)
  exact ⟨(LinearMap.snd ..).comp f, fun n b => congrArg Prod.snd (hf n b)⟩

lemma sample_whole {f : Forms p} (h : ∀ n b, Whole (f (sample r s n b))) :
    ∀ y ∈ pile r s, Whole (f y) := by
  let U := LinearMap.range (Algebra.linearMap (Z p) (K p))
  let V := U.comap (f.restrictScalars (Z p))
  exact fun _ hy => pile_le r s (U := V) h hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
