module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Order.Archimedean.Real.Basic


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Cue

open Finset

/-- A single coordinate: an entire integral halo of width H should still
be in the same R-block, allowing also for the partial block at the end.
No trimming needed at all if there is just one block. -/
@[expose] def interior (m R H : ℕ) (p : Fin m) : Prop :=
  m ≤ R ∨
    p.val / R * R + H ≤ p.val ∧
    p.val + H < min m ((p.val / R + 1) * R)

variable {m R H : ℕ}

private theorem card_bad (r : 0 < R)
    (s : Finset (Fin m)) (bad : ∀ p ∈ s, ¬interior m R H p) :
    s.card * R ≤ 4 * H * m := by
  rcases le_total m R with h|h
  · have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => bad p hp (.inl h)
    simp [hs]
  let stop (i : ℕ) := min m ((i+1)*R)
  let bands (i : ℕ) := Ico (i*R) (i*R+H) ∪ Ico (stop i-H) (stop i)
  let blocks := range (m/R+1)
  have subset : s.map Fin.valEmbedding ⊆ blocks.biUnion bands := by
    intro _ hp'
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hp'
    refine mem_biUnion.mpr ⟨p.val/R,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right p.isLt.le)), ?_⟩
    have hi : p.val < stop (p.val/R) := lt_min p.isLt (by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add r)
    by_cases hlo : p.val/R*R + H ≤ p.val
    · have : stop (p.val/R) ≤ p.val + H :=
        not_lt.mp fun h => bad p hp (.inr ⟨hlo, h⟩)
      exact mem_union_right _ (mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr this, hi⟩)
    · exact mem_union_left _ (mem_Ico.mpr ⟨Nat.div_mul_le_self _ _, lt_of_not_ge hlo⟩)
  have bound : s.card ≤ (m/R+1) * (2*H) := calc
    _ = (s.map Fin.valEmbedding).card := by simp
    _ ≤ ∑ i ∈ blocks, (bands i).card := (card_le_card subset).trans card_biUnion_le
    _ ≤ ∑ _i ∈ blocks, 2*H := by
      refine sum_le_sum fun i _ => (card_union_le ..).trans ?_
      rw [Nat.card_Ico, Nat.card_Ico]
      omega
    _ = _ := by simp [blocks]
  calc
    _ ≤ _ := Nat.mul_le_mul_right R bound
    _ = 2*H * (m/R*R + R) := by ring
    _ ≤ 2*H * (m + m) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) h)
    _ = _ := by ring

private theorem same_period (k : ℤ) (u v : ℝ)
    (hu : u ∈ Set.Ico 0 (m : ℝ)) (hv : v ∈ Set.Ico 0 (m : ℝ))
    (h : u - v = k * (m : ℝ)) : u = v := by
  rcases hu with ⟨hu0, hum⟩
  rcases hv with ⟨hv0, hvm⟩
  rcases lt_trichotomy 0 k with hk|hk|hk
  · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right this (hu0.trans hum.le)]
  · rw [← hk] at h; push_cast at h; linarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right this (hu0.trans hum.le)]

theorem interior.same {p : Fin m} (hp : interior m R H p) (l : Fin m) (k : ℤ)
    (close : |(l.val : ℝ) + k * m - p.val| ≤ H) :
    l.val / R = p.val / R := by
  rcases hp with h | ⟨lower, higher⟩
  · rw [Nat.div_eq_of_lt (l.isLt.trans_le h), Nat.div_eq_of_lt (p.isLt.trans_le h)]
  let i := p.val / R
  let u := (l.val : ℝ) + k * m
  have lo : (↑(i*R) : ℝ) ≤ u := by
    have : (↑(i*R) : ℝ) + H ≤ p.val := by exact_mod_cast lower
    exact le_trans (by linarith : (↑(i*R) : ℝ) ≤ p.val - H) (by
      dsimp [u]; linarith [(abs_le.mp close).1])
  have hi : u < min (m : ℝ) (↑((i+1)*R)) := by
    have : (p.val : ℝ) + H < min (m : ℝ) (↑((i+1)*R)) := by exact_mod_cast higher
    refine lt_of_le_of_lt ?_ this
    dsimp [u]; linarith [(abs_le.mp close).2]
  have e : u = l.val :=
    same_period (m := m) k _ _ ⟨le_trans (by positivity) lo, (lt_min_iff.mp hi).1⟩
      ⟨by positivity, by exact_mod_cast l.isLt⟩ (by unfold u; ring)
  rw [e] at lo hi
  exact Nat.div_eq_of_lt_le (by exact_mod_cast lo)
    (by exact_mod_cast (lt_min_iff.mp hi).2)

variable {ι : Type*}

@[expose] def block (R : ℕ) (l : ι → Fin m) : ι → ℕ :=
  fun i => (l i).val / R

private theorem trimmed_pixels [Fintype ι]
    (dim : Fintype.card ι = 2) (hm : 0 < m) (r : 0 < R)
    (b : (ι → ℕ) → Bool) (H : ℕ) :
    ∃ core : Bool → Finset (ι → Fin m),
      (1 : ℝ) - 8*H/R ≤
        (core false).card / (m : ℝ)^2 + (core true).card / (m : ℝ)^2 ∧
      ∀ η, ∀ l ∈ core η, b (block R l) ≠ η ∧ ∀ i, interior m R H (l i) := by
  classical
  let s := univ.filter (interior m R H)
  let t := Fintype.piFinset (fun _ : ι => s)
  let core (η) := t.filter (fun l => b (block R l) ≠ η)
  refine ⟨core, ?_, ?_⟩
  · have size : (core false).card + (core true).card = s.card^2 := by
      have both : core true = t.filter (fun l => ¬ b (block R l) ≠ false) := by
        refine filter_congr fun l _ => ?_
        cases b (block R l) <;> simp
      rw [both, card_filter_add_card_filter_not, Fintype.card_piFinset]
      simp [dim]
    have bad : ((sᶜ).card : ℝ) * R ≤ 4*H*m := by
      exact_mod_cast (card_bad (H := H) r (sᶜ) fun p hp h =>
        (mem_compl.mp hp) (mem_filter.mpr ⟨mem_univ _, h⟩))
    have bad' : ((sᶜ).card : ℝ) ≤ 4*H*m/R := (le_div_iff₀ (by positivity)).mpr bad
    have sum : (sᶜ).card + (s.card : ℝ) = m := by
      exact_mod_cast (card_compl_add_card s).trans (Fintype.card_fin m)
    have gap : (m : ℝ) - s.card ≤ 4*H*m/R := by linarith only [bad', sum]
    rw [← add_div, ← Nat.cast_add, size, Nat.cast_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    have sq := sq_nonneg ((m:ℝ)-s.card)
    have g := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg m)
    simp only [div_eq_mul_inv] at g ⊢
    linarith only [g, sq]
  · intro η l hl
    obtain ⟨hl, b⟩ := mem_filter.mp hl
    exact ⟨b, fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hl i)).2⟩

variable {T : Type*} [AddCommGroup T]
variable (roll : (ι → ℝ) →+ T)

private def Cell (l : ι → Fin m) (x : T) : Prop :=
  ∃ v, roll v = x ∧
    ∀ i, m * v i ∈ Set.Ico ((l i).val : ℝ) ((l i).val + 1)

variable (ker : ∀ v, roll v = 0 ↔ ∀ i, ∃ k : ℤ, v i = k)

include ker

private theorem cell_exists
    (onto : Function.Surjective roll) (hm : 0 < m) (x : T) : ∃ l, Cell (m := m) roll l x := by
  obtain ⟨v, hv⟩ := onto x
  let w (i) := Int.fract (v i)
  have ww : roll w = x := by
    rw [← hv, eq_comm, ← sub_eq_zero, ← map_sub, ker]
    intro i
    refine ⟨⌊v i⌋, ?_⟩
    change v i - (v i - (⌊v i⌋ : ℝ)) = _
    ring
  have nn (i) : 0 ≤ m * w i := mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg _)
  have lo (i) : ⌊m * w i⌋₊ < m := (Nat.floor_lt (nn i)).mpr
    (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _))
  exact ⟨fun i => ⟨_, lo i⟩, w, ww, fun i =>
    ⟨Nat.floor_le (nn i), Nat.lt_floor_add_one _⟩⟩

private theorem cell_unique {j l : ι → Fin m} {x : T}
    (hj : Cell roll j x) (hl : Cell roll l x) : j = l := by
  obtain ⟨u, hu, fu⟩ := hj
  obtain ⟨v, hv, fv⟩ := hl
  funext i
  obtain ⟨k, hk⟩ := (ker (u-v)).mp (by rw [map_sub, hu, hv, sub_self]) i
  change u i - v i = k at hk
  have aux {n : Fin m} {a : ℝ} (h : a ∈ Set.Ico (n.val : ℝ) (n.val + 1)) :
      a ∈ Set.Ico 0 (m : ℝ) :=
    ⟨le_trans (Nat.cast_nonneg _) h.1,
      h.2.trans_le (by exact_mod_cast (show n.val + 1 ≤ m from n.isLt))⟩
  have e := same_period k _ _ (aux (fu i)) (aux (fv i)) (by rw [← hk]; ring)
  apply Fin.ext
  rw [← Nat.floor_eq_on_Ico _ _ (fu i), ← Nat.floor_eq_on_Ico _ _ (fv i), e]

private theorem cell_shift (hm : 0 < m) (j l : ι → Fin m) :
    ∃ a : T, m • a = 0 ∧ ∀ x, Cell roll j x → Cell roll l (x+a) := by
  let d (i) := ((l i).val - ((j i).val : ℝ))/m
  have val (i) : m * d i = (l i).val - ((j i).val : ℝ) :=
    mul_div_cancel₀ _ (by positivity)
  refine ⟨roll d, ?_, ?_⟩
  · rw [← map_nsmul, ker]
    intro i
    refine ⟨((l i).val : ℤ) - (j i).val, ?_⟩
    rw [Pi.smul_apply, nsmul_eq_mul, val]
    norm_cast
  · rintro x ⟨v, hv, fv⟩
    refine ⟨v+d, by rw [map_add, hv], fun i => ?_⟩
    rw [Pi.add_apply, mul_add, val]
    constructor
    · linarith only [(fv i).1]
    · linarith only [(fv i).2]

variable [Fintype ι]

private theorem retain (dim : Fintype.card ι = 2)
    (onto : Function.Surjective roll) (hm : 0 < m)
    (z : T) (G : AddSubgroup T) [Fintype G]
    (sub : ∀ a : T, m • a = 0 → a ∈ G)
    (core : Finset (ι → Fin m)) :
    ∃ s : Finset G,
      (s.card : ℝ) = core.card / (m : ℝ)^2 * Fintype.card G ∧
      ∀ t ∈ s, ∃ l ∈ core, Cell roll l (z+t) := by
  classical
  let f (l : ι → Fin m) := univ.filter (fun t : G => Cell roll l (z+t))
  have mem (t : G) (l) : t ∈ f l ↔ Cell roll l (z+t) :=
    mem_filter_univ _
  have cmp (j l) : (f j).card ≤ (f l).card := by
    obtain ⟨a, ha, shift⟩ := cell_shift roll ker hm j l
    let e := Equiv.addRight (⟨a, sub _ ha⟩ : G)
    refine card_le_card_of_injOn e ?_ e.injective.injOn
    intro t ht
    apply (mem _ _).mpr
    change Cell roll l (z+(t+a))
    rw [← add_assoc]
    exact shift _ ((mem _ _).mp ht)
  let l₀ : ι → Fin m := fun _ => ⟨0, hm⟩
  let c := (f l₀).card
  have count (b : Finset (ι → Fin m)) : (b.biUnion f).card = b.card * c := by
    have eq (l) : (f l).card = c := (cmp l l₀).antisymm (cmp l₀ l)
    rw [card_biUnion]
    · simp [eq]
    · intro j _ l _ hne
      exact disjoint_left.mpr fun t hj hl => hne (cell_unique roll ker
        ((mem _ _).mp hj) ((mem _ _).mp hl))
  have full : univ.biUnion f = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨l, hl⟩ := cell_exists roll ker onto hm (z+t)
    exact mem_biUnion.mpr ⟨l, mem_univ _, (mem _ _).mpr hl⟩
  have total : Fintype.card G = m^2*c := by
    have n := count univ
    rwa [full, card_univ, card_univ, Fintype.card_fun, dim, Fintype.card_fin] at n
  refine ⟨core.biUnion f, ?_, ?_⟩
  · rw [count, total, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ← mul_assoc,
        div_mul_cancel₀ _ (by positivity)]
  · intro t ht
    obtain ⟨l, hl, h⟩ := mem_biUnion.mp ht
    exact ⟨l, hl, (mem _ _).mp h⟩

private theorem separate
    (rad : T → ℝ) (reach : ∀ x, ∃ v, roll v = x ∧ ‖v‖ ≤ rad x)
    (x y : T) (j l : ι → Fin m) (core : ∀ i, interior m R H (j i))
    (center : Cell roll j y)
    (pixel : ∃ u, roll u = x ∧ ∀ i, |m * u i - (l i).val| ≤ 4)
    (different : block R l ≠ block R j) :
    (H : ℝ) - 5 ≤ m * rad (x-y) := by
  by_contra! close
  obtain ⟨u, ux, hu⟩ := pixel
  obtain ⟨v, vy, hv⟩ := center
  obtain ⟨w, ww, hw⟩ := reach (x-y)
  apply different
  funext i
  obtain ⟨k, hk⟩ := (ker (w-u+v)).mp (by
    rw [map_add, map_sub, ww, ux, vy, sub_right_comm, sub_self, sub_add_cancel]) i
  change w i - u i + v i = k at hk
  apply (core i).same (l i) k
  have b₁ : |m * w i| ≤ m * rad (x-y) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i
    exact mul_le_mul_of_nonneg_left (this.trans hw) (Nat.cast_nonneg _)
  obtain ⟨lo, hi⟩ := hv i
  rw [← hk]
  apply abs_le.mpr
  constructor <;> linarith only [lo, hi, abs_le.mp b₁, close, abs_le.mp (hu i)]

/-- Stick with masks constant on R×R rectangles and the same across
translated grids. For any desired separation W/m, retain centers in
the opposite-mask rectangles, trimmed to stay that far away from all
the pixels in the mask, simultaneously for all translates with
bounded phases.

`f η` = fraction of centers retained to suppress at pixels of bit η.
The fractions are **exact and independent** of both the origin z of
the center grid and its spacing (only asking the group G to contain
the m-torsion). -/
theorem trim
    (dim : Fintype.card ι = 2)
    (rad : T → ℝ) (reach : ∀ x, ∃ v, roll v = x ∧ ‖v‖ ≤ rad x)
    (hm : 0 < m) (r : 0 < R) (b : (ι → ℕ) → Bool)
    (W : ℝ) (hW : 1 ≤ W) :
    ∃ f : Bool → ℝ, 1 - 56*W/R ≤ f false + f true ∧
      ∀ (η : Bool) (z : T) (G : AddSubgroup T) [Fintype G],
        (∀ a : T, m • a = 0 → a ∈ G) →
        ∃ s : Finset G, (s.card : ℝ) = f η * Fintype.card G ∧
          ∀ t ∈ s, ∀ (x : T) (l : ι → Fin m), b (block R l) = η →
            (∃ u, roll u = x ∧ ∀ i, |m * u i - (l i).val| ≤ 4) →
            W ≤ m * rad (x-(z+t)) := by
  let H := ⌈W + 5⌉₊
  obtain ⟨core, card, keep⟩ := trimmed_pixels dim hm r b H
  refine ⟨fun η => (core η).card / (m : ℝ)^2, ?_, ?_⟩
  · refine (sub_le_sub_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg R)) 1).trans card
    have hi : (H : ℝ) < W + 5 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  · intro η z G _ sub
    have onto : Function.Surjective roll := by
      intro x; obtain ⟨v, hv, _⟩ := reach x; exact ⟨_, hv⟩
    obtain ⟨s, sz, centers⟩ := retain roll ker dim onto hm z G sub (core η)
    refine ⟨s, sz, ?_⟩
    intro t ht x l bit pixel
    obtain ⟨j, hj, cell⟩ := centers t ht
    obtain ⟨other, int⟩ := keep η j hj
    have diff : block R l ≠ block R j :=
      fun e => other ((congrArg b e.symm).trans bit)
    exact (le_sub_iff_add_le.mpr (Nat.le_ceil (W+5))).trans
      (separate roll ker rad reach x _ j l int cell pixel diff)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Cue
