module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.ArchCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.WeightCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Cooling and bit combinations

Estimates for geometrically weighted sums, at any finite lengths.
Then binary-mask bounds imply bounds for arbitrary weights on
the same set (or table).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real Filter
variable {I : Type*}

namespace Ops

private theorem slow (u : I → ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ G : Grading u (fun _ => ℕ), ∀ i j, (G.deg i j : ℝ) ≤ δ * j := by
  let d (i : I) (j : ℕ) := ⌊δ * j⌋₊
  refine ⟨Grading.ofCode d ⟨fun _ => id, fun _ => Function.injective_id, ?_⟩, ?_⟩
  · refine Moderate.of_le' (f := fun x => (d x.1 x.2 + 1 : ℝ) / δ) ?_ ?_
    · refine Moderate.div_const (Moderate.add ?_ (.const _ _)) δ; growth_bound
    · intro x; dsimp
      rw [abs_of_nonneg (by positivity), le_div_iff₀ hd, mul_comm]
      exact (Nat.lt_floor_add_one _).le
  · exact fun i j => Nat.floor_le (by positivity)

variable {p : Nat.Primes} {O : Ops p} [O.Laws] [O.Complete]
  {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
  {X : ∀ i, ℕ → Matrix (a i) (b i) O.R}
  {u w : I → ℝ} {δ : ℝ}

/-- Losing geometrical weight prevents overhead from summing a huge
number of terms. -/
theorem Weight.cool (hd : 0 < δ)
    (h : O.Weight (fun z : I × ℕ => u z.1) (fun z => w z.1 - δ * z.2)
      (fun z => X z.1 z.2)) (s : I → Finset ℕ) :
    O.Weight u w (fun i => ∑ j ∈ s i, X i j) := by
  obtain ⟨G,hG⟩ := slow u hd
  have hg : P3.Vol.Weight G.param (G.decay w) (fun z => O.arrow (X z.1 z.2)) :=
    (((h.reindex (fun z : Sigma (fun _ : I => ℕ) => (z.1,z.2))).mono G.poly_base).of_le
      (fun z => sub_le_sub_left (hG z.1 _) _)).arrow
  have hs := (P3.Vol.Weight.subsum (F := fun i j => O.arrow (X i j)) G hg).reindex
    (fun i => ⟨i,s i⟩)
  exact Weight.of_arrow (hs.congr fun i => (map_sum ..).symm)

theorem Weight.ultra_cool {n : I → ℕ} (hd : 0 < δ)
    (h : O.Weight (fun z : I × ℕ => n z.1) (fun z => w z.1 - δ * z.2)
      (fun z => X z.1 z.2))
    (hx : O.Ultra (fun z : I × ℕ => n z.1) (fun z => X z.1 z.2))
    (hw : Poly (fun i => n i) w) (d : I → ℕ) :
    O.Ultra n (fun i => ∑ j ∈ Finset.range (d i), X i j) := by
  -- Uniform weight estimate for tails.
  let r (z : I × ℕ) := w z.1 - δ * z.2
  let N (z : I × ℕ) := n z.1
  let tail (z : I × ℕ) := ∑ j ∈ Finset.range (d z.1 - z.2), X z.1 (z.2 + j)
  have ht : O.Weight (fun z => N z) r tail := by
    refine Weight.cool (X := fun (z : I × ℕ) j => X z.1 (z.2+j)) hd ?_ (fun z => Finset.range (d z.1-z.2))
    refine (h.reindex (fun z : (I × ℕ) × ℕ => (z.1.1,z.1.2+z.2))).of_le ?_
    intro z; rw [Nat.cast_add,mul_add, ← sub_sub]
  obtain ⟨over,hp,hc⟩ := ht.negligible N (.refl _) (Moderate.refl _ |>.ell)
  have cost := hc _ (Eventually.of_forall (fun _ => le_rfl))
  intro k
  have hp' : Poly (fun z => N z) (fun z => (w z.1 + over z + 1 + (N z:ℝ)^k) / δ) := by
    have pw := hw.comp (Prod.fst (β := ℕ))
    change Poly (fun z => N z) _ at pw
    growth_bound
  obtain ⟨q,hq⟩ := hp'.eventually_lt_pow
    (tendsto_natCast_atTop_atTop.comp (tendsto_comap (f := N)))
  let z (i : I) := (i,n i ^ q)
  let head i := ∑ j ∈ Finset.range (min (d i) (n i ^ q)), X i j
  have hh : O.Ultra n head := by
    unfold head
    simp_rw [← Fin.sum_univ_eq_sum_range]
    refine Ultra.sum_fiber ?_ q (Eventually.of_forall (fun _ => by simp))
    exact hx.reindex (fun i : Σ i, Fin (min (d i) (n i ^ q)) => (i.1,i.2.val))
  have he i : ∑ j ∈ Finset.range (d i), X i j = head i + tail (z i) := by
    dsimp [head,tail,z]
    rcases le_total (d i) (n i ^ q) with hle | hle
    · simp [min_eq_left hle, Nat.sub_eq_zero_of_le hle]
    rw [min_eq_right hle, ← Finset.sum_range_add, Nat.add_sub_of_le hle]
  simp only [he]
  refine Achieves.add (hh (max k 0+1)) (Negligible.reindex cost z) ?_
  have tz : Tendsto z (comap n atTop) (comap N atTop) :=
    tendsto_comap_iff.mpr tendsto_comap
  filter_upwards [tz.eventually hq, event_pow_add n k 0] with i hqi hi
  constructor
  · rw [pow_zero] at hi; linarith
  · have hh' := (div_lt_iff₀ hd).mp (lt_of_abs_lt hqi)
    dsimp [r,z,N] at hh' ⊢
    rw [Nat.cast_pow]
    linarith

end Ops

namespace Swatch

/-- Sector colourings of a shape. -/
abbrev Cards (α K : Type*) := α → LocallyConstant ArchSector K

/-- Bit-valued sector colouring. -/
def Bit {α K : Type*} [Zero K] [One K] (x : Cards α K) : Prop :=
  ∀ a γ, x a γ = 0 ∨ x a γ = 1

abbrev Bits (α K : Type*) [Zero K] [One K] := {x : Cards α K // Bit x}

variable {α K : Type*} [CommRing K] (ρ : K →+* ℝ)

/-- Greedy sparse expansion. Coefficient bounds in ρ halve.
We don't use ordinary binary expansion since this must terminate.
-/
theorem sparse_aux (n : ℕ) (w : ℝ) (x : Cards α K)
    (s : Finset K) (hn : s.card ≤ n)
    (hr : ∀ a γ, x a γ = 0 ∨ x a γ ∈ s)
    (hb : ∀ k ∈ s, 0 ≤ ρ k ∧ ρ k ≤ exp w) :
    ∃ (d : ℕ) (c : ℕ → K) (f : ℕ → Bits α K),
      (∀ j, |ρ (c j)| ≤ exp (w - log 2 * j)) ∧
        x = ∑ i ∈ Finset.range d, c i • (f i).val := by
  classical
  induction n using Nat.strong_induction_on generalizing x s w with
  | h n ih =>
  by_cases hs : s.Nonempty
  case neg =>
    have hx : x = 0 := by
      ext a γ
      exact (hr a γ).resolve_right fun h => hs ⟨_,h⟩
    subst x
    exact ⟨0,0, fun _ => ⟨0,fun _ _ => .inl rfl⟩, fun _ => by simp [exp_nonneg], by simp⟩
  obtain ⟨m,hm,hmx⟩ := s.exists_max_image ρ hs
  let u := s.filter (fun k => ρ m / 2 ≤ ρ k)
  have mu : m ∈ u := Finset.mem_filter.mpr ⟨hm, by linarith [(hb _ hm).1]⟩
  obtain ⟨k,kU,hkn⟩ := u.exists_min_image ρ ⟨m,mu⟩
  obtain ⟨ks,hk⟩ := Finset.mem_filter.mp kU
  let flag (y : K) : K := if y ≠ 0 ∧ y ∈ u then 1 else 0
  let g y := y - k * flag y
  have g0 : g 0 = 0 := by simp [g,flag]
  have gk : g k = 0 := by by_cases e : k = 0 <;> simp [e,g,flag,kU]
  let b : Bits α K := ⟨fun a => (x a).map flag, fun a γ => by
    simp only [LocallyConstant.map_apply, Function.comp_apply, flag]; split <;> simp⟩
  let v := (s.erase k).image g
  have vn : v.card < n :=
    lt_of_le_of_lt Finset.card_image_le ((Finset.card_erase_lt_of_mem ks).trans_le hn)
  obtain ⟨d,c,f,hc,he⟩ := ih v.card vn (w-log 2) (x - k • b.val) v le_rfl (by
    intro a γ
    change g (x a γ) = 0 ∨ g (x a γ) ∈ v
    rcases hr a γ with h|h
    · exact .inl (h ▸ g0)
    by_cases e : x a γ = k
    · exact .inl (e ▸ gk)
    exact .inr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨e,h⟩))
    ) (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      replace hy := Finset.mem_of_mem_erase hy
      rw [exp_sub, exp_log (by norm_num : (0:ℝ)<2)]
      by_cases e : y = 0
      · rw [e,g0,map_zero]; exact ⟨le_rfl, by positivity⟩
      by_cases yu : y ∈ u
      · simp only [g,flag,e,Ne,not_false_eq_true,yu,and_self,↓reduceIte,mul_one,map_sub]
        exact ⟨by linarith [hkn _ yu], by linarith [hmx _ hy, (hb _ hm).2]⟩
      · simp [g,flag,yu]
        exact ⟨(hb _ hy).1, by
          have : ¬ ρ m / 2 ≤ ρ y := fun h => yu (Finset.mem_filter.mpr ⟨hy,h⟩)
          linarith [(hb _ hm).2]⟩)
  refine ⟨d+1, fun j => Nat.casesOn j k c, fun j => Nat.casesOn j b f, ?_, ?_⟩
  · rintro (_|j)
    · simpa [abs_of_nonneg (hb _ ks).1] using (hb _ ks).2
    · simpa only [Nat.cast_succ, mul_add, mul_one, ← sub_sub, sub_right_comm w _ (log 2)]
        using hc j
  · rw [Finset.sum_range_succ']
    change x = ∑ i ∈ Finset.range d, c i • (f i).val + k • b.val
    rw [← he,sub_add_cancel]

theorem sparse [Finite α] (w : ℝ) (x : Cards α K)
    (hb : ∀ a γ, 0 ≤ ρ (x a γ) ∧ ρ (x a γ) ≤ exp w) :
    ∃ (d : ℕ) (c : ℕ → K) (f : ℕ → Bits α K),
      (∀ j, |ρ (c j)| ≤ exp (w - log 2 * j)) ∧
        x = ∑ i ∈ Finset.range d, c i • (f i).val := by
  let hs : (⋃ a, Set.range (x a)).Finite :=
    Set.finite_iUnion (fun a => (x a).range_finite)
  refine sparse_aux ρ _ w x hs.toFinset le_rfl (fun a γ => .inr
    (hs.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨a,γ,rfl⟩))) ?_
  intro k hk
  obtain ⟨a,γ,rfl⟩ := Set.mem_iUnion.mp (hs.mem_toFinset.mp hk)
  exact hb a γ

def Le (x : Cards α K) (w : ℝ) : Prop :=
  ∀ a γ, 0 ≤ ρ (x a γ) ∧ ρ (x a γ) ≤ exp w

theorem split (x : Cards α K) (w : ℝ) (hb : ∀ a γ, |ρ (x a γ)| ≤ exp w) :
    ∃ y z, Le ρ y w ∧ Le ρ z w ∧ x = y - z := by
  let f (k : K) := if 0 ≤ ρ k then k else 0
  have h (k : K) (hk : |ρ k| ≤ exp w) :
      (0 ≤ ρ (f k) ∧ ρ (f k) ≤ exp w) ∧ (0 ≤ ρ (f k-k) ∧ ρ (f k-k) ≤ exp w) := by
    have := abs_le.mp hk
    unfold f
    rw [map_sub]
    split
    · constructor <;> constructor <;> linarith [exp_pos w]
    · rw [map_zero]
      constructor <;> constructor <;> linarith [exp_pos w]
  refine ⟨fun a => (x a).map f, _,
    fun a γ => (h _ (hb a γ)).1, ?_, (sub_sub_cancel _ _).symm⟩
  exact fun a γ => (h _ (hb a γ)).2

/-- Bit induction. -/
@[elab_as_elim]
theorem induction [Finite α] {P : Cards α K → Prop}
    (base : ∀ x, Bit x → P x) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (k : K) x, P x → P (k • x)) (x : Cards α K) : P x := by
  classical
  let hs : (⋃ a, Set.range (x a)).Finite :=
    Set.finite_iUnion (fun a => (x a).range_finite)
  let b (k : K) (a) := (x a).map (fun t => if t = k then (1:K) else 0)
  have e : ∑ k ∈ hs.toFinset, k • b k = x := by
    ext a γ
    rw [Finset.sum_apply]
    -- evaluation through add monoid morphism
    rw [show ∀ (s : Finset K) (f : K → LocallyConstant ArchSector K),
        (∑ k ∈ s, f k) γ = ∑ k ∈ s, f k γ from
      fun _ _ => map_sum (LocallyConstant.evalAddMonoidHom (Y := K) γ) _ _]
    change (∑ k ∈ hs.toFinset, k * (if x a γ = k then 1 else 0)) = x a γ
    have hm : x a γ ∈ hs.toFinset := hs.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨a,γ,rfl⟩)
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · intro k _ ne; simp [Ne.symm ne]
  rw [← e]
  refine Finset.sum_induction _ _ (fun _ _ => add _ _) (base _ (fun _ _ => .inl rfl))
    (fun k _ => smul _ _ (base _ ?_))
  intro a γ
  simp only [b, LocallyConstant.map_apply, Function.comp_apply]; split <;> simp

section

variable {p : Nat.Primes} {O : Ops p} [O.Laws] [O.Complete]
  {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
  {A : I → Type*} [∀ i, Finite (A i)]
  (F : ∀ i, Cards (A i) K →+ Matrix (a i) (b i) O.R)
  (lin : ∀ i k x, F i (k • x) = ρ k • F i x)
  {x : ∀ i, Cards (A i) K}
  {u w : I → ℝ}
  {n : I → ℕ}

local notation "B" => Σ i, Bits (A i) K

include lin

private theorem weight_le (hx : ∀ i, Le ρ (x i) (w i))
    (ht : O.Tame (fun j : B => u j.1) (fun j => F j.1 j.2.val)) :
    O.Weight u w (fun i => F i (x i)) := by
  choose d c f hc he using fun i => sparse ρ _ _ (hx i)
  have lt : 0 < log 2 := log_pos (by norm_num)
  simp_rw [he, map_sum, lin]
  refine Ops.Weight.cool lt ?_ _
  exact ((ht.reindex (fun z : I × ℕ => ⟨z.1, f z.1 z.2⟩)).smul
    (fun z => hc z.1 z.2)).of_le fun _ => (add_zero _).le

private theorem ultra_le (hx : ∀ i, Le ρ (x i) (w i))
    (ht : O.Tame (fun j : B => n j.1) (fun j => F j.1 j.2.val))
    (hz : O.Ultra (fun j : B => n j.1) (fun j => F j.1 j.2.val))
    (hw : Poly (fun i => n i) w) :
    O.Ultra n (fun i => F i (x i)) := by
  choose d c f hc he using fun i => sparse ρ _ _ (hx i)
  have lt : 0 < log 2 := log_pos (by norm_num)
  simp_rw [he, map_sum, lin]
  refine Ops.Weight.ultra_cool lt ?_ ?_ hw _
  · exact ((ht.reindex (fun z : I × ℕ => ⟨z.1, f z.1 z.2⟩)).smul
      (fun z => hc z.1 z.2)).of_le fun _ => (add_zero _).le
  · refine (hz.reindex (fun z : I × ℕ => ⟨z.1, f z.1 z.2⟩)).rsmul ?_
    obtain ⟨k,hk⟩ := (hw.comp (Prod.fst (β := ℕ))).eventually_lt_pow
      (tendsto_natCast_atTop_atTop.comp (tendsto_comap (f := fun z : I × ℕ => n z.1)))
    refine ⟨k, ?_⟩
    filter_upwards [hk] with z h
    exact (hc z.1 z.2).trans (exp_le_exp.mpr
      ((sub_le_self _ (by positivity)).trans (lt_of_abs_lt h).le))

/-- Bit tameness controls arbitrary sector colourings, tracking log
radius of input. No uniform bound needed on the number of colours or size of A. -/
theorem weight (hx : ∀ i a γ, |ρ (x i a γ)| ≤ exp (w i))
    (ht : O.Tame (fun j : B => u j.1) (fun j => F j.1 j.2.val)) :
    O.Weight u w (fun i => F i (x i)) := by
  choose y z hy hz he using fun i => split ρ _ _ (hx i)
  simp_rw [he,map_sub]
  exact (weight_le ρ F lin hy ht).sub (weight_le ρ F lin hz ht)

/-- If in addition bit masks are ultra-small, that estimate lifts
to arbitrary sector colourings with polynomial log size. -/
theorem ultra (hx : ∀ i a γ, |ρ (x i a γ)| ≤ exp (w i))
    (ht : O.Tame (fun j : B => n j.1) (fun j => F j.1 j.2.val))
    (hz : O.Ultra (fun j : B => n j.1) (fun j => F j.1 j.2.val))
    (hw : Poly (fun i => n i) w) :
    O.Ultra n (fun i => F i (x i)) := by
  choose y z hy hk he using fun i => split ρ _ _ (hx i)
  simp_rw [he,map_sub]
  exact (ultra_le ρ F lin hy ht hz hw).sub (ultra_le ρ F lin hk ht hz hw)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Swatch
