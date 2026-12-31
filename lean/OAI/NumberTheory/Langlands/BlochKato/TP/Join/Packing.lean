module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Placement
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cell packing for spatial averaging

Upper-cost summation over grid placements with an explicit factor converging to volume.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open Finset Function Filter


private theorem slide (w v : ℕ → ℝ) (m d : ℕ) (c : ℝ)
    (h : ∀ k < m, w k ≤ v k)
    (hh : ∀ k, d+k < m → w (d+k) + v k ≤ v (d+k))
    (vle : ∀ k < m, v k ≤ c) (hc : 0 ≤ c) :
    ∑ k ∈ range m, w k ≤ d * c := by
  let f t := if d ≤ t then v (t-d) else 0
  have h₁ : ∑ k ∈ range m, w k + ∑ k ∈ range m, f k ≤ ∑ k ∈ range m, f (d+k) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    have hf : f (d+k) = v k := by simp [f]
    rw [hf]
    by_cases dk : d ≤ k
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le dk
      simpa [f] using hh t hk
    · simpa [f,dk] using h k hk
  have h₂ := sum_range_add f d m
  rw [add_comm d m, sum_range_add] at h₂
  have z : ∑ k ∈ range d, f k = 0 := by
    refine sum_eq_zero fun k hk => ite_eq_right (not_le.mpr (mem_range.mp hk))
  rw [z, zero_add] at h₂
  have h₃ : ∑ k ∈ range d, f (m+k) ≤ ∑ _ ∈ range d, c := by
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    dsimp [f]
    split
    · exact vle _ (by omega)
    · exact hc
  simp only [sum_const, card_range, nsmul_eq_mul] at h₃
  linarith

@[expose] public def padding (x : ℝ × ℝ) := max (x.1+x.2) 0

abbrev moved (N : ℕ) (x : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  x + (offset N k, -offset N k)

/-- One-variable restriction: additive up to the smaller interval, including reversed. -/
public structure Packed (N : ℕ) (f : ℝ × ℝ → ℝ) : Prop where
  nonneg : ∀ {x}, Fits N x → 0 ≤ f x
  dead : ∀ {x}, Fits N x → x.1 ≤ -x.2 → f x = 0
  cut : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c → c ≤ span N →
    f (b,-a)+f (c,-b) = f (c,-a)

private theorem prefix_le {N f} (h : Packed N f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ span N) :
    f (a,0) ≤ f (b,0) := by
  have eq := h.cut le_rfl ha hab hb
  rw [neg_zero] at eq
  rw [← eq]
  apply le_add_of_nonneg_right
  apply h.nonneg
  simpa [Fits] using And.intro (And.intro (ha.trans hab) hb) (And.intro ha (hab.trans hb))

private theorem slot {N f} (h : Packed N f) {x} (hx : Fits N x) (ne : -x.2 ≤ x.1) :
    f x + f (-x.2,0) = f (x.1,0) := by
  rw [add_comm]
  simpa using h.cut le_rfl hx.2.1 ne hx.1.2

private theorem packing1 {N f} (h : Packed N f) (x : ℝ × ℝ)
    (hN : 0 < N) (fits : ∀ k < N^3, Fits N (moved N x k)) :
    ∑ k : Fin (N^3), f (moved N x k) ≤
      (padding x * N + 1) * f (span N, 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (moved N x k))]
  let z := moved N x
  have b : 0 ≤ padding x * N :=
    mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have hc := h.nonneg (fits_total N)
  rcases le_total x.1 (-x.2) with dead | pos
  · have : ∑ k ∈ range (N^3), f (z k) = 0 := by
      refine sum_eq_zero fun k hk => h.dead (fits k (mem_range.mp hk)) ?_
      simp only [z, moved, Prod.fst_add, Prod.snd_add]
      linarith only [dead]
    exact le_trans this.le (mul_nonneg (add_nonneg b zero_le_one) hc)
  let d := ⌈padding x * N⌉₊
  have hfront (k) : -(z k).2 ≤ (z k).1 := by
    simp only [z, moved, Prod.fst_add, Prod.snd_add]
    linarith only [pos]
  refine le_trans (slide (fun k => f (z k)) (fun k => f ((z k).1,0)) _ d _ ?_ ?_ ?_ hc)
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one b).le hc)
  · intro k hk
    rw [← slot h (fits k hk) (hfront k)]
    apply le_add_of_nonneg_right
    apply h.nonneg
    simpa [Fits, span_nonneg] using (fits k hk).2
  · intro k hk
    rw [← slot h (fits _ hk) (hfront _)]
    apply add_le_add le_rfl
    refine prefix_le h (fits k (by omega)).1.1 ?_ (fits _ hk).2.2
    have hh : x.1+x.2 ≤ (d:ℝ) / N :=
      le_trans (le_max_left ..) ((le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr (Nat.le_ceil _))
    simp only [z, moved, Prod.fst_add, Prod.snd_add, offset, Nat.cast_add, add_div]
    linarith only [hh]
  · intro k hk
    exact prefix_le h (fits k hk).1.1 (fits k hk).1.2 le_rfl

private theorem shuffle {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (i : α) (f : (α → β) → ℝ) :
    ∑ k : α → β, ∑ j : β, f (update k i j) =
      (Fintype.card β : ℝ) * ∑ k : α → β, f k := by
  let sw : ((α → β) × β) → ((α → β) × β) := fun x =>
    (update x.1 i x.2, x.1 i)
  have hs : Involutive sw := by
    rintro ⟨k,j⟩
    simp [sw]
  have h := Fintype.sum_equiv hs.toPerm
    (fun x => f (update x.1 i x.2)) (fun x => f x.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using h

variable {μ : Type} [Fintype μ] [DecidableEq μ] {N : ℕ} {f : (μ → ℝ × ℝ) → ℝ}

/-- Coordinate packing criterion for a charge on boxes. -/
@[expose] public def Tiled (N : ℕ) (f : (μ → ℝ × ℝ) → ℝ) :=
  ∀ J, Inside N J → ∀ i, Packed N (fun x => f (update J i x))


private theorem totalBound (hN : 0 < N) (I : μ → ℝ × ℝ) (hf : Tiled N f)
    (fits : ∀ k, Inside N (locate N k I)) :
    ∑ k, f (locate N k I) ≤
      (∏ i, (padding (I i)*N + 1)) * f (total μ N) := by
  let w (i) := padding (I i)*N + 1
  have wn (i) : 0 ≤ w i := add_nonneg (mul_nonneg (le_max_right ..) (Nat.cast_nonneg _)) zero_le_one
  let box (s : Finset μ) (k : Placement μ N) i :=
    if i ∈ s then locate N k I i else (span N, 0)
  let c s := ∑ k, f (box s k)
  have step (i : μ) (s : Finset μ) (his : i ∉ s) :
      (N:ℝ)^3 * c (insert i s) ≤ w i * c s := by
    have local_sum (k : Placement μ N) :
        ∑ j, f (box (insert i s) (update k i j)) ≤ w i * f (box s k) := by
      have inside : Inside N (box s k) := by
        intro t
        dsimp [box]
        split
        · exact fits k t
        · exact fits_total _
      have hxy (t : ℕ) (ht : t < N^3) : Fits N (moved N (I i) t) :=
        fits (fun _ => ⟨t, ht⟩) i
      have h := packing1 (hf _ inside i) (I i) hN hxy
      have eq (j : Fin (N^3)) :
          update (box s k) i (moved N (I i) j) = box (insert i s) (update k i j) := by
        funext t
        by_cases ht : t = i
        · subst t
          simp [box, locate, shift, moved]
        · simp [box, locate, shift, ht]
      have eq' : update (box s k) i (span N,0) = box s k := by
        funext t
        by_cases ht : t = i
        · subst t; simp [box, his]
        · simp [ht]
      simpa only [eq,eq'] using h
    have hh := sum_le_sum (s := univ) (fun k _ => local_sum k)
    rw [shuffle i (fun k => f (box (insert i s) k)), ← mul_sum,
      Fintype.card_fin, Nat.cast_pow] at hh
    exact hh
  have ind (s : Finset μ) :
      ((N:ℝ)^3)^s.card * c s ≤ s.prod w * c ∅ := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s his ih =>
      rw [card_insert_of_notMem his, pow_succ, prod_insert his, mul_assoc, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left (step i s his) (by positivity)) ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih (wn _)
  have hu (k) : box univ k = locate N k I := by funext; simp [box]
  have hz (k) : box ∅ k = total μ N := by funext; simp [box,total]
  have h := ind univ
  simp only [c, hu, hz, sum_const, card_univ, Placement, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h
  rw [mul_left_comm (univ.prod w)] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- Spectator normalization: total interval volume divided by number of placements. -/
@[expose] public def divisor (μ : Type) (N : ℕ) : ℝ :=
  (span N/(N:ℝ)^3)^(Nat.card μ)

/-- Volume upper proxy at stage N. -/
@[expose] public def mold (N : ℕ) (I : μ → ℝ × ℝ) : ℝ :=
  ∏ i, (padding (I i) + (N:ℝ)⁻¹)*(1 + 2*(N:ℝ)⁻¹)

omit [DecidableEq μ] in
public theorem mold_limit (I : μ → ℝ × ℝ) :
    Tendsto (fun N => mold N I) atTop (nhds (∏ i, padding (I i))) := by
  have h : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  unfold mold
  refine tendsto_finsetProd _ (fun i _ => ?_)
  simpa using ((tendsto_const_nhds (x := padding (I i))).add h).mul
    ((tendsto_const_nhds (x := 1)).add (h.const_mul 2))

omit [DecidableEq μ] in
public theorem mold_nonneg (N : ℕ) (I : μ → ℝ × ℝ) : 0 ≤ mold N I :=
  prod_nonneg fun _ _ =>
    mul_nonneg (add_nonneg (le_max_right ..) (by positivity)) (by positivity)

public theorem divisor_pos (μ : Type) {N : ℕ} (hN : 0 < N) :
    0 < divisor μ N :=
  pow_pos (div_pos (span_pos hN) (by positivity)) _

public theorem Tiled.pack (hf : Tiled N f) (hN : 0 < N) (I : μ → ℝ × ℝ)
    (fits : ∀ k, Inside N (locate N k I)) :
    (∑ k, f (locate N k I)) * divisor μ N ≤ f (total μ N) * mold N I := by
  have h := totalBound hN I hf fits
  refine le_trans (mul_le_mul_of_nonneg_right h (divisor_pos _ hN).le) ?_
  rw [mul_comm _ (f _), mul_assoc]
  apply le_of_eq
  congr 1
  unfold divisor mold
  rw [Nat.card_eq_fintype_card, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold span
  field_simp

public theorem divisor_card (hN : 0 < N) :
    divisor μ N * Fintype.card (Placement μ N) = span N ^ Nat.card μ := by
  simp only [Placement, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    divisor, Nat.card_eq_fintype_card]
  rw [← mul_pow, div_mul_cancel₀]
  positivity

end OAI.NumberTheory.Langlands.BlochKato.TP.Join
