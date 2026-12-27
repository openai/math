module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.MatcherAPI
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Mask operations including sending active to prefix,
payload exchange between two masks, and color-class matching.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
noncomputable section
open Fintype (card)

variable {Ω α I J : Type}
variable {Γ : Info Ω} {c d e : ℕ}

/-- Population. -/
def pop [Fintype I] (m : I → Bool) := ∑ i, (m i).toNat

/-- Zero inactive entries. -/
def restrict (m x : I → Bool) := fun i ↦ m i && x i

/-- Inactive entries already zero. -/
def Canon (m x : I → Bool) : Prop := ∀ i, x i → m i

/-- Extend a word along a fixed injection. -/
def scatter (j : I ↪ J) (x : I → Bool) : J → Bool :=
  Function.extend j x (fun _ ↦ false)

@[simp] theorem scatter_at (j : I ↪ J) (x) (i) : scatter j x (j i) = x i :=
  j.injective.extend_apply ..

theorem scatter_out (j : I ↪ J) (x) {k} (h : k ∉ Set.range j) : scatter j x k = false :=
  Function.extend_apply' _ _ _ h

theorem wired_scatter (j : I ↪ J) : Wired (scatter j) := by
  rintro _ ⟨k,_,rfl,rfl⟩
  by_cases h : k ∈ Set.range j
  · obtain ⟨i,rfl⟩ := h
    exact .inl ⟨i,id,rfl,by ext; simp⟩
  · exact .inr ⟨false,fun x ↦ scatter_out j x h⟩

variable {m x : I → Bool}

theorem Canon.scatter (h : Canon m x) (j : I ↪ J) :
    Canon (scatter j m) (scatter j x) := by
  intro k
  by_cases hk : k ∈ Set.range j
  · obtain ⟨i,rfl⟩ := hk
    simpa using h i
  · simp [scatter_out _ _ hk]

@[simp] theorem canon_restrict (m x : I → Bool) : Canon m (restrict m x) := by
  simp [Canon,restrict]
  exact fun _ h _ ↦ h

theorem restrict_eq_iff : restrict m x = x ↔ Canon m x := by
  rw [funext_iff, Canon]
  exact forall_congr' fun i ↦ by unfold restrict; cases m i <;> cases x i <;> decide

/-- Extend from active bits. -/
theorem range_scatter (j : J ↪ I) (h : ∀ i, i ∈ Set.range j ↔ m i) :
    x ∈ Set.range (scatter j) ↔ Canon m x := by
  constructor
  · rintro ⟨y,rfl⟩ i b
    apply (h i).mp
    by_contra hi
    rw [scatter_out _ _ hi] at b
    cases b
  · intro can
    refine ⟨fun k ↦ x (j k), funext fun i ↦ ?_⟩
    by_cases hi : i ∈ Set.range j
    · obtain ⟨k,rfl⟩ := hi
      rw [scatter_at]
    · rw [scatter_out _ _ hi]
      cases e : x i
      · rfl
      · exact (hi ((h i).mpr (can i e))).elim

theorem scatter_injective (j : J ↪ I) : Function.Injective (scatter j) := by
  intro x y h
  funext k
  simpa using congrFun h (j k)

section

variable [Fintype I]

theorem pop_le (m : I → Bool) : pop m ≤ card I := by
  unfold pop
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    show (m i).toNat ≤ 1 from by cases m i <;> decide

theorem card_active (m : I → Bool) : card {i // m i} = pop m := by
  have t := Finset.sum_filter (s := Finset.univ) (fun i ↦ m i) (fun _ ↦ 1 : I → ℕ)
  simpa [Fintype.card_subtype, pop, Bool.toNat, Bool.cond_eq_ite] using t

theorem pop_prod [Fintype J] (m : I × J → Bool) :
    pop m = ∑ i, pop (fun j ↦ m (i,j)) :=
  Fintype.sum_prod_type _

theorem pop_equiv [Fintype J] (m : J → Bool) (e : I ≃ J) :
    pop (fun i ↦ m (e i)) = pop m :=
  e.sum_comp (fun j ↦ (m j).toNat)

@[simp] theorem pop_scatter [Fintype J] (j : I ↪ J) (m) :
    pop (scatter j m) = pop m := by
  refine (Fintype.sum_of_injective j j.injective _ _ ?_ ?_).symm
  · intro k hk; simp [scatter_out _ _ hk]
  · simp

end

variable {n : ℕ}

def initial (r : I ≃ Fin n) (k : ℕ) (i : I) : Bool :=
  decide ((r i).val < k)

@[simp] theorem initial_eq (r : I ≃ Fin n) (k i) :
    initial r k i = true ↔ (r i).val < k := by simp [initial]

theorem pop_initial [Fintype I] (r : I ≃ Fin n) {k : ℕ} (hk : k ≤ n) :
    pop (initial r k) = k := by
  rw [← card_active]
  let e : {i // initial r k i} ≃ Fin k :=
    { toFun i := ⟨(r i).val, (initial_eq ..).mp i.2⟩
      invFun j := ⟨r.symm (Fin.castLE hk j), by simp⟩
      left_inv i := Subtype.ext (r.symm_apply_apply i.val)
      right_inv j := Fin.ext (congrArg (@Fin.val n) (r.apply_symm_apply (Fin.castLE hk j))) }
  rw [Fintype.card_congr e, Fintype.card_fin]

section
variable [Fintype I]

/-- Packing permutation for a rank and mask. -/
def pack (r : I ≃ Fin n) (m : I → Bool) :=
  matchMasks m (initial r (pop m))

@[simp] theorem pack_twice (r : I ≃ Fin n) (m) (i : I) :
    pack r m (pack r m i) = i := matchMasks_apply_apply ..

theorem pack_spec (r : I ≃ Fin n) (m : I → Bool) (i : I) :
    m i = true ↔ (r (pack r m i)).val < pop m := by
  have l : pop m ≤ n :=
    (pop_le m).trans (by rw [Fintype.card_congr r,Fintype.card_fin])
  rw [matchMasks_spec _ _ (pop_initial r l).symm i]
  exact initial_eq ..

theorem pack_spec' (r : I ≃ Fin n) (m : I → Bool) (i : I) :
    m (pack r m i) = true ↔ (r i).val < pop m := by
  rw [pack_spec r, pack_twice]

/-- Transport a word between two mask conventions. -/
def shift (a b : I → Bool) (x : I → α) : I → α :=
  let r := Fintype.equivFin I
  fun i ↦ x (pack r a (pack r b i))

theorem shift_injective (a b : I → Bool) :
    Function.Injective (shift a b (α := α)) := by
  intro x y h
  funext i
  let r := Fintype.equivFin I
  simpa [shift,r] using congrFun h (pack r b (pack r a i))

theorem Canon.shift {a b : I → Bool} (h : Canon a x) (le : pop a ≤ pop b) :
    Canon b (shift a b x) := by
  intro i z
  exact (pack_spec (Fintype.equivFin I) b i).mpr
    (((pack_spec' ..).mp (h _ z)).trans_le le)

end

/-! Hardware costs. We state them with a common width for the
payloads, counts, etc., and use the following allowance. -/

def routeCost (n w : ℕ) : ℕ := (256+2*matchConst)*n*(w+1)

namespace Pay

variable [Fintype I] {m x : Ω → I → Bool}

theorem restrict (h : Pay Γ c m) (hx : Pay Γ d x) :
    Pay Γ (c+d+card I) (fun ω ↦ restrict (m ω) (x ω)) := by
  apply start
  buy a := h
  buy b := hx
  refine .finish (pi fun i ↦ (a.app i).and (b.app i)) (by simp [add_assoc])

theorem pop (h : Pay Γ c m) (w : ℕ) (cap : card I < 2^w) :
    Pay Γ (c+64*(w+1)*card I) (fun ω ↦ pop (m ω)) :=
  (h.map (u := fun x i ↦ (x i).toNat) (.pi fun i ↦ wiredToNat.comp (Wired.id.app i))).sum w
    (fun _ ↦ (pop_le _).trans_lt cap)

theorem initial {k : Ω → ℕ} (h : Pay Γ c k) (r : I ≃ Fin n) (w : ℕ)
    (cap : card I < 2^w) (low : ∀ ω, k ω < 2^w) :
    Pay Γ (c+card I*(64*(w+1))) (fun ω ↦ initial r (k ω)) := by
  apply start
  buy z := h
  rw [Fintype.card_congr r, Fintype.card_fin] at cap
  refine .finish (pi fun i ↦
    (const (r i).val).lt z w (fun _ ↦ (r i).isLt.trans cap) low) (by simp)

variable [View α] {m' : Ω → I → Bool} {y : Ω → I → α}

theorem matched (h : Pay Γ c m) (k : Pay Γ d m') (z : Pay Γ e y)
    {w : ℕ} (thin : Thin w α) (cap : card I < 2^w) :
    Pay Γ (c+d+e + 2*matchConst*card I*(w+1))
      (fun ω i ↦ y ω (matchMasks (m ω) (m' ω) i)) := by
  have l : (card I).log2 ≤ w := by
    rcases Nat.eq_zero_or_pos (card I) with hz|hz
    · simp [hz]
    exact ((Nat.log2_lt hz.ne').mpr cap).le
  refine ((h.pair (k.pair z)).honors
    (honors_matchMasks _ _ _ (thin.fits _))).mono ?_
  rw [← add_assoc c d e, show 2*matchConst*card I*(w+1) =
    matchConst * card I * (2*(w+1)) from by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem pack (h : Pay Γ c m) (r : I ≃ Fin n) (z : Pay Γ d y)
    {w : ℕ} (thin : Thin w α) (cap : card I < 2^w) :
    Pay Γ (c+d+routeCost (card I) w)
      (fun ω i ↦ y ω (pack r (m ω) i)) := by
  apply start
  buy t := h
  refine .finish (t.matched
    ((t.pop w cap).initial r w cap (fun _ ↦ (pop_le _).trans_lt cap)) z thin cap) ?_
  unfold routeCost; ring_nf; omega

theorem unpack (h : Pay Γ c m) (r : I ≃ Fin n)
    (z : Pay Γ d (fun ω i ↦ y ω (Layer.pack r (m ω) i)))
    {w : ℕ} (thin : Thin w α) (cap : card I < 2^w) :
    Pay Γ (c+d+routeCost (card I) w) y :=
  (h.pack r z thin cap).congr (by simp)

theorem shift (h : Pay Γ c m) (k : Pay Γ d m') (z : Pay Γ e y)
    {w : ℕ} (thin : Thin w α) (cap : card I < 2^w) :
    Pay Γ (c+d+e+2*routeCost (card I) w)
      (fun ω ↦ shift (m ω) (m' ω) (y ω)) :=
  (k.pack _ (h.pack _ z thin cap) thin cap).mono (by omega)

end Pay

/-! Color-class routing. -/

section
variable {C : Type} [DecidableEq C] [Fintype I]

def classMask (a : I → C) (k : C) (i : I) := decide (a i = k)

def SameColors (a b : I → C) := ∀ k, pop (classMask a k) = pop (classMask b k)

variable {a b : I → C}

theorem sameColors_of (σ : Equiv.Perm I) (h : ∀ i, a i = b (σ i)) :
    SameColors a b := by
  intro k
  conv => rhs; rw [← pop_equiv _ σ]
  congr 1
  funext i
  simp only [classMask,h]

def classMove (a b : I → C) (k : C) : Equiv.Perm I :=
  matchMasks (classMask a k) (classMask b k)

private theorem classMove_law (h : SameColors a b) (k i) :
    a i = k ↔ b (classMove a b k i) = k := by
  have e : classMask a k i = classMask b k (classMove a b k i) :=
    matchMasks_spec _ _ (h k) i
  simpa [classMask] using e

@[simp] theorem classMove_twice (a b : I → C) (k i) :
    classMove a b k (classMove a b k i) = i := matchMasks_apply_apply ..

def colorPerm (h : SameColors a b) : Equiv.Perm I where
  toFun i := classMove a b (a i) i
  invFun i := classMove a b (b i) i
  left_inv i := by dsimp only; rw [(classMove_law h (a i) i).mp rfl, classMove_twice]
  right_inv i := by
    have e : a (classMove a b (b i) i) = b i := (classMove_law h ..).mpr (by simp)
    dsimp only; rw [e,classMove_twice]

theorem colorPerm_key (h : SameColors a b) (i : I) :
    b (colorPerm h i) = a i :=
  (classMove_law h (a i) i).mp rfl

theorem colorPerm_symm_key (h : SameColors a b) (i : I) :
    a ((colorPerm h).symm i) = b i := by rw [← colorPerm_key h]; simp

namespace Pay

variable [Fintype C] [View C] [View α] {a b : Ω → I → C} {y : Ω → I → α}

private theorem colors_aux {j : Ω → I → C}
    (ha : Pay Γ 0 a) (hb : Pay Γ 0 b)
    (hj : Pay Γ 0 j) (hy : Pay Γ 0 y)
    {w : ℕ} (colors : Thin w C) (thin : Thin w α) (cap : card I < 2^w) :
    Pay Γ (card C * routeCost (card I) w)
      (fun ω i ↦ y ω (classMove (a ω) (b ω) (j ω i) i)) := by
  apply start
  buy moves := pi fun k : C ↦
    (pi fun i ↦ (ha.app i).eq (.const k) colors).matched
      (pi fun i ↦ (hb.app i).eq (.const k) colors) hy thin cap
  refine .finish (pi fun i ↦
    (hj.app i).fetch (.all fun k ↦ (moves.app k).app i) colors thin) ?_
  unfold routeCost; ring_nf; omega

theorem colors (ha : Pay Γ c a) (hb : Pay Γ d b)
    (bal : ∀ ω, SameColors (a ω) (b ω)) (hy : Pay Γ e y)
    {w : ℕ} (colors : Thin w C) (thin : Thin w α) (cap : card I < 2^w) :
    Pay Γ (c+d+e + card C * routeCost (card I) w)
      (fun ω i ↦ y ω (colorPerm (bal ω) i)) := by
  apply start
  buy u := ha
  buy v := hb
  buy z := hy
  exact .finish (colors_aux u v u z colors thin cap) (by omega)

theorem colorsBack (ha : Pay Γ c a) (hb : Pay Γ d b)
    (bal : ∀ ω, SameColors (a ω) (b ω)) (hy : Pay Γ e y)
    {w : ℕ} (colors : Thin w C) (thin : Thin w α) (cap : card I < 2^w) :
    Pay Γ (c+d+e + card C * routeCost (card I) w)
      (fun ω i ↦ y ω ((colorPerm (bal ω)).symm i)) := by
  apply start
  buy u := ha
  buy v := hb
  buy z := hy
  exact .finish (colors_aux u v v z colors thin cap) (by omega)

end Pay
end

/-! Group activity after packing. -/

theorem pop_initial_le [Fintype I] (r : I ≃ Fin n) (k : ℕ) :
    pop (initial r k) ≤ k := by
  rcases Nat.le_total k n with h|h
  · exact (pop_initial r h).le
  · exact (pop_le _).trans (by rwa [Fintype.card_congr r,Fintype.card_fin])

/-- Which blocks of d slots are active, for n blocks and k live slots.
We can activate the first empty block at exact multiples d. -/
def blocks (n d k : ℕ) (i : Fin n) := decide (d*i.val ≤ k)

theorem pop_blocks_mul (n d k : ℕ) : d*pop (blocks n d k) ≤ k+d := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp
  have eq : blocks n d k = initial (Equiv.refl _) (k/d+1) := by
    funext i
    unfold blocks initial
    simp [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd, mul_comm d]
  rw [eq]
  exact (Nat.mul_le_mul_left d (pop_initial_le ..)).trans (by
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _)

/-- In an inactive block, all slots come from inactive positions. -/
theorem pack_off (m : Fin n × Fin d → Bool)
    {i} (off : blocks n d (pop m) i = false) (j) :
    m (pack finProdFinEquiv m (i,j)) = false := by
  rw [← Bool.not_eq_true, pack_spec']
  change ¬ j.val + d*i.val < pop m
  simp [blocks] at off
  omega

namespace Pay

theorem blocks {k : Ω → ℕ} (h : Pay Γ c k) (n d w : ℕ)
    (cap : n*d < 2^w) (low : ∀ ω, k ω < 2^w) :
    Pay Γ (c+n*(64*(w+1))) (fun ω ↦ blocks n d (k ω)) := by
  apply start
  buy z := h
  rw [mul_comm n] at cap
  refine .finish (pi fun i ↦ (const (d*i.val)).le z w
    (fun _ ↦ (Nat.mul_le_mul_left d i.isLt.le).trans_lt cap) low) ?_
  simp

end Pay
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
