module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import Mathlib.Data.Set.Card


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- A family of finite sets with cardinality bounded by a polynomial. -/
structure PolyCount {I A : Type*} (u : I → ℝ) (s : I → Set A) : Prop where
  fin : ∀ i, (s i).Finite
  poly : Poly u (fun i => (s i).ncard)

namespace PolyCount

variable {I A B : Type*} {u : I → ℝ} {s : I → Set A} {t : I → Set B}

theorem reindex (h : PolyCount u s) {J : Type*} {v : J → ℝ}
    (f : J → I) (hf : Poly v (fun j => u (f j))) :
    PolyCount v (fun j => s (f j)) :=
  ⟨fun _ => h.fin _, hf.trans (h.poly.comp f)⟩

theorem of_injOn (h : PolyCount u t)
    (f : A → B) (hm : ∀ i, Set.MapsTo f (s i) (t i))
    (hi : ∀ i, Set.InjOn f (s i)) :
    PolyCount u s :=
  ⟨fun i => (h.fin i).of_injOn (hm i) (hi i), h.poly.of_le (fun i => by
    simpa using Set.ncard_le_ncard_of_injOn f (fun _ hx => hm i hx) (hi i) (h.fin i))⟩

theorem subset {s' : I → Set A} (h : PolyCount u s) (hs : ∀ i, s' i ⊆ s i) :
    PolyCount u s' :=
  h.of_injOn id hs (fun _ => Function.injective_id.injOn)

theorem image (h : PolyCount u s) (f : A → B) :
    PolyCount u (fun i => f '' (s i)) :=
  ⟨fun i => (h.fin i).image _, h.poly.of_le (fun i => by
    simpa using Set.ncard_image_le (f := f) (h.fin i))⟩

theorem union {s' : I → Set A} (h : PolyCount u s) (k : PolyCount u s') :
    PolyCount u (fun i => s i ∪ s' i) :=
  ⟨fun i => (h.fin i).union (k.fin i), (h.poly.add k.poly).of_le' (fun i => by
    rw [abs_of_nonneg (by positivity : 0 ≤ ((s i ∪ s' i).ncard : ℝ))]
    exact_mod_cast Set.ncard_union_le (s i) (s' i))⟩

theorem prod (h : PolyCount u s) (k : PolyCount u t) :
    PolyCount u (fun i => s i ×ˢ t i) :=
  ⟨fun i => (h.fin i).prod (k.fin i), (h.poly.mul k.poly).congr fun _ => by
    simp [Set.ncard_prod]⟩

theorem finite [Finite A] (u : I → ℝ) (s : I → Set A) :
    PolyCount u s :=
  have : PolyCount u (fun _ => (Set.univ : Set A)) :=
    ⟨fun _ => Set.finite_univ, Poly.const u _⟩
  this.subset (fun _ => Set.subset_univ _)

end PolyCount

/-- An index list, with polynomially many entries through each depth. -/
structure RList where
  ι : Type
  d : ι → ℕ
  count : PolyCount (fun n : ℕ => n) (fun n => {i | d i ≤ n})

namespace RList

instance : CoeSort RList Type := ⟨ι⟩

instance (X : RList) : Countable X := by
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion fun n => (X.count.fin n).countable).mono
  intro i _
  exact Set.mem_iUnion_of_mem (X.d i) (le_refl _ : X.d i ≤ _)

variable (X Y : RList)

/-- Depth used for the decay of rapid operators. -/
def r (i : X) : ℕ := Nat.sqrt (X.d i)

theorem r_le (i : X) : X.r i ≤ X.d i := Nat.sqrt_le_self _

theorem lt_sq_r (i : X) : X.d i < (X.r i + 1) ^ 2 := Nat.lt_succ_sqrt' _

theorem count_r :
    PolyCount (fun n : ℕ => n) (fun n => {i | X.r i ≤ n}) := by
  have hp : Poly (fun n : ℕ => n) (fun n => (((n + 1) ^ 2 : ℕ) : ℝ)) := by
    push_cast
    exact ((Poly.refl _).add (Poly.const _ 1)).pow 2
  apply (X.count.reindex (fun n => (n + 1) ^ 2) hp).subset
  rintro n i (h : X.r i ≤ _)
  exact show X.d i ≤ _ from (X.lt_sq_r i).le.trans (by gcongr)

/-- Uniform bound on band sizes. -/
def Thin : Prop :=
  ∃ c : ℕ, ∀ n, {i | X.d i = n}.ncard ≤ c

/-- List induced along an injection. -/
@[instance_reducible] def comap {A : Type} (f : A → X) (hf : Function.Injective f) : RList where
  ι := A
  d i := X.d (f i)
  count := X.count.of_injOn f (fun _ _ h => h) (fun _ => hf.injOn)

/-- Restriction to a subset. -/
@[instance_reducible] def sub (s : Set X) : RList := X.comap (Subtype.val : s → _) Subtype.val_injective

/-- List of depth zero. -/
@[instance_reducible] def single (A : Type) [Finite A] : RList :=
  ⟨A, fun _ => 0, .finite _ _⟩

instance : Zero RList := ⟨single Empty⟩
instance : One RList := ⟨single Unit⟩

instance : Add RList where
  add X Y := {
    ι := X ⊕ Y
    d := Sum.elim X.d Y.d
    count := ((X.count.image Sum.inl).union (Y.count.image Sum.inr)).subset (by
      rintro n (i | i) h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr ⟨i, h, rfl⟩)
  }

instance : Mul RList where
  mul X Y := {
    ι := X × Y
    d := fun i => max (X.d i.1) (Y.d i.2)
    count := (X.count.prod Y.count).subset (by
      rintro n i (h : max (X.d _) (Y.d _) ≤ _)
      exact max_le_iff.mp h)
  }

@[simp] lemma d_one (i : (1 : RList)) : (1 : RList).d i = 0 := rfl
@[simp] lemma r_one (i : (1 : RList)) : (1 : RList).r i = 0 := Nat.sqrt_zero

@[simp] lemma d_inl (i : X) : (X + Y).d (.inl i) = X.d i := rfl
@[simp] lemma d_inr (i : Y) : (X + Y).d (.inr i) = Y.d i := rfl
@[simp] lemma r_inl (i : X) : (X + Y).r (.inl i) = X.r i := rfl
@[simp] lemma r_inr (i : Y) : (X + Y).r (.inr i) = Y.r i := rfl

@[simp] lemma d_mul (i : (X * Y : RList)) :
    (X * Y).d i = max (X.d i.1) (Y.d i.2) := rfl

@[simp] lemma r_mul (i : (X * Y : RList)) :
    (X * Y).r i = max (X.r i.1) (Y.r i.2) :=
  Monotone.map_max (f := Nat.sqrt) @Nat.sqrt_le_sqrt

@[simp] lemma d_sub (s : Set X) (i : X.sub s) : (X.sub s).d i = X.d i.val := rfl
@[simp] lemma r_sub (s : Set X) (i : X.sub s) : (X.sub s).r i = X.r i.val := rfl

end RList

/-- A grid on a list: two depth coordinates recovering the depth
(by max), with uniformly finite fibers for the pair. -/
structure Grid (X : RList) where
  a : X → ℕ
  b : X → ℕ
  max_eq : ∀ i, max (a i) (b i) = X.d i
  card : ∃ c : ℕ, ∀ m n, {i | a i = m ∧ b i = n}.ncard ≤ c

namespace Grid

variable {X Y : RList}

theorem a_le (G : Grid X) (i : X) : G.a i ≤ X.d i :=
  (G.max_eq i) ▸ le_max_left _ _

theorem b_le (G : Grid X) (i : X) : G.b i ≤ X.d i :=
  (G.max_eq i) ▸ le_max_right _ _

theorem fin (G : Grid X) (m n : ℕ) :
    {i | G.a i = m ∧ G.b i = n}.Finite := by
  apply (X.count.fin (max m n)).subset
  intro i h
  exact ((G.max_eq i).symm.trans (congrArg₂ _ h.1 h.2)).le

/-- Extra decay for entries from `j` to `i`. -/
def penalty (G : Grid X) (i j : X) : ℕ :=
  max (if G.a i < 2 * G.a j then G.a j else 0)
    (if G.b j < 2 * G.b i then G.b i else 0)

/-- Extra decay for column entries. -/
def colPenalty (G : Grid X) (i : X) : ℕ :=
  if G.a i < G.b i then G.b i else 0

theorem penalty_le (G : Grid X) (i j : X) :
    G.penalty i j ≤ max (X.d i) (X.d j) := by
  unfold penalty
  apply max_le
  · split
    · exact (G.a_le j).trans (le_max_right _ _)
    · exact Nat.zero_le _
  · split
    · exact (G.b_le i).trans (le_max_left _ _)
    · exact Nat.zero_le _

theorem colPenalty_le (G : Grid X) (i : X) : G.colPenalty i ≤ X.d i := by
  unfold colPenalty
  split
  · exact G.b_le _
  · exact Nat.zero_le _

/-- Standard grid on a product. -/
def prod (hX : X.Thin) (hY : Y.Thin) : Grid (X * Y) where
  a := fun i => X.d i.1
  b := fun i => Y.d i.2
  max_eq := fun _ => rfl
  card := by
    obtain ⟨x, xh⟩ := hX
    obtain ⟨y, yh⟩ := hY
    refine ⟨x * y, fun m n => ?_⟩
    change ({i | X.d i = m} ×ˢ {i | Y.d i = n}).ncard ≤ _
    exact Set.ncard_prod.trans_le (Nat.mul_le_mul (xh m) (yh n))

/-- Grid on a sum from grids on the summands. -/
def sum (G : Grid X) (H : Grid Y) : Grid (X + Y) where
  a := Sum.elim G.a H.a
  b := Sum.elim G.b H.b
  max_eq := by
    rintro (i | i)
    · exact G.max_eq i
    · exact H.max_eq i
  card := by
    obtain ⟨x, xh⟩ := G.card
    obtain ⟨y, yh⟩ := H.card
    refine ⟨x + y, fun m n => ?_⟩
    let s := {i | G.a i = m ∧ G.b i = n}
    let t := {i | H.a i = m ∧ H.b i = n}
    calc
      _ ≤ (Sum.inl '' s ∪ Sum.inr '' t).ncard := by
        apply Set.ncard_le_ncard _ (((G.fin m n).image _).union ((H.fin m n).image _))
        rintro (i | i) h
        · exact Or.inl ⟨i, h, rfl⟩
        · exact Or.inr ⟨i, h, rfl⟩
      _ ≤ s.ncard + t.ncard :=
        (Set.ncard_union_le _ _).trans <| add_le_add
          (Set.ncard_image_le (G.fin m n)) (Set.ncard_image_le (H.fin m n))
      _ ≤ x + y := add_le_add (xh m n) (yh m n)

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
