module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Leak

/-!
# Accounting

The kernel arguments pay for imposing simultaneous constraints. Each
constraint from one tape to another has a price tag (`bill`); paying it
permits imposing the constraint, by shrinking the source, or by extending
the target. Paying means allowing a volume change of at most that size.

Everything here uses a common normalization: total volume times
`λ / card(A)`, where A is the underlying register, and a tape P really means
the slot P*A. Thus to go from per-dimension quantities, multiply by tape
width. This lets us compare costs of very different constraints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2

/-- Cloud cell for tape P and register A. -/
abbrev Cell (e : Env) (A P : Slot) [Live A] [Live P] :=
  Cloud e (P*A)

variable {e : Env} {A P Q R : Slot} [Live A]
  [Live P] [Live Q] [Live R]
variable {X X' : Cell e A P} {Y Y' : Cell e A Q} {Z : Cell e A R}
variable {f : Op (Q*A) (P*A)}

/-- Cell volume in tape normalization. -/
def cash [Span e P] (X : Cell e A P) := width e P * vol X

/-- Price of a constraint. -/
def bill [Span e P] [Span e Q] (X : Cell e A P) (f : Op (Q*A) (P*A)) (Y : Cell e A Q) :=
  width e Q * X.leak f Y

variable [Span e P] [Span e Q] [Span e R]

theorem cash_mono (h : X ≤ X') : cash X ≤ cash X' :=
  mul_le_mul_of_nonneg_left (vol_mono h) Span.pos.le

@[simp] theorem cash_zero : cash (0 : Cell e A P) = 0 := by simp [cash]

theorem cash_shift (X : Cell e A P) (s : ℝ) :
    cash (shift s X) = cash X + width e P * s := by
  simp [cash, mul_add]

theorem bill_extend : bill X f Y = cash (X.extend f Y) - cash Y :=
  mul_sub ..

theorem bill_free (h : X.Carry f Y) : bill X f Y = 0 := by
  rw [bill, h.no_leak, mul_zero]

section

variable (hf : e.Admits f)
include hf

theorem bill_cut : bill X f Y = cash X - cash (X.cut f Y) := by
  rw [bill, leak_cut hf, ← mul_assoc, cell_ratio, mul_sub]
  rfl

theorem bill_nonneg : 0 ≤ bill X f Y := by
  rw [bill_extend]
  exact sub_nonneg.mpr (cash_mono (le_extend hf ..))

theorem bill_mono (hx : X ≤ X') (hy : Y' ≤ Y) :
    bill X f Y ≤ bill X' f Y' :=
  mul_le_mul_of_nonneg_left (leak_mono hf hx hy) Span.pos.le

theorem bill_add {g} (hg : e.Admits g) : bill X (f+g) Y ≤ bill X f Y + bill X g Y := by
  unfold bill
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (leak_add hf hg ..) Span.pos.le

theorem bill_mm {g : Op (R*A) (Q*A)} (hg : e.Admits g)
    (X : Cell e A P) (Y : Cell e A Q) (Z : Cell e A R) :
    bill X (g ◆ f) Z ≤ bill X f Y + bill Y g Z := by
  have h := mul_le_mul_of_nonneg_left (leak_mm hf hg X Y Z) (width_pos e R).le
  rw [mul_add, ← mul_assoc, cell_ratio] at h
  exact h

theorem bill_mm_right {g} (h : Y.Carry g Z) :
    bill X (g ◆ f) Z ≤ bill X f Y := by
  simpa only [bill_free h, add_zero] using bill_mm hf h.admits X Y Z

theorem bill_mm_left {g} (h : Z.Carry g X) :
    bill Z (f ◆ g) Y ≤ bill X f Y := by
  simpa only [bill_free h, zero_add] using bill_mm h.admits hf Z X Y

end

/-- Payment by shrinking source. -/
theorem bill_shrink (hx : X' ≤ X) (h : X'.Carry f Y) :
    bill X f Y ≤ cash X - cash X' := by
  rw [bill_cut h.admits]
  exact sub_le_sub le_rfl (cash_mono ((le_cut h.admits).mpr ⟨hx,h⟩))

/-- Payment by enlarging target. -/
theorem bill_grow (hy : Y ≤ Y') (h : X.Carry f Y') :
    bill X f Y ≤ cash Y' - cash Y := by
  rw [bill_extend]
  exact sub_le_sub (cash_mono ((extend_le h.admits).mpr ⟨h,hy⟩)) le_rfl

/-- Incremental price of tightening a target. -/
theorem bill_extra (hf : e.Admits f) (hy : Y' ≤ Y) :
    bill (X.cut f Y) f Y' = bill X f Y' - bill X f Y := by
  have e : (X.cut f Y).cut f Y' = X.cut f Y' := by
    apply eq_of_forall_le_iff
    intro
    simp only [le_cut hf]
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨a,b.mono le_rfl hy⟩, b⟩⟩
  simp only [bill_cut hf, e]
  abel

theorem bill_extra_mm (hf : e.Admits f) (hy : Y' ≤ Y)
    {g} (h : Z.Carry g X) (h' : Z.Carry (f ◆ g) Y) :
    bill Z (f ◆ g) Y' ≤ bill X f Y' - bill X f Y := by
  rw [← bill_extra hf hy]
  exact bill_mm_left hf ((carry_cut hf _).mpr ⟨h,h'⟩)

/-- Pay the sum to satisfy all constraints. -/
theorem shrink_many {ι : Type*} [Fintype ι]
    (X : Cell e A P)
    {B : ι → Slot} [∀ i, Live (B i)] [∀ i, Span e (B i)]
    {g : (i : ι) → Op (B i*A) (P*A)} (hg : ∀ i, e.Admits (g i))
    (Y : (i : ι) → Cell e A (B i)) :
    ∃ X' ≤ X, (∀ i, X'.Carry (g i) (Y i)) ∧
      cash X - cash X' ≤ ∑ i, bill X (g i) (Y i) := by
  classical
  suffices ∀ s : Finset ι, ∃ X' ≤ X,
      (∀ i ∈ s, X'.Carry (g i) (Y i)) ∧ cash X - cash X' ≤ ∑ i ∈ s, bill X (g i) (Y i)
    from by simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨X, le_rfl, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,hT,ht,hb⟩ := ih
    refine ⟨_,(cut_le (hg i) T (Y i)).trans hT,fun j hj => ?_,?_⟩
    · rcases Finset.mem_insert.mp hj with rfl|hj
      · exact .cut (hg _) ..
      · exact (ht j hj).mono (cut_le (hg i) ..) le_rfl
    · rw [Finset.sum_insert hi, ← sub_add_sub_cancel (cash X) (cash T), ← bill_cut (hg i),
        add_comm]
      exact add_le_add (bill_mono (hg i) hT le_rfl) hb

/-- Lower cost bound from independent subtests. If a smaller-budget
subcell carries many comparisons, derive a savings lower bound by feeding
test inputs that pass all comparisons except their own. -/
theorem charges_many {ι : Type*} [Fintype ι] (hx : X' ≤ X)
    {U V : ι → Slot} [∀ i, Live (U i)] [∀ i, Span e (U i)]
    [∀ i, Live (V i)] [∀ i, Span e (V i)]
    {Y : (i : ι) → Cell e A (U i)} {Z : (i : ι) → Cell e A (V i)}
    {a : (i : ι) → Op (P*A) (U i*A)}
    {b : (i : ι) → Op (V i*A) (P*A)}
    (ha : ∀ i, (Y i).Carry (a i) X)
    (hb : ∀ i, X'.Carry (b i) (Z i))
    (hc : ∀ i j, i ≠ j → (Y i).Carry (b j ◆ a i) (Z j)) :
    ∑ i, bill (Y i) (b i ◆ a i) (Z i) ≤ cash X - cash X' := by
  classical
  suffices ∀ s : Finset ι, ∀ T : Cell e A P,
      X' ≤ T → (∀ i ∈ s, (Y i).Carry (a i) T) →
      ∑ i ∈ s, bill (Y i) (b i ◆ a i) (Z i) ≤ cash T - cash X'
    from this _ X hx (fun _ _ => ha _)
  intro s
  induction s using Finset.induction with
  | empty => intro T h _; simpa using cash_mono h
  | @insert i s hi ih =>
    intro T h ht
    have m := (hb i).admits
    rw [Finset.sum_insert hi, ← sub_add_sub_cancel (cash T) (cash (T.cut (b i) (Z i))),
      ← bill_cut m]
    refine add_le_add (bill_mm_left m (ht i (by simp)))
      (ih _ ((le_cut m).mpr ⟨h,hb i⟩) (fun j hj => ?_))
    exact (carry_cut m _).mpr ⟨ht j (Finset.mem_insert_of_mem hj),
      hc j i (by rintro rfl; contradiction)⟩

/-- Independent submatrix lower bound. -/
theorem bill_independent (hf : e.Admits f)
    {ι : Type*} [Fintype ι]
    {U V : ι → Slot} [∀ i, Live (U i)] [∀ i, Span e (U i)]
    [∀ i, Live (V i)] [∀ i, Span e (V i)]
    {X' : (i : ι) → Cell e A (U i)} {Y' : (i : ι) → Cell e A (V i)}
    {a : (i : ι) → Op (P*A) (U i*A)}
    {b : (i : ι) → Op (V i*A) (Q*A)}
    (ha : ∀ i, (X' i).Carry (a i) X)
    (hb : ∀ i, Y.Carry (b i) (Y' i))
    (hc : ∀ i j, i ≠ j → (X' i).Carry ((b j ◆ f) ◆ a i) (Y' j)) :
    ∑ i, bill (X' i) ((b i ◆ f) ◆ a i) (Y' i) ≤ bill X f Y := by
  rw [bill_cut hf]
  exact charges_many (cut_le hf ..) ha (fun i => (Carry.cut hf X Y).mm (hb i)) hc


theorem cash_modular (X X' : Cell e A P) :
    cash (X ⊓ X') + cash (X ⊔ X') = cash X + cash X' := by
  simp only [cash, ← mul_add, vol_modular]

theorem bill_submodular (hf : e.Admits f) (X X' : Cell e A P) (Y Y' : Cell e A Q) :
    bill (X ⊓ X') f (Y ⊓ Y') + bill (X ⊔ X') f (Y ⊔ Y') ≤ bill X f Y + bill X' f Y' := by
  have hi : (X ⊓ X').extend f (Y ⊓ Y') ≤ X.extend f Y ⊓ X'.extend f Y' :=
    le_inf (extend_mono hf inf_le_left inf_le_left)
      (extend_mono hf inf_le_right inf_le_right)
  have hs : (X ⊔ X').extend f (Y ⊔ Y') ≤ X.extend f Y ⊔ X'.extend f Y' :=
    (extend_le hf).mpr ⟨carry_sup.mpr
      ⟨(Carry.extend hf ..).mono le_rfl le_sup_left, (Carry.extend hf ..).mono le_rfl le_sup_right⟩,
      sup_le_sup (le_extend hf ..) (le_extend hf ..)⟩
  simp only [bill_extend]
  linear_combination cash_mono hi + cash_mono hs + cash_modular (X.extend f Y) (X'.extend f Y')
    - cash_modular Y Y'

theorem bill_inf (h : X'.Carry f Y') :
    bill (X ⊓ X') f (Y ⊓ Y') ≤ bill X f Y := by
  have t := bill_submodular h.admits X X' Y Y'
  rw [bill_free h, add_zero] at t
  exact (le_add_of_nonneg_right (bill_nonneg h.admits)).trans t

theorem bill_sup (h : X'.Carry f Y') :
    bill (X ⊔ X') f (Y ⊔ Y') ≤ bill X f Y := by
  have t := bill_submodular h.admits X X' Y Y'
  rw [bill_free h, add_zero] at t
  exact (le_add_of_nonneg_left (bill_nonneg h.admits)).trans t

theorem bill_one : bill X 1 X' = cash (X ⊔ X') - cash X' := by
  rw [bill_extend, extend_one]

theorem bill_neg (h : e.Admits f) :
    bill X (-f) Y = bill X f Y := by
  rw [bill,leak_neg h,bill]

theorem bill_congr (hf : e.Admits f) {g} (h : X.Carry (g-f) Y) :
    bill X g Y = bill X f Y := by
  apply le_antisymm
  · simpa only [sub_add_cancel, bill_free h, zero_add] using
      (bill_add (X:=X) (Y:=Y) h.admits hf)
  · have hg := h.admits.add hf
    rw [sub_add_cancel] at hg
    have k := h.neg
    rw [neg_sub] at k
    simpa only [sub_add_cancel, bill_free k, zero_add] using
      (bill_add (X:=X) (Y:=Y) k.admits hg)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
