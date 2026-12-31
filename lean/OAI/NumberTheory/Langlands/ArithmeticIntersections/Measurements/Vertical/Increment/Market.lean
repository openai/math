module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.TotalAdd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Book

/-!
# The market order with total priced in front of arbitrary legal stamps

Matrix, tensor and face properties, and pull reduction to scalar pricing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {c : LocalScene p N} {K : Kit c.s p N L}
variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

abbrev proper (K : Kit c.s p N L) : Submonoid (Waves c.s p L) where
  carrier := {u | Proper K.osc u}
  one_mem' := proper_one
  mul_mem' := fun hu hv => hu.mul hv

abbrev Slots.tag (S : Slots (Book N) α) : Tag N :=
  { Val := α, fmt := S.fmt, score := S.score, ok := S.good }

variable {A : Table (Book N) (proper K) α} {B : Table (Book N) (proper K) β}
variable {T : Stamp c.s p N L}

abbrev Table.stamp (A : Table (Book N) (proper K) α) : Stamp c.s p N L :=
  ⟨A.toSlots.tag, (fun l i => A.val i l), .nil⟩

theorem Table.ok (A : Table (Book N) (proper K) α) : A.stamp.Legal K.osc :=
  ⟨Rack.legal_nil _, fun l i => A.legal i l⟩

variable [Finite L] {P : Probe c.D.data L}

def Compares (P : Probe c.D.data L) (A : Table (Book N) (proper K) α)
    (B : Table (Book N) (proper K) β) : Prop :=
  ∀ {T}, T.Legal K.osc → total c P K (A.stamp.pair T) ≤ total c P K (B.stamp.pair T)

namespace Compares

variable [Process] [Helpers] (hk : K.Good)
include hk

theorem prod (h : Compares P A B) (C : Table (Book N) (proper K) γ) :
    Compares P (A.prod C) (B.prod C) := by
  intro T ht
  change total _ _ _ ((A.stamp.pair C.stamp).pair T) ≤
    total _ _ _ ((B.stamp.pair C.stamp).pair T)
  rw [total_assoc hk A.ok C.ok ht, total_assoc hk B.ok C.ok ht]
  apply h (C.ok.pair ht)

theorem face {B : Table (Book N) (proper K) α}
    (g : α → ℝ) (s : A.toSlots = B.toSlots)
    (hg : B.fmt.LocalSum g) (supp : ∀ i, B.val i ≠ 0 → 0 ≤ g i)
    (v : ∀ i, A.val i = if g i = 0 then B.val i else 0) :
    Compares P A B := by
  intro T ht
  have ha := A.ok
  have hb := B.ok
  obtain ⟨_,a,_⟩ := A
  obtain ⟨_,b,_⟩ := B
  cases s
  unfold total
  gcongr P * ?_
  refine bill_face hk (hb.pair ht) (fun i => g i.1) 0 ?_ ?_ _
    (ha.pair ht) ?_
  · exact (hg.prod (.const 0)).congr (fun _ => add_zero _)
  · rintro l ⟨i,j⟩
    exact .of_forall fun n h => supp i (fun hz => h (by
      change b i l n * _ = 0
      change b i = _ at hz
      simp [hz]))
  · rintro l ⟨i,j⟩
    refine .of_forall fun n => ?_
    change a i l n * _ = if 0 = g i then b i l n * _ else 0
    have hv : a i = _ := v i
    simp only [hv, eq_comm (a := (0 : ℝ))]
    split <;> simp

end Compares

omit [Finite L] in
theorem int_mem (K : Kit c.s p N L) (z : ℤ) :
    (z : Waves c.s p L) ∈ proper K := by
  intro l
  rw [show (z : Waves c.s p L) l = fun _ => ↑z from funext fun _ => by simp]
  simpa using
    (Osc.here_C (M := K.osc) (t := 0) (l := l) z).legal (s := c.s)

private theorem intRate {s : Scale} (f : Frame s) (z : ℤ) :
    Rate f (fun _ => (z : QpBar p)) 0 := by
  induction z using Int.induction_on with
  | zero => simp; exact Rate.zero
  | succ z h => simp only [Int.cast_add, Int.cast_one]; exact h.add Rate.one
  | pred z h =>
    rw [sub_eq_add_neg, Int.cast_add]
    simp only [Int.cast_neg, Int.cast_one] at h ⊢
    exact h.add Rate.one.neg

section Matrix

variable {I J : Type} [Finite I] [Fintype J]
variable {x : Book N} {s : I → ℝ} {t : J → ℝ} {S : Slots (Book N) γ}

private abbrev rows (a : A.toSlots.Cut x s S) (T : Stamp c.s p N L)
    (i : I) (r : γ × T.tag.Val) : Waves c.s p L :=
  fun l => A.val (a.eqv (i, r.1)) l * T.val l r.2

omit [Finite L] in
private lemma split (a : A.toSlots.Cut x s S) (T : Stamp c.s p N L) :
    (A.stamp.pair T).Same (tile T.rack x (S.tag.pair T.tag) s (rows a T)) := by
  symm
  refine ⟨.refl _, (Equiv.prodAssoc ..).symm.trans (a.eqv.prodCongr (.refl _)), ?_, ?_, fun _ _ => rfl⟩
  · rintro y ⟨i,r,j⟩ ⟨i',r',j'⟩
    change (_ ∧ _ ∧ _) ↔ (A.fmt.eqAt y (a.eqv (i,r)) (a.eqv (i',r')) ∧ _)
    rw [a.layout, and_assoc]
    exact and_congr (by simp [Tags.single]) .rfl
  · intro i
    exact ((congrArg (· + T.tag.score i.2.2) (a.score (i.1,i.2.1))).trans (add_assoc ..)).symm

theorem Compares.matrix [Process] [Helpers] (hk : K.Good)
    (a : A.toSlots.Cut x s S) (b : B.toSlots.Cut x t S)
    (k : I → J → ℤ)
    (cost : ∀ i j, k i j ≠ 0 → s i ≤ t j)
    (eq : ∀ i v, A.val (a.eqv (i,v)) = ∑ j, ↑(k i j) * B.val (b.eqv (j,v))) :
    Compares P A B := by
  intro T ht
  rw [total_same hk (A.ok.pair ht) (split a T), total_same hk (B.ok.pair ht) (split b T)]
  refine le_trans (total_tile (d := 0) hk ((split b T).legal.mp (B.ok.pair ht))
    ((split a T).legal.mp (A.ok.pair ht)) (fun i j _ => k i j) ?_ ?_) (by simp)
  · intro i j
    by_cases h : k i j = 0
    · simp [h]; exact Rate.zero
    · exact (intRate ..).mono (by linarith [cost i j h])
  · rintro l i ⟨r,j⟩
    refine .of_forall fun n => ?_
    simp [rows, eq, Finset.sum_mul, finsum_eq_sum_of_fintype,
      Finset.sum_apply, mul_assoc, Algebra.smul_def]

end Matrix

abbrev pad (K : Kit c.s p N L) (F : Tensor.Format (Book N) α) :
    Table (Book N) (proper K) α where
  fmt := F
  score _ := 0
  good := .const _
  val _ := 1
  legal _ := proper_one

theorem pull [Process] [Helpers] (hk : K.Good)
    (f : α → β)
    (loc : ∀ x i j, A.fmt.eqAt x i j → B.fmt.eqAt x (f i) (f j))
    (sco : ∀ i, A.score i = B.score (f i))
    (val : ∀ i, A.val i = B.val (f i)) :
    Compares P A ((pad K A.fmt).prod B) := by
  intro T ht
  refine total_thin_zero hk ((Table.ok _).pair ht) (A.ok.pair ht) (.pair_right ?_ T)
  classical
  let q (i : α × β) := if f i.1 = i.2 then some i.1 else none
  have some' (i : α × β) (r : α) : q i = some r ↔ i = (r, f r) := by
    rcases i with ⟨a,b⟩
    by_cases e : a = r
    · subst a; simp [q,eq_comm]
    · simp [q,e]
  refine ⟨.refl _,q, fun _ => True, ⟨?_,?_⟩, fun _ _ => .of_forall fun _ _ => trivial, ?_, ?_⟩
  · rintro ⟨i,j⟩ - h
    have ne : f i ≠ j := by simpa [q] using h
    obtain ⟨x,hx⟩ := not_forall.mp (mt B.fmt.sep ne)
    use x
    rintro ⟨i',j'⟩ - ⟨a,b⟩
    simp [q]
    rintro rfl
    exact hx ((B.fmt.equiv x).trans (loc x i i' a) ((B.fmt.equiv x).symm b))
  · intro i j _ _ u v a b x h
    rw [(some' ..).mp a, (some' ..).mp b] at h
    exact h.1
  · intro i j _ h
    rw [(some' ..).mp h]
    change A.score j ≤ 0 + B.score (f j) + 0
    simp [sco]
  · intro l i
    refine .of_forall fun n => ?_
    let := Fintype.ofFinite (α × β)
    simp [Directed.eraseSum, finsum_eq_sum_of_fintype, some', Table.stamp, Table.prod, pad, val]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment
