module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Specialize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Mix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Ticket

/-! Ticket arrows inherit any grading. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp

open Filter
open scoped Ac NNReal
open Tensor (Format)

open Arith

variable {I P Q S L : Type}

def Packet.sum {M : Type} [AddCommMonoid M] (a : Packet L) (d : L → M) :=
  ∑ i, d (a.j i)

section Grades

variable {C : Ac.{0}} [Tensor C] {k : Kit C}
  {H : Type} [Zero H] {R : Ledger I H} {t : Timer I}
  {M : Type} [AddCommMonoid M]

structure Tariff (k : Kit C) (M : Type) [AddCommMonoid M] where
  pays : M → ∀ {X Y : C}, Mor X Y → Prop
  free {X Y} {f : Mor X Y} : k.Free f → pays 0 f
  zero (d X Y) : pays d (0 : Mor X Y)
  add {d X Y} {f g : Mor X Y} : pays d f → pays d g → pays d (f+g)
  seq {c d X Y Z} {f : Mor X Y} {g : Mor Y Z} :
    pays c f → pays d g → pays (c+d) (f ≫ₐ g)
  tensor {c d X Y Z W} {f : Mor X Y} {g : Mor Z W} :
    pays c f → pays d g → pays (c+d) (f ⊗ₐ g)

variable (g : Tariff k M)

def Tariff.grade (d : M) : Grade k where
  atN n := g.pays (n • d)
  free h := by rw [zero_smul]; exact g.free h
  zero n := g.zero _
  add := g.add
  seq h h' := by rw [add_smul]; exact g.seq h h'
  tensor h h' := by rw [add_smul]; exact g.tensor h h'

theorem Tariff.shape (s : Shape) {X Y : s.pos → C} (d : s.pos → M)
    {f : ∀ i, Mor (X i) (Y i)} (h : ∀ i, g.pays (d i) (f i)) :
    g.pays (∑ i, d i) (s.map f) := by
  induction s with
  | one =>
    rw [Shape.map_one, Fintype.sum_empty]
    exact g.free (k.free_id _)
  | leaf =>
    rw [Fintype.sum_unique]
    exact h _
  | pair s t hs ht =>
    rw [Shape.map_pair, Fintype.sum_sum_type]
    exact g.tensor (hs _ (fun _ => h _)) (ht _ (fun _ => h _))

variable [BatchAPI]
  {A B : Ports C} {F : Format S L} {f : L → Mor A.obj B.obj} {d : L → M}

theorem Tariff.packet (a : Packet L) (hd : F.Symmetric d)
    (hf : ∀ i, g.pays (d i) (f i)) (j : a.shape.pos → L) :
    g.pays (a.sum d) (a.data A B F f j) := by
  by_cases hj : j ∈ F.sector a.j
  · rw [Packet.data, Set.indicator_of_mem hj, Packet.sum, ← hd.sum_eq hj]
    have hA := k.free_structural (BatchAPI.structural A a.shape)
    have hB := k.free_structural (BatchAPI.structural B a.shape)
    have cost := g.seq (g.free hA.1) (g.seq
      (g.shape a.shape (d ∘ j) (f := fun i => f (j i)) (fun _ => hf _)) (g.free hB.2))
    rw [add_zero, zero_add] at cost
    exact cost
  rw [Packet.data, Set.indicator_of_notMem hj]
  exact g.zero ..

theorem Tariff.ticket [Finite L] {u : Ticket C I A.pos B.pos S L} {check}
    (hu : u.Valid R t k A B F f check)
    (hd : F.Symmetric d) (hf : ∀ i, g.pays (d i) (f i)) :
    ∀ᶠ i in t.fl, g.pays (t.n i • u.a.sum d) (u.run i) := by
  apply hu.grade (g.grade (u.a.sum d))
  intro j
  change g.pays ((1 : ℕ) • _) _
  rw [one_smul]
  exact g.packet u.a hd hf j

end Grades

variable {R : Arith} [SlopeTensor R] {W : Set R.Place} [BandAPI R]

def budget (W : Set R.Place) : Tariff (genKit W) R.Twist where
  pays d {X Y} f := Bundle.Budget X Y f.1 d
  free h := Bundle.budget_zero.mpr h
  zero _ _ _ := Bundle.integral_zero ..
  add := Bundle.Budget.add
  seq := Bundle.Budget.seq
  tensor := Bundle.Budget.tensor

variable (v : W) [v.val.Central]

def bounded : Tariff (genKit W) ℝ where
  pays d {_ _} f := v.val.HasBound (atPlace v f) d
  free := by
    intro _ _ f h
    obtain ⟨x, rfl⟩ := genKit_free.mp h
    erw [atPlace_incl v x]
    exact v.val.hasBound_atL _
  zero _ _ _ := by rw [atPlace_zero]; exact v.val.hasBound_zero ..
  add h g := by rw [atPlace_add]; exact h.add g
  seq h g := by rw [atPlace_seq]; exact h.seq g
  tensor h g := by rw [atPlace_tensor]; exact h.tensor g

/-- Specialization as a kit shift. -/
def shift : Shift (D := stampAt v) (genKit W) (localKit v.val) :=
  { strictAt v with
    map_inl := atPlace_inl v
    map_inr := atPlace_inr v
    rank _ := rfl
    fits _ := rfl
    free h := showT_free v.val v.property _ h
    lift := by
      rintro X Y _ ⟨x, rfl⟩
      exact ⟨_, genKit_free.mpr ⟨x, rfl⟩, atPlace_incl v x⟩ }

section

variable {H : Type} [Zero H] {q : Ledger I H} {t : Timer I}
  {A B : Ports (R.boundCat W)} [Finite L] {F : Format S L}
  {f : L → Mor A.obj B.obj} {u : Ticket (R.boundCat W) I A.pos B.pos S L}
  {check : Set (Seating A.pos B.pos S H)}
  [BatchAPI]

omit [SlopeTensor R] in
theorem Ticket.Valid.eventually_free (hu : u.Valid q t (genKit W) A B F f check)
    (hf : ∀ l, (genKit W).Free (f l)) :
    ∀ᶠ i in t.fl, (genKit W).Free (u.run i) := by
  filter_upwards [(budget W).ticket hu (.const 0)
    (fun l => Bundle.budget_zero.mpr (hf l))] with i hi
  rw [Packet.sum, Finset.sum_const_zero, smul_zero] at hi
  exact Bundle.budget_zero.mp hi

theorem Ticket.Valid.eventually_bounded (hu : u.Valid q t (genKit W) A B F f check)
    (hf : ∀ l, v.val.HasBound (atPlace v (f l)) 0) :
    ∀ᶠ i in t.fl, v.val.HasBound (atPlace v (u.run i)) 0 := by
  filter_upwards [(bounded v).ticket hu (.const 0) hf] with i hi
  rw [Packet.sum, Finset.sum_const_zero, smul_zero] at hi
  exact hi

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp
