module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Link

/-!
# Visible arrows across cabin coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Boat

variable (q : Boat) (w : Height)

/-- Pair of measurements with common wire. -/
structure Dish where
  X : q.N
  d : (q.D.socket w).H.C
  chartD : Sq (q.dv w X) d
  a : q.I → (q.A.socket w).H.C
  chartA (i) : Sq (q.av w X i) (a i)

variable {q w}

namespace Dish

variable (x y : q.Dish w)

abbrev ep := q.ev w x.X

abbrev DH := Mor x.d y.d
abbrev AH := ∀ i, Mor (x.a i) (y.a i)
abbrev EH := Mor x.ep y.ep

@[instance_reducible]
def dishD : Mount (q.D.eye w) := ⟨x.X, x.d, x.chartD⟩

@[instance_reducible]
def dishA (i : q.I) : Mount (q.A.eye w) := ⟨q.each x.X i, x.a i, x.chartA i⟩

def ReadsD (f : x.DH y) (g : x.EH y) :=
  ∃ h, q.SeesD w h g ∧ x.dishD.Fits y.dishD h f

def ReadsA (f : x.AH y) (g : x.EH y) :=
  ∃ h, q.SeesA w h g ∧ ∀ i, (x.dishA i).Fits (y.dishA i) (h i) (f i)

lemma zeroD : x.ReadsD y 0 0 :=
  ⟨_,q.seesD_zero w _ _,by
    rw [Mount.Fits, Bench.Eye.map_zero]; exact Sq.square_zero ..⟩

section
variable {x y}

lemma ReadsD.seq {z : q.Dish w} {f g f' g'} (p : x.ReadsD y f g)
    (r : y.ReadsD z f' g') :
    x.ReadsD z (f ≫ₐ f') (g ≫ₐ g') := by
  obtain ⟨_,p,a⟩ := p
  obtain ⟨_,r,b⟩ := r
  refine ⟨_,p.seq r,?_⟩
  rw [Mount.Fits, Bench.Eye.map_seq]
  exact Sq.Square.seq a b

lemma ReadsD.add {f g f' g'} (p : x.ReadsD y f g)
    (r : x.ReadsD y f' g') :
    x.ReadsD y (f + f') (g + g') := by
  obtain ⟨_,p,a⟩ := p
  obtain ⟨_,r,b⟩ := r
  refine ⟨_,p.add r,?_⟩
  rw [Mount.Fits, Bench.Eye.map_add]
  exact Sq.Square.add a b

end

lemma zeroA : x.ReadsA y (fun _ => 0) 0 :=
  ⟨_,q.seesA_zero w _ _,fun i => by
    rw [Mount.Fits, Bench.Eye.map_zero]; exact Sq.square_zero ..⟩

section
variable {x y}

lemma ReadsA.seq {z : q.Dish w} {f g f' g'} (p : x.ReadsA y f g)
    (r : y.ReadsA z f' g') :
    x.ReadsA z (fun i => f i ≫ₐ f' i) (g ≫ₐ g') := by
  obtain ⟨_,p,a⟩ := p
  obtain ⟨_,r,b⟩ := r
  refine ⟨_,p.seq r,fun i => ?_⟩
  rw [Mount.Fits, Bench.Eye.map_seq]
  exact Sq.Square.seq (a i) (b i)

lemma ReadsA.add {f g f' g'} (p : x.ReadsA y f g)
    (r : x.ReadsA y f' g') :
    x.ReadsA y (fun i => f i + f' i) (g + g') := by
  obtain ⟨_,p,a⟩ := p
  obtain ⟨_,r,b⟩ := r
  refine ⟨_,p.add r,fun i => ?_⟩
  rw [Mount.Fits, Bench.Eye.map_add]
  exact Sq.Square.add (a i) (b i)

end

variable {x y} {ι : Type}

lemma readsD_sum (s : Finset ι) {f : ι → x.DH y}
    {g : ι → x.EH y}
    (p : ∀ j, x.ReadsD y (f j) (g j)) :
    x.ReadsD y (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using x.zeroD y
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (p j).add ih

lemma readsA_sum (s : Finset ι) {f : ∀ i, ι → Mor (x.a i) (y.a i)}
    {g : ι → x.EH y}
    (p : ∀ j, x.ReadsA y (fun i => f i j) (g j)) :
    x.ReadsA y (fun i => ∑ j ∈ s, f i j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using x.zeroA y
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (p j).add ih

end Dish

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
