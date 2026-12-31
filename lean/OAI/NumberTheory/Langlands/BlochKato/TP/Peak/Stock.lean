module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Book

/-! Books on one momentum page. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

open NNReal

inductive Request (ι : Type)
  | mark (c : ℝ≥0) (h : ℝ)
  | edge (d : Dir ι) (h : ℝ)

def Request.offer (p : Page ι) : Request ι → Offer ι
  | .mark c h => (.mark c,h)
  | .edge d h => (.edge (d.key p),h)

structure Stock (ι : Type) where
  page : Page ι
  J : Type
  [fin : Fintype J]
  want : J → Request ι

attribute [instance] Stock.fin

namespace Stock

def book (D : Stock ι) : Book ι := ⟨D.J, fun j => (D.want j).offer D.page⟩

def cons (D : Stock ι) (q : Request ι) : Stock ι :=
  ⟨D.page,Option D.J,fun j => j.elim q D.want⟩

theorem book_cons (D : Stock ι) (q) :
    (D.cons q).book = D.book.cons (q.offer D.page) := by
  unfold book Book.cons
  dsimp [cons]
  congr 1
  funext j
  cases j <;> rfl

end Stock

abbrev Tests (P : Plot ι) := ↥(P.tests.toFinset)

def facets (P : Plot ι) : Stock ι :=
  ⟨P.page, Tests P, fun j => .edge j.val.1 (-j.val.2)⟩

def stock (B : Bundle ι) : Stock ι :=
  ((facets B.plot).cons (.mark B.c B.h)).cons (.mark 0 B.base)

def red (B : Bundle ι) (d : Dir ι) (b : ℝ) : Stock ι :=
  (stock B).cons (.edge d (-b))

def blue (B : Bundle ι) (d : Dir ι) (b : ℝ) : Stock ι :=
  (stock B).cons (.edge (-d) b)

def both (B : Bundle ι) (d : Dir ι) (b : ℝ) : Stock ι :=
  (red B d b).cons (.edge (-d) b)

theorem stock_taps (B : Bundle ι) (f : Signal A R) :
    (stock B).book.taps f = B.taps f := by
  rw [stock,Stock.book_cons,Book.cons_taps,Stock.book_cons,Book.cons_taps,Bundle.taps]
  apply congrArg (insert _)
  apply congrArg (insert _)
  ext t
  constructor
  · rintro ⟨⟨⟨d,b⟩,hm⟩,rfl⟩
    exact ⟨d,b,List.mem_toFinset.mp hm,rfl⟩
  · rintro ⟨d,b,hm,rfl⟩
    exact ⟨⟨(d,b),List.mem_toFinset.mpr hm⟩,rfl⟩

theorem split_eq (B : Bundle ι) (f : Signal A R) (i d b) :
    B.split f i d b = (red B d b).book.taps (X i) ∪ (blue B d b).book.taps (f-X i) := by
  simp only [red,blue,Stock.book_cons,Book.cons_taps,stock_taps]
  rw [Set.insert_union,Set.union_insert]
  rfl

theorem base_mem (B : Bundle ι) (f : Signal A R) : (f, .mark 0, B.base) ∈ B.taps f :=
  Set.mem_insert ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
