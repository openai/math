module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Scene

/-! A book of offers for tapping one signal. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

structure Book (ι : Type) where
  J : Type
  [fin : Fintype J]
  offer : J → Offer ι

attribute [instance] Book.fin

namespace Book

variable (B : Book ι)

def cons (d : Offer ι) : Book ι := ⟨Option B.J, fun j => j.elim d B.offer⟩

def taps (f : Signal A R) : Scene ι A R := Set.range fun j => (f,B.offer j)

theorem mem (f : Signal A R) (j) : (f,B.offer j) ∈ B.taps f := ⟨j,rfl⟩

theorem finite (f : Signal A R) : (B.taps f).Finite := Set.finite_range _

@[simp] theorem cons_taps (d) (f : Signal A R) :
    (B.cons d).taps f = insert (f,d) (B.taps f) := by
  ext t
  constructor
  · rintro ⟨(_|j),rfl⟩
    · exact .inl rfl
    · exact .inr (B.mem f j)
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some j,rfl⟩

abbrev Index := B.J → ℕ

def deg (i : B.Index) := ∑ j, i j

def model (z : B.Index × ℕ) : ℚ := if z.2 = B.deg z.1 then 1 else 0

end Book

variable [Algebra ℚ A]

namespace Market
variable (w : Market ι A Ω)
  {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

variable (B : Book ι)

def page : Table Ω B.Index := .pi fun j => w.leg (B.offer j)

def paper : Table Ω (B.Index × ℕ) :=
  (w.page B).prod (.single w.x (fun n => -w.rent * n))

/-- Premium of a book. -/
def premium := w.rates.cost (w.paper B) (scalar A B.model)

theorem deg_local : (w.page B).fmt.LocalSum (fun i => (B.deg i : ℝ)) := by
  refine (Format.LocalSum.pi (fun j => Format.LocalSum.single
    (w.loc (B.offer j).1) (fun n : ℕ => (n : ℝ)))).congr fun i => ?_
  simp [finsum_eq_sum_of_fintype,Book.deg]

theorem book (f : Signal A R) :
    w.Chart (B.taps f) (w.page B) (fun i => f ^ B.deg i) := by
  let r (i : B.Index) (j) := Multiset.replicate (i j) (f,B.offer j)
  let b (i) (s : Finset B.J) := ∑ j ∈ s, r i j
  have hz i : b i ∅ = 0 := Finset.sum_empty
  have ha i {s : Finset B.J} {j} (hj : j ∉ s) : b i (insert j s) = r i j + b i s :=
    Finset.sum_insert hj
  refine ⟨fun i => b i Finset.univ,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    generalize (Finset.univ : Finset B.J) = s
    induction s using Finset.induction with
    | empty => rw [hz]; exact .zero
    | @insert j s hj ih => rw [ha i hj]; exact (InScene.replicate (B.mem f j) _).add ih
  · intro i
    unfold Book.deg
    generalize (Finset.univ : Finset B.J) = s
    induction s using Finset.induction with
    | empty => rw [hz,Finset.sum_empty,pow_zero]; exact .one
    | @insert j s hj ih =>
      rw [ha i hj,Finset.sum_insert hj,pow_add]
      exact (Reads.pow (f,B.offer j) _).prod ih
  · intro i
    change (∑ j, i j * w.weight (B.offer j)) = _
    generalize (Finset.univ : Finset B.J) = s
    induction s using Finset.induction with
    | empty => rw [hz,Finset.sum_empty,total_zero]
    | @insert j s hj ih => rw [ha i hj,Finset.sum_insert hj,total_add,total_rep,ih]
  · intro i k t eq
    generalize (Finset.univ : Finset B.J) = s
    induction s using Finset.induction with
    | empty => rw [hz,hz]
    | @insert j s hj ih =>
      rw [ha i hj,ha k hj,Multiset.count_add,Multiset.count_add,ih]
      rcases eq_or_ne (f,B.offer j) t with rfl|ne
      · unfold r
        rw [(Format.single_eqAt ..).mp (eq j) rfl]
      · simp [r,Multiset.count_replicate,ne]
  · intro c hc
    induction c using Multiset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp [b,r]⟩
    | cons a c ih =>
      obtain ⟨i,hi⟩ := ih (fun _ hm => hc _ (Multiset.mem_cons_of_mem hm))
      obtain ⟨j,rfl⟩ := hc a (Multiset.mem_cons_self ..)
      let i' (k) := (if j = k then 1 else 0) + i k
      have step k : r i' k = (if j = k then {(f,B.offer k)} else 0) + r i k := by
        unfold r i'
        rw [Multiset.replicate_add]
        split <;> simp
      refine ⟨i',?_⟩
      rw [← hi]
      simp [b, step, Finset.sum_add_distrib]

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
