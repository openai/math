module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Box

/-!
# The two modes of face coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

open scoped Classical

inductive Mode
| disk
| laurent

def Mode.ok : Mode → ℝ → Prop
  | .disk, a => a = 0
  | .laurent, a => 0 ≤ a

theorem Mode.zero (m : Mode) : m.ok 0 := by cases m <;> simp [Mode.ok]
theorem Mode.nn {m : Mode} (h : m.ok a) : 0 ≤ a := by cases m; exact h.ge; exact h

/-- The active axes stay in the block, avoiding the permanent axis. -/
structure Row (A : Finset ℕ) : Prop where
  sub : A ⊆ F.I
  new : F.z ∉ A

/-- Uniform pole allowance at v on the active axes. -/
def pole (A : Finset ℕ) (a : ℝ) : Paint K := ∑ i ∈ A, F.pin i a

@[simp] theorem pole_zero (A) : F.pole A 0 = 0 := by simp [pole]
@[simp] theorem pole_empty (a) : F.pole ∅ a = 0 := by simp [pole]

theorem pole_mono : Monotone (F.pole A) :=
  fun _ _ h => Finset.sum_le_sum fun _ _ => needle_mono _ h

theorem pole_nonneg (ha : 0 ≤ a) : 0 ≤ F.pole A a := by simpa using F.pole_mono (A:=A) ha

theorem pole_widen (s : A ⊆ B) (ha : 0 ≤ a) : F.pole A a ≤ F.pole B a :=
  Finset.sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => F.pin_nonneg ha)

theorem pole_pin (hi : i ∈ A) (ha : 0 ≤ a) : F.pin i a ≤ F.pole A a :=
  Finset.single_le_sum (fun j _ => F.pin_nonneg (i:=j) ha) hi

abbrev spray (A : Finset ℕ) (a : ℝ) := fun _ : ℕ => F.pole A a

theorem spray_sum (A a) : F.spray A a = ∑ i ∈ A, F.nail i a := by
  funext _
  rw [Finset.sum_apply]; rfl

theorem spray_mono (h : a ≤ b) : F.Below (F.spray A a) (F.spray A b) :=
  .of_forall fun _ => F.pole_mono h

@[simp] theorem spray_zero (A) : F.spray A 0 = 0 := funext fun _ => F.pole_zero _
@[simp] theorem spray_empty (a) : F.spray ∅ a = 0 := funext fun _ => F.pole_empty _

theorem pass_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → Paint K)
    (h : ∀ i ∈ s, F.Pass A (u i)) : F.Pass A (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (pass_zero (F:=F) (A:=A))
  | insert i s n ih =>
    rw [Finset.sum_insert n]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem of_pass (s : A ⊆ F.I) {x} (h : F.Pass A x) : F.Good A x := by
  simpa using (good_zero s).plus h

abbrev page (A : Finset ℕ) (a) := F.box A (F.spray A a)

@[simp] theorem page_zero (A) : F.page A 0 = F.box A 0 := by rw [page,spray_zero]

theorem page_mono : Monotone (F.page A) :=
  fun _ _ h => F.box_mono (by rfl) (F.spray_mono h)

theorem page_widen (s : A ⊆ B) (ha : 0 ≤ a) : F.page A a ≤ F.page B a :=
  F.box_mono s (.of_forall fun _ => F.pole_widen s ha)

-- Deliberate opacity: don't normalize two different face spaces against
-- each other while comparing complex maps in face incidence.
opaque padBook (F : Oven K) :
    {f : Mode → Finset ℕ → Submodule F.target.R F.Y //
      (∀ A, f .disk A = F.box A 0) ∧
      (∀ A, f .laurent A = ⨆ a : Set.Ici (0:ℝ), F.page A a)} :=
  ⟨(fun
    | .disk, A => F.box A 0
    | .laurent, A => ⨆ a : Set.Ici (0:ℝ), F.page A a), fun _ => rfl, fun _ => rfl⟩

def folio := F.padBook.val

theorem disk_page : F.folio .disk A = F.box A 0 := F.padBook.property.1 _
theorem laurent_page : F.folio .laurent A = ⨆ a : Set.Ici (0:ℝ), F.page A a :=
  F.padBook.property.2 _

variable {m : Mode}

theorem page_le (h : m.ok a) : F.page A a ≤ F.folio m A := by
  cases m with
  | disk => rw [show a = 0 from h,page_zero,disk_page]
  | laurent =>
    rw [laurent_page]
    exact le_iSup (fun a : Set.Ici (0:ℝ) => F.page A a) ⟨a,h⟩

theorem box_le : F.box A 0 ≤ F.folio m A := by simpa using F.page_le (A:=A) m.zero

theorem laurent : F.folio m A ≤ F.folio .laurent A := by
  cases m
  · rw [disk_page]; exact F.box_le
  · exact le_rfl

theorem pages {x} (h : x ∈ F.folio m A) : ∃ a, m.ok a ∧ x ∈ F.page A a := by
  cases m with
  | disk => rw [disk_page] at h; exact ⟨0,rfl,by simpa⟩
  | laurent =>
    rw [laurent_page] at h
    have k : Monotone (fun a : Set.Ici (0:ℝ) => F.page A a) :=
      fun _ _ h => F.page_mono h
    obtain ⟨a,ha⟩ := (Submodule.mem_iSup_of_directed _ k.directed_le).mp h
    exact ⟨_, a.2, ha⟩

theorem folio_widen (s : A ⊆ B) : F.folio m A ≤ F.folio m B := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := F.pages hx
  exact F.page_le ha (F.page_widen s (Mode.nn ha) hx)

theorem row_empty : F.Row ∅ := ⟨by simp,by simp⟩

namespace Row

variable {F} (h : F.Row A)
include h

theorem mono (s : B ⊆ A) : F.Row B := ⟨s.trans h.sub,fun x => h.new (s x)⟩
theorem ne (hi : i ∈ A) : i ≠ F.z := ne_of_mem_of_not_mem hi h.new

theorem pass (a) : F.Pass A (F.spray A a) := by
  rw [spray_sum]
  exact F.pass_sum _ _ (fun _ hi => F.nail_pass hi (h.sub hi) (h.ne hi) _)

theorem good (a) : F.Good A (F.spray A a) := F.of_pass h.sub (h.pass a)
theorem zero : F.Good A 0 := good_zero h.sub

end Row

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
