module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Section

/-!
# Following a column

A wire sends lane `i` to lane `j` with decoration `x` (typically a gate).
This will let us simulate coherence and some actions on one-lane
objects in the graded symbol category.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Wire
open OAI.NumberTheory.HeckeWeil.G

variable {F : Frame} {A B C : F} {ι κ τ υ : Type}

structure Sends (m : Wire A ι κ) (i : ι) (j : κ) (x : Entry A) : Prop where
  main : m j i = x
  off (k) : k ≠ j → m k i = 0

lemma sends_iff [DecidableEq κ] (m : Wire A ι κ) (i j x) :
    Sends m i j x ↔ ∀ k, m k i = if k = j then x else 0 := by
  constructor
  · intro h k
    split
    · subst k; exact h.main
    · exact h.off _ ‹_›
  · exact fun h => ⟨by simp [h],fun k e => by simp [h,e]⟩

namespace Sends
variable {m : Wire A ι κ} {i : ι} {j : κ} {x : Entry A}

lemma one [DecidableEq ι] (i : ι) : Sends (A := A) 1 i i 1 :=
  (sends_iff ..).mpr fun _ => Matrix.one_apply ..

lemma line (e : ι → κ) (g : ι → (A ⟶ᵍ A)) (i : ι) :
    Sends (line e g) i (e i) (bead (g i)) := by
  classical
  exact (sends_iff ..).mpr fun _ => line_apply ..

lemma fwd (e : ι → κ) (i : ι) : Sends (fwd A e) i (e i) 1 := by
  classical
  exact (sends_iff ..).mpr fun _ => fwd_apply ..

lemma mul_apply [Fintype κ] (h : Sends m i j x) (n : Wire A κ τ) (k) :
    (n * m) k i = n k j * x := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j,h.main]
  · intro a _ ne; rw [h.off a ne,mul_zero]
  · simp

lemma mul [Fintype κ] {n : Wire A κ τ} {k y} (g : Sends n j k y) (h : Sends m i j x) :
    Sends (n * m) i k (y * x) where
  main := by rw [h.mul_apply,g.main]
  off _ ne := by rw [h.mul_apply,g.off _ ne,zero_mul]

lemma tensor (z : A ▣ B ⟶ᵍ C) (h : Sends m i j x) {n : Wire B τ υ} {a b y}
    (k : Sends n a b y) :
    Sends (tensor z m n) (i,a) (j,b) (pair z x y) where
  main := by rw [tensor_apply,h.main,k.main]
  off := by
    rintro ⟨j',b'⟩ ne
    rw [tensor_apply]
    by_cases e : j' = j
    · rw [k.off b' (fun w => ne (Prod.ext e w)),map_zero]
    · simp [h.off j' e]

lemma same (h : Sends m i j x) {n} (k : Sends n i j x) (a) :
    m a i = n a i := by
  classical
  rw [(sends_iff ..).mp h,(sends_iff ..).mp k]

end Sends

lemma Section.sends [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]
    {e : ι → τ} {f : κ → υ} {m : Wire A ι κ} {n}
    (s : Section e f m n) {i j x} (h : Sends m i j x) :
    Sends n (e i) (f j) x where
  main := by
    classical
    rw [s.column,h.mul_apply,fwd_apply,ite_eq_left rfl,one_mul]
  off a ne := by
    classical
    rw [s.column,h.mul_apply,fwd_apply,ite_eq_right ne,zero_mul]

end OAI.NumberTheory.BSD.RADCOM.C02.Wire
