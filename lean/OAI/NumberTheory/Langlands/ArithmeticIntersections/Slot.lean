module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Word
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Vec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Page
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.DigitScale
public import OAI.NumberTheory.Langlands.Digit.Ordinary
public import OAI.ArithmeticGeometry.Langlands.LetterDefs

/-!
# Ordinary digit slot

Scalar congruences imposed at all axes. We use additive rounded
depths. The modulus serves as precision; for intended applications
a high enough power of p (see `Precise`).
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter

section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] (l : ℕ+)
local notation "T" => AinfOrder p K
local notation "D" => (ι → OKMod K l)

/-- Coordinate plate and its reduction. -/
def plate (I : Ideal T) : Submodule (AinfC p) (ι → T) :=
  (Submodule.pi Set.univ (fun _ => I)).restrictScalars (AinfC p)

omit [Fintype ι] in
theorem mem_plate (I : Ideal T) (x : ι → T) :
    x ∈ plate p K ι I ↔ ∀ i, x i ∈ I :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

def ink (I : Ideal T) : Raw p (DA p D) :=
  (plate p K ι I).map ((inc p _).comp (page p K ι l))

theorem ink_mono : Monotone (ink p K ι l) := by
  intro I J h
  refine Submodule.map_mono ?_
  intro x hx
  rw [mem_plate] at *
  exact fun i => h (hx i)

theorem ink_le_std (I : Ideal T) : ink p K ι l I ≤ Digit.std p _ := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨_,rfl⟩

@[simp] theorem ink_top : ink p K ι l ⊤ = Digit.std p _ := by
  apply le_antisymm (ink_le_std ..)
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := page_surjective p K ι l x
  exact ⟨x, (mem_plate ..).mpr (fun _ => trivial), rfl⟩

end

variable {o : OrdFrame} {p : ℕ} [Fact p.Prime] {F : GField}
  (ι : F →+* Cp p) (m : Axes o) (W : Width o)

/-- Use coordinate-congruence kernel for a sequence of ideal families. -/
def readInk (I : ℕ → ℝ → Ideal (AinfOrder p F)) :
    OShell p (vec F m W) :=
  fun n u => ink p F _ (W.L n) (I n u)

theorem readInk_mono : Monotone (readInk (p := p) (F := F) m W) :=
  fun _ _ h n u => ink_mono _ _ _ _ (h n u)

theorem readInk_le_std (I : ℕ → ℝ → Ideal (AinfOrder p F)) :
    readInk m W I ≤ (o.digitScale.geom p _).std :=
  fun _ _ => ink_le_std ..

variable (X : Profile F.G)

/-- The slit ideal at vertical power v (zero for horizontal slots). -/
def slotIdeal (v : ℕ → ℕ) (H : ℝ) (n : ℕ) (u : ℝ) : Ideal (AinfOrder p F) :=
  boxSlice p ((p : AinfOrder p F)^ (v n) *
    word ι (rollN X p u n.factorial))
    (roundDepth p n.factorial H u)

def slotV (v : ℕ → ℕ) (H : ℝ) : OShell p (vec F m W) :=
  readInk m W (slotIdeal ι X v H)

/-- Horizontal slot. -/
def slot (H : ℝ) : OShell p (vec F m W) :=
  slotV ι m W X 0 H

/-- Enough precision for an ideal family, literally. -/
def Precise (I : ℕ → ℝ → Ideal (AinfOrder p F)) : Prop :=
  ∀ᶠ n in o.U.f, ∀ u ∈ slit p, ((W.L n : ℕ) : AinfOrder p F) ∈ I n u

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
open First

variable {o : OrdFrame}

/-- Pure modulus condition to use ordinary digits. -/
def Width.Pure (W : Width o) (p : ℕ) : Prop :=
  ∀ n, ∃ k : ℕ, (W.L n : ℕ) = p^k

theorem ppow_pure (p : Nat.Primes) (s : ℝ) : (o.ppow p s).Pure p :=
  fun _ => ⟨_,rfl⟩

theorem Width.Pure.vec {W : Width o} {p : ℕ} (h : W.Pure p) (K : Type) [Field K] (m : Axes o)
    (n : ℕ) : Digit.PPower p (First.vec K m W n) := by
  obtain ⟨k,e⟩ := h n
  refine ⟨k, ?_⟩
  rw [← e]
  intro x
  ext
  simp [nsmul_eq_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
