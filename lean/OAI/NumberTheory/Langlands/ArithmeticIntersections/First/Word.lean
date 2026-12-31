module

public import OAI.NumberTheory.Langlands.Profile.Roll
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchDefs

/-!
# Equation read on a slit

`word` is the product of all branch letters, with given multiplicities
(used with `rollN`). Index convention: `(k,g)` means `x = u + k log p`,
branch evaluation via Frobenius `-k` and embedding `ι ∘ g⁻¹`.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

variable {F : GField} {p : ℕ} [Fact p.Prime] (ι : F →+* Cp p)

def readColor (g : F.G) : F →+* Cp p :=
  ι.comp (g⁻¹).toRingEquiv.toRingHom

def seed (z : ℤ × F.G) : AinfOrder p F :=
  AinfOrder.branch p (readColor ι z.2) (-z.1)

def word (m : ℤ × F.G →₀ ℕ) : AinfOrder p F :=
  m.prod fun z a => seed ι z ^ a

def rollN (X : Profile F.G) (p : ℕ) [Fact p.Prime] (u : ℝ) (n : ℕ) :
    ℤ × F.G →₀ ℕ :=
  (X.roll p u).mapRange (fun a : ℝ => ⌈n * a⌉₊) (by simp)

@[simp] theorem word_zero : word ι 0 = 1 := Finsupp.prod_zero_index

theorem word_add (m n : ℤ × F.G →₀ ℕ) : word ι (m+n) = word ι m * word ι n :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)

theorem word_dvd {m n : ℤ × F.G →₀ ℕ} (h : m ≤ n) : word ι m ∣ word ι n := by
  obtain ⟨a, rfl⟩ := exists_add_of_le h
  rw [word_add]
  exact dvd_mul_right ..

@[simp] theorem word_single (z : ℤ × F.G) (a : ℕ) :
    word ι (Finsupp.single z a) = seed ι z ^ a :=
  Finsupp.prod_single_index (pow_zero _)

variable (p) (X Y : Profile F.G) (u : ℝ) (n : ℕ)

theorem rollN_apply (z : ℤ × F.G) : rollN X p u n z = ⌈n * X.roll p u z⌉₊ := rfl

@[simp] theorem rollN_zero : rollN (0 : Profile F.G) p u n = 0 := by simp [rollN]

theorem rollN_mono {X Y : Profile F.G} (h : X ≤ Y) :
    rollN X p u n ≤ rollN Y p u n :=
  fun _ => Nat.ceil_mono <| mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg n)

@[simp] theorem rollN_sup :
    rollN (X ⊔ Y) p u n = rollN X p u n ⊔ rollN Y p u n :=
  Finsupp.ext fun _ => (show Monotone (fun a : ℝ => ⌈n*a⌉₊) from fun _ _ ha =>
    Nat.ceil_mono <| mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)).map_sup _ _

@[simp] theorem rollN_inf :
    rollN (X ⊓ Y) p u n = rollN X p u n ⊓ rollN Y p u n :=
  Finsupp.ext fun _ => (show Monotone (fun a : ℝ => ⌈n*a⌉₊) from fun _ _ ha =>
    Nat.ceil_mono <| mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)).map_inf _ _

theorem rollN_support :
    (rollN X p u n).support ⊆ (X.roll p u).support := by
  intro z
  simp only [Finsupp.mem_support_iff, rollN_apply]
  contrapose!
  intro h
  simp [h]

theorem rollN_step {X : Profile F.G} (h : X.Step) :
    StepOn (fun u => rollN X p u n) (Digit.slit p) :=
  (h.roll p).map (Finsupp.mapRange _ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
