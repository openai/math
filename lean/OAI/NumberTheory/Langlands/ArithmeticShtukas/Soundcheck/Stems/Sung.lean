module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.Velocity

/-!
# Horizontal wave compatibility at cyclotomic samples
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck

open CategoryTheory.Langlands

open ArithmeticIntersections EN

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {S : WireSys N} {F : TFun N (FB C)}
variable {p : Nat.Primes}

/-- Samples at rotated powers. -/
structure Stems (s : Soundcheck p S F) where
  lag : s.I → ℤ
  amp : s.I → ℤ_[p]ˣ
  z_eq (i) : s.z i = Cyc.pow (amp i) (Cyc.base p (lag i))
  rung : ℕ → S.Sub

variable {s : Soundcheck p S F} (t : s.Stems)
  (B : Base) {K : LabelKit} (N₀ : Sky K B.R)
  (e : (B.prime p).Eval) (wire : Lab K → N)
  (draw : ∀ {A}, State (N₀.fiber e) A → (LForm.base (F (wire A))).Cell)
  [VelocityKit.{0}] [S.Complete]

def Stems.Sung : Prop :=
  ∀ (E : GField) (n : ℕ) (ζ : E), IsPrimitiveRoot ζ (p.val ^ n) →
    ∀ {A} (x : TimeGroup Gal(E/ℚ) → State N₀.gen A), Horizontal.Wave B N₀ E x →
      (∀ z (g : Gal(E/ℚ)), g ζ = ζ → x (z * (1,g)) = x z) →
    ∃ f : S.Flag (wire A), (∀ r, (t.rung n).mem (f.ge r)) ∧
      ∀ i, ∃ g : Gal(E/ℚ),
        g⁻¹ ζ = ζ ^ (PadicInt.toZModPow n (t.amp i).val).val ∧
        ∀ T : ℝ, 0 ≤ T →
          ((LForm.base (F (wire A))).velocity ((s.still i).flag f)).ray 0 T =
            draw (N₀.fiberSun e (dilate T
              (x (Multiplicative.ofAdd (t.lag i * logPrime p), g))))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck
