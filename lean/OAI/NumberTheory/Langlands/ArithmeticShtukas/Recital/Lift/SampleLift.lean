module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Stems.Sung

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open CategoryTheory.Langlands

open LatticeModifications ArithmeticIntersections Meters EN

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {p : Nat.Primes}

variable [VelocityKit.{0}] [TensorMeasured (FG C)] {N : Ac.{0}} [Tensor N]
  {S : WireSys N} [S.Complete] {F : TFun N (FB C)}
  {s : Soundcheck p S F} {t : s.Stems}

variable {G : Geo finiteKit}

/-- Specializing horizontal row flags. -/
def Lift (t : s.Stems) (M : PhysicalModel p G) (wire : Lab finiteKit → N)
    (draw : ∀ {A}, State G A → (LForm.base (F (wire A))).Cell) : Prop :=
  ∀ {m : ℕ} (b : Tone p m) (i : ℕ), b.I = {i} →
    ∃ f : S.Flag (wire (leaf p m)), (∀ r, (t.rung (b.n+i+1)).mem (f.ge r)) ∧
      ∀ j T, 0 < T →
        ((LForm.base (F _)).velocity ((s.still j).flag f)).ray 0 T =
          draw (b.Z M (s.z j) T)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
