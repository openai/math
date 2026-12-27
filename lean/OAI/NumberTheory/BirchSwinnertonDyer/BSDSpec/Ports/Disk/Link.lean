module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Exact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk

open CategoryTheory BSDSpec.Laurent Exact

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {C : Canvas B}

def toEntry {X Y : C.C} (f : X ⟶ Y) : Entry (C.base X) (C.base Y) where
  val z := C.shift f z 0 0
  coeff d := C.shift f d.c d.r

def toFamily (A : BPair C.C) : Family C where
  R := A.R
  a j := toEntry (A.a j)
  b j := toEntry (A.b j)
  c j := toEntry (A.c j)
  k j := toEntry (A.p j - 𝟙 _)

def Applies (A : BPair C.C) : Prop :=
  let F := toFamily A
  F.rows = rows A ∧ Hyp F ∧
    ∀ G : ℂ → F.Fold, (∀ z, Folded F z (G z)) → ∀ z, RapidNear F G z

/- Existence of the realizations for these schedules (possibly after increasing
m) is provided separately by FixedLevels for every jumping pair. -/
def Links (D : Dock B) (S : Spray B) : Prop :=
  Exact.Result S ∧ ∀ Q : Pair D, Q.Jumps →
    (∀ t : ℝ, 0 < t → ∀ A, FixedPair Q S.C (fun _ => Dock.stretch t) A → Applies A) ∧
    (∃ m, ∀ s, LinearSchedule m s → (∃ n : ℕ, ∀ i : ℤ, (s i)⁻¹ ≤ (2 + |(i : ℝ)|)^n) →
      ∀ A, FixedPair Q S.C (fun i d => s i * d) A → Applies A)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk
