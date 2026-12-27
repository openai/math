module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Map

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter
open CategoryTheory MonoidalCategory
open P2.Count (Scale)

variable {P : Places} {G : Rig} {σ : Scale}

/-- Compatible family of generic points specifying the recentering direction. -/
structure Aim (S : HSystem P G) where
  d (A : G) : S.gen.pt A
  act {A B} (e : A ≅ B) : e ◃ d A = d B
  ten (A B) : d A ⊗ₛ d B = d (A ⊗ B)
  blk {A B T} (s : SumFrame A B T) : s⟬d A, d B⟭ = d T
  centered (A) : Centered (d A)
  free (A) : S.h (d A) = 0
  dense (A) : Dense {x : S.gen.pt A | S.h x ≠ ⊤}

/-- Aim compatible with pre-anchor data. -/
structure Course (B : PRE P G σ) extends Aim B.toHSystem where
  label (A) : d (B.F.obj A) = B.c none 1 A

/-- Internal target: recenter the system on the same rig, retaining
systems mapping into the zero-direction part. -/
def Travel {B : PRE P G σ} (b : Course B) : Prop :=
  ∃ C : Anchored P G σ, Nonempty (Journey B C) ∧
    ∀ {H : Rig} {S : HSystem P H} (f : S.Embedding B.toHSystem 1),
      (∀ A, b.d (f.F.obj A) = 0) → Nonempty (S.Embedding C.toHSystem 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter
