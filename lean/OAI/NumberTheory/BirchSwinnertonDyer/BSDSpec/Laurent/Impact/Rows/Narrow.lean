module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Lifts

/-!
# Face objects at shorter horizons

Three equivalent ways to form face sections:
* over the face and all larger faces;
* over just this face;
* over this face with a fixed root in the face.

Each still works at any shorter positive horizon; and with that
horizon even on stars with only plain (color-independent) windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Impact

namespace Rows

variable {C : Type 1} [LargeCategory C] [Abelian C]
  {J : Finset ℝ} {X : Cpx C}

section
variable {A : Type} [Preorder A]
  {face : A → Finset ℝ} {V : A → C}
  (R : Rows J face V X) (p : A → Prop)

abbrev along {a b : Subtype p} (h : a ≤ b) :
    V a.val ⟶ V b.val := R.res h

/-- UPs using stars in the smaller locus p. -/
structure Also (root : A → ℝ) : Prop where
  over (s : Faces J) : Represents (R.along p) (fun a => s.val ⊆ face a.val)
    (fun a h => R.leg s a.val h)
  here (s : Faces J) : Represents (R.along p) (fun a => face a.val = s.val)
    (fun a h => R.leg s a.val h.ge)
  fixed (s : Faces J) (i : ℝ) : i ∈ s.val →
    Represents (R.along p) (fun a => face a.val = s.val ∧ root a.val = i)
      (fun a h => R.leg s a.val h.1.ge)

end


variable {S : Finset Nat.Primes} {W : World S} {I : Finset ℝ}
    {V : Windmill (Mode.glob (W := W)) I → C}

def Narrow (R : Rows J (fun a => a.val.face) V X) : Prop :=
  ∀ ℓ, 0 < ℓ → ℓ ≤ reach S →
    R.Also (fun a => a.val.Short ℓ) (fun a => a.val.root) ∧
    R.Also (fun a => a.val.Plain ∧ a.val.Short ℓ) (fun a => a.val.root)

end Rows
end BSDSpec.Laurent.Impact

end OAI.NumberTheory.BirchSwinnertonDyer
