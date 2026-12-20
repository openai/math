module
public import OAI.NumberTheory.HeckeWeil.G.Reset

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Conic W] [Blocks W]
variable {A : F}

/-- Clock hypothesis, in mark form. To approximate `tD`
there must be a family of points parameterized by scores
on finitely many marks. One may permute an added clock
according to the mark, leaving `y` (extended by the clock
origin) unchanged. -/
def Clocked (D y : W A) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (M : Type) (_ : Fintype M) (p : (M → ℝ) → W A) (d : M → ℝ),
      (∀ f s, p (fun m => f m + s) = shift (p f) s) ∧
      dist (p d) (dil t D) < ε ∧
      ∀ (I : Slots) (e : M → Equiv.Perm I) (f : I → ℝ),
        ∃ g : F.copy I ▣ A ⟶ᵍ F.copy I ▣ A,
          g ▷ᵍ (0 ⊗ᵍ y) = (0 ⊗ᵍ y) ∧
          g ▷ᵍ stack I (fun i => anchor (f i)) =
            stack I (fun i => p (fun m => f (e m i)))

variable {P : Type} {ν : P → ℝ} {S : Bare ν}

/-- A bound against every test. -/
def FeeBound (T : Tests S) (s : Finset P) {A} (x : S.X A) (a : ℝ) : Prop :=
  ∀ ⦃m z⦄, T.test m z → S.fee s x m z ≤ a

/-- Stable bound against every test after adjoining a clock. -/
def ChargeBound (T : Tests S) (s : Finset P) {A} (x : S.X A) (a : ℝ) : Prop :=
  ∀ I : Slots, FeeBound T s (S.X.o (S.F.copy I) ⊗ᵍ x) a

/-- Tangency condition. -/
def Touch {X : Type*} [Cone X] (D x y : X) : Prop :=
  Tendsto (fun t => dist (cadd (dil t D) x) (cadd (dil t D) y)) atTop (𝓝 0)

class ClockAPI : Prop where
  degen {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S}
      {s : Finset P} {A B : S.F} {D x y : S.X A} (hc : Clocked D y)
      (ht : Touch D x y) {z : S.X B} {a : ℝ} :
    ChargeBound T s (z ⊗ᵍ x) a → ChargeBound T s (z ⊗ᵍ y) a

end OAI.NumberTheory.HeckeWeil.G
