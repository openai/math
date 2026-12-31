module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sky

/-!
# Arc-recovery criterion

Part of the backend for compact comparison in Paper 9, based on Synthetic II.
States the wire-recovery property used for low degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album

variable {R : Type} [Ring R] {W : Nominal R} {M : Coef} {S : Finset VPlace}

/-- Left-action cocycle on Galois with nominal values. -/
structure Crossed (a : Dye M) (c : AbsGal ℚ → W.val M) : Prop where
  lc : IsLocallyConstant c
  mul : ∀ g h, c (g * h) = W.map (a g) (c h) + c g

/-- Either already through level N or an unramified character and long period. -/
def Quiet (a : Dye M) (N : Level) (B : ℝ) (v : VPlace) (c : AbsGal ℚ → W.val M) :=
  (∀ g ∈ N, c g = 0) ∨
  (∀ g x, a g x = x) ∧ ∃ q : FinPlace ℚ, q.toPlace = v ∧
    B ≤ Real.log (q.p.val : ℝ) ∧
    ∀ τ ∈ AbsGal.inertia q.Comp, c (q.loc.galMap τ) = 0

variable (A : Album W)

/-- The compatibility assumption. At the root coordinate of an edge:
nominal + leaf - root is zero in principal parts.
The local inputs are cocycles on *absolute* Galois. -/
def Links (a : Dye M) (B : ℝ) (c : ↥S → AbsGal ℚ → W.val M)
    (x : ∀ i, A.p S M (Fan.vertex i)) : Prop :=
  ∀ i j, i ≠ j → ∀ X : Fan, X.Short B → X.face = {i,j} → X.root = i →

    ∀ (hi : X ≤ Fan.vertex i) (hj : X ≤ Fan.vertex j),
    (A.curve M X.test).mkP S ((A.fil M X.test).mer S)
        (fun v => A.showAt X.test v (fun g => c v (g i * (g j)⁻¹))) +
      A.send S a hj (x j) - A.send S a hi (x i) = 0

/-- Use place-valued functions as a vertex cochain via nominal showings. -/
def vertices (y : ↥S → AbsGal ℚ → W.val M) (i) : A.p S M (Fan.vertex i) :=
  (A.curve M (Fan.vertex i).test).mkP S _
    (fun v => A.showAt (Fan.vertex i).test v (fun g => y v (g i)))

/-- Recovery at coarse level N. The cocycle factoring through N is produced, not
assumed. -/
def Recovers (N : Level) (B : ℝ) :=
  ∀ {S : Finset VPlace}, Scene S B → ∀ (M : Coef) (a : Dye M),
    a.Good S → (∀ g ∈ N, ∀ x, a g x = x) →
    ∀ (c : ↥S → AbsGal ℚ → W.val M),
    (∀ v, Crossed a (c v)) → (∀ v : ↥S, Quiet a N B v (c v)) →
    ∀ (x : ∀ i, A.p S M (Fan.vertex i)), A.Links a B c x →
    ∃ (r : AbsGal ℚ → W.val M) (y : ↥S → AbsGal ℚ → W.val M),
    Crossed a r ∧ (∀ g ∈ N, r g = 0) ∧
    (∀ v, IsLocallyConstant (y v)) ∧
    (∀ v g σ, y v (g * v.val.loc.galMap σ) = y v g) ∧
    (∀ v g h, r g = c v g + W.map (a g) (y v h) - y v (g*h)) ∧
    x = A.vertices y


def Cubic (N : Level) :=
  ∀ g : AbsGal ℚ, (∀ z : AlgClosure ℚ, z ^ 3 = 1 → g z = z) → g ∈ N

structure RecoversArcs : Prop where
  any (N : Level) : ∃ B > 0, A.Recovers N B
  cubic (N : Level) : Cubic N → A.Recovers N (Real.log 3)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album
