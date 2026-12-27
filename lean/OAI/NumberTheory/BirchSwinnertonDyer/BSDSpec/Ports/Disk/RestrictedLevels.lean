module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Faces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Linear


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false

open CategoryTheory Limits Laurent

namespace Disk

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}

/-- Inclusion of the lane fixed by `f`: test by `1-f` into rate
`q'`, use kernel subobject with induced ball. Here `f` is constant
in the complex parameter, so use the constant coefficient.
Compare `Restricted.Fixed`. -/
def FixedLane {C : Canvas B} {X : D.Obj} {U V : C.C}
    (q q' : ℝ → ℝ) (h : C.base V = D.lane X)
    (f : X ⟶ X) (j : U ⟶ V) : Prop :=
  (∀ n, C.coeff j (n + 1) = 0) ∧
  ∃ test : V ⟶ V, Gauged q q' h h (𝟙 X - f) test ∧ TotalGauged q q' h h (𝟙 X - f) test ∧
    let ι := B.draw.map (C.coeff j 0)
    let S := kernelSubobject (B.draw.map (C.coeff test 0))
    (∃ e : B.draw.obj (C.base U) = S, ι = eqToHom e ≫ S.arrow) ∧
      ∀ r W (x : Sec L (B.draw.obj (C.base U)) W),
        B.ball _ r x ↔ B.ball _ r (readout L ι x)

/-- Restricted realization at levels `q`, with `q'` used
for testing fixity. Cohomology (in any reading) and evaluated
log determinants of the restricted model are as for the masked one. -/
def Restricts (C : Canvas B) (Q : Pair D) (f : ∀ i, Q.R i ⟶ Q.R i) (R : Pair D)
    (q q' : ℤ → ℝ → ℝ) : Prop :=
  ∃ (A M K : BPair C.C) (h : FixedPair Q C q A) (j : ∀ i, K.R i ⟶ A.R i),
    (∀ i,
      FixedLane (q i) (q' i) (h.lanes i) (f i) (j i) ∧
      j i ≫ A.a i = K.a i ≫ j (i+1) ∧
      j i ≫ A.b i = K.b i ≫ j (i+1+1) ∧
      j i ≫ A.c i = K.c i ≫ j (i+1) ∧
      j i ≫ A.p i = K.p i ≫ j i) ∧
    FixedPair R C q M ∧ MatchLevels C K M ∧
    ∀ i z, B.Priceable ((rows K).pivot i z) ∧ (rows K).u i z = R.det i z

/-- Restricted realization works for any mask of jumping pairs.
Use double speed for testing fixity. -/
def RestrictedLevels (C : Canvas B) (D : Dock B) : Prop :=
  ∀ Q f (R : Pair D), Masks Q f R → Q.Jumps → R.Jumps →
    (∀ t, 0 < t → Restricts C Q f R (fun _ => Dock.stretch t)
      (fun _ => Dock.stretch (2*t))) ∧
    ∃ m, ∀ s, LinearSchedule m s →
      Restricts C Q f R (fun i d => s i * d) (fun i d => 2 * s i * d)

end Disk

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
