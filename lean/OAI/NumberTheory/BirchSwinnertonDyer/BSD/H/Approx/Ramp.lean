module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BoxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelBand

/-!
# Tape criterion for box rays

Premises of a `Gen` (global pressure guarantee) constructor. See `Box` here
for the main result. The criterion applies when all operations are repeated
box observations on a single letter, with band profiles as here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
open _root_.Filter Filter Topology Row Model P2
open BSD.P2.Count (Scale)
open scoped NumberField

/-- A ramp approximating the linear profile on an open band. -/
structure Ramp (B : FreqBox) where
  ψ : ℝ → ℝ
  continuous : Continuous ψ
  nonneg : ∀ r, 0 ≤ ψ r
  le : ∀ r, 0 ≤ r → ψ r ≤ r
  off : ∀ r ∉ Set.Ioo B.a B.b, ψ r = 0

/-- We allow any pointwise convergence. -/
def Sharpens {B : FreqBox} (p : ℕ+ → Ramp B) : Prop :=
  ∀ r ∈ Set.Ioo B.a B.b, Tendsto (fun R => (p R).ψ r) atTop (𝓝 r)

/-- A rotation. -/
abbrev Rotation := Base ≃ₗᵢ[ℝ] Base

def turn (Q : Rotation) (e : Axis) : Axis :=
  ⟨Q e, (Q.norm_map _).trans e.property⟩

variable {F : Level} {σ : Scale}

/-- Structure used for single-letter operations. -/
def form (D : Model.Shade F) (B : FreqBox) (m : ℕ) (v : FPlace F)
    (e : Axis) : BoxShape v.p D.K :=
  { shell := ⟨e, B.a, B.a_pos⟩
    page := default
    σ := D.branch v
    m }

/-- Description of the single-letter observation after any rotation.
`L` is already scaled by k, `m` is rounded thickness. -/
def TrailsBand (D : Model.Shade F) {B : FreqBox} (m : ℕ)
    (P : Ramp B) (L : ℝ) (v : FPlace F)
    {M : ℕ} (Y : Reel Temp (CPlus v.p) (Model.Letter D.K M)) : Prop :=
  ∀ Q : Rotation, BoxOp (form D B m v (turn Q north)) (readLetter D.K M)
    (Reel.map (fun _ => Space.map Q) Y) 0
    (.branch fun q => L * P.ψ (horizontal (turn Q north) q))

/-- Side lengths are divisible by the needed depths, at all places used. -/
def DeepBox (s : Finset (FPlace F)) (B : FreqBox) (M : Radix σ) : Prop :=
  ∀ (v : s) (n : ℕ), v.val.p.val ^ rounds σ B.h n ∣ M n

variable {s : Finset (FPlace F)}

/-- A left realization by repeated copies of a full box. -/
def BoxTape (D : Model.Shade F) (c : Count.Coords σ)
    {B : FreqBox} (P : ℕ+ → Ramp B) (M : Radix σ)
    {A : Shape Tick} (y : Wagon s A) : Prop :=
  ∀ i : Shot, ∃ e : ∀ t, A ⟨i,t⟩ ≃ (Fin i.N → c i.n → Model.Letter D.K (M i.n)),
    ∀ r > (0:ℝ), ∀ v : s,
      ∃ Y : Reel Temp (CPlus v.val.p) (Model.Letter D.K (M i.n)),
        TrailsBand D (rounds σ B.h i.n) (P i.R) (σ.k i.n * r) v.val Y ∧
        ∀ t, ∃ a, y r v ⟨i,t⟩ =
          (∏ j : Fin i.N, ∏ k : c i.n, Factor.pull (fun x => e t x j k) (Y t)) *
            Factor.cash a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
