module

public import OAI.NumberTheory.BSD.C11.C.Gauge.Defs
public import OAI.NumberTheory.BSD.C11.C.GrLim.Defs
public import OAI.NumberTheory.BSD.Cat.Diag

/-!
# Matching interface

The limit of the graded initial families is matched to another gauged family,
adjusting the twist on each label. The single-letter instance will come
from interpolation. We also propagate the match to external powers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage Obj HeckeWeil.AR Filter

/-- The label-dependent twist on the parameter space, and degrees on paths. -/
structure Offset (ι ℓ : Type) where
  theta : ℓ → Line (pow ι).sp
  slope : ℓ → (ι → ℤ) → ℤ

variable {ι ℓ : Type} {C : Stage} {W : C.Obj}

namespace Offset

variable (O : Offset ι ℓ)

def «on» (l : ℓ) (t : ι → Tors) (w : ι → ℤ) : Line M.sp :=
  (O.theta l).pull (track t w).hom

def Valid : Prop :=
  ∀ l t w, Deg (O.on l t w) (O.slope l w)

def Centered (e : ℓ → W.End) : Prop :=
  ∀ w, ∑ᶠ l, len (e l).range * O.slope l w = 0

def Positive (w : ι → ℤ) (d : ℤ) : Prop :=
  0 < d ∧ ∀ l, 0 < d + O.slope l w

def Large (w : ι → ℤ) (d : ℤ) (A : Finset Tors) : Prop :=
  d < A.card ∧ ∀ l, d + O.slope l w < A.card

def letter (T : ℓ → Matrix (Fin 2) (Fin 2) ℤ) : Offset (Fin 2) ℓ where
  theta l := mat (T l) .id
  slope l w := dotProduct w ((T l).mulVec w)

end Offset

variable [Fintype ι] {C₀ : ℕ → Stage} {W₀ : ∀ n, (C₀ n).Obj}

namespace GrLim

variable (g : GrLim W₀ W)

/-- Degeneration of the initial (stagewise) codes. -/
def code (G₀ : ∀ n, Gauge (W₀ n) ι) (t : ι → Tors) (w : ι → ℤ)
    (H : Line M.sp) (A : Finset Tors) : (C.copies A W).Cut :=
  g.cut (fun n => (G₀ n).code t w H A)

/-- Projection hypothesis: injectivity on as many arguments as the adjusted degree.
Only required for a two-axis letter and primitive directions. -/
def Projects (G₀ : ∀ n, Gauge (W₀ n) (Fin 2)) (O : Offset (Fin 2) ℓ) (e : ℓ → W.End) :
    Prop :=
  ∀ w, Prim w → ∀ d, O.Positive w d → ∀ t H, Deg H d →
    ∀ A, O.Large w d A → ∀ l B, ∀ h : B ⊆ A, (B.card : ℤ) = d + O.slope l w →
      ∀ x ∈ (Obj.Hom.piMap (fun _ => e l)).map (g.code G₀ t w H A),
        (∀ r hr, x ⟨r,h hr⟩ = 0) → x = 0

end GrLim
namespace Gauge

/-- The projected codes agree at the specified path, twist and sample. -/
def Agree (G : Gauge W ι) (g : GrLim W₀ W) (G₀ : ∀ n, Gauge (W₀ n) ι)
    (O : Offset ι ℓ) (e : ℓ → W.End) (t : ι → Tors) (w : ι → ℤ)
    (H : Line M.sp) (A : Finset Tors) : Prop :=
  ∀ l, (Obj.Hom.piMap (fun _ => e l)).map (g.code G₀ t w H A) =
    (Obj.Hom.piMap (fun _ => e l)).map (G.code t w (H + O.on l t w) A)

/-- Agreement for all high twists in a direction. -/
def Matches (G : Gauge W ι) (g : GrLim W₀ W) (G₀ : ∀ n, Gauge (W₀ n) ι)
    (O : Offset ι ℓ) (e : ℓ → W.End) (w : ι → ℤ) : Prop :=
  ∀ᶠ d : ℤ in atTop, ∀ t H, Deg H d → ∀ A, O.Large w d A → G.Agree g G₀ O e t w H A

/-- The matching **setup**, NOT asserting agreement yet. -/
structure Matched (G : Gauge W ι)
    (k : C.Scalars Kalg) (k₀ : ∀ n, (C₀ n).Scalars Kalg) (u : Ultrafilter ℕ)
    (g : GrLim W₀ W) (G₀ : ∀ n, Gauge (W₀ n) ι)
    (O : Offset ι ℓ) (e : ℓ → W.End) : Prop where
  good : G.Good k
  initial : ∀ n, (G₀ n).Good (k₀ n)
  grGood : g.Good u k₀ k
  valid : O.Valid
  diag : Diag e
  centered : O.Centered e
  stable : ∀ l, g.Stable (e l)
  acts : ∀ l, G.Acts (e l)

/-- A matched letter. -/
structure Letter (G : Gauge W (Fin 2))
    (k : C.Scalars Kalg) (k₀ : ∀ n, (C₀ n).Scalars Kalg) (u : Ultrafilter ℕ)
    (g : GrLim W₀ W) (G₀ : ∀ n, Gauge (W₀ n) (Fin 2))
    (O : Offset (Fin 2) ℓ) (e : ℓ → W.End) : Prop
    extends G.Matched k k₀ u g G₀ O e where
  matches_dir : ∀ w, Prim w ∨ w = 0 → G.Matches g G₀ O e w
  high : ∀ w, Prim w → G.HighMDS w
  acts_of_stable : ∀ a, g.Stable a → (∀ l, Commute a (e l)) → G.Acts a

/-- A matched word. Agreement in directions primitive-or-zero on each row;
high interpolation (detection at d) in the single-row primitive case. -/
structure Word {J : Type} [Fintype J] (G : Gauge W (J × Fin 2))
    (k : C.Scalars Kalg) (k₀ : ∀ n, (C₀ n).Scalars Kalg) (u : Ultrafilter ℕ)
    (g : GrLim W₀ W) (G₀ : ∀ n, Gauge (W₀ n) (J × Fin 2))
    (O : Offset (J × Fin 2) ℓ) (e : ℓ → W.End) : Prop
    extends G.Matched k k₀ u g G₀ O e where
  matches_dir : ∀ w, (∀ j, Prim (atRow w j) ∨ atRow w j = 0) → G.Matches g G₀ O e w
  high : ∀ w j, Prim (atRow w j) → (∀ j', j' ≠ j → atRow w j' = 0) → G.HighMDS w

end Gauge
end OAI.NumberTheory.BSD.C11
