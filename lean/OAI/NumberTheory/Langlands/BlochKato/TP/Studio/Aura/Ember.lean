module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Mist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedStage

/-!
# The pigment on the palette
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Aura

variable (A : Aura K)

abbrev S := A.fixed.stage

abbrev bed := A.S.bed

abbrev paint (U) := A.S.F U

abbrev canvas (m : ℕ) [NeZero m] := A.paint (Coef.pair m)

abbrev eta (U) : A.fixed.M U →ₗ[A.E.R] (A.paint U).A := Lens.eta _ _

def glyph (U) : A.D.M U → (A.paint U).A := A.eta U ∘ A.L.ink U

def flare (m : ℕ) [NeZero m] (d : Paint K) (r : ℝ) : Set (A.canvas m).A :=
  A.glyph _ '' A.dye.low m d.1 r

def flareW (m : ℕ) [NeZero m] (d : Paint K) (r : ℝ) : Set ((A.canvas m).W d) :=
  {x | x.val ∈ A.flare m d r}

lemma mem_flare (m : ℕ) [NeZero m] (d : Paint K) (r : ℝ) (x : A.fixed.M (Coef.pair m)) :
    A.eta _ x ∈ A.flare m d r ↔ x ∈ A.mist m d r := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact ⟨y,hy,Lens.eta_inj _ _ e⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,rfl⟩

variable {I : ℕ → Type}

abbrev plates (f : ∀ n, I n → Paint K) (n : ℕ) :=
  ∀ i, (A.canvas (mg n)).W (f n i)

def plate (f : ∀ n, I n → Paint K) (n : ℕ) (r : ℝ) : Set (A.plates f n) :=
  {x | ∀ i, (x i).val ∈ A.flare (mg n) (f n i) r}

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
