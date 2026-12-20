module
public import OAI.NumberTheory.BSD.RADCOM.C02.Listen
public import OAI.NumberTheory.BSD.RADCOM.C02.Mark
public import OAI.NumberTheory.BSD.RADCOM.C02.Box

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.HeckeWeil G AR

variable {F : Frame} {τ : Type}

namespace Mark

variable {W : Web (frame F τ)}

/-- Tensor with an empty-layout point. -/
def paste {A B : F} {L : Layout τ} (x : base W A) (y : W (B ⌢ₘ L)) :
    W ((A ▣ B) ⌢ₘ L) :=
  (F.id _ ⌣ₘ Layout.Hom.left L) ▷ᵍ
    ((show W (A ⌢ₘ Layout.empty) from x) ⊗ᵍ y)

/-- Add extra legs at origin. -/
def pad {A : F} (L : Layout τ) (x : base W A) : W (A ⌢ₘ L) :=
  (F.unitor A ⌣ₘ Layout.Hom.refl L) ▷ᵍ paste x (0 : W (F.unit ⌢ₘ L))

/-- Cancel the base unit register in arrays on fixed rows. -/
def cancel (F : Frame) [Copies F] (I : Slots) (L : Layout τ) :
    (I ▤ (F.unit ⌢ₘ L)) ⟶ᵍ (F.copy I ⌢ₘ L) :=
  (F.unitor _, .refl L)

end Mark

namespace Enlarge

open C02 Layout Mark
open scoped Classical

variable [Copies F] {S : Signals F} {σ : Type*} {α : τ → Type}

/-- Prepared sample: marked web plus base signal interpretation. -/
structure Meter (S : Signals F) (τ : Type) where
  W : Web (Mark.frame F τ)
  [lat : Lat W]
  [loose : Loose W]
  play : Run S (base W)

attribute [instance] Meter.lat Meter.loose

/-- Omit extra legs. -/
abbrev Meter.room (r : Meter S τ) : Room S :=
  { W := base r.W, play := r.play }

/-- Rational-box interpretation. Values on non-good boxes are arbitrary. -/
abbrev Paint (W : Web (Mark.frame F τ)) (α : τ → Type) :=
  (L : Layout τ) → (I : Slots) → QBox I (L.Letters α) → W (F.copy I ⌢ₘ L)

/-- Laws of rational-box interpretation. -/
structure BoxLaws [∀ t, Fintype (α t)] {W : Web (Mark.frame F τ)}
    [Lat W] [LooseData W] (pt : Paint W α) : Prop where
  mono (L : Layout τ) (I : Slots) (x y : QBox I (L.Letters α)) :
    x.Good → y.Good → x ≤ y → pt L I x ≤ pt L I y
  units (L) (I : Slots) : pt L I (QBox.units ..) = 0
  shift (L : Layout τ) (I : Slots) (s : ℝ) (x : QBox I (L.Letters α)) :
    x.Good → pt L I (x.shift s) = shift (pt L I x) s
  perm (L : Layout τ) (I J : Slots) (e : I ≃ J) (x : QBox I (L.Letters α)) :
    x.Good → pt L J (x.perm e) = (F.perm I J e ⌣ₘ .refl L) ▷ᵍ pt L I x
  stack (L : Layout τ) (I J : Slots) (x : I → QBox J (L.Letters α)) :
    (∀ i, (x i).Good) → pt L (I.prod J) (QBox.stack I x) =
      (F.fuse I J ⌣ₘ .refl L) ▷ᵍ lstk I (fun i => pt L J (x i))
  mix (L : Layout τ) (I : Slots) (g : I.GLQ) (x : QBox I (L.Letters α)) :
    x.Good → (cancel F I L)⁻¹ᵍ ▷ᵍ pt L I (x.mix g) =
      lmix I g ((cancel F I L)⁻¹ᵍ ▷ᵍ pt L I x)
  relabel (L M : Layout τ) (I : Slots) (h : L.Hom M) (x : QBox I (L.Letters α)) :
    x.Good → pt M I (x.relabel (h.relabel α)) = (F.id _ ⌣ₘ h) ▷ᵍ pt L I x
  prod (L M : Layout τ) (I J : Slots)
      (x : QBox I (L.Letters α)) (y : QBox J (M.Letters α)) :
    x.Good → y.Good →
    pt (L ++ₗ M) (I.prod J) ((x.prod y).relabel (pack L M α)) =
      (F.fuse I J ⌣ₘ .refl (L ++ₗ M)) ▷ᵍ (pt L I x ⊗ᵍ pt M J y)

/-- Distances between rational-box points common across samples. -/
def Common (W : σ → Web (Mark.frame F τ)) (pt : ∀ a, Paint (W a) α) : Prop :=
  ∀ (a b : σ) (L : Layout τ) (I : Slots) (x y : QBox I (L.Letters α)),
    x.Good → y.Good →
    dist (pt a L I x) (pt a L I y) = dist (pt b L I x) (pt b L I y)

/-- Fixed-row gates are fixed permutations, uniformly across samples. -/
def Rigid (W : σ → Web (Mark.frame F τ)) : Prop :=
  ∀ (I J : Slots) (g : F.copy I ⟶ᵍ F.copy J), ∃ e : I ≃ J,
    ∀ (a : σ) (L : Layout τ) (x : W a (F.copy I ⌢ₘ L)),
      (g ⌣ₘ .refl L) ▷ᵍ x = (F.perm I J e ⌣ₘ .refl L) ▷ᵍ x

/-- Hypotheses used on the comparison functional. -/
structure TestDiff (Δ : (σ → ℝ) →ₗ[ℝ] ℝ) : Prop where
  const (c : ℝ) : Δ (fun _ => c) = 0
  bound {f : σ → ℝ} {B : ℝ} : (∀ a, |f a| ≤ B) → |Δ f| ≤ 2 * B

/-- Pair a broadcast with a test point tensored with an extra factor. -/
def Meter.boxPair (r : Meter S τ) {A B C : F} {L : Layout τ}
    (z : Broadcast S A) (g : A ⟶ᵍ (B ▣ C))
    (m : Cue B) (t : ℝ) (x : r.W (C ⌢ₘ L)) : ℝ :=
  rayPair (fun s => pad L (g ▷ᵍ z.run r.play s)) (paste (m.run (base r.W) t) x)

def ComparesBoxes (r : σ → Meter S τ) (pt : ∀ a, Paint (r a).W α)
    (Δ : (σ → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ {A B : F} (z : Broadcast S A) (m : Cue B) (t : ℝ), 0 < t →
    ∀ (I : Slots) (g : A ⟶ᵍ (B ▣ F.copy I))
      (L : Layout τ) (x : QBox I (L.Letters α)), x.Good →
      Δ (fun a => (r a).boxPair z g m t (pt a L I x)) ≤ c * z.cost

end Enlarge
end OAI.NumberTheory.BSD.RADCOM
