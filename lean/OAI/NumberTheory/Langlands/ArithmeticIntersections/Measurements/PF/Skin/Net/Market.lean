module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Pair

/-!
# Matched market

Restricting sensor comparison to sub-scenes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

open Filter
open scoped Topology

variable {N : Type}

/-- Paired sub-scenes of a sampling setup. -/
structure Net (B : Samples N) where
  fixed (p) (i) : FixedScene (B.loc p i).frame (p : Nat.Primes) N
  web (p) (i) : Web (fixed p i) (B.loc p i).toFixedScene

namespace Net

variable {L K : Type} [Finite L] [Finite K]
variable {B : Samples N} (G : Net B)

abbrev samples : Samples N where
  sample := B.sample
  loc p i := (G.fixed p i).toLocalScene
  emb := B.emb
  mean := B.mean

def Linked (x : G.samples.Pack L) (y : B.Pack L) :=
  ∀ p i, (G.web p i).Match (x p i) (y p i)

def Below (E : Finset Nat.Primes) (y : B.Pack L) (x : G.samples.Pack L) :=
  ∀ p ∈ E, ∀ i, ∃ z ≤ x p i, (G.web p i).Match z (y p i)

def Mobile (x : ℝ → G.samples.Pack L) :=
  ∀ {ι : Type} [Finite ι] (w : Weight ι) (s : ι → ℝ), (∀ i, 0 ≤ s i) →
    G.samples.Blend w (x (w.bary s)) (fun i => x (s i))

def Tracks (x : ℝ → G.samples.Pack L) (y : ℝ → B.Pack L) :=
  G.Mobile x ∧ ∀ t, 0 ≤ t → G.Linked (x t) (y t)

def market (M : Market B) : Market G.samples where
  Regular x := ∃ y, G.Linked x y ∧ M.Regular y
  Dil x := ∃ y, G.Tracks x y ∧ M.Dil y
  Compare E x y c := ∃ x' y', (∀ᶠ δ in 𝓝[≥] (0 : ℝ), G.Linked (x δ) (x' δ)) ∧
    G.Below E y' y ∧ M.Compare E x' y' c

def Sound := ∀ p i, (G.web p i).Sound

variable {G}
variable {M : Market B} {x x' : ℝ → G.samples.Pack L} {y y' : ℝ → B.Pack L}

theorem Tracks.dil (h : G.Tracks x y) (k : M.Dil y) : (G.market M).Dil x :=
  ⟨y,h,k⟩

theorem Tracks.compatible (h : G.Tracks x y) (h' : G.Tracks x' y')
    {r : ℝ} (hr : 0 ≤ r) (k : M.Compatible r y y') :
    (G.market M).Compatible r x x' where
  left := h.dil k.left
  right := h'.dil k.right
  compare E γ ne pos sum :=
    ⟨_,_, Eventually.of_forall (fun _ => h.2 _ (div_nonneg hr (Nat.cast_nonneg _))),
      fun _ hp _ => ⟨_, le_rfl, h'.2 _ (pos _ hp) _ _⟩,
      k.compare E γ ne pos sum⟩

end Net
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin
