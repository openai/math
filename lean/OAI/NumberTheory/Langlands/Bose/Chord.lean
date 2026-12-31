module

public import OAI.NumberTheory.Langlands.Bose.Window
public import OAI.NumberTheory.Langlands.Tensor.Blend

/-! # Exact lens families on straight chords -/

public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor Topology

/-- Arbitrary two-position input profiles on all of space, agreeing near
zero with the proposed lower profiles. One can upgrade from lower to
higher exposures with a common experiment moving along the straight
chord. No conditions here on the lower profiles themselves. -/
class ChordAPI : Prop where
  chord : ∀ {f g : Space → ℝ}, IsPL f → IsPL g →
    ∀ {h k}, h ≤ f → k ≤ g → h =ᶠ[𝓝 0] f → k =ᶠ[𝓝 0] g →
    ∃ l r : Lens Space, l.Upgrade h f ∧ r.Upgrade k g ∧
      ∀ {a c : ℝ}, 0 ≤ a → 0 ≤ c → a+c = 1 →
        ∃ m : Lens Space,
          m.Upgrade (fun z => a * h z + c * k z) (fun z => a * f z + c * g z) ∧
          ∀ b {A} [CommRing A] (y : A),
            Sheet.Blend a c (l.sheet b y) (r.sheet b y) (m.sheet b y)
  window : ∀ {B f a c}, InBand a c B f →
    (windowLens B f).Upgrade (fun z => B z.snd) (fun z => f z.snd)

theorem InBand.upgrade [ChordAPI] {B f a c} (h : InBand a c B f) :
    (windowLens B f).Upgrade (fun z => B z.snd) (fun z => f z.snd) :=
  ChordAPI.window h

end OAI.NumberTheory.Langlands.Bose
