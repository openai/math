module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Volume
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Drum.ShotGrant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.WarmGrant

/-!
# Named grants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements First

variable [VerticalSystem]

lemma Grant.listed_warmer (S : ChainShelf) (a) : (warmer S a).Listed :=
  fun n _ _ _ => Written.oven (S n) _

namespace Drum

variable {o : OrdFrame} (d : Drum o) [TestAPI]

lemma listed_shotOrd (c : Case o) : (d.shotOrd c).Listed := by
  intro n p m t
  unfold shotOrd
  exact Written.belt _ _ fun j => ((Written.tone _ m t j).echo (c.m.ι n)).echo (d.I n)

lemma listed_shotPhys (K : ℕ → Type) [∀ n, Finite (K n)] (x : Reading) (c : Crest) :
    (d.shotPhys K x c).Listed := by
  intro n p m t
  unfold shotPhys
  exact Written.belt _ _ fun _ => ((Written.physical x c.σ m t).echo (K n)).echo (d.I n)

end Drum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
