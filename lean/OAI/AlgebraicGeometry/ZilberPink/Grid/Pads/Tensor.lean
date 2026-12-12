module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Order
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Compare FullBand.Stitch; here directly restriction=ribbon stitch.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

open Nonstandard ValuedLattice Filter

class TensorData (M : World) [Arith M] : Prop where

  tensor_viable {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {j : Ix} {x : Roll a t i} {y : Roll a t j}
      (hx : x.Viable) (hy : y.Viable) : (x.tensor y).Viable
  tensor_length {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {j : Ix} {x : Roll a t i} {y : Roll a t j}
      (hx : x.Viable) (hy : y.Viable) : (x.tensor y).length = x.length + y.length
  tensor_band {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {j : Ix} (x : Roll a t i) (y : Roll a t j) (K : Band) :
      (x.tensor y).band K = Band.stitch ((x.band K).pack (y.band K))

open StateSpace OAI.NumberTheory.Transcendence.Schanuel.Circuit in
theorem TensorData.event : ∀ᵂ M, TensorData M := by
  eventually M =>
  constructor
  all_goals transfer
  all_goals rintro a ⟨_,⟨_⟩⟩ t i
  · intro j x y hx hy
    exact ⟨localized_reindex (localized_tensor hx.1 hy.1) _,Maxwell_ctensor hx.2 hy.2⟩
  · intro j x y hx hy
    rw [ctensor,length_reindex,length_tensor hx.1 hy.1]
  · intro j x y K
    rw [ctensor,restrict_reindex,restrict_tensor,DigitBand.stitch,← run_seq]
    rfl

export TensorData (
  tensor_viable tensor_length tensor_band)

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : Model k a t}
variable {i : Ix} [Finite i.E]

variable [TensorData M] {j : Ix} [Finite j.E]

def tensor (X : Orb b i) (Y : Orb b j) : Orb b (i.sum j) :=
  orb b (tensor_viable b.fit X.sounds.viable Y.sounds.viable)

theorem sounds_tensor (X : Orb b i) (Y : Orb b j) :
    Sounds (X.raw.tensor Y.raw) (tensor X Y) :=
  sound b _

theorem height_tensor (X : Orb b i) (Y : Orb b j) :
    height (tensor X Y) = height X + height Y := by
  rw [(sounds_tensor X Y).height_eq,tensor_length b.fit X.sounds.viable Y.sounds.viable,map_add]
  rfl

theorem band_tensor (K : Band) (X : Orb b i) (Y : Orb b j) :
    (tensor X Y).band K = pair (X.band K) (Y.band K) := by
  refine ((sounds_tensor X Y).band K).uniq ?_
  rw [tensor_band b.fit]
  exact (X.sounds.band K).pair (Y.sounds.band K)

theorem Sounds.tensor {x y} {X : Orb b i} {Y : Orb b j} (hx : Sounds x X) (hy : Sounds y Y) :
    Sounds (x.tensor y) (tensor X Y) := by
  refine ⟨tensor_viable b.fit hx.viable hy.viable, fun K => ?_⟩
  rw [tensor_band b.fit,band_tensor]
  exact (hx.band K).pair (hy.band K)

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
