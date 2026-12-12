module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Tensor
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.ConjugationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts.ConjugateFrameLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

open Nonstandard ValuedLattice Filter

class MirrorData (M : World) [Arith M] : Prop where

  mirror_band {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (K : Band) :
    ∃ (e : Relabel (K.wire i) (K.wire i)), ∃ f, e.Mirrors f ∧
      ∀ x : Roll a t i, x.conj.band K = e.play (x.band K)
  mirror_ok {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x : Roll a t i} (hx : x.Viable) : x.conj.Viable
  mirror_len {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x : Roll a t i} (hx : x.Viable) : x.conj.length = x.length
  mirror_mirror {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (x : Roll a t i) : x.conj.conj = x
  mirror_tensor {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {j : Ix} (x : Roll a t i) (y : Roll a t j) :
    (x.tensor y).conj = x.conj.tensor y.conj

open FlagInterpolation.TransverseCharts StateSpace in
theorem MirrorData.event : ∀ᵂ M, MirrorData M := by
  eventually M =>
  constructor
  all_goals transfer
  all_goals rintro a ⟨_,⟨_⟩⟩ t i

  · intro K
    let d := Band.regionWire K i
    obtain ⟨f,h⟩ := (d.trEquiv d).surjective (flipBand i.α K).symm.toAddMonoidHom
    exact ⟨_,f,h,fun x => ((ConjugateFrameLaws.optics i.α).pad K x).1⟩
  · exact fun {_} hx => ⟨Localized.conj hx.1,Maxwell.conj hx.2⟩
  · exact fun {_} hx => length_conj hx.1
  · exact conj_conj
  · exact fun {_} => conj_ctensor

export MirrorData (
  mirror_band mirror_ok mirror_len mirror_mirror mirror_tensor)

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : Model k a t}
variable {i : Ix} [Finite i.E]

variable [MirrorData M]

def mirror (X : Orb b i) : Orb b i := orb b (mirror_ok b.fit X.sounds.viable)

theorem sounds_mirror (X : Orb b i) : Sounds X.raw.conj (mirror X) := sound b _

omit [BandLaw M] in
private theorem mirrors (b : Model k a t) (i : Ix) (K : Band) :
    ∃ f : Hom (K.wire i) (K.wire i), f.Bij ∧
      ∀ {x} {X : Orb b i}, Sounds x X → b.Rep (x.conj.band K) (push f (X.band K)) := by
  obtain ⟨e,f,h,p⟩ := mirror_band (i:=i) (t:=t) b.fit K
  exact ⟨_,h.bij,fun hx => by rw [p]; exact (hx.band K).play h⟩

theorem band_mirror (b : Model k a t) (i : Ix) [Finite i.E] (K : Band) :
    ∃ f : Hom (K.wire i) (K.wire i), f.Bij ∧
      ∀ X : Orb b i, (mirror X).band K = push f (X.band K) := by
  obtain ⟨f,h,p⟩ := mirrors b i K
  exact ⟨_,h,fun X => ((sounds_mirror X).band K).uniq (p X.sounds)⟩

theorem Sounds.conj {x} {X : Orb b i} (hx : Sounds x X) : Sounds x.conj (mirror X) := by
  refine ⟨mirror_ok b.fit hx.viable,fun K => ?_⟩
  obtain ⟨f,_,p⟩ := mirrors b i K
  rw [((sounds_mirror X).band K).uniq (p X.sounds)]
  exact p hx

theorem mirror_twice (X : Orb b i) : mirror (mirror X) = X := by
  exact (X.sounds.conj.conj).uniq (by rw [mirror_mirror b.fit]; exact X.sounds)

theorem height_mirror (X : Orb b i) : height (mirror X) = height X := by
  rw [(sounds_mirror X).height_eq,mirror_len b.fit X.sounds.viable]
  rfl

theorem tensor_mirror [TensorData M] {j : Ix} [Finite j.E] (X : Orb b i) (Y : Orb b j) :
    mirror (tensor X Y) = tensor (mirror X) (mirror Y) :=
  (sounds_tensor X Y).conj.uniq (by rw [mirror_tensor b.fit]; exact (sounds_mirror X).tensor (sounds_mirror Y))

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
