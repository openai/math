module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Apply
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic

/-!
# Cheap extensions by auxiliary masks

A `Bose.Path` adjoins masks one at a time, bounding their cumulative normalized
cost by a real number. This is how we record virtual programs, cf. "From spectral
cuts to finite certificates" and "Charging the finite places".

Here we take uniform integral bounds for all `t > 0`. The normalized cost bound
will work even if the base has been augmented by other masks in parallel.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L : Type} [CommRing R]

/-- Sequence of mask steps from `T` to `U`, including the old rows via `e`, with
cumulative normalized cost ≤ `ε`. -/
inductive Path : {X Y : Type} → (T : Bose R L X) → (U : Bose R L Y) → (e : X → Y) → (ε : ℝ) → Prop
  | refl {X} (T : Bose R L X) {ε} (h : 0 ≤ ε) : Path T T id ε
  | mask {X} {T : Bose R L X} (M : Mask) {z : Signal R L X} {g : PL} {ε}
      (hr : T.Read z g) (h : M.profile 0 < g 0)
      (bound : ∀ t : ℝ, 0 < t → ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
      Path T (T.mask M z) Sum.inl ε
  | trans {X Y Z} {T : Bose R L X} {U : Bose R L Y} {V : Bose R L Z} {e d ε δ}
      (h : Path T U e ε) (h' : Path U V d δ) : Path T V (d ∘ e) (ε + δ)

variable {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε δ : ℝ}

lemma Path.mono (h : T.Path U e ε) (hle : ε ≤ δ) : T.Path U e δ := by
  simpa using h.trans (.refl _ (sub_nonneg.mpr hle))

lemma Path.embeds (h : T.Path U e ε) : T.Embeds U e := by
  induction h with
  | refl => exact .refl _
  | mask M => exact (embeds_addRows _ M.row).trans (embeds_addTaps _ _ _)
  | trans _ _ ih ih' => exact ih.trans ih'

lemma Path.finite [hx : Finite X] (h : T.Path U e ε) : Finite Y := by
  revert hx
  induction h with
  | refl => intro hx; infer_instance
  | mask => intro hx; infer_instance
  | trans _ _ ih ih' =>
    intro hx
    have := ih
    exact ih'

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
