module

public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.Cut
public import OAI.SetTheory.CountableIncompleteness
public import OAI.NumberTheory.Beal.Residue

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField
open OAI.SetTheory (not_countableInterFilter_iff_exists_tendsto_atTop)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K]

/-- Supply predicate for a residue or exact sector tap: all finite additive
images killing the modulus have the corresponding mask. Includes typing
and tap at zero. Modulus zero denotes an exact tap. -/
structure World.HasTapMod (W : World L) (c : Cut) (d : ℝ) (m : ℕ)
    (x : W.Val (fun _ => 𝓞 K)) : Prop where
  typed : W.Typed c.I x
  floor : W.At 0 x
  send {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) (h : ∀ i z, φ i (m • z) = 0) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w))

namespace SectorTap

/-- Positive moduli to realize exact taps. -/
def seq (u : Ultrafilter ι) (i : ι) : ℕ := by
  classical
  exact if h : ¬ CountableInterFilter u.toFilter then
    ((not_countableInterFilter_iff_exists_tendsto_atTop u).mp h).choose i + 1
  else 1

instance (i : ι) : NeZero (seq u i) := by
  constructor
  unfold seq
  split <;> simp

theorem seq_tendsto [Fact (¬ CountableInterFilter u.toFilter)] : Tendsto (seq u) u atTop := by
  have h : ¬ CountableInterFilter u.toFilter := Fact.out
  have hf := (not_countableInterFilter_iff_exists_tendsto_atTop u).mp h
  refine tendsto_atTop_mono ?_ hf.choose_spec
  intro i
  simp [seq, h]

end SectorTap

namespace Read

variable [NumberField K]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Tap `x` across `c.J` at depth `d`, modulo `m`; `m = 0` denotes an exact tap.
The specification assumes `A.Typed c.I x` (and countable incompleteness of `u` for exact taps). -/
def tapMod (c : Cut) (d : ℝ) (m : ℕ) (x : X → 𝓞 K) : Read L (fun _ => A) :=
  if h : m = 0 then
    (Probe.mask (I := c.I) c.J 0 (up d)).read (fun i y => modO (SectorTap.seq u i) (x y))
  else
    letI : NeZero m := ⟨h⟩
    (Probe.mask (I := c.I) c.J 0 (up d)).read (fun _ y => modO m (x y))

theorem tapMod_ne_zero (c : Cut) (d : ℝ) (m : ℕ) [NeZero m] (x : X → 𝓞 K) :
    (tapMod c d m x : Read L (fun _ => A)) =
      (Probe.mask (I := c.I) c.J 0 (up d)).read (fun _ y => modO m (x y)) := by
  rw [tapMod, dite_eq_right (NeZero.ne m)]

theorem tapMod_exact (c : Cut) (d : ℝ) (x : X → 𝓞 K) :
    (tapMod c d 0 x : Read L (fun _ => A)) =
      (Probe.mask (I := c.I) c.J 0 (up d)).read (fun i y => modO (SectorTap.seq u i) (x y)) := by
  rw [tapMod, dite_eq_left rfl]

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
