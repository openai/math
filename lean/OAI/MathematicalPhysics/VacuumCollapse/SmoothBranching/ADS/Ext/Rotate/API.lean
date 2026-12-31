module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core

/-!
# Symmetry for scores

We allow a combination:

* Euclidean isometry in spacetime.
* Conjugation toggle.
* Negating shifts (or reflecting in the midpoint of the integration
  interval) on selected axes.
* Momentum scaling.
* Tag permutation.

Compare any pair of calls, not necessarily with the same score or
ink or certificates, but on a common tune. We give a criterion on
the input data and the pilots for the solutions to match, on a
specified open set in spacetime (phase space in the case of optics),
through specified degrees.

The result is exact and coefficient-by-coefficient.
See `ScoreMatch.sync`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open Score ZoomCalc

section

variable [Zoom] {t : Tune} {σ β ρ β' ρ' : Type}

/-- Symmetry criterion on pilots. -/
structure PilotMatch (φ : Map) (U : Set K4) (Y : Avg.Port) (c : K) (flip : Bool)
    (Ω Ω' : Avg.Port) {i : Type} [Finite i] (p p' : Pilot i) : Prop where
  ops : OpsMatch φ U (Mirror flip) p.zone p'.zone p.ops p'.ops
  device : DeviceMatch φ Y c flip Ω Ω' (p.guard Ω) (p'.guard Ω') p.device p'.device

/-- Domains of comparison: open sets `U` in spacetime and `Y` in phase space. -/
structure Domains (φ : Map) (U : Set K4) (Y : Avg.Port) (c : K)
    (Ω Ω' : Avg.Port) : Prop where
  near ⦃x⦄ : x ∈ U → NearZ x U
  phase : PhaseDomain φ Y c Ω Ω'
  proj : Set.MapsTo Prod.fst Y U

variable (φ : Map) (U : Set K4) (Y : Avg.Port) (c : K) (flip : t.Note → Bool)
  (π : Equiv.Perm σ) (D : Set (MI σ))

/-- Criterion for comparing solutions. -/
structure ScoreMatch
    (H : Hall σ β ρ) (L : Lines t σ β ρ) (k : Inputs t σ β ρ) (b : Cases β ρ)
    (H' : Hall σ β' ρ') (L' : Lines t σ β' ρ') (k' : Inputs t σ β' ρ') (b' : Cases β' ρ') :
    Prop where
  coverage : Coverage π D H.D H'.D
  domains : Domains φ U Y c (H.Ω b) (H'.Ω b')
  pilot (a) ⦃θ θ'⦄ : Mirrors flip θ θ' →
    PilotMatch φ U Y c (flip a) (H.Ω b) (H'.Ω b')
      ((L a).pilot b θ) ((L' a).pilot b' θ')
  lambda : H'.Λ b' = φ.scalar (H.Λ b)
  bed : InSync π D (FieldMatch φ U) (k b).bed (k' b').bed
  seed (a) : InSync π D (ProfileMatch φ U (Mirrors flip)) ((k b).seed a) ((k' b').seed a)

/-- Pointwise part of device matching. -/
structure ShapeMatch {i : Type} (d d' : Avg.Device i) : Prop where
  χ ⦃z⦄ : z ∈ Y → d'.χ (φ.lift c z) = φ.scalar (d.χ z)
  M ⦃z⦄ : z ∈ Y →
    Matrix.of (fun j k => d'.M j k (φ.lift c z)) = φ.mat (Matrix.of (fun j k => d.M j k z))

variable [Finite σ]

/-- Synchronized solutions. -/
structure ScoreSync (s s' : Score t) (k k' : Ink t σ) : Prop where
  lambda : s'.Λ = φ.scalar s.Λ
  bed : InSync π D (FieldMatch φ U) k.bed k'.bed
  seed (a) : InSync π D (ProfileMatch φ U (Mirrors flip)) (k.seed a) (k'.seed a)
  wave (a) : InSync π D (ProfileMatch φ U (Mirrors flip)) (s.wave k a) (s'.wave k' a)
  fabric : InSync π D (ProfileMatch φ U (Mirrors flip)) (s.fabric k) (s'.fabric k')
  corr : InSync π D (ProfileMatch φ U (Mirrors flip)) (s.corr k) (s'.corr k')
  dens : InSync π D (ProfileMatch φ U (Mirrors flip)) (s.dens k) (s'.dens k')
  h (u) : InSync π D (ProfileMatch φ U (Mirrors flip)) (s.h k u) (s'.h k' u)
  e (u) : InSync π D (ProfileMatch φ U (Mirrors flip)) (s.e k u) (s'.e k' u)
  optics : OpticsSync φ Y c flip π D s.rig s'.rig
    (principal (s.fabric k)) (principal (s'.fabric k'))
  shape (a) ⦃θ θ'⦄ : Mirrors flip θ θ' →
    ShapeMatch φ Y c (s.rig.dev a θ) (s'.rig.dev a θ')

variable {φ U Y c flip π D}

theorem ScoreSync.ham {s s' k k'} (h : ScoreSync φ U Y c flip π D s s' k k')
    {u} (hu : IsLowerSet u) :
    InSync π D (WaveMatch φ Y c (Mirrors flip) 2) (s.ham k u) (s'.ham k' u) :=
  h.optics.cut hu

theorem ScoreSync.axis {s s' k k'} (h : ScoreSync φ U Y c flip π D s s' k k')
    (a) {θ θ'} (ht : Mirrors flip θ θ') :
    AxisSync φ Y c (flip a) π D (s.rig.dev a θ) (s'.rig.dev a θ')
      (Avg.focusS a (s.ham k (Set.Iio a)) θ) (Avg.focusS a (s'.ham k' (Set.Iio a)) θ') :=
  h.optics.axis a ht

end

class Theory : Prop where
  /-- Symmetry of the score solutions: given calls satisfying the matching criterion,
  each played legally, the solutions match. -/
  sync [Zoom] {t : Tune} {σ β ρ β' ρ' : Type} [Finite σ] [Finite ρ] [Finite ρ']
    {φ U Y c flip π D}
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ} {k b}
    {H' : Hall σ β' ρ'} {L' : Lines t σ β' ρ'} {G' : Cuts t σ β' ρ'} {k' b'}
    (h : ScoreMatch φ U Y c flip π D H L k b H' L' k' b')
    (hl : H.Played L G k)
    (hr : H'.Played L' G' k') :
    ScoreSync φ U Y c flip π D (H.score L b) (H'.score L' b') (k b) (k' b')

namespace ScoreMatch
export Rotate.Theory (sync)
end ScoreMatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
