module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIEuler

/-!
# Clipped error

Basic properties of `clipError`, the transfer of Cartan equation errors
to action forces (ADS `xlocal`, `ysetup`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Micro CEFE MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed

def doubledError (r : ESU → Res) : ESU → Phase :=
  doublePhase fun p => pushError p (r p)

section
variable [Period] [RawKit]

theorem clipError_eq (r) :
    clipError r = projectPhase† (Pack.cf Pack.phase (doubledError r)) :=
  rfl

def errorA (r : ESU → Res) :=
  Pack.cf Pack.packA (fun p => (doubledError r p).a)

end

class ClipAPI [RawKit] : Prop where
  add [Period] {r s} (h : MemLp r 2 (cylVol.restrict ESU.half))
    (k : MemLp s 2 (cylVol.restrict ESU.half)) : clipError (r + s) = clipError r + clipError s
  sub [Period] {r s} (h : MemLp r 2 (cylVol.restrict ESU.half))
    (k : MemLp s 2 (cylVol.restrict ESU.half)) : clipError (r - s) = clipError r - clipError s
  smul [Period] (t : ℝ) {r} (h : MemLp r 2 (cylVol.restrict ESU.half)) :
    clipError (t • r) = t • clipError r
  congr [Period] {r s} (h : Set.EqOn r s ESU.half) : clipError r = clipError s
  fits [Period] {r} (h : MemLp r 2 (cylVol.restrict ESU.half)) : Fits 1 (clipError r)
  fitsA [Period] {r} (h : MemLp r 2 (cylVol.restrict ESU.half)) : Fits 1 (errorA r)
  clip_conn [Period] {r} (h : MemLp r 2 (cylVol.restrict ESU.half))
    (hF : ∀ p ∈ ESU.half, (r p).F = 0) :
    clipError r = projectConn† (errorA r)

  pair_clip [Period] {r} (h : MemLp r 2 (cylVol.restrict ESU.half))
    {v : StateField} (hv : Fits 1 v) {f} (hf : CRep (projectPhase v) f) :
    pair (clipError r) v =
      ∫ p, Pack.enc Pack.phase (doubledError r p) ⬝ᵥ f p ∂cylVol

  bar [Period] {r} (h : MemLp r 2 (cylVol.restrict ESU.half)) :
    cbar (clipError r) = clipError r
  wall [Period] {r} (h : MemLp r 2 (cylVol.restrict ESU.half)) :
    reflectState .wall (clipError r) = clipError r
  inversion [Period] {r} (h : MemLp r 2 (cylVol.restrict ESU.half))
    (w : ℝ) {g : ESU → Phase} (s : ℝ → ℝ)
    (hg : ∀ p ∈ ESU.half, pullPhase .inversion g p = w • g p)
    (hr : ∀ p ∈ ESU.half, r p = s p.1 • Strip.instant (g p)) :
    reflectState .inversion (clipError r) = w • clipError r

  bound : ∃ C : ℝ, ∀ [Period] {r}, MemLp r 2 (cylVol.restrict ESU.half) →
    wnorm 1 (clipError r) ≤ C * lpNorm r 2 (cylVol.restrict ESU.half)
  tile_bound : ∃ C : ℝ, ∀ [Period] (i : Pane) {r},
    MemLp r 2 (cylVol.restrict ESU.half) → Per r →
    wnorm 1 (tile i (clipError r)) ≤ C * lpNorm r 2 (iSlabVol (unroll i))
  temporal (k : ℕ) : ∃ C : ℝ, ∀ [Period] {r}, Per r → Cm ESU ∞ r →
    Fits (temp k) (clipError r) ∧
    wnorm (temp k) (clipError r) ≤ C * dNorm k (cylVol.restrict ESU.half) r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
