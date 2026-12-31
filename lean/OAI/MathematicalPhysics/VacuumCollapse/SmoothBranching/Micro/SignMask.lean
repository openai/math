module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWavePath

/-!
# Temporal masks by backward wave response

Apply a smooth spacetime cutoff along a freely evolving wave, and sum
its contributions backward in time by solving a wave equation with this
as (negative) source, and zero terminal values. Here waves are
displacement-velocity pairs. The resulting operator on initial data,
in sign frames, is microlocally the integral of the cutoff along rays.

`exists_waveMask`: formulation using actual backward response and
true wave equations, with smooth (all standard orders) stability of
the setup. The symbol refers to actual rays and converges smoothly to
the symbol of the limiting setup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Set
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I : Type} [Fintype I]

def maskMul [DecidableEq I] (ζ : V 3 → ℝ) : Op (WaveIdx 3 I) (WaveIdx 3 I) :=
  bdiag fun _ => vmulOp (fun x => ζ x • 1)

omit [Fintype I] in
def maskSymbol (w : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P : ℝ)
    (σ : Bool) (z : PS 3) : ℝ :=
  ∫ t in (0:ℝ)..P, ζ t (ray (fun u => (w u).p σ) 0 z t).1

/-- Homogeneous wave solution, at level s. -/
structure MaskFree (w : ℝ → WC 3 I) (P s : ℝ) (x : Traj (WaveIdx 3 I)) : Prop where
  fits : FitsOn (Icc 0 P) (waveWt s) x
  deriv : PathDerivOn (Icc 0 P) x (fun t => (w t).trueGen (x t))

variable [DecidableEq I]

structure MaskResp (w : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P s : ℝ)
    (x y : Traj (WaveIdx 3 I)) : Prop where
  fits : FitsOn (Icc 0 P) (waveWt s) y
  terminal : y P = 0
  deriv : PathDerivOn (Icc 0 P) y
    (fun t => (w t).trueGen (y t) - maskMul (ζ t) (x t))

/-- Free and response operators. The level s and bound C are parameters here;
we will get a common choice across levels. -/
structure MaskPair (w : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P s C : ℝ)
    (X Y : ℝ → Op (WaveIdx 3 I) (WaveIdx 3 I)) : Prop where
  boundX : BdOn (Icc 0 P) (waveWt s) (waveWt s) X C
  boundY : BdOn (Icc 0 P) (waveWt s) (waveWt s) Y C
  init (z) (hz : Fits (waveWt s) z) : X 0 z = z
  free (z) (hz : Fits (waveWt s) z) : MaskFree w P s (fun t => X t z)
  free_unique (x) (hx : MaskFree w P s x) (t) (ht : t ∈ Icc 0 P) : X t (x 0) = x t
  resp (x) (hx : MaskFree w P s x) : MaskResp w ζ P s x (fun t => Y t (x 0))
  resp_unique (x y) (hx : MaskFree w P s x) (hy : MaskResp w ζ P s x y)
    (t) (ht : t ∈ Icc 0 P) : Y t (x 0) = y t

structure WaveMask (w : Hy (ℝ → WC 3 I)) (w₀ : ℝ → WC 3 I)
    (ζ : ℝ → V 3 → ℝ) (P : ℝ)
    (X Y : Hy (ℝ → Op (WaveIdx 3 I) (WaveIdx 3 I))) : Prop where
  pair (s : ℝ) : ∃ C : ℝ, Ev (MaskPair w ζ P s C X Y)
  tends (k : ℕ) (σ : Bool) :
    HTends uf k 0 (fun i => maskSymbol (@w i) ζ P σ) (maskSymbol w₀ ζ P σ)
  exists_frame (s : ℝ) : ∃ F : Hy (SignFrame 3 I), GoodFrame Budget.base s (w 0) F
  quant {s : ℝ} {F : Hy (SignFrame 3 I)} (hF : GoodFrame Budget.base s (w 0) F) :
    Quant Budget.base 0 (98/100) (sdiag fun σ z => maskSymbol w ζ P σ z • 1)
      (F.D ∘ₗ Y 0 ∘ₗ F.E)

class MaskAPI : Prop where

  /-- Temporal mask theorem. -/
  exists_waveMask
      {J : Type} [Fintype J] [DecidableEq J]
      {w : Hy (ℝ → WC 3 J)} {w₀ : ℝ → WC 3 J} {ζ : ℝ → V 3 → ℝ} {P : ℝ} {T : Set ℝ}
      (hP : 0 ≤ P) (hT : Icc 0 P ⊆ T)
      (hζ : ContDiff ℝ ∞ (Ground.uncurry ζ)) (hpζ : ∀ t, TPer (ζ t))
      (h₀ : ∀ k : ℕ, WC.Region T k w₀)
      (he : Ev (∀ t ∈ T, TPer (w t) ∧ ∀ x,
        ((w t).a x).IsSymm ∧ (w t).a x 0 0 = -1))
      (hw : ∀ (k : ℕ), ∀ t ∈ T, ∀ x : V 3,
        TendsCAt k uf (fun i => Ground.uncurry (@w i)) (Ground.uncurry w₀) (tx t x)) :
    ∃ X Y : Hy (ℝ → Op (WaveIdx 3 J) (WaveIdx 3 J)), WaveMask w w₀ ζ P X Y

export MaskAPI (exists_waveMask)

namespace WaveMask
open scoped FilterAll

variable {w : Hy (ℝ → WC 3 I)} {w₀ : ℝ → WC 3 I} {ζ : ℝ → V 3 → ℝ} {P : ℝ}
variable {X Y : Hy (ℝ → Op (WaveIdx 3 I) (WaveIdx 3 I))}
variable (h : WaveMask w w₀ ζ P X Y) {u : Hy ℝ}
include h

lemma bdX (s : ℝ) (hu : Ev (u ∈ Icc 0 P)) :
    OBd Budget.base (waveWt s) (waveWt s) (X u) 1 :=
  let ⟨_,h⟩ := h.pair s
  ⟨_, filter_all _ => (¡h).boundX _ ¡hu, Budget.bound_base.mpr (.const _)⟩

lemma bdY (s : ℝ) (hu : Ev (u ∈ Icc 0 P)) :
    OBd Budget.base (waveWt s) (waveWt s) (Y u) 1 :=
  let ⟨_,h⟩ := h.pair s
  ⟨_, filter_all _ => (¡h).boundY _ ¡hu, Budget.bound_base.mpr (.const _)⟩

end WaveMask

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
