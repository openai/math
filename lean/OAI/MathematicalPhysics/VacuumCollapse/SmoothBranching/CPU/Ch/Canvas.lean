module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Short wave fronts, actual or model

This records what we ask of the positive phase (`Art`) and the leading
displacement symbol. It also sets up a `Sketch`: a short-step parametrix
on a test window with chosen aperture. In this file we do not need to
know the particular wave coefficients to be used.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open WJ.LC

/-! ## Parameters -/

/-- Symbol estimates are full-strength through this order. -/
@[upar_def] def penOrd : Hy ℕ := giant 1420

/-- Enough WKB terms for master evaluation. -/
@[upar_def] def penDepth : Hy ℕ := 10 * A

/-- Above the full-strength orders we use this mild fee per differentiation. -/
@[upar_def] def penFee : ℝ := 100 * b0

class Tempo [Gait] : Prop where
  step_pos : Ev (0 < step)
  step_std : Std YY step
  step_le_one : Ev (step ≤ 1)

export Tempo (step_pos step_std step_le_one)

/-- Symbol test in rescaled coordinates. -/
structure Asking [Scale] [Gait] (s t : Hy ℝ) (x k : Hy (V 3)) : Prop where
  span : Ev (|t - s| ≤ step)
  lim : Lim ‖x‖
  sub : ‖k‖ ≐[sub] 1

/-! ## Leading symbol -/

/-- Scalar prefactor for impulse. -/
def coin (l : Coeff) (s : ℝ) (e : Phase) : ℂ :=
  (Complex.I * ↑(2 * speed l s e))⁻¹

/-- Real-to-complex matrix inclusion. -/
def castM : Matrix SymIx SymIx ℝ →ₐ[ℝ] Mtx :=
  (Algebra.ofId ℝ ℂ).mapMatrix

/-- `phase` as a Band. -/
abbrev front [Master] (c : Coeff) : Band := phase c

/-- Regard a band as a joint function. -/
def Band.all (m : Band) : Args → ℝ :=
  fun z => m z.1 z.2.1 z.2.2.1 z.2.2.2

/-- Leading symbol: displacement transport times the square root of
the spatial Jacobian (input with respect to output); for impulse also
an initial prefactor. -/
def lead [Master] (c : Coeff) (imp : Bool) (z : Args) : Mtx :=
  let e := ((front c).y z.1 z.2.1 z.2.2.1 z.2.2.2, z.2.2.2)
  (if imp then coin (clip c) z.1 e else 1) •
    (front c).J z.1 z.2.1 z.2.2.1 z.2.2.2 •
      castM (transport0 (clip c) z.1 e z.2.1)

/-- Pullback and normalisation to order zero. -/
def aScale (K : ℝ) (a : Bool → ℝ → ℝ → V 3 → V 3 → Mtx)
    (imp : Bool) (z : Args) : Mtx :=
  (if imp then K else 1) • onScale K (a imp) z

attribute [irreducible] lead

/-! ## Phase symmetries -/

section
variable [Master]

class MasterSym : Prop where
  phase_smul {c : Coeff} {s t K : ℝ} {x k : V 3} :
    0 < K → phase c s t x (K • k) = K * phase c s t x k
  phase_echo {c : Coeff} {s t r : ℝ} :
    shift r (clip c) = clip c → phase c (s+r) (t+r) = phase c s t

export MasterSym (phase_smul phase_echo)

variable [MasterSym]
variable {c : Coeff} {s t K r : ℝ} {x k : V 3} {imp : Bool}

lemma phScale_front (hK : 0 < K) : phScale K (front c) = (front c).all := by
  funext z
  rw [phScale, onScale, front, phase_smul hK, mul_div_cancel_left₀ _ hK.ne']
  rfl

lemma y_smul (hK : 0 < K) :
    (front c).y s t x (K • k) = (front c).y s t x k := by
  have he : (fun k => front c s t x (K • k)) = K • front c s t x :=
    funext fun _ => phase_smul hK
  have d : fderiv ℝ (front c s t x) (K • k) = fderiv ℝ (front c s t x) k := by
    apply smul_right_injective _ hK.ne'
    beta_reduce
    rw [← fderiv_comp_smul, he, fderiv_const_smul_field]
    rfl
  funext j
  simp only [Band.y, pd, d]

lemma J_smul (hK : 0 < K) : (front c).J s t x (K • k) = (front c).J s t x k := by
  simp only [Band.J, y_smul hK]

lemma lead_smul (hK : 0 < K) :
    lead c imp (s,t,x,K • k) = (if imp then K⁻¹ else 1) • lead c imp (s,t,x,k) := by
  simp only [lead, y_smul hK, J_smul hK]
  rw [show (_, K • k) = rescale K ((front c).y s t x k, k) from rfl, transport0_rescale hK]
  split
  · rw [← Complex.coe_smul K⁻¹, smul_smul, coin, speed_rescale hK, mul_left_comm 2,
      Complex.ofReal_mul, mul_left_comm Complex.I, mul_inv, Complex.ofReal_inv, coin]
  · simp only [one_smul]

lemma y_echo (he : shift r (clip c) = clip c) :
    (front c).y (s+r) (t+r) = (front c).y s t := by
  funext x k j
  simp only [Band.y, front, phase_echo he]

lemma J_echo (he : shift r (clip c) = clip c) :
    (front c).J (s+r) (t+r) = (front c).J s t := by
  funext x k
  simp only [Band.J, y_echo he]

lemma lead_echo (he : shift r (clip c) = clip c)
    (ha : Along (clip c) (s+r) ((front c).y s t x k, k) (t+r)) :
    lead c imp (s+r,t+r,x,k) = lead c imp (s,t,x,k) := by
  simp only [lead, y_echo he, J_echo he, coin]
  rw [← speed_shift, ← transport0_shift _ ha, he]

end

/-! ## Short-wave geometry -/

section
variable [Gait] [Master] [Scale]
local notation "small" => Budget.level YY

/-- Phase and leading symbol properties on a logarithmic time neighbourhood. -/
structure Art (o : Hy ℝ) (c : Hy Coeff) : Prop where
  medium : Medium o (metric c)
  good {z : Hy (V 4)} :
    NearTime o (z 0) → Ev (WJ.GoodA (clip c z).a)
  clip_jet {z : Hy (V 4)} :
    NearTime o (z 0) → Jet penOrd 0 0 (clip c) z
  /-- Inverse characteristic gap estimate. -/
  gap {z k : Hy (V 4)} :
    NearTime o (z 0) → Ev (sp k ≠ 0) →
      ∃ σ : Hy ℝ, Ev (σ = 1 ∨ σ = -1) ∧
        ‖σ • k - cov (metric c) (z 0) (sp z, σ • sp k)‖ ≲[small]
          bil (clip c z).a k k / ‖k‖
  speed {s : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Ev (e.2 ≠ 0) →
      WJ.LC.speed (clip c) s e ≐[small] ‖e.2‖
  along {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → NearTime o t → Ev (e.2 ≠ 0) →
      Ev (Along (clip c) s e t)
  rad_short {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Ev (|t - s| ≤ step) → Ev (e.2 ≠ 0) →
      Ev (rad ((ray (metric c) s e t).1 - e.1) ≤ 0.000001)
  transport_short {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Ev (|t - s| ≤ step) → Ev (e.2 ≠ 0) →
      Lim ‖transportHalf (clip c) s e t‖
  generates {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Ev (|t - s| ≤ step) → Ev (k ≠ 0) →
      Ev ((front c).Generates (metric c) s t x k)
  recovery {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Ev (|t - s| ≤ step) → Ev (e.2 ≠ 0) →
      Ev ((front c).y s t (ray (metric c) s e t).1 e.2 = e.1)
  phase_eq {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Ev (|t - s| ≤ step) → Ev (k ≠ 0) →
      Ev (phase c s t x k = (front c).y s t x k ⬝ᵥ k)
  jac {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Ev (|t - s| ≤ step) → Ev (k ≠ 0) →
      (front c).J s t x k ≐[small] 1
  phase_low {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Ev (|t - s| ≤ step) → Lim ‖x‖ → ‖k‖ ≐[small] 1 →
      Lim (jnorm 3 (front c).all (s,t,x,k))
  lead_low {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Ev (|t - s| ≤ step) → Lim ‖x‖ → ‖k‖ ≐[small] 1 →
      ∀ imp : Hy Bool, Lim (jnorm 1 (lead c imp) (s,t,x,k))
  phase_jet {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Asking s t x k →
      Jet penOrd 0 0 (front c).all (s,t,x,k)
  lead_jet {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Asking s t x k →
      ∀ imp : Hy Bool, Jet penOrd 0 0 (lead c imp) (s,t,x,k)

/-- Comparison of two phases and leading symbols. -/
structure ArtNear (o : Hy ℝ) (c c' : Hy Coeff) (d : Hy ℝ) : Prop where
  medium : MediumNear o (metric c) (metric c') d
  phase {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Asking s t x k →
      Jet penOrd 0 d ((front c).all - (front c').all) (s,t,x,k)
  lead {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Asking s t x k →
      ∀ imp : Hy Bool, Jet penOrd 0 d (lead c imp - lead c' imp) (s,t,x,k)

/-- Backward radial confinement through the 0.13265 disk. -/
def Recess (o : Hy ℝ) (g : Hy Met) : Prop :=
  ∀ ⦃s t : Hy ℝ⦄ ⦃e : Hy Phase⦄, NearTime o s → NearTime o t →
    Ev (t ≤ s) → Ev (e.2 ≠ 0) → Ev (rad e.1 ≤ 0.13265) →
      Ev (rad (ray g s e t).1 ≤ max 0.12 (rad e.1))
end

/-! ## Sketches -/

class Graphite where
  IsSketch [Scale] (n : Hy Fld) (l r r1 r2 : Hy ℝ) (F : Hy Sym) : Prop

/-- The kernel for perturbation `n` in window [l,r], with spatial aperture
going from `r1` to `r2`, is `F`. Many choices are possible. -/
def Sketch [Graphite] [Scale]
    (n : Hy Fld) (l r r1 r2 : Hy ℝ) (F : Hy Sym) : Prop :=
  Graphite.IsSketch n l r r1 r2 F

structure Border (r1 r2 : Hy ℝ) : Prop where
  std1 : Std YY r1
  std2 : Std YY r2
  range : Ev (0.12 < r1 ∧ r1 < r2 ∧ r2 < Rcpu)

def stage [Gait] : Hy (ℝ → ℝ → Studio) :=
  fun l r => ⟨l,r,step,1.6⟩

/-! ## Simple consequences -/

section
open scoped Ultra.Grow
variable [Scale] [Gait]
variable {s t l r K e : Hy ℝ} {x k : Hy (V 3)}

omit [Scale] in
lemma step_lim [Tempo] : Lim step := by
  unfold Lim
  ugrow [step_pos, step_le_one]

lemma Asking.short [Tempo] (h : Asking s t x k) : Lim (t - s) := by
  have h1 := step_lim
  unfold Lim at *
  ugrow [h1, h.span]

lemma Asking.ne (h : Asking s t x k) : Ev (k ≠ 0) := by
  have m : Ev (‖k‖ ≠ 0) := by ugrow [h.sub]
  exact m.mono fun h => norm_ne_zero_iff.mp h

lemma Studio.Test.asking (h : Studio.Test (stage l r) K e s t x k) :
    Asking s t x k := by
  refine ⟨?_, ?_, ⟨h.norm.1.mono level_le_sub, h.norm.2.mono level_le_sub⟩⟩
  · filter_upwards [h.slot] with i h
    rw [abs_of_nonneg (sub_nonneg.mpr h.2.1)]
    exact h.2.2.2
  · unfold Lim
    ugrow [h.space, show Ev (0 ≤ ‖x‖) from .of_forall (norm_nonneg _)]

namespace Art

variable [Master] {o : Hy ℝ} {c : Hy Coeff} (h : Art o c)
include h

lemma ok : Scale.Ok := h.medium.ok

lemma recovers {p : Hy Phase}
    (hs : NearTime o s) (hd : Ev (|t - s| ≤ step))
    (hp : Ev (p.2 ≠ 0)) :
    Ev ((front c).p s t (ray (metric c) s p t).1 p.2 = (ray (metric c) s p t).2) := by
  filter_upwards [h.generates (x := (ray (metric c) s p t).1) hs hd hp, h.recovery hs hd hp]
    with i g e
  have a := g.arrival
  rw [e] at a
  exact congrArg Prod.snd a.symm

lemma along_echo [MasterSym] {d : Hy ℝ}
    (he : Ev (shift d (clip c) = clip c))
    (hs : NearTime o (s+d)) (ht : NearTime o (t+d))
    (hk : Ev (k ≠ 0)) (imp : Hy Bool) :
    Ev (lead c imp (s+d,t+d,x,k) = lead c imp (s,t,x,k)) := by
  have a := h.along (e := ((front c).y s t x k,k)) hs ht hk
  filter_upwards [he, a] with i he a
  exact lead_echo he a

end Art
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
