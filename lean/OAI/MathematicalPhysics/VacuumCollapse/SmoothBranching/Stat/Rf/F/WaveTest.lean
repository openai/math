module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.SeedLift

/-!
# A test on lifted waves

This is used to connect symbol analysis of the system to the transportation
and mean law of a spectrum. The main tests are:

* A matched pair of gravity lifts inserted in the frozen order-zero-output
  vertex reproduces the emission of a ray current, after trace on
  polarizations.
* Projected WKB transport, in symmetrized (pair) form. We test with an
  eikonal phase jet whose spatial Hessian vanishes. We write out only the
  terms that occur: time derivative, frequency drift, subprincipal action,
  and principal action on spatial derivatives of the amplitude. The
  output of the projected test is the covariant divergence weight.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

/-- Time derivative along the eikonal jet (at fixed spatial position). -/
def phaseDt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → PS 3 → ℝ) (a : ℝ → PS 3 → E) (t : ℝ) (z : PS 3) : E :=
  deriv (fun u => a u z) t + ∑ i, px i (φ t) z • pξ i (a t) z

/-- Residual of evolution at next order, at this jet; matrix of amplitudes. -/
def wkb {ι κ : Type} [Fintype ι] [Fintype κ]
    (φ : ℝ → PS 3 → ℝ) (G h : ℝ → MSym 3 ι ι) (a : ℝ → MSym 3 κ ι)
    (t : ℝ) (z : PS 3) : Matrix ι κ ℂ :=
  phaseDt φ a t z - h t z * a t z -
    Complex.I⁻¹ • ∑ i, pξ i (G t) z * px i (a t) z

/-- Current of a ray on the phase. -/
def plane (m : Mat 4 4) (σ : Bool) (ξ : V 3) : Current :=
  m.det • long4 (raised m σ ξ) (m *ᵥ raised m σ ξ)

namespace Canvas

variable (c : Canvas) (σ : Bool) (t : ℝ) (z : PS 3)

def lift : Matrix I PolIndex ℂ :=
  let b := c.slice t z.1
  Lift b.cof b.bg.I σ z.2 (signedLong c.long σ z.1 z.2)

def phase := phi (c.slice t z.1).cof σ z.2

def flux :=
  let m := (c.slice t z.1).cof
  m.det • raised m σ z.2

def expansion :=
  (phaseDt (c.phase σ) (c.flux σ) t z 0 +
    ∑ i : Fin 3, px i (c.flux σ t) z i.succ) / c.flux σ t z 0

end Canvas

open Ultra

structure WaveTest (c : Hy Canvas) (s : Hy (Sys I layout)) : Prop where
  phase : Ev (∀ σ t z, z.2 ≠ 0 → s.phase σ t 0 z = c.phase σ t z)
  lift_good (σ : Bool) : HomGood 1 (c.lift σ)
  lift : Ev (∀ σ t z, z.2 ≠ 0 → s.wave σ t 0 z * c.lift σ t z = c.lift σ t z)
  source :
    Ev (∀ t, s.d t = -s.V₀.op t (vhat fun x => let b := c.slice t x; emit b b.gas))
  mean : Ev (∀ σ t z, z.2 ≠ 0 →
    let b := c.slice t z.1
    (∑ j, let v := (c.lift σ t z).col j
          s.frozen₀ t z.1 z.2 (-z.2) v (star v))
      = ((2 : ℝ)⁻¹ • enc (emit b (plane b.cof σ z.2))))
  wkb : ∃ h : Hy (ℝ → MSym 3 I I), HomGood 0 h ∧
    (∀ t : Hy ℝ, StdOp sharp (-1) (s.H t - qt 0 (homCut (s.G t 0 + h t)))) ∧
    Ev (∀ σ t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z, z.2 ≠ 0 →
      let a := c.lift σ
      let v := s.wave σ t 0 z * wkb (c.phase σ) (fun u => s.G u 0) h a t z
      v * (a t z)ᴴ + (a t z) * vᴴ = c.expansion σ t z • (a t z * (a t z)ᴴ))

lemma plane_reverse (m : Mat 4 4) (σ : Bool) (ξ : V 3) :
    plane m (!σ) (-ξ) = plane m σ ξ := by
  rw [plane, raised_reverse, Matrix.mulVec_neg, plane]
  apply congrArg
  funext i
  exact neg_smul_neg _ _

lemma Canvas.lift_reverse (c : Canvas) (σ : Bool) (t : ℝ) (x ξ : V 3) :
    c.lift (!σ) t (x,-ξ) = (c.lift σ t (x,ξ)).map (starRingEnd ℂ) := by
  simp only [Canvas.lift, signedLong_reverse, Lift_reverse]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
