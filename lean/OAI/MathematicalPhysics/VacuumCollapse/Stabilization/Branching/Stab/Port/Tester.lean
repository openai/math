module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Params
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

/-!
# Response distributions: contracts

Hi1–2, Hj, V.I. We have three testers:
* `testerB`, the unstable-output tester;
* `testerR`, the direct reading tester (retarded response);
* `testerG`, its Green counterpart.

After the time-domain theory and representation properties we give
the microlocal results. The wavefront bounds for the unstable and late
Green testers involve the same trapping condition; for the direct tester
we must also allow singularities associated with its incoming segment.
These are the results which allow restricting to rays (to construct the
send response and direct kernel).

We also give a few support properties for the Ward argument and
identities for the response maps on sky, including the line formula.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

open MeasureTheory

namespace Scope

variable [Tracks]
variable {e : Cal.Env} {n : ℕ} (b : Scope e n)

/-! ## Support and compact pulses -/

structure Support : Prop where
  /-- Forces vanishing on the closed inside don't affect unstable return. -/
  next {a} : b.τ.Plays a → b.τ.Plays (Song.shift b.P 1 a) →
    a.tape = 0 → a.rates = 0 →
    (∀ x ∈ b.closedInside, x 0 ∈ Icc 0 b.P → a.force.uncurry x = 0) →
    b.f.get (b.τ.slice 0 (Song.shift b.P 1 a)) = b.A (b.f.get (b.τ.slice 0 a))

  ret_before {f} : RetForce f →
    (∀ x ∈ b.closedInside, x 0 ≤ 0 → f.uncurry x = 0) →
    b.f.get (b.τ.slice 0 (b.ret f)) = 0

  B_zero {f} : Brief f → EqOn f.uncurry 0 b.closedInside → b.B f = 0

  detect {v} : EqOn (b.mode v).u.uncurry 0 b.inside → (b.mode v).slots = 0 → v = 0

  extend {h : V 4 → G} : Test h univ →
    ∃ f, Brief f ∧ EqOn f.uncurry h {x | sp x ∈ Ha.ki}

  /-- Pulse a field perturbation away from red. No unstable output.
  We can keep the field, force and gauge error smooth. -/
  pulse {h : V 4 → G} : Test h b.warm →
    ∃ v, Brief v ∧ EqOn v.uncurry h {x | sp x ∈ Ha.ki} ∧
      let f := b.τ.scene.dF b.τ.u v
      let c := b.τ.scene.dC b.τ.u v
      Brief f ∧ b.B f = 0 ∧
        Ha.Profile ⊤ c ∧ ∃ s t, ∀ p, p ∉ Icc s t → c p = 0

/-! ## Tester representation -/

structure Represents (T : Sq (V 4 → G)) (L : Ground G → ℝ) : Prop where
  weak (x) : Weak T x
  rf_of_clean {x ξ} : Clean T x ξ → RF T x ξ
  pair {h f} : Test h univ → Brief f → EqOn f.uncurry h b.closedInside →
    dotPair T h = L f
  exterior {x} : x ∉ b.closedInside → T =ᵈ[x] 0

/-- Wave source at a receiver. -/
def incoming (z : Sky) (h : V 4 → G) : ℝ :=
  ∫ t in Iic z.t, h (z.atTime b.g t).1 ⬝ᵥ b.receiveCoef z t

structure Testing : Prop where
  B (v) : b.Represents (b.testerB v) (fun f => b.B f ⬝ᵥ v)
  R {z} : z ∈ b.recv → b.Represents (b.testerR z) (fun f => b.read (b.ret f) z)
  G_rep {z} : z ∈ b.recv → b.Represents (b.testerG z) (fun f => b.read (b.green f) z)

  R_future {z} : z ∈ b.recv → ∀ {x}, z.t < x 0 → b.testerR z =ᵈ[x] 0
  R_shift {z} : z ∈ b.recv → ∀ (k : ℤ) x,
    (fun y => b.testerR (z.shift (k * b.P)) (y + tx (k * b.P) 0)) =ᵈ[x] b.testerR z

  remainder {z} : z ∈ b.recv → ∀ x,
    b.testerG z =ᵈ[x] b.testerR z - b.testerB (b.C z)

  R_test {z} : z ∈ b.recv → ∀ {h}, Test h univ →
    Sm (fun y => dotPair (b.testerR y) h) z
  R_param {z} : z ∈ b.recv → ∀ x, Param (fun y => b.testerR y) z x

  /-- Away from sensors, there is no smooth correction. -/
  B_pulse (v) {h} : Test h (b.warm \ b.τ.setup.locus) →
    dotPair (b.testerB v) (lapp b.lc h) = 0
  R_pulse {z} : z ∈ b.recv → ∀ {h}, Test h (b.warm \ b.τ.setup.locus) →
    dotPair (b.testerR z) (lapp b.lc h) = b.incoming z h

  /-- Transposed equation on the warm region, including sensors. -/
  R_wave : ∃ d : Sky → V 4 → G, ∀ z ∈ b.recv,
    (∀ x ∈ b.warm, Sm (Function.uncurry d) (z,x)) ∧
    ∀ h, Test h b.warm →
      dotPair (b.testerR z) (lapp b.lc h) =
        b.incoming z h + ∫ x, h x ⬝ᵥ d z x

  lc_sm {x} : x ∈ b.warm → Sm b.lc x

  h_weak {x} : x ∈ b.warm → ∀ v, Weak (b.hSend v) x
  h_exterior {x} : x ∈ b.warm → x ∉ b.closedInside → ∀ v, b.hSend v =ᵈ[x] 0
  h_add {x} : x ∈ b.warm → ∀ u v, b.hSend (u + v) =ᵈ[x] b.hSend u + b.hSend v
  h_smul {x} : x ∈ b.warm → ∀ (r : ℝ) v, b.hSend (r • v) =ᵈ[x] r • b.hSend v
  h_shift {u v : V n} : (∀ a, b.A a ⬝ᵥ u = a ⬝ᵥ v) →
    ∀ {x}, x ∈ b.warm →
      (fun y => b.hSend v (y + tx b.P 0)) =ᵈ[x] Real.exp (2 * b.P) • b.hSend u

/-! ## Wavefront conditions -/

/-- Possible bad covectors from rays that don't escape the closed inside. -/
def Trapped (x p : V 4) : Prop :=
  ∃ z : Sky, z.1 = x ∧ z.2 ≠ 0 ∧ (∃ r : ℝ, p = r • z.cov b.g) ∧ ¬ b.Escapes z

/-- For the direct tester there are also bad covectors associated
with the propagation from the vertex and incoming segment. -/
def Lit (z : Sky) (x p : V 4) : Prop :=
  (∃ t ≤ z.t, (z.atTime b.g t).1 = x) ∨
  ∃ y : Sky, y.1 = x ∧ y.2 ≠ 0 ∧ (∃ r : ℝ, p = r • y.cov b.g) ∧
    y.t ≤ z.t ∧ Through b.g {w | rad (sp w) < 0.12} y.t y.phase z.t ∧
    (y.atTime b.g z.t).1 = z.1

/-- The late Green tester, normalized. -/
def late (k : ℕ) (z : Sky) : Sq (V 4 → G) :=
  Real.exp (b.η * (k * b.P)) • b.testerG (z.shift (k * b.P))

structure Wavefront : Prop where
  B (v) {x p} : x ∈ b.warm → p ≠ 0 → ¬ b.Trapped x p →
    RF (b.testerB v) x (dotDual p)
  R {z x p} : z ∈ b.recv → x ∈ b.warm → p ≠ 0 → ¬ b.Trapped x p → ¬ b.Lit z x p →
    RF (b.testerR z) x (dotDual p) ∧
    ParamClean (fun y => b.testerR y) z x (dotDual p)

  late_param {k : Hy ℕ} {z} : Near atTop k → z ∈ b.recv → ∀ x,
    Param (fun y => b.late k y) z x
  late_clean {k : Hy ℕ} {z x p} : Near atTop k → z ∈ b.recv → x ∈ b.warm →
    p ≠ 0 → ¬ b.Trapped x p → ParamClean (fun y => b.late k y) z x (dotDual p)

/-! ## Response identities -/

/-- Emission path and weight in elapsed time. -/
def path (z : Sky) (s : ℝ) : V 4 := (z.atTime b.g (z.t + s)).1
def weight (z : Sky) (s : ℝ) : G →L[ℝ] ℝ := dotDual (b.emitCoef z (z.t + s))

structure Reply : Prop where
  C_sm {z} : z ∈ b.recv → Sm b.C z
  C_shift {z} : z ∈ b.recv → ∀ (k : ℤ) v,
    b.C (z.shift (k * b.P)) ⬝ᵥ v = b.C z ⬝ᵥ (b.A ^ k) v
  C_dilate {z} : z ∈ b.recv → ∀ {r}, 0 < r → b.C (z.dilate r) = r • b.C z
  S_sm {z} : z ∈ b.O → Sm b.S z
  S_shift {z} : z ∈ b.O → ∀ k : ℤ, b.S (z.shift (k * b.P)) = (b.A ^ (-k)) (b.S z)
  S_dilate {z} : z ∈ b.O → ∀ {r}, 0 < r → b.S (z.dilate r) = r • b.S z

  segment_sm {z s} : b.Segment z (z.t+s) → ∀ t ∈ Icc 0 s,
    Sm (Function.uncurry b.path) (z,t) ∧ Sm (Function.uncurry b.weight) (z,t)
  B_line {z s} : z ∈ b.O → b.Segment z (z.t+s) → ∀ v,
    Shoots (Icc 0 s) (b.testerB v) (b.path z) ∧
    Distr.line (Icc 0 s) (b.testerB v) (b.path z) (b.weight z) = b.S z ⬝ᵥ v

  dark_iff (side v) : b.Dark side v ↔ v ∈ b.darkSpace side
  dark_receive_shift {v} : b.Dark .receive v → ∀ k : ℤ, b.Dark .receive ((b.A ^ k) v)
  dark_send_shift {u v} : b.Dark .send u → (∀ a, b.A a ⬝ᵥ u = a ⬝ᵥ v) → b.Dark .send v

end Scope

class SupportAPI [Tracks] [Stage] : Prop where
  support {e n} {b : Scope e n} : b.OK → b.Support

class TesterAPI [Tracks] [Stage] : Prop where
  testing {e n} {b : Scope e n} : b.OK → b.Testing

class WavefrontAPI [Tracks] [Stage] : Prop where
  wavefront {e n} {b : Scope e n} : b.OK → b.Wavefront

class ReplyAPI [Tracks] [Stage] : Prop where
  reply {e n} {b : Scope e n} : b.OK → b.Reply

namespace Scope.OK

export SupportAPI (support)
export TesterAPI (testing)
export WavefrontAPI (wavefront)
export ReplyAPI (reply)
end Scope.OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
