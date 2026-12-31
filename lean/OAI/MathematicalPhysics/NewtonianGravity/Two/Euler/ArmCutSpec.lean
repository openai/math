module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PlanarSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.MiddleSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.EjectionSpec

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple Filter
open scoped ComplexConjugate Topology

/-- Euler frame. The coordinates are in split A, hence the angle measured
from wall B; f points towards wall A. -/
def Wedge.frame (m : Wedge) : PFrame where
  m := m
  e := (Real.cos (m.theta .B), Real.sin (m.theta .B))
  f := (-↑(Real.sin (m.theta .B)), Real.cos (m.theta .B))
  k₁ := 1 + 2 * m.nu
  k₂ := 1 - m.nu

@[simp] lemma Wedge.frame_m (m : Wedge) : m.frame.m = m := rfl

lemma Wedge.frame_k₁ (m : Wedge) : m.frame.k₁ = 1 + 2 * m.nu := rfl
lemma Wedge.frame_k₂ (m : Wedge) : m.frame.k₂ = 1 - m.nu := rfl

lemma Wedge.frame_real (m : Wedge) : m.frame.IsReal := by
  rw [PFrame.IsReal, Wedge.frame]
  exact ⟨Prod.ext (Complex.conj_ofReal _) (Complex.conj_ofReal _),
    Prod.ext ((map_neg _ _).trans (congrArg Neg.neg (Complex.conj_ofReal _)))
      (Complex.conj_ofReal _)⟩

/-- Properties needed of the Lagrange frame. -/
structure PFrame.Lagrange (o : PFrame) : Prop where
  good : o.Good
  noncol : (conj o.e.1 * o.e.2).im ≠ 0
  k₁_pos : 0 < o.k₁
  k₂_pos : 0 < o.k₂
  trace : o.k₁ + o.k₂ = 3

/-- Euler frame properties and existence of Lagrange frame. -/
structure FrameSpec : Prop where
  frame {m : Wedge} : m.Pos → m.frame.Good
  U_eq {m : Wedge} : m.Pos → m.frame.U = m.star
  lagrange {m : M} : m.Pos → ∃ o : PFrame, o.m = m ∧ o.Lagrange

lemma FrameSpec.b_eq (f : FrameSpec) {m : Wedge} (hm : m.Pos) :
    m.frame.b = m.bStar := by rw [PFrame.b, f.U_eq hm, Wedge.bStar]

/-! ## Arm data on cuts -/

structure ArmCuts where
  /-- (H,B) sufficiently small. -/
  Small : Wedge → ℝ → ℝ → Prop
  /-- Cut data in scaled arguments. -/
  arm : Side → Wedge → ℝ → ℝ → W
  /-- Factor to square root mass radius. -/
  factor : Wedge → ℝ → ℝ → ℝ

instance : Inhabited ArmCuts := ⟨⟨fun _ _ _ => False, 0, 0⟩⟩

namespace ArmCuts

/-- Cut data in physical arguments. -/
def armAt (c : ArmCuts) (s : Side) (m : Wedge) (ρ h a : ℝ) : W :=
  c.arm s m (h * ρ ^ 2) (a * ρ ^ (m.p - 1))

def SmallAt (c : ArmCuts) (m : Wedge) (ρ h a : ℝ) : Prop :=
  0 < ρ ∧ c.Small m (h * ρ ^ 2) (a * ρ ^ (m.p - 1))

/-- Square root mass radius. -/
def rmass (c : ArmCuts) (m : Wedge) (ρ h a : ℝ) : ℝ :=
  ρ * c.factor m (h * ρ ^ 2) (a * ρ ^ (m.p - 1))

end ArmCuts

/-- Reference outgoing arm in wedge, in physical arguments (ρ now mass-based). -/
def Wedge.armOut (m : Wedge) (ρ h a : ℝ) : State :=
  arms.arm .near m (h * ρ ^ 2) (a * ρ ^ (m.p - 1))

structure ArmCuts.Spec (c : ArmCuts) : Prop where
  pos {m H B} : c.Small m H B → m.Pos
  zero {m} : m.Pos → c.Small m 0 0
  open_small (m) : IsOpen {x : ℝ × ℝ | c.Small m x.1 x.2}

  /- The germ and its mode. -/
  analytic (s) {m H B} : c.Small m H B →
    AnalyticAt ℝ (fun x : ℝ × ℝ => c.arm s m x.1 x.2) (H, B)
  analytic_factor {m H B} : c.Small m H B →
    AnalyticAt ℝ (fun x : ℝ × ℝ => c.factor m x.1 x.2) (H, B)
  factor_bound {m H B} : c.Small m H B → c.factor m H B ∈ Set.Ioo 0 2
  center_zero (s) {m H B} : c.Small m H B → (c.arm s m H B).1 = 0
  rev (s : Side) {m H B} : c.Small m H B →
    c.arm s.flip m H B = (c.arm s m H B).rev
  factor_zero {m H} : c.Small m H 0 → c.factor m H 0 = 1
  arm_zero (s) {m H} : c.Small m H 0 → c.arm s m H 0 = 0
  mode (s) {m} : m.Pos →
    HasDerivAt (fun B => c.arm s m 0 B)
      ((0, (1, s.time (m.frame.b * (m.p + 1) / 2))) : W) 0

  /- Physical matching. -/
  eventually_small {m} : m.Pos → ∀ h a,
    ∀ᶠ x in (𝓝[>] (0:ℝ)) ×ˢ (𝓝 a), c.SmallAt m x.1 h x.2
  analyticAt (s) {m ρ h a} : c.SmallAt m ρ h a →
    AnalyticAt ℝ (c.armAt s m ρ h) a
  deriv_ne (s) {m ρ h a} : c.SmallAt m ρ h a → deriv (c.armAt s m ρ h) a ≠ 0
  on_cut (s) {m ρ h a} : c.SmallAt m ρ h a →
    m.frame.On ρ h 0 (c.armAt s m ρ h a)
  match_small {m ρ h a} : c.SmallAt m ρ h a →
    let R := c.rmass m ρ h a
    arms.Small .near m (h * R ^ 2) (a * R ^ (m.p - 1))
  match_phys {m ρ h a} : c.SmallAt m ρ h a →
    let R := c.rmass m ρ h a
    m.frame.slice .future ρ h (0, c.armAt .future m ρ h a) =
      m.toPhys R (m.armOut R h a)

  /-- For any sufficiently small cut, positive passage from cut to a reference
  arm. Continuous family locally in amplitude. -/
  to_ref {m R h a} : 0 < R → arms.Small .near m (h * R ^ 2) (a * R ^ (m.p - 1)) →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ t : ℝ → ℝ, ∀ᶠ b in 𝓝 a, ContinuousAt t b ∧ 0 < t b ∧
      Pass m h (m.frame.slice .future ρ h (0, c.armAt .future m ρ h b))
        (m.toPhys R (m.armOut R h b)) (t b)

@[no_expose] def armCuts : ArmCuts := Classical.epsilon ArmCuts.Spec

abbrev ArmCutSpec : Prop := armCuts.Spec

theorem armCutSpec_of_exists (h : ∃ c : ArmCuts, c.Spec) : ArmCutSpec :=
  Classical.epsilon_spec h

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
