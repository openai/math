module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData

/-!
# Static end facts

Contract for the Schwarzschild chart (`Static.Defs`). Also defines the map
`Ξ` to the more usual isotropic coordinates and `iso` for the metric there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology Raw
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- Isotropic, static metric. -/
def iso (m : ℝ) (p : V 4) : Mat 4 4 :=
  let a := m / (2 * rad (sp p))
  Matrix.diagonal (tx (-(((1 - a) / (1 + a)) ^ 2)) (fun _ => (1 + a)^4))

/-- Standard outgoing null label. -/
def ret (m : ℝ) (x : V 3) : ℝ := -star m (areal m (rad x))

/-- Areal radius (signed). -/
def r (m : ℝ) (p : V 4) : ℝ := L m p / Far.y p

def isoRadius (m r : ℝ) : ℝ := r * ((1 + √(1 - 2 * m / r)) / 2) ^ 2

/-- Map to isotropic coordinates. -/
def Ξ (m : ℝ) (p : V 4) : V 4 :=
  tx (ret m (sp p) + star m (r m p)) (isoRadius m (r m p) • ang p)

def massPar (m : ℝ) : ℝ × ℝ := (m, entropy (2 * m))

variable {E F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Resolving log mass dependence. -/
structure SmoothMass (f : ℝ → E → F') (m : ℝ) (x : E) : Prop where
  factor : ∃ g : ((ℝ × ℝ) × E) → F', ContDiffAt ℝ ∞ g (massPar m, x) ∧
    ∀ᶠ a in 𝓝 (m, x), g (massPar a.1, a.2) = f a.1 a.2
  tends : TendsCAt ∞ (𝓝 m) f (f m) x

lemma SmoothMass.cd {f : ℝ → E → F'} {m : ℝ} {x : E} (hf : SmoothMass f m x) :
    ContDiffAt ℝ ∞ (f m) x :=
  hf.tends.contDiffAt

structure OuterFacts (m : ℝ) (x : V 3) : Prop where
  F_smooth : SmoothMass F m x
  F_lower : 19/10 < F m x
  F_upper : F m x < 21/10
  bottom_zone : Zone m (bottom m x)
  bottom_cd : ContDiffAt ℝ ∞ (bottom m) x
  B_cd (R : ℝ) : ContDiffAt ℝ ∞ (B m R) x
  B_lower {R : ℝ} : 0 ≤ R → -(1/10) ≤ B m R x
  B_le_F (R : ℝ) : B m R x ≤ F m x
  B_pos (R : ℝ) : 0 < B m R x ↔ rad x < 10 * R
  B_nonneg (R : ℝ) : 0 ≤ B m R x ↔ rad x ≤ 10 * R
  bend_zone {R : ℝ} : 0 ≤ R → Zone m (bend m R (tx 0 x))
  ret_smooth : SmoothMass ret m x
  starF : star m (rad x / F m x) = -(ret m x) / 2
  d_ret (v : V 3) :
    fderiv ℝ (ret m) x v = -(alpha (z m x)) * (dir x ⬝ᵥ v)
  d_F (v : V 3) :
    fderiv ℝ (F m) x v =
      (alpha (z m x) * (F m x)^2 * (1 - z m x * F m x) / 2 - F m x) *
        (-(dir x ⬝ᵥ v) / rad x)

structure ZoneFacts (m : ℝ) (p : V 4) : Prop where
  h_smooth : SmoothMass h m p
  L_smooth : SmoothMass L m p
  lap_smooth : SmoothMass lap m p
  L_lower : 4/5 < L m p
  L_upper : L m p < 9/4
  L_scri : p 0 = 0 → L m p = 1
  lap_lower : 99/100 < lap m p
  lap_upper : lap m p < 101/100
  bil_h (v w : V 4) :
    bil (h m p) v w = lap m p * rad (sp p) *
      ((Far.dt p ⬝ᵥ v) * (Far.dy p ⬝ᵥ w) + (Far.dy p ⬝ᵥ v) * (Far.dt p ⬝ᵥ w)) +
      L m p ^ 2 * (fderiv ℝ ang p v ⬝ᵥ fderiv ℝ ang p w)
  dn : Far.DN (h m p) p
  lapse : Far.lapse (h m p) p = lap m p
  N : Far.N (h m p) p = -p
  metric : Coord.IsMetricAt ∞ (h m) p
  pull_dil {c : ℝ} : 0 < c → Coord.pullback (dil c) (h (c*m)) p = h m p

structure InteriorFacts (m : ℝ) (p : V 4) : Prop where
  r_lower : 2 * m < r m p
  r_smooth : SmoothMass r m p
  star_r : star m (r m p) = star m (1 / Far.y p) - ret m (sp p) / 2
  Ξ_smooth : SmoothMass Ξ m p
  Ξ_radius : m / 2 < rad (sp (Ξ m p))
  Ξ_det : (jacmat (Ξ m) p).det ≠ 0
  Ξ_neg : jacmat (Ξ m) p 0 0 < 0
  Ξ_dil {c : ℝ} : 0 < c → Ξ (c*m) (dil c p) = c • Ξ m p
  pull_Ξ : Coord.pullback (Ξ m) (iso m) p = Far.phys (h m) p
  bondi (v w : V 4) :
    let R := r m p
    let dR := fderiv ℝ (r m) p
    let dU := fderiv ℝ (ret m ∘ sp) p
    let dθ := fderiv ℝ ang p
    bil (Far.phys (h m) p) v w =
      -((1 - 2*m / R) * dU v * dU w) -
      (dU v * dR w + dR v * dU w) + R^2 * (dθ v ⬝ᵥ dθ w)

structure BottomFacts (m : ℝ) (x : V 3) : Prop where
  Ξ_bottom : Ξ m (bottom m x) = tx 0 x
  r_bottom : r m (bottom m x) = areal m (rad x)
  pull_bottom : Coord.pullback (bottom m) (Far.phys (h m)) x = (Data.schwarzschild m).h x
  second (v : V 4) :
    (jacmat (bottom m) x)ᵀ *ᵥ (Far.phys (h m) (bottom m x) *ᵥ v) = 0 →
    Coord.second (Far.phys (h m)) (bottom m) x v = 0
  sliceData {R : ℝ} :
    rad x < 2 * R →
    Coord.sliceData (Coord.pullback (bend m R) (Far.phys (h m))) 0 x =
      Data.schwarzschild m x

structure IsoFacts (m : ℝ) (p : V 4) : Prop where
  cd_joint : ContDiffAt ℝ ∞ (Function.uncurry iso) (m, p)
  metric : Coord.IsMetricAt ∞ (iso m) p
  sliced : Sliced (iso m p)
  ricci : Coord.ricci (iso m) p = 0
  sliceData : Coord.sliceData (iso m) (p 0) (sp p) = Data.schwarzschild m (sp p)

structure StereoFacts (m : ℝ) (b : Bool) (p : V 4) : Prop where
  σ : Far.σ (Far.localMetric b (h m) p) =
    ((L m (Far.stereo b p))^2 * (sph.factor (sp (sp p)))^2) • (1 : Mat 2 2)
  f : Far.f (Far.localMetric b (h m) p) = lap m (Far.stereo b p)
  bsh : Far.bsh (Far.localMetric b (h m) p) = 0

class API : Prop where
  outerFacts {m : ℝ} {x : V 3} : Outer m x → OuterFacts m x
  zoneFacts {m : ℝ} {p : V 4} : Zone m p → ZoneFacts m p
  interiorFacts {m : ℝ} {p : V 4} : Zone m p → 0 < p 0 → InteriorFacts m p
  bottomFacts {m : ℝ} {x : V 3} : Outer m x → BottomFacts m x
  isoFacts {m : ℝ} {p : V 4} : |m| / 2 < rad (sp p) → IsoFacts m p
  stereoFacts {m : ℝ} {b : Bool} {p : V 4} : Zone m (Far.stereo b p) → StereoFacts m b p
  metric_phys {m : ℝ} {p : V 4} : Zone m p → p 0 ≠ 0 →
    Coord.IsMetricAt ∞ (Far.phys (h m)) p
  ricci_phys {m : ℝ} {p : V 4} : Zone m p → p 0 ≠ 0 →
    Coord.ricci (Far.phys (h m)) p = 0
  weyl_scri {m : ℝ} {p : V 4} : Zone m p → p 0 = 0 → Coord.weyl (h m) p = 0
  bend_cd {m : ℝ} {p : V 4} (R : ℝ) : Outer m (sp p) → ContDiffAt ℝ ∞ (bend m R) p
  bend_det {m : ℝ} {p : V 4} (R : ℝ) : Outer m (sp p) → (jacmat (bend m R) p).det ≠ 0
  d_bend {m R : ℝ} {p : V 4} :
    Outer m (sp p) → 0 < R → 0 ≤ p 0 → B m R (sp p) ≤ p 0 →
    ∃ a > (0 : ℝ), jacmat (bend m R) p 0 = a • Far.dt p - rad (sp p) • Far.dy p
  sliced_bend {m R : ℝ} {p : V 4} :
    Zone m (bend m R p) → 0 < R → 0 ≤ bend m R p 0 → p 0 ≤ 0 →
    Sliced (Coord.pullback (bend m R) (h m) p)
  massPar_continuous : Continuous massPar
  F_flat (x : V 3) : F 0 x = 2
  L_flat {p : V 4} : Zone 0 p → L 0 p = 1 + p 0 / 2
  lap_flat (p : V 4) : lap 0 p = 1
  Ξ_flat {p : V 4} : Zone 0 p → 0 < p 0 →
    Ξ 0 p = tx ((1 / p 0 - 1/2) * rad (sp p)) ((1 / p 0 + 1/2) • sp p)
  iso_flat (p : V 4) : iso 0 p = eta 4
  iso_smul {c : ℝ} (m : ℝ) (p : V 4) : 0 < c → iso (c*m) (c • p) = iso m p

namespace Zone

export API (zoneFacts interiorFacts stereoFacts metric_phys ricci_phys weyl_scri)

end Zone
namespace Outer

export API (outerFacts bottomFacts)

end Outer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static
