module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Table
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RaysSeed

/-!
# Seed selection

From a positive incoming seam amplitude, we select devices for the macro
controller and local seeds jointly. Their connection via quartic
interaction, and the through beams and seam taper, are provided by the
interior formalism.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

section
namespace Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section

open Ultra EAlg Ray Port Port.Control Polar

variable [Base]

/-- Incoming seam amplitudes as germs on the label space. -/
class Wick where
  seam (e : Cal.Env) (i : Fin (Base.count e)) : SeamAmp

/-- Device, dome amplitude for through beam, and seam bump. -/
class Bouquet where
  dev (e : Cal.Env) (i : Fin (Base.count e)) : Hy Device
  amp (e : Cal.Env) (i : Fin (Base.count e)) : Hy DomeAmp
  bump (e : Cal.Env) (i : Fin (Base.count e)) : Hy (Label → ℝ)

variable [Plan] [Layout] [Bouquet]

namespace Bouquet

def seed (e : Cal.Env) (i : Fin (Base.count e)) : Hy WaveFn :=
  beamPair (key e) i (amp e i)

def halves (e : Cal.Env) (i : Fin (Base.count e)) : Hy (Half → WaveFn) :=
  fun s => beamHalf (key e) i s (amp e i)

def exchange [Keys] [Tracks] {e : Cal.Env} (r : Request e) : Exchange (key e) :=
  (key e).exchange (Base.show0 e) width width (dev e) r.twist r.gain

structure Good [Wick] (e : Cal.Env) (i : Fin (Base.count e)) : Prop where
  slim : Device.Design pulse.slim (dev e i) (Base.gain e i) width
  design : Device.Design pulse.sub (dev e i) (Base.gain e i) width
  local_seed : SeedLocal (key e) i pulse.slim width width (dev e i) (amp e i)
  edge : SeedEdge (key e) i pulse.slim (Wick.seam e i) (halves e i) (bump e i)

end Bouquet

class WickAPI [Requested] [Wick] : Prop where
  ready {e : Cal.Env} (he : Requested.valid e) (i : Fin (Base.count e)) :
    SeamReady (key e) i (Wick.seam e i)

class BouquetAPI [Requested] [Wick] : Prop where
  good {e : Cal.Env} (he : Requested.valid e) (i : Fin (Base.count e)) : Bouquet.Good e i

end

end Laser.GlobalK
end

namespace Port.Control.Device.Design
open scoped Ultra.Grow

open Ultra
open scoped ContDiff

variable {b B : Budget} {y : Hy (Desk → ℝ)}

private lemma scaled (b : Budget) (hy : Tame B y) (c : Hy ℝ) (h : c ≺[B] 1) :
    Tame b (c • y) where
  cd := hy.cd.mono fun d => contDiff_const.smul d
  jets x k := by
    have a := hy.jets x k
    refine JetAt.of_bound (B := |c| * jnorm k y x) (by ugrow [h,a.bound]) ?_
    exact a.cd.mono fun d => ⟨contDiffAt_const.smul d, (jnorm_const_smul c d).le⟩

variable {L : Hy Device} {g : ℝ} {r : Hy ℝ}

/-- Enlarging the budget still preserves the device axioms. -/
lemma widen (d : Design b L g r) (le : b ≤ B) : Design B L g r :=
  { d with
    tame := by
      intro y hy
      have cd := hy.cd
      have cd' : Ev (ContDiff ℝ ∞ (L y)) := by
        filter_upwards [d.nice,cd] with _ n h
        exact n.cd h
      refine ⟨cd',?_⟩
      intro x k
      have smooth : Ev (ContDiffAt ℝ k (L y) x) :=
        cd'.mono fun f => (f.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt
      refine ⟨smooth,?_⟩
      by_contra bad
      have nn : Ev (0 ≤ jnorm k (L y) x) := .of_forall (jnorm_nonneg ..)
      let c : Hy ℝ := (Real.sqrt (jnorm k (L y) x))⁻¹
      have hc : c ≺[B] 1 := by unfold c; ugrow [bad,nn]
      have h := ((d.tame (scaled b hy c hc)).jets x k).bound.mono le
      have e : Ev (jnorm k (L (c • y)) x = |c| * jnorm k (L y) x) := by
        filter_upwards [d.nice,cd,smooth] with _ n f s
        rw [n.smul f, jnorm_const_smul _ s, Real.norm_eq_abs]
      have bound : |c| * jnorm k (L y) x ≲[B] 1 := .trans (.of_ev_eq (e.mono Eq.symm)) h
      unfold c at bound
      apply bad
      ugrow [nn,bound] }

end Port.Control.Device.Design

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
