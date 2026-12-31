module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Foundation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar

/-!
# Sights at a focus

An ordinary polar chart near the focus, and the (infinitesimal) active region
of each half-wave. See K1/K2. Signs here:

* `s = .out` exterior eikon `t - r`; `s = .back` eikon `t + r`.
* `sight` and `origin` use **future** sight directions. `sight` uses time here and
the signed polar direction; `origin` reads time and direction at the ray origin.
Thus `origin` is constant along each spoke, and the two agree to O(r) at the axis.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ GlobalK SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Port
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

abbrev SkyPt := ℝ × V 3

def domePoint (l : Label) : SkyPt := (l.1, skyDir l.2)

def Dome (d : ℝ) (u : SkyPt) : Prop := |u.1| < d ∧ rad u.2 = 1

def Spotting (u : Hy SkyPt) : Prop := Near (𝓝 (domePoint 0)) u

def sight (s : Half) (z : V 4) : SkyPt := (z 0, s.sign • dir (sp z))

section

variable (K : Key) (i : Fin K.count) (s : Half)

def origin (z : V 4) : SkyPt :=
  let p := (K.fleet.cone i).launch (signed s z)
  (p.t, p.u)

def Active (z : Hy (V 4)) : Prop := Spotting (origin K i s z)

/-- Eulerian representation of an interior wave. -/
def waveE : WaveFn →ₗ[ℝ] WaveFn where
  toFun w z := w (K.fleet.toChart i z.1, z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phaseE : PhaseFn →ₗ[ℝ] PhaseFn where
  toFun f x := f (K.fleet.toChart i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Amplitude transport in the interior, on local fields. -/
def waveOp (w : WaveFn) (z : V 4) (θ : ℝ) : Ten ℝ :=
  K.W (K.fleet.φ i s) (waveE K i w) (K.fleet.chart i z, θ)

def phaseOp (f : PhaseFn) (z : V 4) : ℝ :=
  K.D (K.fleet.φ i s) (phaseE K i f) (K.fleet.chart i z)

end

def skyLabel (u : SkyPt) : Label := (u.1, skyDrop u.2)

namespace Chart

variable {d : ℝ} {s : Half} {u : SkyPt}
variable {z : V 4} {l : Label}

theorem sight_dome (hz : punct d z) : Dome d (sight s z) := by
  refine ⟨dia_time hz.1, ?_⟩
  rw [sight, rad_smul, rad_dir (rad_pos_iff.mp hz.2), s.abs_sign, one_mul]

theorem sight_cd (hz : punct d z) : ContDiffAt ℝ ∞ (sight s) z :=
  let h : ContDiffAt ℝ ∞ (signed s) z := cd_signed _ (rad_pos_iff.mp hz.2)
  h.fst.prodMk h.snd.snd

theorem north : skyDir 0 2 = 1 := by
  change √(1 - rad (0 : V 2) ^ 2) = 1
  simp

@[simp] theorem skyLabel_domePoint (l : Label) : skyLabel (domePoint l) = l := by
  simp [skyLabel, domePoint]

theorem domePoint_skyLabel (h : rad u.2 = 1) (hn : 0 ≤ u.2 2) :
    domePoint (skyLabel u) = u :=
  Prod.ext rfl (skyDir_skyDrop h hn)

theorem domePoint_cd (h : rad l.2 < 1) : ContDiffAt ℝ ∞ domePoint l :=
  contDiffAt_id.fst.prodMk ((cd_skyDir h).comp _ contDiffAt_id.snd)

theorem skyLabel_cd : ContDiff ℝ ∞ skyLabel :=
  contDiff_fst.prodMk (cd_skyDrop.comp contDiff_snd)

theorem domePoint_near (l : Hy Label) : Spotting (domePoint l) ↔ Near (𝓝 0) l := by
  constructor
  · intro (h : Near _ _)
    simpa only [skyLabel_domePoint] using h.map_nhds skyLabel_cd.continuous.continuousAt
  · intro h
    exact h.map_nhds (domePoint_cd (by simp)).continuousAt

theorem spotting_iff {u : Hy SkyPt} (hu : Ev (rad u.2 = 1)) :
    Spotting u ↔ ∃ l : Hy Label, Near (𝓝 0) l ∧ Ev (u = domePoint l) := by
  constructor
  · intro (h : Near _ _)
    have hn : Ev (0 < u.2 2) := (h.snd.apply 2).ev_pos (zero_lt_one.trans_eq north.symm)
    refine ⟨skyLabel u, ?_, ?_⟩
    · simpa only [skyLabel_domePoint] using h.map_nhds skyLabel_cd.continuous.continuousAt
    · filter_upwards [hu, hn] with k hk hn using (domePoint_skyLabel hk hn.le).symm
  · rintro ⟨l, hl, h⟩
    exact Near.congr ((domePoint_near l).mpr hl) (h.mono fun hi => hi.symm)

end Chart

/-! ## Screens and signals

A screen field is attached to the dome: vertex time, future unit direction.
A broadcast is an outer amplitude, of weight `r⁻¹`. The source class (`Signal`)
has weight `r⁻²`. All on one side. Our amplitudes are actual, not multiplied by
the weight.
-/

abbrev Screen := SkyPt × ℝ → Ten ℝ

def DomeTame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : Budget) (d : ℝ) (y : Hy (SkyPt → E)) : Prop :=
  ∀ u : Hy SkyPt, Ev (Dome d u) → TameAt β y u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar
