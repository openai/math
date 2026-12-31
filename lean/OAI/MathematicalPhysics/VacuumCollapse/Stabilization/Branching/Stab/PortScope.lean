module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Read
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Show
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Choosing a scope for testing (Hi1, Xn1)

We will vary the station while keeping the spectral cut in a gap, using
frames to identify unstable coordinates. This file holds the raw data of
a test scope and some derived objects. In particular:

* Geometry of receive and send: `recv` on past-approaching, nonpolar
  points strictly inside; `send` when we can go outside staying off red.
  Neither requires the whole ray to be ordinary.
* Test set `O`: more selectively, ports issued from designated safe patches,
  ordinary in both directions and usable for the eventual laser design.
* Reading `Show.portRead` and unstable output `B` by Green subtraction.
  The latter will be used on time-compact acceleration drives.

The sheet and optical variables always use the **site** I metric.
Metric variations from seam solutions are taken after decoding, in
chamber normalization. We use acceleration coordinates for the forces;
conversion from Einstein stresses happens separately.

See also `Stab.Seam.Defs`, `Stab.Port.Sky`, `Stab.Port.Read`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

namespace Show

open SmoothBranching.Stab.Port
variable {θ : Turf} (s : Show θ)

/-- Extract chamber metric variation and frame-slot variation. -/
def portVary : Song θ →ₗ[ℝ] Sky.Vary θ.a where
  toFun a :=
    (fun x => ten (fderiv ℝ Reduced.decode (s.u.uncurry x) (a.body.u.uncurry x)),
      fun t => (a.body.slots t).frame)
  map_add' a b := by
    rw [map_add]
    refine Prod.ext (funext fun x => ?_) ?_
    · simp only [map_add, Prod.fst_add, Pi.add_apply, Ground.uncurry_apply]
    · rw [Prod.snd_add]
      change (fun t => ((a.body + b.body).slots t).frame) = _
      rw [map_add]; rfl
  map_smul' r a := by
    rw [RingHom.id_apply, map_smul]
    refine Prod.ext (funext fun x => ?_) ?_
    · simp only [map_smul, Prod.smul_fst, Pi.smul_apply, Ground.uncurry_apply]
    · rw [Prod.smul_snd]
      change (fun t => ((r • a.body).slots t).frame) = _
      rw [map_smul]; rfl

def portRead : Song θ →ₗ[ℝ] (Sky → ℝ) :=
  (Sky.read s.site.i (fun t => (s.slots t).frame)).comp s.portVary

end Show

namespace Port
open SmoothBranching.Stab.Port

open SmoothBranching.Bichar

@[ext] structure Scope (e : Cal.Env) (n : ℕ) where
  /-- Station with playback settings. -/
  s : Show e.θ
  /-- Positive decay rate to charge in delayed kernel estimates. -/
  η : ℝ
  /-- A little margin: signed growth rate smaller than -η. -/
  r : ℝ
  /-- One frame for both gaps. -/
  f : Green.Frame (State e.θ) n

namespace Scope

variable {e : Cal.Env} {n : ℕ} (b : Scope e n)

abbrev τ : Take e.θ := b.s.toTake

abbrev P : ℝ := b.τ.P
abbrev shell := b.s.site.shell

abbrev g := b.shell.i
abbrev sheet := b.shell.sheet

/-! ## Regions -/

def inside : Set (V 4) := {x | b.sheet.gap x < 0}

def closedInside : Set (V 4) := {x | b.sheet.gap x ≤ 0}

def punctured : Set (V 4) := {x | sp x ≠ (b.shell.red (x 0)).1}

/-- Closed inside off red. We use equations *near* these points. -/
def heart : Set (V 4) := b.closedInside ∩ b.punctured

/-- Read the incoming variation on this region. -/
def recv : Set Sky :=
  {z | z.1 ∈ b.inside ∧ z.2 ≠ 0 ∧ b.sheet.Approaches b.g z.t z.phase ∧
    b.sheet.label b.g z.t z.phase ≠ b.shell.src z.t ∧
    b.sheet.label b.g z.t z.phase ≠ b.shell.sink z.t}

/-- Use an outgoing integral until reaching the exterior.
It is canonical even if coefficients are not smooth everywhere
on the segment after leaving the sheet: there the integrand vanishes. -/
def send : Set Sky :=
  {z | z.2 ≠ 0 ∧ ∃ t, z.t ≤ t ∧
    Through b.g (b.punctured ∩ {x | rad (sp x) < 0.12}) z.t z.phase t ∧
    0 < b.sheet.gap (z.atTime b.g t).1}

/-- Available vertices away from feedback supports. -/
def Patch (x : V 4) : Prop := x ∈ e.safety.patch ∧ x ∉ b.τ.setup.locus

def eligible : Set Sky :=
  {z | b.Patch z.1 ∧ Cal.Sight e.farm b.shell z.1 z.2}

def O : Set Sky :=
  {z | b.Patch z.1 ∧ Cal.Beam e.farm b.shell z.1 z.2}

/-! ## Response operators -/

abbrev read := b.s.portRead

def Reads (u : Song e.θ) (z : Sky) : Prop :=
  Sky.Reads b.g (fun t => (b.τ.slots t).frame) (b.s.portVary u) z (b.read u z)

abbrev A : V n ≃ₗ[ℝ] V n := b.f.action

variable [Tracks]

def ret : Ground G →ₗ[ℝ] Song e.θ :=
  b.τ.ret.comp Drive.accel

def green : Ground G →ₗ[ℝ] Song e.θ :=
  (b.τ.green b.r).comp Drive.accel

def mode : V n →ₗ[ℝ] Song e.θ :=
  (b.τ.unst b.r).comp b.f.emb

/-- Unstable output after a compact drive. -/
def B : Ground G →ₗ[ℝ] V n :=
  b.f.get.comp ((b.τ.slice 0).comp (b.ret - b.green))

/-- Receive response. -/
def C (z : Sky) : V n := fun i => b.read (b.mode (Pi.single i 1)) z

theorem C_dot (z : Sky) (v : V n) :
    b.C z ⬝ᵥ v = b.read (b.mode v) z := by
  calc
    _ = ∑ i, v i • b.read (b.mode (Pi.single i 1)) z :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = b.read (b.mode (∑ i, v i • Pi.single i 1)) z := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    _ = _ := by
      have h : ∑ i, v i • (Pi.single i 1 : V n) = v := by
        funext j; simp [Pi.single_apply]
      rw [h]

end Scope

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
