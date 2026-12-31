module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Blade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.CameraJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet

/-!
# Linearity of jet arguments

The arguments of the deleted equation are affine-linear scans of exterior
film data, modulo regularity. We can extend their linear part off the
regular subspace to simplify coefficient manipulations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Film

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open WJ EAlg
open scoped Matrix Matrix.Norms.Elementwise ContDiff Real Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "Cd" => ContDiffAt ℝ ∞

/-- Smoothness at a point. -/
structure Clean (u : Film) (x : V 4) (θ : ℝ) : Prop where
  g : Cd u.g x
  p : Cd u.p x
  v : Cd u.v (x, θ)
  β : Cd u.β x
  j : Cd u.j x

variable {u w : Film} {x : V 4} {θ : ℝ}

lemma Clean.zero (x : V 4) (θ : ℝ) : Clean 0 x θ := by
  constructor <;> rw [map_zero] <;> exact contDiffAt_const

lemma Clean.add (h : u.Clean x θ) (h' : w.Clean x θ) : Clean (u + w) x θ :=
  ⟨h.g.add h'.g, h.p.add h'.p, h.v.add h'.v, h.β.add h'.β, h.j.add h'.j⟩

lemma Clean.smul (h : u.Clean x θ) (t : ℝ) : Clean (t • u) x θ :=
  ⟨h.g.const_smul t, h.p.const_smul t, h.v.const_smul t, h.β.const_smul t, h.j.const_smul t⟩

variable {c : Bool} {z : V 4 × ℝ}

private theorem slow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {y : V 4} (h : Cd f (putAt c y)) :
    ContDiffAt ℝ 2 (f ∘ putAt c) y :=
  (h.comp y (contDiff_putAt c).contDiffAt).of_le (by decide)

private theorem fast (h : u.Clean (putAt c z.1) z.2) :
    ContDiffAt ℝ 2 (fun w => u.v (putAt c w.1, w.2)) z :=
  (h.v.comp z (contDiff_put_fast c).contDiffAt).of_le (by decide)

variable [Bank.API]

lemma dargs_add (hu : u.Clean (putAt c z.1) z.2) (hw : w.Clean (putAt c z.1) z.2) :
    (u + w).dargs c z = u.dargs c z + w.dargs c z := by
  simp only [dargs, Bank.dargs, map_add, neg_add, Prod.mk_add_mk, zero_add]
  rw [Bank.dp_add hu.β hw.β]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (reads_j2.add (slow hu.g) (slow hw.g))))
    (Prod.ext (jCov_add (slow hu.p) (slow hw.p)) (jFast_add (fast hu) (fast hw)))

lemma dargs_smul (hu : u.Clean (putAt c z.1) z.2) (t : ℝ) :
    (t • u).dargs c z = t • u.dargs c z := by
  simp only [dargs, Bank.dargs, map_smul, ← smul_neg, Prod.smul_mk, smul_zero]
  rw [Bank.dp_smul hu.β]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (reads_j2.smul (slow hu.g) _)))
    (Prod.ext (jCov_smul ..) (reads_jFast.smul (fast hu) _))

lemma dargs_zero (c : Bool) (z : V 4 × ℝ) : (0 : Film).dargs c z = 0 := by
  simpa only [zero_smul] using dargs_smul (c := c) (z := z) (Clean.zero ..) 0

lemma args_zero (s : Site) (c : Bool) (b : ℝ) (z : V 4 × ℝ) :
    (0 : Film).args s c b z = ((b^4, s.mint.par c z.1, 0), jCov (s.carrier ∘ putAt c) z.1, 0) := by
  simp only [args, Bank.Mint.args, map_zero, neg_zero, Bank.Mint.param_zero, add_zero]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (reads_j2.zero z.1))) (Prod.ext rfl (jFast_zero z))

lemma args_split {s : Site} (hp : Cd s.carrier (putAt c z.1))
    (hu : u.Clean (putAt c z.1) z.2) (b : ℝ) :
    u.args s c b z = (0 : Film).args s c b z + u.dargs c z := by
  rw [args_zero]
  simp only [args, Bank.Mint.args, dargs, Bank.dargs, Prod.mk_add_mk, add_zero, zero_add]
  exact Prod.ext rfl (Prod.ext (jCov_add (slow hp) (slow hu.p)) rfl)

lemma args_add {s : Site} (hp : Cd s.carrier (putAt c z.1))
    (hu : u.Clean (putAt c z.1) z.2) (hw : w.Clean (putAt c z.1) z.2) (b : ℝ) :
    (u + w).args s c b z = u.args s c b z + w.dargs c z := by
  rw [args_split hp (hu.add hw), args_split hp hu, dargs_add hu hw, add_assoc]

theorem scan_exists (c : Bool) (z : V 4 × ℝ) :
    ∃ L : Film →ₗ[ℝ] DelArgs,
      ∀ u : Film, u.Clean (putAt c z.1) z.2 → L u = u.dargs c z := by
  let M : Submodule ℝ Film :=
    { carrier := {u | Clean u (putAt c z.1) z.2}
      add_mem' := fun h h' => Clean.add h h'
      zero_mem' := Clean.zero ..
      smul_mem' := fun a _ h => Clean.smul h a }
  let A : M →ₗ[ℝ] DelArgs :=
    { toFun := fun u => u.1.dargs c z
      map_add' := fun u w => dargs_add u.2 w.2
      map_smul' := fun _ u => dargs_smul u.2 _ }
  obtain ⟨L, h⟩ := A.exists_extend
  exact ⟨L, fun u hu => LinearMap.congr_fun h ⟨u,hu⟩⟩

/-- An arbitrary linear extension. -/
def scan (c : Bool) (z : V 4 × ℝ) : Film →ₗ[ℝ] DelArgs :=
  (scan_exists c z).choose

lemma scan_apply (hu : u.Clean (putAt c z.1) z.2) : scan c z u = u.dargs c z :=
  (scan_exists c z).choose_spec u hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Film
