module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Evaluating the ray field on a metric first jet

To use the ray field at limited regularity we factor through the first jet,
on which dependence is smooth.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot

set_option autoImplicit false

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr SmoothBranching.Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

abbrev Jet := Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)

def jetForce (j : Jet) (p : V 3) : V 3 :=
  fun i ↦ -fderiv ℝ (fun s : Mat 4 4 × V 3 ↦ ham s.1 s.2) (j.1, p)
    (j.2 (Pi.single i.succ 1), 0)

def jetField (j : Jet) (p : V 3) : Phase := (Bichar.vel j.1 p, jetForce j p)

variable {j : Jet} {p : V 3} {k : ℕ∞ω}

lemma cd_jetForce (hj : Sliced j.1) (hp : p ≠ 0) :
    ContDiffAt ℝ k (fun a ↦ jetForce a.1 a.2) (j, p) := by
  rw [contDiffAt_pi]
  intro i
  let a := contDiffAt_id (𝕜 := ℝ) (n := k) (x := (j, p))
  have hd := (cd_ham (n := k + 1) hj hp).fderiv_right (le_refl (k + 1))
  exact ((hd.comp (j, p) (a.fst.fst.prodMk a.snd)).clm_apply
    ((a.fst.snd.clm_apply contDiffAt_const).prodMk contDiffAt_const)).neg

lemma cd_jetField (hj : Sliced j.1) (hp : p ≠ 0) :
    ContDiffAt ℝ k (fun a ↦ jetField a.1 a.2) (j, p) :=
  ((cd_vel hj hp).comp (j, p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
    (cd_jetForce hj hp)

variable {g : V 4 → Mat 4 4} {z : V 4}

lemma jetForce_eq (hg : DifferentiableAt ℝ g z) (hs : Sliced (g z)) (hp : p ≠ 0) :
    jetForce (Scri.gw g z) p = force g z p := by
  funext i
  have hd := ((cd_ham hs hp).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (hg.hasFDerivAt.prodMk (hasFDerivAt_const p z))
  exact congrArg Neg.neg (DFunLike.congr_fun hd.fderiv (Pi.single i.succ 1)).symm

lemma jetField_eq {a : ℝ × Phase}
    (hg : DifferentiableAt ℝ g (tx a.1 a.2.1))
    (hs : Sliced (g (tx a.1 a.2.1))) (hp : a.2.2 ≠ 0) :
    jetField (Scri.gw g (tx a.1 a.2.1)) a.2.2 = field g a :=
  Prod.ext rfl (jetForce_eq hg hs hp)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot
