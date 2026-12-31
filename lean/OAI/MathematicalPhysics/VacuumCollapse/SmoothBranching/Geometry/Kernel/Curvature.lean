module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.API

/-!
# Curvature algebra for local estimates

* Box scaling (exact, even for rough inputs)
* Commutator with a cutoff
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 4
local notation "I" => Fin 4

/-! ## Scaling -/

namespace Box

open Coord

variable (z : X) (R : ℝ)

def fieldBox {E : Type} (f : X → E) : X → E :=
  fun x => f (z + R • x)

lemma pd_fieldBox {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (x : X) (i : I) :
    pd i (fieldBox z R f) x = R • pd i f (z + R • x) := by
  have h := fderiv_comp_smul (f := fun y => f (z+y)) (x := x) R
  rw [fderiv_comp_add_left] at h
  exact DFunLike.congr_fun h (Pi.single i 1)

variable (g : Met)

lemma pd_box (x : X) (i : I) :
    pd i (box g z R) x = R • pd i g (z + R • x) :=
  pd_fieldBox ..

lemma christ (x : X) :
    Coord.christ (box g z R) x = R • Coord.christ g (z + R • x) := by
  simp only [christ_eq_expr, christExpr, jet2, pd_box]
  exact (christL ((g (z + R • x))⁻¹)).map_smul R (fun i => pd i g _)

lemma pd_christ (x : X) (i : I) :
    pd i (Coord.christ (box g z R)) x =
      R ^ 2 • pd i (Coord.christ g) (z + R • x) := by
  have : Coord.christ (box g z R) = R • fieldBox z R (Coord.christ g) :=
    funext (christ z R g)
  rw [this, pd_const_smul, pd_fieldBox, sq, mul_smul]

lemma up (x : X) :
    riemannUp (box g z R) x = R ^ 2 • riemannUp g (z + R • x) := by
  funext i j k l
  simp only [riemannUp, pd_christ, christ, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma ricci (x : X) :
    Coord.ricci (box g z R) x = R ^ 2 • Coord.ricci g (z + R • x) := by
  ext j l
  simp only [Coord.ricci, Matrix.of_apply, up, Pi.smul_apply, Matrix.smul_apply,
    Finset.smul_sum]

lemma linRic (h : Met) (x : X) :
    Coord.linRic (box g z R) (box h z R) x =
      R ^ 2 • Coord.linRic g h (z + R • x) := by
  have e : (fun t : ℝ => Coord.ricci (box g z R + t • box h z R) x) =
      R ^ 2 • (fun t : ℝ => Coord.ricci (g + t • h) (z + R • x)) :=
    funext (fun t => ricci z R (g + t • h) x)
  rw [Coord.linRic, e, deriv_const_smul_field, Coord.linRic]

lemma src (f : Met) (x : X) :
    source (box g z R) (box f z R) x =
      R ^ 2 • source g f (z + R • x) :=
  linRic z R g (f - g) x

lemma ricDiff_box (f : Met) (x : X) :
    ricDiff (box g z R) (box f z R) x =
      R ^ 2 • ricDiff g f (z + R • x) := by
  simp only [ricDiff, ricci, smul_sub, Pi.sub_apply]

end Box

/-! ## Commutator -/

open Coord

section
open SmoothBranching.Extensions

variable {g h : Met} {χ : X → ℝ} {x : X}

/-- At most first derivatives of h. -/
def commJet (χ : X → ℝ) (h : Met) (x : X) : G2 4 :=
  ((0, fun i => pd i χ x • h x),
   fun i j =>
     pd i χ x • pd j h x + pd j χ x • pd i h x + pd i (pd j χ) x • h x)

lemma jet2_cut (hh : ContDiffAt ℝ 2 h x) (hc : ContDiffAt ℝ 2 χ x) :
    jet2 (χ • h) x = χ x • jet2 h x + commJet χ h x := by
  have dh := hh.differentiableAt (by decide)
  have dc := hc.differentiableAt (by decide)
  refine Prod.ext (Prod.ext (add_zero _).symm (funext fun i =>
    (pd_smul dc dh).trans (add_comm ..))) (funext fun i => funext fun j => ?_)
  have ph := (hh.pd j (by decide)).differentiableAt one_ne_zero
  have pc := (hc.pd j (by decide)).differentiableAt one_ne_zero
  have he : pd j (χ • h) =ᶠ[𝓝 x] (pd j χ • h + χ • pd j h) := by
    filter_upwards [hc.eventually (by decide), hh.eventually (by decide)]
      with y hc hh using pd_smul (hc.differentiableAt (by decide)) (hh.differentiableAt (by decide))
  change pd i (pd j (χ • h)) x = χ x • pd i (pd j h) x +
    (pd i χ x • pd j h x + pd j χ x • pd i h x + pd i (pd j χ) x • h x)
  rw [he.pd_eq, pd_add (pc.smul dh) (dc.smul ph), pd_smul pc dh, pd_smul dc ph]
  abel

lemma linRic_jet (hg : Coord.IsMetricAt 2 g x)
    (hh : ContDiffAt ℝ 2 h x) (hs : ∀ᶠ y in 𝓝 x, (h y).IsSymm) :
    Coord.linRic g h x = fderiv ℝ ricciExpr (jet2 g x) (jet2 h x) :=
  (hg.linRic_eq hh hs).trans (fderiv_ricciExpr hg.det_ne _).symm

lemma linRic_cut (hg : Coord.IsMetricAt 2 g x)
    (hh : ContDiffAt ℝ 2 h x) (hs : ∀ᶠ y in 𝓝 x, (h y).IsSymm)
    (hc : ContDiffAt ℝ 2 χ x) :
    Coord.linRic g (χ • h) x =
      χ x • Coord.linRic g h x + fderiv ℝ ricciExpr (jet2 g x) (commJet χ h x) := by
  rw [linRic_jet hg (hc.smul hh) (hs.mono fun y h => h.smul (χ y)),
    linRic_jet hg hh hs, jet2_cut hh hc, map_add, map_smul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
