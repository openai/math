module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Hist
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ModelLinearCoeff

/-!
# Error curl equations for histories

The first version (`curl_moving`) uses explicit sources and the moving
Killing connection. The second (`curl_fixed`) packages the sources via
a smooth coefficient and uses the Schwarzschild Killing connection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Valid

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix
open Set Filter
open scoped ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

open SmoothBranching.CEFE

public section
open SmoothBranching

variable {h : Hist} {S : Set (V 4)} {z : V 4}

/-- Parameter dependence term in differentiating the model. -/
lemma pd_model_A (v : h.Valid S) (hz : z ∈ S) (i : Fin 4) :
    pd i (fun y => (h.model y).A) z =
      pd i (fun y => (Model.raw (h.p (z 0)) y).A) z +
        e4 i 0 • Model.rateA z (h.p (z 0)) (deriv h.p (z 0)) := by
  have hp := ((v.cd_p hz).differentiableAt (by simp)).hasDerivAt
  have hm := (v.regular hz).snd.fst.differentiableAt (by simp)
  have := Model.pd_with_parameter _ hm hp i
  exact this

private lemma diff_A (v : h.Valid S) (hz : z ∈ S) :
    DifferentiableAt ℝ (fun y => (h.model y).A) z :=
  (v.cd_model hz).snd.fst.differentiableAt (by simp)

variable [CartanAPI]

lemma weyl_errW (v : h.Valid S) (hz : z ∈ S) :
    IsWeyl (h.errW z) := by
  rw [errW, model]
  exact Curl.weyl_difference (v.vac hz) (v.frozen hz)

lemma stab_errA (v : h.Valid S) (hs : UniqueDiffOn ℝ S) (hz : z ∈ S) (i : Fin 4) :
    (h.errA z i).act (Model.I z) = 0 := by
  let g := Model.raw (h.p (z 0))
  have h₁ : DifferentiableAt ℝ (fun y => (h.u y).I) z := (v.vac hz).diff.fst
  have h₂ : DifferentiableAt ℝ (fun y => (g y).I) z := (v.frozen hz).diff.fst
  have hI : ∀ y ∈ S, (h.u y).I = (g y).I := fun _ hy =>
    (v.I hy).trans (Model.raw_I _ _).symm
  have he := hs.eq hz h₁.hasFDerivAt.hasFDerivWithinAt
    (h₂.hasFDerivAt.hasFDerivWithinAt.congr hI (hI z hz))
  have hdiff : pd i (fun y => (h.u y).I) z = pd i (fun y => (g y).I) z := by
    rw [pd, pd, he]
  have := Curl.stab_difference (v.vac hz) (v.frozen hz) i (hI z hz) hdiff
  rw [Model.raw_I] at this
  exact this

lemma curl_moving (v : h.Valid S) (hz : z ∈ S) (i j : Fin 4) :
    let e := legs (h.u z).A
    let d := Model.rateA z (h.p (z 0)) (deriv h.p (z 0))
    connCurl (kconn ∘ h.model) i j h.errA z =
      (insertJ (Model.I z)
          (on₂ (h.errW z) (e i) (e j) +
            on₂ (weyl (h.model z)) (h.errA z i).e (h.errA z j).e)
        - (h.errA z i).br (h.errA z j)) -
        (e4 i 0 • d j - e4 j 0 • d i) := by
  have := Curl.moving (v.vac hz) (v.frozen hz) (v.I hz)
    (m := h.model) rfl (v.diff_A hz)
    (Model.rateA z (h.p (z 0)) (deriv h.p (z 0))) (v.pd_model_A hz) i j
  have hI : (h.model z).I = Model.I z := Model.raw_I _ _
  dsimp only at this ⊢
  rw [hI] at this
  unfold errA errW
  with_reducible exact this

lemma curl_fixed (v : h.Valid S) (hz : z ∈ S) (i j : Fin 4) :
    connCurl Model.K i j h.errA z =
      Model.curlCoeff z (h.p (z 0)) (h.errA z) i j (h.err z, deriv h.p (z 0)) := by
  have := Curl.fixed (v.vac hz) (v.frozen hz) (v.I hz)
    (m := h.model) rfl (v.diff_A hz)
    (Model.rateA z (h.p (z 0))) (deriv h.p (z 0)) (v.pd_model_A hz)
    (Model.raw 0) i j
  exact this

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Valid
