module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.ShapeProjection
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Rep
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCoord

/-!
# Differentiating with a shape

The model endomorphisms have exact rotation covariance; in particular
both projections commute with all our rotating derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

lemma Drum.Z_jxi (d : Drum) (a : Axis) :
    d.jxi.Z a = if a = .radial then -d.jxi else 0 := by
  rw [Jet.Z, jxi, Jet.D_post]
  change Jet.ap _ (d.jx.Z a) = _
  rw [d.Z_jx]
  split
  · apply Jet.ext
    intro i z
    have hx := (d.good.x_pos z.property).ne'
    simp only [Jet.run_ap, Jet.run_post, Jet.run_neg, d.jx_apply]
    rw [fderiv_inv' hx]
    simp [hx]
  · exact Jet.ext fun _ => map_zero _

namespace Far
open SmoothBranching
variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma Rep.Y_ang_run (σ : Rep E) (a : Axis)
    (F : V 3 → E) (h : ContDiff ℝ ∞ F) [UIdx] (z : d.zone.Loc) :
    σ.Y a (d.jang.post F (fun _ => h.contDiffAt)) z =
      match a with
      | .ang i => σ.rotD i F (ang z)
      | .time | .radial => 0 := by
  rw [Rep.run_Y, Jet.Z, Jet.D_post, Jet.run_ap, Jet.run_post, Jet.run_post, d.jang_apply]
  change fderiv ℝ F (ang z) (d.jang.Z a z) - _ = _
  cases a with
  | time => simp [Drum.Z_time_jang]
  | radial => simp [Drum.Z_radial_jang]
  | ang i => rw [Drum.Z_ang_jang]; rfl

private lemma Rep.Y_ang_zero (σ : Rep E)
    (F : V 3 → E) (h : ContDiff ℝ ∞ F)
    (h0 : ∀ n, rad n = 1 → ∀ i, σ.rotD i F n = 0)
    (a : Axis) :
    σ.Y a (d.jang.post F (fun _ => h.contDiffAt)) = 0 := by
  apply Jet.ext
  intro i z
  rw [Rep.Y_ang_run _ _ _ h]
  cases a with
  | time | radial => rfl
  | ang i => exact h0 _ (rad_ang (d.good.x_lt z.property)) _

lemma Rep.Y?_sub (σ : Rep E) (j : Option Axis) (u v : Jet d.zone E) :
    σ.Y? j (u - v) = σ.Y? j u - σ.Y? j v :=
  match j with
  | some _ => Rep.Y_sub ..
  | none => rfl

namespace Shape

lemma Lj_sub (s : Shape E) (K : Option Axis → Jet d.zone (End E)) (u v : Jet d.zone E) :
    s.Lj K (u - v) = s.Lj K u - s.Lj K v := by
  rw [Lj, Lj, Lj, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rep.Y?_sub]
  exact Jet.ext fun _ => map_sub _ _ _

namespace Good

variable {s : Shape E} (hs : s.Good)
include hs

lemma Y_Pj (a : Axis) : (s.spin.hom s.spin).Y a (s.Pj d) = 0 :=
  Rep.Y_ang_zero _ _ s.cdP (fun _ hn => (hs.sphere hn).rotP) _

lemma Y_Tj (a : Axis) : (s.spin.hom s.spin).Y a (s.Tj d) = 0 :=
  Rep.Y_ang_zero _ _ s.cdT (fun _ hn => (hs.sphere hn).rotT) _

lemma Y_Aj (a : Axis) : (s.spin.hom s.spin).Y a (s.Aj d) = 0 :=
  Rep.Y_ang_zero _ _ s.cdA (fun _ hn => (hs.sphere hn).rotA) _

lemma Y_Bj (a : Axis) (k : Fin 3) :
    (s.spin.hom s.spin).Y a (s.Bj d k) =
      match a with
      | .ang i => ∑ j, eps i j k • s.Bj d j
      | .time | .radial => 0 := by
  apply Jet.ext
  intro i z
  rw [Bj, Rep.Y_ang_run _ _ _ (s.cdB k)]
  cases a with
  | time | radial => rfl
  | ang i =>
    simp only [Jet.run_sum, Jet.run_real_smul, run_Bj]
    exact (hs.loc z).rotB i k

lemma Ys_p (w : Word) (u : Jet d.zone E) :
    s.spin.Ys w (s.p u) = s.p (s.spin.Ys w u) :=
  Rep.Ys_ap_parallel _ _ _ _ _ hs.Y_Pj

lemma Ys_q (w : Word) (u : Jet d.zone E) :
    s.spin.Ys w (s.q u) = s.q (s.spin.Ys w u) := by
  rw [q_eq, Rep.Ys_sub, hs.Ys_p, q_eq]

lemma Y_p (a : Axis) (u : Jet d.zone E) :
    s.spin.Y a (s.p u) = s.p (s.spin.Y a u) :=
  hs.Ys_p [a] u

lemma Y?_q (j : Option Axis) (u : Jet d.zone E) :
    s.spin.Y? j (s.q u) = s.q (s.spin.Y? j u) :=
  match j with
  | some a => hs.Ys_q [a] u
  | none => rfl

lemma Y_pp (a : Axis) (K : Jet d.zone (End E)) :
    (s.spin.hom s.spin).Y a (s.pp K) = s.pp ((s.spin.hom s.spin).Y a K) := by
  have hadd (u v : Jet d.zone E) : s.p (u + v) = s.p u + s.p v :=
    Jet.ext fun _ => map_add _ _ _
  have test (u : Jet d.zone E) :
      ((s.spin.hom s.spin).Y a (s.pp K)).ap u = (s.pp ((s.spin.hom s.spin).Y a K)).ap u := by
    have h := congrArg (s.spin.Y a) (s.pp_ap u K)
    rw [Rep.Y_ap s.spin s.spin, hs.Y_p, Rep.Y_ap s.spin s.spin, hs.Y_p, hadd, pp_ap] at h
    exact add_right_cancel h
  apply Jet.ext
  intro i z
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fun f : Jet d.zone E => f z) (test (Jet.const _ u))

lemma Ys_pp (w : Word) (K : Jet d.zone (End E)) :
    (s.spin.hom s.spin).Ys w (s.pp K) = s.pp ((s.spin.hom s.spin).Ys w K) := by
  induction w with
  | nil => rfl
  | cons a _ ih =>
    rw [Rep.Ys_cons, ih]
    exact hs.Y_pp a _

end Good
end Shape
end Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
