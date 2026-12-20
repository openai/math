module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Local
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Germ

/-!
# Étale frames for neutral TBs

At each geometric point the transport matrix itself gives a germ of frame;
the frame equation is the cocycle.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Filter Matrix Site

variable {X : Scheme.{0}} {i j : Type}

lemma mat_eval_v1_eq_iff [Finite i] [Finite j] (p : X.GeomPt) {F G : Matrix i j X.R0} :
    (F.map X.v1).map p.r1 = (G.map X.v1).map p.r1 ↔
      ∀ᶠ q in geomNear p.center, F.map q.r0 = G.map q.r0 := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, eventually_all]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ eval_v1_eq_iff p

lemma mat_eval_e12_eq_iff [Finite i] [Finite j] (p : X.GeomPt) {F G : Matrix i j X.R1} :
    (F.map X.e12).map p.r2 = (G.map X.e12).map p.r2 ↔
      ∀ᶠ q in geomNear p.center, F.map q.r1 = G.map q.r1 := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, eventually_all]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ eval_e12_eq_iff p

namespace TB
variable [Fintype i] [DecidableEq i]

private lemma transport (A : X.TB i) (h : A.Neutral) (p : X.GeomPt) {F : Matrix i i X.R0}
    (hF : (F.map X.v1).map p.r1 = A.mat.map p.r1) :
    ∀ᶠ q in geomNear p.center,
      (F.map X.v1).map q.r1 = (A.mat * F.map X.v0).map q.r1 := by
  rw [← mat_eval_e12_eq_iff, Matrix.map_mul, ← rmap_sq X.e02_v1, rmap_sq X.e12_v0]
  rw [Matrix.map_mul, rmap_sq (eval_e02 p), rmap_sq (eval_e01 p), hF,
    ← rmap_sq (eval_e02 p), ← rmap_sq (eval_e01 p), ← Matrix.map_mul, h.eq]
  simp

lemma Neutral.et_frame {A : X.TB i} (h : A.Neutral) :
    X.EtLocally (fun f ↦ ∃ F, (A.pull f).Frame F) := by
  intro x
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  let a : Bool × i × i → X.R1
    | (false,r,s) => A.mat r s
    | (true,r,s) => (A.mat)⁻¹ r s
  obtain ⟨Y,f,q,_,rfl,b,hb⟩ := lift_v1_germ p a
  let F := of fun r s ↦ b (false,r,s)
  let G := of fun r s ↦ b (true,r,s)
  have hF : (F.map Y.v1).map q.r1 = (A.mat.map f.r1).map q.r1 :=
    Matrix.ext fun _ _ ↦ hb (false,_,_)
  have hG : (G.map Y.v1).map q.r1 = ((A.mat)⁻¹.map f.r1).map q.r1 :=
    Matrix.ext fun _ _ ↦ hb (true,_,_)
  have hFG : ∀ᶠ r in geomNear q.center, (F * G).map r.r0 = (1 : Matrix i i Y.R0).map r.r0 := by
    rw [← mat_eval_v1_eq_iff, Matrix.map_mul, Matrix.map_mul, hF, hG, ← Matrix.map_mul,
      ← Matrix.map_mul, A.equiv.mul_inv, rmap_one, rmap_one Y.v1, rmap_one]
  obtain ⟨U,hq,hU⟩ := eventually_geomNear.mp
    ((transport (A.pull f) (h.pull f) q hF).and hFG)
  rw [q.center_push]
  refine ⟨_, U.ι ≫ f, inferInstance, ⟨⟨_,hq⟩,rfl⟩, F.map U.ι.r0, ?_⟩
  rw [pull_comp]
  have hx (r : U.toScheme.GeomPt) : (r.push U.ι).center ∈ U := by
    rw [r.center_push]; exact r.center.2
  constructor
  · rw [hom_from_one, mat_pull, ← rmap_sq U.ι.r1_v1, ← rmap_sq U.ι.r1_v0, ← Matrix.map_mul]
    exact R1.mat_ext fun r ↦ by
      rw [rmap_sq (eval_r1 r U.ι), rmap_sq (eval_r1 r U.ι), (hU _ (hx r)).1]
  · have h1 : F.map U.ι.r0 * G.map U.ι.r0 = 1 := by
      rw [← Matrix.map_mul, ← rmap_one U.ι.r0]
      exact R0.mat_ext fun r ↦ by
        rw [rmap_sq (eval_r0 r U.ι), rmap_sq (eval_r0 r U.ι), (hU _ (hx r)).2]
    exact .of_inverse _ (mul_eq_one_comm.mp h1) h1

end TB
end AlgebraicGeometry.Scheme
