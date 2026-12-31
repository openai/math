module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticMSmooth

/-!
# Cylinder smoothness and derivative tactics

See `esmooth` and `etangent`.

```lean
sb_fix_matrix

open ADS
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

example (f : ESU → ℝ) (hf : Cm ESU ∞ f) (i : Fin 4) :
    Cm ESU ∞ (fun p => f p * Ederiv i f (p.1, S3.mirror p.2)) := by
  esmooth

example (f : ESU → ℝ) (hf : Cm ESU ∞ f) (i j : Fin 4) (x : ESU) :
    Ederiv i (fun p => f p * Ederiv j f p) x =
      Ederiv i f x * Ederiv j f x + f x * Ederiv i (Ederiv j f) x := by
  etangent (disch := esmooth; decide)
  rfl

example (f : S3 → ℝ) (hf : Cm S3 1 f) (a x : S3) (i : Fin 3) :
    Qderiv i (fun q => f (q * a) + f q) x =
      Qderiv i f (x * a) + Qderiv i f x := by
  etangent (disch := esmooth)
  rw [Qderiv_mul_const (hf _)]

example (f : ESU → ℝ) (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (fun p => Matrix.of fun i j => Ederiv i (Ederiv j f) p) := by
  esmooth
```
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.EmptyTactic

set_option autoImplicit false

public section
open scoped Extensions.Matrix

sb_fix_matrix

open scoped MSmooth

open scoped ContDiff Matrix Matrix.Norms.Elementwise

variable {m n : ℕ} {M : Mfd m} {x : M} {k : ℕ∞ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Side condition for a general frame. -/
@[expose] def Frame (M : Mfd m) (fr : M → Mat m n) : Prop :=
  ∃ co, IsDFrame M fr co

lemma frame_Q : Frame S3 S3.frame := ⟨_, S3.isDFrame⟩
lemma frame_R : Frame S2 S2.frame := ⟨_, S2.isDFrame⟩
lemma frame_E : Frame ESU ESU.frame := ⟨_, ESU.isDFrame⟩
lemma frame_B : Frame BCyl BCyl.frame := ⟨_, BCyl.isDFrame⟩
lemma frame_sph : Frame (sph n) sph.coframe := ⟨_, isDFrame_sph n⟩
lemma frame_flat : Frame (flat n) (fun _ => (1 : Mat n n)) := ⟨_, isDFrame_flat n⟩
lemma frame_line : Frame line lineFrame := ⟨_, isDFrame_line⟩

variable {fr : M → Mat m n} {f : M → E}

lemma frame_deriv (h : Frame M fr) (i : Fin n) (hf : CmAt M (k + 1) f x) :
    CmAt M k (frD M fr i f) x := by
  obtain ⟨_, h⟩ := h
  exact hf.frD h i le_rfl

lemma frame_derivs (h : Frame M fr) (is : List (Fin n)) (hf : CmAt M (k + is.length) f x) :
    CmAt M k (frDs M fr is f) x := by
  obtain ⟨_, h⟩ := h
  exact hf.frDs h is le_rfl

lemma cm_Q {f : S3 → E} {x : S3} (i : Fin 3) (hf : CmAt S3 (k+1) f x) :
    CmAt S3 k (Qderiv i f) x :=
  frame_deriv frame_Q i hf

lemma cm_Qs {f : S3 → E} {x : S3} (is : List (Fin 3))
    (hf : CmAt S3 (k + is.length) f x) :
    CmAt S3 k (Qderivs is f) x :=
  frame_derivs frame_Q is hf

lemma cm_R {f : S2 → E} {x : S2} (i : Fin 3) (hf : CmAt S2 (k+1) f x) :
    CmAt S2 k (Rderiv i f) x :=
  frame_deriv frame_R i hf

lemma cm_Rs {f : S2 → E} {x : S2} (is : List (Fin 3))
    (hf : CmAt S2 (k + is.length) f x) :
    CmAt S2 k (Rderivs is f) x :=
  frame_derivs frame_R is hf

lemma cm_E {f : ESU → E} {x : ESU} (i : Fin 4) (hf : CmAt ESU (k+1) f x) :
    CmAt ESU k (Ederiv i f) x :=
  frame_deriv frame_E i hf

lemma cm_Es {f : ESU → E} {x : ESU} (is : List (Fin 4))
    (hf : CmAt ESU (k + is.length) f x) :
    CmAt ESU k (Ederivs is f) x :=
  frame_derivs frame_E is hf

lemma cm_B {f : BCyl → E} {x : BCyl} (i : Fin 4) (hf : CmAt BCyl (k+1) f x) :
    CmAt BCyl k (Bderiv i f) x :=
  frame_deriv frame_B i hf

lemma cm_Bs {f : BCyl → E} {x : BCyl} (is : List (Fin 4))
    (hf : CmAt BCyl (k + is.length) f x) :
    CmAt BCyl k (Bderivs is f) x :=
  frame_derivs frame_B is hf

lemma cm_val {p : M → sph n} (hp : CdAt M (sph n) k p x) :
    CmAt M k (fun y => (p y).1) x :=
  sph.cdAt_iff_cm_incl.mp hp

lemma cd_neg {p : M → sph n} (hp : CdAt M (sph n) k p x) :
    CdAt M (sph n) k (fun y => - p y) x :=
  (cd_sph_neg _).comp x hp

lemma cd_inv {p : M → S3} (hp : CdAt M S3 k p x) :
    CdAt M S3 k (fun y => (p y)⁻¹) x :=
  (S3.cd_inv _).comp x hp

lemma cm_adj {p : M → S3} {v : M → V 4} (hp : CdAt M S3 k p x) (hv : CmAt M k v x) :
    CmAt M k (fun y => S3.adj (p y) (v y)) x :=
  ((cm_val hp).mulQ hv).mulQ (cm_val (cd_inv hp))

lemma cm_basisAt {p : M → S3} {v : M → V 3} (hp : CdAt M S3 k p x) (hv : CmAt M k v x) :
    CmAt M k (fun y => S3.basisAt (p y) (v y)) x := by
  simp only [← S3.basis_mulVec]
  exact ((S3.cm_basisMat _).comp x hp).matrix_mulVec hv

variable {s : M → ℝ}

lemma cd_shift {N : Mfd n} {p : M → line ×ᵐ N} (hs : CmAt M k s x)
    (hp : CdAt M (line ×ᵐ N) k p x) :
    CdAt M (line ×ᵐ N) k (fun y => prodTimeShift (s y) (p y)) x :=
  ((hp.fst.cmAt.add hs).cdAt line).prodMk hp.snd

lemma cd_Eshift {p : M → ESU} (hs : CmAt M k s x) (hp : CdAt M ESU k p x) :
    CdAt M ESU k (fun y => ESU.shift (s y) (p y)) x :=
  cd_shift hs hp

lemma cd_Bshift {p : M → BCyl} (hs : CmAt M k s x) (hp : CdAt M BCyl k p x) :
    CdAt M BCyl k (fun y => BCyl.shift (s y) (p y)) x :=
  cd_shift hs hp

variable {a b c d : M → E} {u : M → Fin 3 → E} {w : M → Fin 4 → E}

lemma cm_arr2 (ha : CmAt M k a x) (hb : CmAt M k b x) :
    CmAt M k (fun y => arr2 (a y) (b y)) x := by unfold arr2; msmooth

lemma cm_arr3 (ha : CmAt M k a x) (hb : CmAt M k b x)
    (hc : CmAt M k c x) :
    CmAt M k (fun y => arr3 (a y) (b y) (c y)) x := by
  unfold arr3
  msmooth

lemma cm_arr4 (ha : CmAt M k a x) (hb : CmAt M k b x)
    (hc : CmAt M k c x) (hd : CmAt M k d x) :
    CmAt M k (fun y => arr4 (a y) (b y) (c y) (d y)) x := by
  unfold arr4
  msmooth

lemma cm_packQ (hu : CmAt M k u x) (ha : CmAt M k a x) :
    CmAt M k (fun y => packQ (u y) (a y)) x := by
  unfold packQ
  msmooth [cm_arr4]

lemma cm_vecT (ha : CmAt M k a x) (hu : CmAt M k u x) :
    CmAt M k (fun y => vecT (a y) (u y)) x := by
  unfold vecT
  msmooth [cm_arr4]

lemma cm_space (hw : CmAt M k w x) :
    CmAt M k (fun y => space (w y)) x := by
  unfold space
  msmooth

lemma cm_imQ (hw : CmAt M k w x) :
    CmAt M k (fun y => imQ (w y)) x := by
  unfold imQ
  msmooth

lemma cm_reQ (hw : CmAt M k w x) :
    CmAt M k (fun y => reQ (w y)) x := by
  unfold reQ
  msmooth

variable {v : V m} {a' b' c' d' : E} {u' : Fin 3 → E} {w' : Fin 4 → E}

lemma tan_arr2 (ha : HasMTan M x v a a') (hb : HasMTan M x v b b') :
    HasMTan M x v (fun y => arr2 (a y) (b y)) (arr2 a' b') := by
  unfold arr2
  mtangent [ha, hb]
  rfl

lemma tan_arr3 (ha : HasMTan M x v a a') (hb : HasMTan M x v b b')
    (hc : HasMTan M x v c c') :
    HasMTan M x v (fun y => arr3 (a y) (b y) (c y)) (arr3 a' b' c') := by
  unfold arr3
  mtangent [ha, hb, hc]
  rfl

lemma tan_arr4 (ha : HasMTan M x v a a') (hb : HasMTan M x v b b')
    (hc : HasMTan M x v c c') (hd : HasMTan M x v d d') :
    HasMTan M x v (fun y => arr4 (a y) (b y) (c y) (d y)) (arr4 a' b' c' d') := by
  unfold arr4
  mtangent [ha, hb, hc, hd]
  rfl

lemma tan_packQ (hu : HasMTan M x v u u') (ha : HasMTan M x v a a') :
    HasMTan M x v (fun y => packQ (u y) (a y)) (packQ u' a') := by
  unfold packQ
  mtangent [tan_arr4, hu, ha]
  rfl

lemma tan_vecT (ha : HasMTan M x v a a') (hu : HasMTan M x v u u') :
    HasMTan M x v (fun y => vecT (a y) (u y)) (vecT a' u') := by
  unfold vecT
  mtangent [tan_arr4, ha, hu]
  rfl

lemma tan_space (hw : HasMTan M x v w w') :
    HasMTan M x v (fun y => space (w y)) (space w') := by
  unfold space
  mtangent [hw]
  rfl

lemma tan_imQ (hw : HasMTan M x v w w') :
    HasMTan M x v (fun y => imQ (w y)) (imQ w') := by
  unfold imQ
  mtangent [hw]
  rfl

lemma tan_reQ (hw : HasMTan M x v w w') :
    HasMTan M x v (fun y => reQ (w y)) (reQ w') := by
  unfold reQ
  mtangent [hw]
  rfl

lemma cm_block {f : M → Mat 3 3} (hf : CmAt M k f x) :
    CmAt M k (fun y => ESU.spatialBlock (f y)) x := by
  unfold ESU.spatialBlock
  msmooth [cm_vecT]

lemma cm_conjQ {q : M → V 4} (hq : CmAt M k q x) :
    CmAt M k (fun y => conjQ (q y)) x := by
  unfold conjQ
  msmooth [cm_packQ, cm_reQ, cm_imQ]

lemma cd_Sexp {q : M → V 3} (hq : CmAt M k q x) :
    CdAt M S3 k (fun y => S3.exp (q y)) x :=
  (S3.cd_exp _).comp x (hq.cdAt _)

lemma cd_Eexp {q : M → V 4} (hq : CmAt M k q x) :
    CdAt M ESU k (fun y => ESU.exp (q y)) x :=
  (ESU.cd_exp _).comp x (hq.cdAt _)

meta section

open MSmooth

def smooth : TangentTactic.Engine := {
  smoothEngine with
  judgments := { name := ``Frame, focus := 3 } :: smoothEngine.judgments
  builtin := smoothEngine.builtin ++ [
    ``frame_Q, ``frame_R, ``frame_E, ``frame_B, ``frame_sph, ``frame_flat, ``frame_line,
    ``frame_deriv, ``frame_derivs, ``cm_Q, ``cm_Qs, ``cm_R, ``cm_Rs,
    ``cm_E, ``cm_Es, ``cm_B, ``cm_Bs,
    ``sph.reg, ``sph.cm_incl, ``cm_val, ``cd_neg, ``cd_inv,
    ``S3.cm_z, ``S3.cm_xyz, ``S3.cd_equator, ``S3.cd_mirror,
    ``S3.cm_rotate, ``S3.cm_basisMat, ``cm_basisAt, ``cm_adj,
    ``S2.cm_rotMat, ``CdAt.mulS3, ``CdAt.rotateS2,
    ``CmAt.mulQ, ``CmAt.cross3, ``cm_conjQ,
    ``ESU.cm_incl, ``ESU.cm_z, ``ESU.cm_mirrorO, ``ESU.cm_mirrorRot,
    ``ESU.cd_mirror, ``ESU.cd_opposite, ``ESU.cd_inversion, ``BCyl.cd_embed,
    ``cd_shift, ``cd_Eshift, ``cd_Bshift, ``cd_Sexp, ``cd_Eexp,
    ``cm_arr2, ``cm_arr3, ``cm_arr4, ``cm_packQ, ``cm_reQ, ``cm_imQ,
    ``cm_vecT, ``cm_space, ``cm_block, ``CmAt.matrix_col, ``CmAt.prodMat]
}

def tangent (chain : Bool) : TangentTactic.Engine := {
  tangentEngine with
  builtin := tangentEngine.builtin ++ [
    ``tan_arr2, ``tan_arr3, ``tan_arr4, ``tan_packQ,
    ``tan_reQ, ``tan_imQ, ``tan_vecT, ``tan_space]
  judgments := tangentEngine.judgments.map fun j =>
    if chain then j else { j with compHeadFirst := [], comp := [] }
}

def derivSpec : TangentTactic.Derivative := {
  derivative with
  aliases := [⟨``frD, 3⟩, ⟨``Qderiv, 1⟩, ⟨``Rderiv, 1⟩, ⟨``Ederiv, 1⟩, ⟨``Bderiv, 1⟩]
}

/--
Like `msmooth`, with rules for the spheres, cylinders and frame derivatives.
Uses order `k+1` to prove `k` derivatives of a frame derivative (and `k + is.length`
for a word).
-/
scoped syntax &"esmooth" msOpts : tactic

elab_rules : tactic
| `(tactic| esmooth $opts) => evalSmooth smooth opts

/--
Like `mtangent`, preset for `frD`, `Qderiv`, `Rderiv`, `Ederiv`, `Bderiv`.

* Disables fallback chain rule (to preserve e.g. `Ederiv` of `f ∘ ESU.mirror`
  for further rewriting). Use `etangent chain` to enable it.
* Also has rules for `arr2`, `arr3`, `arr4`, `packQ`, `reQ`, `imQ`, `vecT`, `space`.
-/
scoped syntax &"etangent" (&" chain")? mtOpts : tactic

elab_rules : tactic
| `(tactic| etangent $[chain%$b]? $opts) => evalTangent (tangent b.isSome) derivSpec opts

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.EmptyTactic
