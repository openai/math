module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Two-variable derivatives

The partial derivative here holds one input fixed; `fderiv_split` splits
the derivative into these partials and `fderiv_comp₂` gives the resulting
chain rule. For interchanging derivatives in the two slots see
`fderiv_interchange`/`pd_interchange`. All local (assumptions at one point,
`CAt` for `C^k` regularity). Finally, regularity of partial derivatives as
functions of both slots: `CAt.fderiv_fst` etc.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped FastAdditive

open Filter Topology

variable {E F G H ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : F × G → H} {x : F} {y : G}

lemma Extensions.HasFDerivAt.fderiv_apply {f : F → G} {L : F →L[ℝ] G}
    (hf : HasFDerivAt f L x) (v : F) : fderiv ℝ f x v = L v := by rw [hf.fderiv]

open Extensions

lemma fderiv_chain {a : E → F} {f : F → G} {z : E}
    (hf : DifferentiableAt ℝ f (a z)) (ha : DifferentiableAt ℝ a z) (v : E) :
    fderiv ℝ (fun p => f (a p)) z v = fderiv ℝ f (a z) (fderiv ℝ a z v) :=
  (hf.hasFDerivAt.comp z ha.hasFDerivAt).fderiv_apply v

lemma fderiv_left (hf : DifferentiableAt ℝ f (x, y)) (v : F) :
    fderiv ℝ (fun p => f (p, y)) x v = fderiv ℝ f (x, y) (v, 0) :=
  (hf.hasFDerivAt.comp (f := fun p => (p, y)) x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv_apply v

lemma fderiv_right (hf : DifferentiableAt ℝ f (x, y)) (v : G) :
    fderiv ℝ (fun q => f (x, q)) y v = fderiv ℝ f (x, y) (0, v) :=
  (hf.hasFDerivAt.comp (f := fun q => (x, q)) y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv_apply v

lemma fderiv_split (hf : DifferentiableAt ℝ f (x, y)) (v : F) (w : G) :
    fderiv ℝ f (x, y) (v, w) =
      fderiv ℝ (fun p => f (p, y)) x v + fderiv ℝ (fun q => f (x, q)) y w := by
  rw [fderiv_left hf, fderiv_right hf, ← map_add]
  simp

lemma fderiv_uncurry {f : F → G → H} (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y))
    (v : F) (w : G) :
    fderiv ℝ (Function.uncurry f) (x, y) (v, w) =
      fderiv ℝ (fun p => f p y) x v + fderiv ℝ (f x) y w := fderiv_split hf v w

lemma fderiv_comp₂ (f : F → G → H) {a : E → F} {b : E → G} {z : E}
    (hf : DifferentiableAt ℝ (fun x => f x.1 x.2) (a z, b z))
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : E) :
    fderiv ℝ (fun p => f (a p) (b p)) z v =
      fderiv ℝ (fun p => f p (b z)) (a z) (fderiv ℝ a z v) +
        fderiv ℝ (f (a z)) (b z) (fderiv ℝ b z v) :=
  calc
    _ = fderiv ℝ (fun x => f x.1 x.2) (a z, b z) (fderiv ℝ a z v, fderiv ℝ b z v) :=
      (hf.hasFDerivAt.comp (f := fun p => (a p, b p)) z
        (ha.hasFDerivAt.prodMk hb.hasFDerivAt)).fderiv_apply v
    _ = _ := fderiv_split hf _ _

lemma fderiv_clm {f : F → G} (A : G →L[ℝ] H)
    (hf : DifferentiableAt ℝ f x) (v : F) :
    fderiv ℝ (fun p => A (f p)) x v = A (fderiv ℝ f x v) :=
  (A.hasFDerivAt.comp x hf.hasFDerivAt).fderiv_apply v

lemma fderiv_eval {A : F → G →L[ℝ] H} {f : F → G}
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) (v : F) :
    fderiv ℝ (fun p => A p (f p)) x v =
      fderiv ℝ A x v (f x) + A x (fderiv ℝ f x v) := by
  rw [fderiv_clm_apply hA hf, add_comm (fderiv ℝ A x v (f x))]
  rfl

lemma fderiv_eval_const {A : F → G →L[ℝ] H}
    (hA : DifferentiableAt ℝ A x) (v : F) (w : G) :
    fderiv ℝ (fun p => A p w) x v = fderiv ℝ A x v w :=
  fderiv_clm (ContinuousLinearMap.apply ℝ H w) hA v

lemma fderiv_left_right (hf : CAt 2 f (x, y)) (v : F) (w : G) :
    fderiv ℝ (fun p => fderiv ℝ (fun q => f (p, q)) y w) x v =
      fderiv ℝ (fderiv ℝ f) (x, y) (v, 0) (0, w) := by
  let g (z : F × G) := fderiv ℝ f z (0, w)
  have e : (fun p => fderiv ℝ (fun q => f (p, q)) y w) =ᶠ[𝓝 x] (fun p => g (p, y)) :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hf.ev (by decide))).mono
      fun p hp => fderiv_right (hp.diff (by decide)) w
  have d := (hf.fderiv_c le_rfl).diff1
  rw [e.fderiv_eq, fderiv_left (f := g) (d.clm_apply (differentiableAt_const _))]
  exact fderiv_eval_const d _ _

lemma fderiv_right_left (hf : CAt 2 f (x, y)) (v : F) (w : G) :
    fderiv ℝ (fun q => fderiv ℝ (fun p => f (p, q)) x v) y w =
      fderiv ℝ (fderiv ℝ f) (x, y) (0, w) (v, 0) := by
  let g (z : F × G) := fderiv ℝ f z (v, 0)
  have e : (fun q => fderiv ℝ (fun p => f (p, q)) x v) =ᶠ[𝓝 y] (fun q => g (x, q)) :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hf.ev (by decide))).mono
      fun q hq => fderiv_left (hq.diff (by decide)) v
  have d := (hf.fderiv_c le_rfl).diff1
  rw [e.fderiv_eq, fderiv_right (f := g) (d.clm_apply (differentiableAt_const _))]
  exact fderiv_eval_const d _ _

lemma fderiv_interchange (f : F → G → H) (hf : CAt 2 (fun z => f z.1 z.2) (x, y))
    (v : F) (w : G) :
    fderiv ℝ (fun p => fderiv ℝ (fun q => f p q) y w) x v =
      fderiv ℝ (fun q => fderiv ℝ (fun p => f p q) x v) y w :=
  (fderiv_left_right hf v w).trans
    ((hf.isSymmSndFDerivAt (by simp) _ _).trans (fderiv_right_left hf v w).symm)

lemma pd_interchange [Axes F ι] [Axes G κ]
    (f : F → G → H) (hf : CAt 2 (fun z => f z.1 z.2) (x, y)) (i : ι) (j : κ) :
    pd i (fun p => pd j (fun q => f p q) y) x =
      pd j (fun q => pd i (fun p => f p q) x) y :=
  fderiv_interchange f hf _ _

lemma pd_chain₂ [Axes E ι] (f : F → G → H) {a : E → F} {b : E → G} {z : E}
    (hf : DifferentiableAt ℝ (fun x => f x.1 x.2) (a z, b z))
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (i : ι) :
    pd i (fun p => f (a p) (b p)) z =
      fderiv ℝ (fun p => f p (b z)) (a z) (pd i a z) +
        fderiv ℝ (f (a z)) (b z) (pd i b z) :=
  fderiv_comp₂ f hf ha hb _

variable {k l : ℕ∞}

lemma CAt.left (hf : CAt k f (x, y)) : CAt k (fun p => f (p, y)) x :=
  hf.chain (f := fun p => (p, y)) (contDiffAt_id.prodMk contDiffAt_const)

lemma CAt.right (hf : CAt k f (x, y)) : CAt k (fun q => f (x, q)) y :=
  hf.chain (f := fun q => (x, q)) (contDiffAt_const.prodMk contDiffAt_id)

lemma CAt.fderiv_fst (hf : CAt k f (x, y)) (hl : l + 1 ≤ k) :
    CAt l (fun z => fderiv ℝ (fun p => f (p, z.2)) z.1) (x, y) :=
  .fderiv (f := fun z p => f (p, z.2)) (g := Prod.fst)
    (hf.chain (f := fun z : (F × G) × F => (z.2, z.1.2)) (by unfold CAt; fun_prop))
    (by fun_prop) (by exact_mod_cast hl)

lemma CAt.fderiv_snd (hf : CAt k f (x, y)) (hl : l + 1 ≤ k) :
    CAt l (fun z => fderiv ℝ (fun q => f (z.1, q)) z.2) (x, y) :=
  .fderiv (f := fun z q => f (z.1, q)) (g := Prod.snd)
    (hf.chain (f := fun z : (F × G) × G => (z.1.1, z.2)) (by unfold CAt; fun_prop))
    (by fun_prop) (by exact_mod_cast hl)

lemma CAt.pd_fst [Axes F ι] (hf : CAt k f (x, y)) (i : ι) (hl : l + 1 ≤ k) :
    CAt l (fun z => StableAttractors.pd i (fun p => f (p, z.2)) z.1) (x, y) :=
  (hf.fderiv_fst hl).clm_apply (CAt.const _)

lemma CAt.pd_snd [Axes G κ] (hf : CAt k f (x, y)) (j : κ) (hl : l + 1 ≤ k) :
    CAt l (fun z => StableAttractors.pd j (fun q => f (z.1, q)) z.2) (x, y) :=
  (hf.fderiv_snd hl).clm_apply (CAt.const _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
