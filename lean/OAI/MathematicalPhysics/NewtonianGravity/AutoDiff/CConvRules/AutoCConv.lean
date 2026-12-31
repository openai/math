module

public import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt
public import OAI.MathematicalPhysics.NewtonianGravity.CConv.Partial

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.CConvRules
open Filter
open scoped ContDiff Topology

attribute [ad_prop 1 2 out] CConv
-- Allowed as a primitive.
attribute [ad_prop 3 1] Tendsto

attribute [ad_rule] cConv_id CConv.prodMk CConv.add CConv.neg CConv.sub CConv.fst CConv.snd
  CConv.smul CConv.mul CConv.pow CConv.inv CConv.div CConv.clm_apply CConv.sum
attribute [ad_rule 1100] CConv.clm

variable {X E F G ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι} {x : X} {k n : ℕ∞ω}
  {g : ι → X → E} {p : X → E}

@[ad_rule const]
theorem fixed (a : E) : CConv k l x (fun _ _ => a) (fun _ => a) :=
  cConv_const tendsto_const_nhds

@[ad_rule]
theorem index {a : E} : CConv k (𝓝 a) x (fun i _ => i) (fun _ => a) :=
  cConv_const tendsto_id

@[ad_rule]
theorem cle (L : E ≃L[ℝ] F) (hg : CConv k l x g p) :
    CConv k l x (fun i x => L (g i x)) (fun x => L (p x)) :=
  hg.clm L.toContinuousLinearMap

attribute [ad_rule app f] CConv.apply

@[ad_rule]
theorem pi {J : Type*} [Fintype J]
    {H : J → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace ℝ (H j)]
    {f : (j : J) → ι → X → H j} {q : (j : J) → X → H j}
    (hf : ∀ j, CConv k l x (f j) (q j)) :
    CConv k l x (fun i x j => f j i x) (fun x j => q j x) :=
  .pi hf

attribute [ad_rule lift h] cConv_const

@[ad_rule lift hg 900]
theorem direct {x' : X} (hg : CConv n l x' g p) (he : x = x') (hk : Below k n) :
    CConv k l x g p :=
  he ▸ hg.of_le hk

variable [FiniteDimensional ℝ X]

section
variable {y : E} {f : ι → E → F} {q : E → F}

@[ad_rule lift hf g]
theorem compose (hf : CConv n l y f q) (hg : CConv k l x g p)
    (he : p x = y) (hk : Below k n) :
    CConv k l x (fun i x => f i (g i x)) (fun x => q (p x)) :=
  hg.post (direct hf he hk)

@[ad_rule lift hf g]
theorem cAt (hf : CAt n q y) (hg : CConv k l x g p)
    (he : p x = y) (hk : Below k n) :
    CConv k l x (fun i x => q (g i x)) (fun x => q (p x)) :=
  compose (cConv_fixed hf.ev) hg he hk

@[ad_rule lift hf g]
theorem cdFixed (hf : ContDiff ℝ n q) (hg : CConv k l x g p) (hk : Below k n) :
    CConv k l x (fun i x => q (g i x)) (fun x => q (p x)) :=
  cAt (ContDiff.cAt hf) hg rfl hk

@[ad_rule lift hf g]
theorem cdAt (hf : ContDiffAt ℝ n q y) (hg : CConv k l x g p)
    (he : p x = y) (hk : Below k n) (h : n ≠ ∞ ∨ k ≠ ∞) :
    CConv k l x (fun i x => q (g i x)) (fun x => q (p x)) := by
  rcases h with h | h
  · exact cAt (ContDiffAt.cAt hf h) hg he hk
  · exact cAt (ContDiffAt.cAt (hf.of_le hk) h) hg he le_rfl

@[ad_rule lift hf g]
theorem analytic [CompleteSpace F] (hf : AnalyticAt ℝ q y)
    (hg : CConv k l x g p) (he : p x = y) :
    CConv k l x (fun i x => q (g i x)) (fun x => q (p x)) :=
  cAt (AnalyticAt.cAt hf) hg he le_rfl
end

@[ad_rule]
theorem clm_comp
    {f : ι → X → F →L[ℝ] G} {g : ι → X → E →L[ℝ] F}
    {q : X → F →L[ℝ] G} {p : X → E →L[ℝ] F}
    (hf : CConv k l x f q) (hg : CConv k l x g p) :
    CConv k l x (fun i x => (f i x).comp (g i x)) (fun x => (q x).comp (p x)) :=
  cdFixed (contDiff_fst.clm_comp contDiff_snd) (hf.prodMk hg) le_rfl

@[ad_rule 1100]
theorem fderiv_simple {f : ι → E → F} {q : E → F}
    (hg : CConv k l x g p) (hf : CConv (k+1) l (p x) f q) :
    CConv k l x (fun i x => fderiv ℝ (f i) (g i x)) (fun x => fderiv ℝ q (p x)) :=
  hg.post (hf.fderiv le_rfl)

@[ad_rule 1100]
theorem deriv_simple {f : ι → ℝ → F} {q : ℝ → F} {g : ι → X → ℝ} {p : X → ℝ}
    (hg : CConv k l x g p) (hf : CConv (k+1) l (p x) f q) :
    CConv k l x (fun i x => deriv (f i) (g i x)) (fun x => deriv q (p x)) :=
  hg.post (hf.deriv le_rfl)

@[ad_rule]
theorem fderiv_joint {f : ι → X → E → F} {q : X × E → F}
    (hg : CConv k l x g p)
    (hf : CConv (k+1) l (x, p x) (fun i => Function.uncurry (f i)) q) :
    CConv k l x (fun i x => fderiv ℝ (f i x) (g i x))
      (fun x => fderiv ℝ (fun y => q (x, y)) (p x)) :=
  CConv.fderiv_param (p := Function.curry q) hf hg le_rfl

@[ad_rule]
theorem deriv_joint {f : ι → X → ℝ → F} {q : X × ℝ → F} {g : ι → X → ℝ} {p : X → ℝ}
    (hg : CConv k l x g p)
    (hf : CConv (k+1) l (x, p x) (fun i => Function.uncurry (f i)) q) :
    CConv k l x (fun i x => deriv (f i x) (g i x))
      (fun x => deriv (fun y => q (x, y)) (p x)) :=
  CConv.deriv_param (p := Function.curry q) hf hg le_rfl

example {f : ι → X → E → F} {q : X × E → F}
    (hg : CConv ω l x g p)
    (hf : CConv (k+1) l (x, p x) (fun i z => f i z.1 z.2) q)
    {c : ι → ℝ} (hc : Tendsto c l (𝓝 1)) :
    CConv k l x (fun i x => f i x (g i x) + c i • f i x (g i x))
      (fun x => q (x, p x) + q (x, p x)) := by
  cd [hf, hg, hc]
  simp

end OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.CConvRules
