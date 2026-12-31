module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Rules
import Mathlib.Analysis.Calculus.FDeriv.Pow
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Lemmas for pointwise symbolic differentiation

Predicate Reads captures two conclusions: the expression is smooth (in the required
extendible sense) and has the specified directional derivative. Zero variants track a
zero derivative for suppression of some product-rule terms and the pure smoothness case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.AD

set_option autoImplicit false

public section
open scoped Attributes
/-- Evaluate field operations (apart from of, post). -/
scoped register_simp_attr jet_eval
end

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching

section
variable {z : Zone} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : Jet z E) (a : ∀ [UIdx], z.Loc → E)

lemma swapSmooth (h : ∀ [UIdx] (x : z.Loc), f x = a x) : ∀ [UIdx], Zone.Smooth a := by
  intro
  rw [← funext h]
  exact f.smooth

lemma swap (h : ∀ [UIdx] (x : z.Loc), f x = a x) : f = Jet.mk a (swapSmooth f a h) :=
  Jet.ext h

end
variable {z : Zone} [UIdx] (Z : Jet z (V 4))
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def Reads (Z : Jet z (V 4)) (a da : z.Loc → E) : Prop :=
  ∃ g, Zone.Represents a g ∧ ∀ x, fderiv ℝ g x.val (Z x) = da x

/-! ## Top level -/

def quiet (z : Zone) : Jet z (V 4) := const z 0

def basis (z : Zone) (i : Fin 4) : Jet z (V 4) := const z (Pi.single i 1)

lemma smooth (a : z.Loc → E) (h : Reads (quiet z) a (fun _ => 0)) : Zone.Smooth a :=
  let ⟨g, hg, _⟩ := h
  ⟨g, hg⟩

lemma eq (f : Jet z E) (da : z.Loc → E) (h : Reads Z f.run da)
    (x : z.Loc) : D Z f x = da x :=
  let ⟨_, hg, he⟩ := h
  (hg.eq_D Z x).trans (he x)

/-! ## Leaves -/

lemma changeVal (a b da : z.Loc → E) (h : ∀ x, a x = b x) (r : Reads Z b da) :
    Reads Z a da := funext h ▸ r

private lemma changeDeriv {a da db : z.Loc → E} (r : Reads Z a da) (h : ∀ x, da x = db x) :
    Reads Z a db := funext h ▸ r

lemma constant (a : E) : Reads Z (fun _ => a) (fun _ => 0) :=
  ⟨Function.const _ a, ⟨fun _ => contDiffAt_const, fun _ => rfl⟩, fun x => by
    rw [fderiv_const]; rfl⟩

lemma atom (f : Jet z E) : Reads Z f.run (fun x => D Z f x) :=
  ⟨f.rep, f.represents, fun _ => rfl⟩

lemma atomP (i : Fin 4) (f : Jet z E) :
    Reads (basis z i) f.run (fun x => P i f x) :=
  atom (basis z i) f

lemma atom0 (f : Jet z E) : Reads (quiet z) f.run (fun _ => 0) :=
  ⟨f.rep, f.represents, fun x => map_zero (fderiv ℝ f.rep x.val)⟩

lemma coord : Reads Z (fun x => x.val) (fun x => Z x) :=
  ⟨id, ⟨fun _ => contDiffAt_id, fun _ => rfl⟩, fun x => by rw [fderiv_id]; rfl⟩

lemma coordP (i : Fin 4) :
    Reads (basis z i) (fun x => x.val) (fun _ => Pi.single i 1) :=
  coord (basis z i)

lemma coord0 : Reads (quiet z) (fun x => x.val) (fun _ => 0) :=
  coord (quiet z)

/-! ## Unary -/

omit [UIdx] in
private lemma diff {g : V 4 → E} {x} (h : ContDiffAt ℝ ∞ g x) :
    DifferentiableAt ℝ g x :=
  h.differentiableAt (by simp)

lemma chain (f : E → F) (h : ContDiff ℝ ∞ f)
    (a da : z.Loc → E) (ha : Reads Z a da) :
    Reads Z (fun x => f (a x)) (fun x => fderiv ℝ f (a x) (da x)) := by
  rcases ha with ⟨g, hg, dg⟩
  refine ⟨f ∘ g, ⟨fun x => h.contDiffAt.comp _ (hg.cd x), fun x => congrArg f (hg.eq x)⟩, ?_⟩
  intro x
  rw [fderiv_comp _ (h.differentiable (by simp) _) (diff (hg.cd x)),
      ContinuousLinearMap.comp_apply, dg, hg.eq]

lemma chain0 (f : E → F) (h : ContDiff ℝ ∞ f)
    (a : z.Loc → E) (ha : Reads Z a (fun _ => 0)) :
    Reads Z (fun x => f (a x)) (fun _ => 0) :=
  changeDeriv Z (chain Z f h _ _ ha) (fun _ => map_zero _)

lemma linear (f : E → F) (h : Linear f)
    (a da : z.Loc → E) (ha : Reads Z a da) :
    Reads Z (fun x => f (a x)) (fun x => f (da x)) :=
  changeDeriv Z (chain Z _ h.contDiff _ _ ha) (fun _ => by rw [h.fderiv]; rfl)

lemma linear0 (f : E → F) (h : Linear f)
    (a : z.Loc → E) (ha : Reads Z a (fun _ => 0)) :
    Reads Z (fun x => f (a x)) (fun _ => 0) :=
  chain0 Z _ h.contDiff _ ha

lemma pow (n : ℕ) (a da : z.Loc → ℝ) (ha : Reads Z a da) :
    Reads Z (fun x => (a x)^n) (fun x => n * (a x)^(n-1) * da x) :=
  changeDeriv Z (chain Z (fun y => y^n) (contDiff_id.pow n) _ _ ha) (fun _ => by
    rw [fderiv_pow_ring, nsmul_eq_mul]; rfl)

lemma pow0 (n : ℕ) (a : z.Loc → ℝ) (ha : Reads Z a (fun _ => 0)) :
    Reads Z (fun x => (a x)^n) (fun _ => 0) :=
  chain0 Z (fun y => y^n) (contDiff_id.pow n) _ ha

omit [UIdx] in
lemma divLinear (c : ℝ) : Linear (fun y => y / c) := by
  have e : (fun y => y / c) = fun y => c⁻¹ * y := funext fun y =>
    (div_eq_mul_inv y c).trans (mul_comm _ _)
  rw [e]
  exact IsBoundedLinearMap.id.smul c⁻¹

/-! ## Binary -/

private lemma pair {a da : z.Loc → E} {b db : z.Loc → F}
    (ha : Reads Z a da) (hb : Reads Z b db) :
    Reads Z (fun x => (a x, b x)) (fun x => (da x, db x)) := by
  rcases ha with ⟨g, hg, dg⟩
  rcases hb with ⟨f, hf, df⟩
  refine ⟨fun y => (g y, f y), ⟨fun x => (hg.cd x).prodMk (hf.cd x),
    fun x => Prod.ext (hg.eq x) (hf.eq x)⟩, ?_⟩
  intro x
  rw [((diff (hg.cd x)).hasFDerivAt.prodMk (diff (hf.cd x)).hasFDerivAt).fderiv]
  exact Prod.ext (dg x) (df x)

lemma joint (f : E → F → G) (h : Joint f)
    (a da : z.Loc → E) (b db : z.Loc → F)
    (ha : Reads Z a da) (hb : Reads Z b db) :
    Reads Z (fun x => f (a x) (b x)) (fun x => f (da x) (db x)) :=
  linear Z _ h _ _ (pair Z ha hb)

lemma joint0 (f : E → F → G) (h : Joint f)
    (a : z.Loc → E) (b : z.Loc → F)
    (ha : Reads Z a (fun _ => 0)) (hb : Reads Z b (fun _ => 0)) :
    Reads Z (fun x => f (a x) (b x)) (fun _ => 0) :=
  linear0 Z _ h _ (pair Z ha hb)

lemma bil (f : E → F → G) (h : Bilinear f)
    (a da : z.Loc → E) (b db : z.Loc → F)
    (ha : Reads Z a da) (hb : Reads Z b db) :
    Reads Z (fun x => f (a x) (b x)) (fun x => f (da x) (b x) + f (a x) (db x)) :=
  changeDeriv Z (chain Z _ h.contDiff _ _ (pair Z ha hb)) (fun _ => by
    rw [h.fderiv, h.deriv_apply]
    exact add_comm ..)

lemma bil0 (f : E → F → G) (h : Bilinear f)
    (a : z.Loc → E) (b : z.Loc → F)
    (ha : Reads Z a (fun _ => 0)) (hb : Reads Z b (fun _ => 0)) :
    Reads Z (fun x => f (a x) (b x)) (fun _ => 0) :=
  chain0 Z _ h.contDiff _ (pair Z ha hb)

lemma bilL (f : E → F → G) (h : Bilinear f)
    (a da : z.Loc → E) (b : z.Loc → F)
    (ha : Reads Z a da) (hb : Reads Z b (fun _ => 0)) :
    Reads Z (fun x => f (a x) (b x)) (fun x => f (da x) (b x)) :=
  changeDeriv Z (bil Z f h _ _ _ _ ha hb) (fun x => by
    rw [show f (a x) 0 = 0 from map_zero (h.toContinuousLinearMap (a x)), add_zero])

lemma bilR (f : E → F → G) (h : Bilinear f)
    (a : z.Loc → E) (b db : z.Loc → F)
    (ha : Reads Z a (fun _ => 0)) (hb : Reads Z b db) :
    Reads Z (fun x => f (a x) (b x)) (fun x => f (a x) (db x)) :=
  changeDeriv Z (bil Z f h _ _ _ _ ha hb) (fun x => by
    rw [show f 0 (b x) = 0 from map_zero (h.toContinuousLinearMap.flip (b x)), zero_add])

/-! ## Arrays -/

variable {ι : Type} [Fintype ι]

lemma pi (a da : ι → z.Loc → E) (ha : ∀ i, Reads Z (a i) (da i)) :
    Reads Z (fun x i => a i x) (fun x i => da i x) := by
  choose g hg dg using ha
  refine ⟨fun y i => g i y,
    ⟨fun x => contDiffAt_pi.mpr fun i => (hg i).cd x, fun x => funext fun i => (hg i).eq x⟩, ?_⟩
  intro x
  rw [fderiv_pi (fun i => diff ((hg i).cd x))]
  exact funext fun i => dg i x

lemma pi0 (a : ι → z.Loc → E) (ha : ∀ i, Reads Z (a i) (fun _ => 0)) :
    Reads Z (fun x i => a i x) (fun _ => 0) :=
  pi Z a (fun _ _ => 0) ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.AD
