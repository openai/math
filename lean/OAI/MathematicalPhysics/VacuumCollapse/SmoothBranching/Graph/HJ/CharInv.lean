module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Char
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Sol
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Characteristic identities

Tangency of classical solutions and the calculation underlying the
Legendrian graph transform: preservation of infinitesimal contact by
the variational equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

@[expose] public section

open Set Filter Topology

section PushLemmas

/-!
## Pointwise pushforward calculations

A forward-mode wrapper around `HasFDerivAt`, recording the value at a
specified direction instead of the entire derivative. This supports
differentiating identities and computing derivatives without manipulating
nested continuous linear maps.
-/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is differentiable at `x` with derivative sending `v` to `a`. -/
def Push (x v : E) (f : E → F) (a : F) : Prop :=
  ∃ d : E →L[ℝ] F, HasFDerivAt f d x ∧ d v = a

namespace Push

variable {x v w : E} {f g : E → F} {a b : F}

theorem of_diff (h : DifferentiableAt ℝ f x) (v : E) :
    Push x v f (fderiv ℝ f x v) :=
  ⟨_, h.hasFDerivAt, rfl⟩

theorem of_has {d : E →L[ℝ] F} (h : HasFDerivAt f d x) (v : E) :
    Push x v f (d v) :=
  ⟨_, h, rfl⟩

theorem diff (h : Push x v f a) : DifferentiableAt ℝ f x := by
  obtain ⟨_, h, _⟩ := h
  exact h.differentiableAt

theorem eq (h : Push x v f a) : fderiv ℝ f x v = a := by
  obtain ⟨_, h, rfl⟩ := h
  rw [h.fderiv]

theorem unique (h : Push x v f a) (k : Push x v f b) : a = b :=
  h.eq.symm.trans k.eq

theorem has {d : E →L[ℝ] F} (h : ∀ v, Push x v f (d v)) :
    HasFDerivAt f d x :=
  (h 0).diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => (h v).eq)

theorem changeVal (h : Push x v f a) (e : a = b) : Push x v f b :=
  e ▸ h

theorem congr (h : Push x v f a) (e : g =ᶠ[𝓝 x] f) : Push x v g a := by
  obtain ⟨_, h, rfl⟩ := h
  exact of_has (h.congr_of_eventuallyEq e) _

theorem unique_congr (h : Push x v f a) (k : Push x v g b)
    (e : f =ᶠ[𝓝 x] g) : a = b :=
  h.unique (k.congr e)

/-- Push through the inner map `f`, then through `g`. -/
theorem through {g : F → G} {b : G} (h : Push x v f a) (k : Push (f x) a g b) :
    Push x v (fun y => g (f y)) b := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  exact of_has (k.comp x h) _

protected theorem id (x v : E) : Push x v (fun y => y) v :=
  of_has (hasFDerivAt_id x) _

theorem const (x v : E) (a : F) : Push x v (fun _ => a) 0 :=
  of_has (hasFDerivAt_const _ _) _

theorem clm (x v : E) (l : E →L[ℝ] F) : Push x v l (l v) :=
  of_has l.hasFDerivAt _

theorem map_clm (h : Push x v f a) (l : F →L[ℝ] G) :
    Push x v (fun y => l (f y)) (l a) :=
  h.through (clm _ _ l)

theorem prod {g : E → G} {b : G} (h : Push x v f a) (k : Push x v g b) :
    Push x v (fun y => (f y, g y)) (a, b) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  exact of_has (h.prodMk k) _

theorem fst {f : E → F × G} {a : F × G} (h : Push x v f a) :
    Push x v (fun y => (f y).1) a.1 :=
  h.map_clm (.fst _ _ _)

theorem snd {f : E → F × G} {a : F × G} (h : Push x v f a) :
    Push x v (fun y => (f y).2) a.2 :=
  h.map_clm (.snd _ _ _)

theorem add (h : Push x v f a) (k : Push x v g b) :
    Push x v (fun y => f y + g y) (a + b) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  exact of_has (h.add k) _

theorem sub (h : Push x v f a) (k : Push x v g b) :
    Push x v (fun y => f y - g y) (a - b) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  exact of_has (h.sub k) _

theorem const_smul (h : Push x v f a) (c : ℝ) :
    Push x v (fun y => c • f y) (c • a) := by
  obtain ⟨_, h, rfl⟩ := h
  exact of_has (h.const_smul c) _

theorem const_mul {f : E → ℝ} {a : ℝ} (h : Push x v f a) (c : ℝ) :
    Push x v (fun y => c * f y) (c * a) :=
  h.const_smul c

theorem clm_apply {g : E → F →L[ℝ] G} {b : F →L[ℝ] G}
    (h : Push x v g b) (k : Push x v f a) :
    Push x v (fun y => g y (f y)) (g x a + b (f x)) := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  exact of_has (h.clm_apply k) _

theorem apply_const {g : E → F →L[ℝ] G} {b : F →L[ℝ] G}
    (h : Push x v g b) (a : F) :
    Push x v (fun y => g y a) (b a) :=
  h.map_clm (ContinuousLinearMap.apply ℝ G a)

theorem vadd (h : Push x v f a) (k : Push x w f b) :
    Push x (v + w) f (a + b) :=
  (of_diff h.diff _).changeVal (by rw [map_add, h.eq, k.eq])

/-- If the derivative exists, it can be computed in slices. -/
theorem slices {y w : F} {f : E × F → G} {a b : G}
    (h : DifferentiableAt ℝ f (x, y))
    (h₁ : Push x v (fun z => f (z, y)) a)
    (h₂ : Push y w (fun z => f (x, z)) b) :
    Push (x, y) (v, w) f (a + b) := by
  have l := of_diff h (v, 0)
  have r := of_diff h (0, w)
  rw [h₁.unique (((Push.id x v).prod (const _ _ y)).through l)]
  rw [h₂.unique (((const _ _ x).prod (Push.id y w)).through r)]
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using l.vadd r

theorem hasDeriv {f : ℝ → F} {x : ℝ} (h : Push x 1 f a) : HasDerivAt f a x := by
  obtain ⟨_, h, rfl⟩ := h
  exact h.hasDerivAt

theorem of_hasDeriv {f : ℝ → F} {x : ℝ} (h : HasDerivAt f a x) (v : ℝ) :
    Push x v f (v • a) :=
  of_has h.hasFDerivAt v

theorem unit {f : ℝ → F} {x : ℝ} (h : HasDerivAt f a x) :
    Push x 1 f a :=
  (of_hasDeriv h 1).changeVal (one_smul _ _)

/-- Symmetry of directional second derivatives. -/
theorem symmetric (h : ContDiffAt ℝ 2 f x)
    (hvw : Push x v (fun z => fderiv ℝ f z w) a)
    (hwv : Push x w (fun z => fderiv ℝ f z v) b) : a = b := by
  have h' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hvw.unique ((of_diff h' v).apply_const w), hwv.unique ((of_diff h' w).apply_const v)]
  exact h.isSymmSndFDerivAt (by simp) v w

end Push

end PushLemmas

/-! ## Tangency -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "P" => X →L[ℝ] ℝ
local notation "Y" => ℝ × P
local notation "Z" => X × Y
local notation "Q" => ℝ × Z

variable [FiniteDimensional ℝ X]

theorem char_shift (τ : ℝ) (s : ℝ) (H : Q → ℝ) :
    char τ (shift s H) = shift s (char τ H) := by
  funext q
  unfold char
  rw [fderiv_shift]
  rfl

/-- A classical solution is tangent to the characteristic field.
The differentiated PDE gives the momentum equation. -/
theorem SolAt.deriv_char {τ : ℝ} {H : Q → ℝ} {u : ℝ × X → Y} {q : ℝ × X}
    (hτ : τ ≠ 0)
    (hH : DifferentiableAt ℝ H (q.1, q.2, u q))
    (hu : ContDiffAt ℝ 2 u q)
    (hs : ∀ᶠ r in 𝓝 q, SolAt τ H u r) :
    fderiv ℝ u q (1, (char τ H (q.1, q.2, u q)).1) =
      (char τ H (q.1, q.2, u q)).2 := by
  let i (r : ℝ × X) := (r.1, r.2, u r)
  let f (r : ℝ × X) := τ * (u r).1
  let V := char τ H (i q)
  let v : ℝ × X := (1, V.1)
  have h2 : ContDiffAt ℝ 2 f q := contDiffAt_const.mul hu.fst

  have hf {r : ℝ × X} (hr : SolAt τ H u r) (t : ℝ) (x : X) :
      fderiv ℝ f r (t, x) = τ * (H (i r) * t) + (u r).2 x := by
    unfold SolAt at hr
    have h := (Push.of_has hr (t, x)).const_mul τ
    refine h.eq.trans ?_
    change τ * (H (i r) * t + τ⁻¹ * (u r).2 x) = _
    rw [mul_add, mul_inv_cancel_left₀ hτ]
  have fv : (fun r => fderiv ℝ f r v) =ᶠ[𝓝 q]
      (fun r => τ * H (i r) + (u r).2 V.1) := by
    refine hs.mono fun r hr => (hf hr 1 V.1).trans ?_
    rw [mul_one]
  have du := Push.of_diff (hu.differentiableAt (by norm_num))
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun x => ?_)
  · -- Height component.
    apply mul_left_cancel₀ hτ
    exact ((du v).fst.const_mul τ).eq.symm.trans
      (fv.self_of_nhds.trans (char_contact τ H (i q)).symm)

  -- Momentum: evaluate the Hessian of f on v and the pure x direction.
  let w := fderiv ℝ u q (0, x)
  have fx : (fun r => fderiv ℝ f r (0, x)) =ᶠ[𝓝 q] (fun r => (u r).2 x) := by
    refine hs.mono fun r hr => (hf hr 0 x).trans ?_
    rw [mul_zero, mul_zero, zero_add]
  have ww : τ * w.1 = (u q).2 x :=
    ((du (0, x)).fst.const_mul τ).eq.symm.trans fx.self_of_nhds
  have di : Push q (0, x) i (0, x, w) :=
    (Push.id _ _).fst.prod ((Push.id _ _).snd.prod (du (0, x)))
  have dx := ((du v).snd.apply_const x).congr fx
  have dv := (((di.through (Push.of_diff hH _)).const_mul τ).add
    ((du (0, x)).snd.apply_const V.1)).congr fv
  refine ((Push.symmetric h2 dx dv).trans (char_identity τ H (i q) (x, w))).trans ?_
  change V.2.2 x + _ * (τ * w.1 - (u q).2 x) = _
  rw [ww, sub_self, mul_zero, add_zero]

/-! ## Contact transport -/

namespace Char

private lemma scalar_unique {f c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ContinuousAt c t ∧ HasDerivAt f (c t * f t) t)
    (ha : f a = 0) : f b = 0 := by
  have hc : ContinuousOn c (Icc a b) := fun t ht =>
    (h t ht).1.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := M)
    (fun t ht => (h t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    ha _ _ (right_mem_Icc.mpr hab)
  intro t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM t (Ico_subset_Icc_self ht)) (norm_nonneg _)

private lemma cancel {z h a b c d : ℝ}
    (hz : z = h + (a + b)) (hh : h + b = c + d) : z - (a + c) = d := by
  rw [hz, add_comm a b, ← add_assoc, hh]
  abel

/-- A tangent vector annihilated by the contact form remains so when
transported along a characteristic by the variational equation. -/
theorem transport {τ : ℝ} {H : Q → ℝ} (hH : ContDiff ℝ 1 H)
    {a b : ℝ} (hab : a ≤ b) (z w : ℝ → Z)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (char τ H (t, z t)) t)
    (hv : ∀ t ∈ Icc a b, DifferentiableAt ℝ (char τ H) (t, z t))
    (hw : ∀ t ∈ Icc a b,
      HasDerivAt w (fderiv ℝ (char τ H) (t, z t) (0, w t)) t)
    (ha : τ * (w a).2.1 = (z a).2.2 (w a).1) :
    τ * (w b).2.1 = (z b).2.2 (w b).1 := by
  let f := fun t => τ * (w t).2.1 - (z t).2.2 (w t).1
  let c := fun t => fderiv ℝ H (t, z t) (0, 0, 1, 0)
  refine sub_eq_zero.mp (scalar_unique (f := f) (c := c) hab ?_ (sub_eq_zero.mpr ha))
  intro t ht
  constructor
  · have hd := (hH.continuous_fderiv one_ne_zero).continuousAt.comp
      (continuousAt_id.prodMk (hz t ht).continuousAt)
    exact hd.clm_apply continuousAt_const

  -- Differentiate the vector-field contact identity in the direction w.
  let q : Q := (t, z t)
  have hp := Push.id q (0, w t)
  have hV := Push.of_diff (hv t ht) (0, w t)
  have hH' := Push.of_diff ((hH.differentiable one_ne_zero) q) (0, w t)
  have eq := (hV.snd.fst.const_mul τ).unique_congr
    ((hH'.const_mul τ).add (hp.snd.snd.snd.clm_apply hV.fst))
    (Eventually.of_forall (char_contact τ H))

  -- Differentiate the contact form applied to w along the characteristic.
  have dz := Push.unit (hz t ht)
  have dw := Push.unit (hw t ht)
  have df := (dw.snd.fst.const_mul τ).sub (dz.snd.snd.clm_apply dw.fst)
  exact (df.changeVal (cancel eq (char_identity τ H q (w t)))).hasDeriv

omit [FiniteDimensional ℝ X] in
/-- A family of characteristics emitted from a Legendrian graph and
parametrised by final time and final base point generates an HJ solution.
Here `φ` stands for a contact flow; the required infinitesimal property,
including dependence on final time, is isolated as `hc`. -/
theorem solution {τ : ℝ} {H : Q → ℝ} {s : X → Y}
    {foot : ℝ × X → X} {u : ℝ × X → Y} {q : ℝ × X}
    (hτ : τ ≠ 0) (hf : DifferentiableAt ℝ foot q)
    (hs : DifferentiableAt ℝ s (foot q)) (hl : LegendrianAt τ s (foot q))
    (φ : Q → Z)
    (h : ∀ᶠ r in 𝓝 q, φ (r.1, foot r, s (foot r)) = (r.2, u r))
    (hc : let p : Q := (q.1, foot q, s (foot q))
          ∀ (t : ℝ) (v : Z), τ * v.2.1 = p.2.2.2 v.1 →
            ∃ w : Z, Push p (t, v) φ w ∧
              τ * w.2.1 = τ * (H (p.1, φ p) * t) + (φ p).2.2 w.1) :
    SolAt τ H u q := by
  apply Push.has
  intro d
  let x := foot q
  let a := fderiv ℝ foot q d
  let b := fderiv ℝ s x a

  have df : Push q d foot a := Push.of_diff hf d
  have ds : Push x a s b := Push.of_diff hs a
  have hab : τ * b.1 = (s x).2 a := by
    unfold LegendrianAt at hl
    have hb : b.1 = τ⁻¹ * (s x).2 a :=
      ds.fst.unique (Push.of_has hl _)
    rw [hb, mul_inv_cancel_left₀ hτ]
  obtain ⟨w, hφ, hw⟩ := hc d.1 (a, b) hab
  have idp := Push.id q d
  have dw : Push q d (fun r => (r.2, u r)) w :=
    ((idp.fst.prod (df.prod (df.through ds))).through hφ).congr
      (h.mono fun _ e => e.symm)
  have hwx := dw.fst.unique idp.snd
  refine dw.snd.fst.changeVal (mul_left_cancel₀ hτ ?_)
  change τ * w.2.1 = τ * (H (q.1, q.2, u q) * d.1 + τ⁻¹ * (u q).2 d.2)
  rw [mul_add, mul_inv_cancel_left₀ hτ]
  rw [hwx, h.self_of_nhds] at hw
  exact hw

end Char

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
