module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Smooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamModeDefs

/-!
# Slow variations in the ambient chart (Cf)

Alongside the periodic metrics we must bring along fields of slow growth
in either time direction (echo responses). For jet estimates and
genericity we take, as second ambient field, the bounded tensor obtained
by attenuation. All actual propagation and strike tests still use the
unattenuated field.

`Audio` is the needed regularity API for echo modes on the chart. In
particular it localizes attenuation to a single slab for probe arguments:
test tiny jet coefficients voice-by-voice, on that slab and for the
*actual* field. Then the aggregate attenuated field is already dim
globally, so can be used in trials involving both fields.

See separately the higher API for control on individual voice seam
slices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Bichar Filter Set
open scoped Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

namespace Stab

variable [Tracks] {θ : Turf} (τ : Take θ)

def Voice.metric (v : Voice) (τ : Take θ) : Cx Met :=
  Cx.map (τ.dI ∘ₗ Body.u ∘ₗ Song.body) (v.song τ)

lemma Voice.metric_apply (v : Voice) (w : ℂ) :
    v.metric τ w = τ.dI (v.song τ w).u := rfl

lemma Choir.metric_eq_sum (c : Choir) :
    c.metric τ = ∑ i, (c.voice i).metric τ 1 :=
  map_sum (τ.dI ∘ₗ Body.u ∘ₗ Song.body) _ _

end Stab

namespace Generic

open Stab

def muffle (x : V 4) : ℝ := (Real.cosh (x 0))⁻¹

/-- Attenuate a mode by the inverse cosh. -/
def wrap : Met →ₗ[ℝ] Met where
  toFun g x := muffle x • g x
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c g := funext fun x => smul_comm (muffle x) c (g x)

def unwrap : Met →ₗ[ℝ] Met where
  toFun g x := Real.cosh (x 0) • g x
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c g := funext fun x => smul_comm (Real.cosh (x 0)) c (g x)

lemma wrap_apply (g : Met) (x : V 4) : wrap g x = muffle x • g x := rfl

lemma unwrap_apply (g : Met) (x : V 4) :
    unwrap g x = Real.cosh (x 0) • g x := rfl

@[simp] lemma unwrap_wrap (g : Met) : unwrap (wrap g) = g :=
  funext fun _ => smul_inv_smul₀ (Real.cosh_pos _).ne' _

@[simp] lemma wrap_unwrap (g : Met) : wrap (unwrap g) = g :=
  funext fun _ => inv_smul_smul₀ (Real.cosh_pos _).ne' _

variable {M : ℕ}

/-- Recover actual field from packed tensor. -/
def unmask (t : Tensor 0 M) : Met := unwrap t.met

def unmaskₗ : Tensor 0 M →ₗ[ℝ] Met := unwrap.comp Tensor.metₗ

@[simp] lemma unmaskₗ_apply (t : Tensor 0 M) : unmaskₗ t = unmask t := by
  simp [unmaskₗ, unmask]

@[simp] lemma wrap_unmask (t : Tensor 0 M) : wrap (unmask t) = t.met :=
  wrap_unwrap _

lemma unmask_symm (t : Tensor 0 M) (x : V 4) : (unmask t x).IsSymm :=
  (t.shape.symm x).smul (Real.cosh (x 0))

lemma cd_muffle {n : WithTop ℕ∞} : ContDiff ℝ n muffle := by
  unfold muffle
  exact ContDiff.inv (by simp only [Real.cosh_eq]; fun_prop) fun _ => (Real.cosh_pos _).ne'

lemma cd_unmask :
    ContDiff ℝ M (fun z : Tensor 0 M × V 4 => unmask z.1 z.2) := by
  unfold unmask
  simp only [unwrap_apply]
  apply ContDiff.smul (f := fun z : Tensor 0 M × V 4 => Real.cosh (z.2 0)) _ (Tensor.met_cd 0 M)
  simp only [Real.cosh_eq]
  fun_prop

/-- Pass exact agreement in a tube from packed to actual. -/
lemma Tube.unmasked {s : Finset ℕ} {g : Met} {S : Set (V 4)} {v : HC (Tensor 0 M)}
    (h : Tube s (wrap g) S v.met) : Tube s g S (unmask v) := by
  constructor
  · filter_upwards [h.root] with _ e
    exact (congrArg unwrap e).trans (unwrap_wrap g)
  · filter_upwards [h.agrees] with _ e
    intro _ hi x hx
    exact ((EventuallyEq.refl _ (fun y : V 4 => Real.cosh (y 0))).smul (e hi x hx)).trans
      (EventuallyEq.of_eq (unwrap_wrap g))

lemma muffle_add (x y : V 4) :
    muffle (x + y) = muffle x *
      (Real.cosh (y 0) + Real.tanh (x 0) * Real.sinh (y 0))⁻¹ := by
  simp only [muffle, Pi.add_apply, Real.cosh_add, Real.tanh_eq_sinh_div_cosh, ← mul_inv]
  congr 1
  have := (Real.cosh_pos (x 0)).ne'
  field_simp

lemma bound_muffle (b : Budget) (x : Hy (V 4)) : AllJetAt b (muffle x) muffle x := by
  let q : Hy ℝ := Real.tanh (x 0)
  have qlo : Ev (q ∈ Icc (-1) 1) :=
    .of_forall ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
  have qb : ‖q‖ ≲[b] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (qlo.mono fun h => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr h)
  have iv : AllJetAt b 1 id (-x + x) :=
    .of_compact (isCompact_singleton (x := (0 : V 4))) (fun _ _ => contDiffAt_id)
      (.of_forall (by simp))
  have hi := (iv.comp_add_left (-x)).prodMk (.const qb)
  let F (z : V 4 × ℝ) := (Real.cosh (z.1 0) + z.2 * Real.sinh (z.1 0))⁻¹
  have hf : AllJetAt b 1 F (-x + x, q) := by
    refine .of_compact ((isCompact_singleton (x := (0 : V 4))).prod isCompact_Icc) ?_
      (qlo.mono fun h => ⟨by simp, h⟩)
    rintro ⟨y, t⟩ ⟨hy, _⟩
    change y = 0 at hy
    subst y
    exact ContDiffAt.inv
      (by simp only [Real.cosh_eq, Real.sinh_eq]; fun_prop)
      (by simp)
  have h := (hi.comp_left hf).const_smul (c := muffle x) .rfl
  simp only [mul_one] at h
  refine h.congr (.of_forall (.of_forall fun y => ?_))
  exact (congrArg muffle (add_neg_cancel_left x y)).symm.trans (muffle_add _ _)

lemma muffle_pos (x : V 4) : 0 < muffle x :=
  inv_pos.mpr (Real.cosh_pos _)

lemma muffle_exp_le (x : V 4) (r : ℝ) (hr : |r| ≤ 1) :
    muffle x * Real.exp (r * x 0) ≤ 2 := by
  rw [muffle, inv_mul_le_iff₀ (Real.cosh_pos _)]
  have h1 := Real.exp_pos (x 0)
  have h2 := Real.exp_pos (-(x 0))
  rw [Real.cosh_eq]
  rcases le_total 0 (x 0) with h|h
  · exact (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left h ((le_abs_self r).trans hr))).trans (by linarith)
  · have : r * x 0 ≤ -(x 0) := by
      rw [← neg_one_mul]
      exact mul_le_mul_of_nonpos_right (abs_le.mp hr).1 h
    exact (Real.exp_le_exp.mpr this).trans (by linarith)

lemma muffle_le (x : V 4) : muffle x ≤ 2 := by
  simpa using muffle_exp_le x 0 (by simp)

lemma jetAt_wrap {b : Budget} {A : Hy ℝ} {g : Hy Met} {x : Hy (V 4)}
    (hg : JetAt b M A g x) : JetAt b M (muffle x * A) (wrap g) x :=
  (bound_muffle b x M).smul hg (.const _)

lemma JBound.wrapped {p : Prop} {s : Finset ℕ} {g : HC Met} {x : Hy (V 4)}
    (h : JBound p s M g x) : JBound p s M (wrap g) x := by
  have b : muffle x ≲[poly] 1 :=
    .trans (.of_le (.of_forall (muffle_pos _).le) (.of_forall (muffle_le _))) (.const 2)
  have m : JBound False s M muffle x :=
    .of_JAt (.of_jet ((bound_muffle poly x M).mono b))
  exact (m.smul_or h).weaken Or.inr

namespace Arena

variable (u : Arena)

/-- Absolute comoving label, for probe covector `q` at event `e`. -/
def label (p : Page) (e : SmoothBranching.V 4) (q : SmoothBranching.V 3) : Phase :=
  let s := u.star p
  Frame.label s.I s.rates (fun t => (s.slots t).frame) (e 0) (sp e, q)

/-- Probe tag in tape frame. -/
def tag (p : Page) (c : Choir) (e : SmoothBranching.V 4) (q : SmoothBranching.V 3) : Mat 2 2 :=
  let l := u.label p e q
  c.symbol l.1 l.2

variable [Tracks]

/-- Packaged slow field. -/
def choir (c : Choir) (q : View u.B) : Tensor 0 u.panel.M :=
  capture _ _ (wrap (c.metric (u.a.play q).toTake))

@[simp] lemma choir_empty (q : View u.B) : u.choir Choir.empty q = 0 := by simp [choir]

end Arena

structure Audible [Tracks] (u : Arena) (p : Page) (c : Choir) : Prop where
  capture {x} : x ∈ u.U → unmask (u.choir c x) = c.metric (u.a.play x).toTake
  fine : Fine (p,0) (u.choir c)
  dim {q : HC (View u.B)} {S : Set (V 4)} :
    Path (p,0) q →
    (∀ x, x ∈ S ↔ x + tx (u.star p).P 0 ∈ S) →
    (∀ i w t, t ⊆ duo → t.Nonempty →
      Faint u.panel.M (S ∩ {x | x 0 ∈ Icc 0 (u.star p).P})
        (coef t ((c.voice i).metric (u.a.play q).toTake w))) →
    DimField 0 u.panel.M duo (wrap (c.metric (u.star p).toTake)) S
      (wrap (c.metric (u.a.play q).toTake))

class Audio [Tracks] [Stadium] : Prop where
  audible {u : Arena} {p : Page} {c : Choir} :
    u.Good → u.Has p → c.OK (u.star p).toTake → Audible u p c

end Generic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
