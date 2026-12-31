module

public import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
public import OAI.Analysis.AsymptoticField.Point
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayerExponents
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Imposed chart at an instant during a symmetrized step

Paper II `A5:time`, `A5.7`: in analyzing a single stretch or trim step,
we factor out an imposed incompressible motion. Here is the class of allowed
instantaneous charts. We need them even on virtual traversals used for
the endpoint symmetry argument; there, there is no continuity requirement
between charts in different traversals.

In addition to crude widths and
the special exterior guarantees, we need on the sharp unit ball:

* Lipschitz in both directions at a specified rate,
* inverse Lipschitz with no loss **modulo rotation**,
* angle plots for the conjugation action.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Working with widths

Instead of caching regularity and jet certificates separately at every scale
we often work with the open ball Disc criterion.
-/

namespace HarmonicTransfer.Tip.PrescribedStep

open Function Set Analysis.AsymptoticField Metric
open scoped FastCol

variable [Scale]

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Preservation of analytic discs within each ball of radius `r`.
This lets us get jet bounds in finite-dimensional
spaces, given near internality and boundedness. -/
def Span (r : ℝ) (f : X → Y) : Prop :=
  ∀ x, RigOn f (ball x r)

end

namespace Span
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

variable {r s A : ℝ} {f g : X → Y}

theorem mono (h : Span r f) (le : s ≤ r) : Span s f :=
  fun x => (h x).mono (ball_subset_ball le)

theorem id : Span r (fun x : X => x) :=
  fun _ => RigOn.id

theorem const (y : Y) : Span r (fun _ : X => y) :=
  fun _ => RigOn.const y

theorem add (hf : Span r f) (hg : Span r g) : Span r (fun x => f x + g x) :=
  fun x => (hf x).add (hg x)

theorem sub (hf : Span r f) (hg : Span r g) : Span r (fun x => f x - g x) :=
  fun x => (hf x).sub (hg x)

theorem map (hf : Span r f) (L : Y →L[𝓡] Z) : Span r (fun x => L (f x)) :=
  fun x => (hf x).map L

theorem comp {g : Y → Z} (hg : Span s g) (hf : Span r f)
    (hm : ∀ x y, ‖x - y‖ < r → ‖f x - f y‖ < s) :
    Span r (fun x => g (f x)) :=
  fun x => (hg (f x)).comp (hf x) fun _ hy =>
    mem_ball_iff_norm.mpr (hm _ _ (mem_ball_iff_norm.mp hy))

/-- Uniform widths and boundedness give joint rigidity. -/
theorem joint [IsUltrametricDist Z] [CompleteSpace Z] {H : X → Y → Z}
    (hX : ∀ y, Span r (fun x => H x y))
    (hY : ∀ x, Span r (H x))
    (hb : ∀ x y, ‖H x y‖ ≤ A) :
    Span r (uncurry H) := by
  rintro ⟨x, y⟩
  rw [← ball_prod_same]
  intro q hq mq
  exact disc_diag_of_rigOn (f := fun z => H (q z).1) (fun _ _ => hY _ y)
    (fun b _ => hX b x hq.fst (fun z hz => (mq z hz).1))
    (fun _ _ _ _ => hb _ _) hq.snd (fun z hz => (mq z hz).2)

section
variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem of_jet (hr : 0 < r) (hf : Regular f)
    (hj : ∀ x, JetBound {v | ‖v‖ ≤ r} f x A) :
    Span r f :=
  fun _ => rigOn_ball_of_cjet hr (hf.mono (subset_univ _)) (fun x _ => hj x)

variable [FiniteDimensional 𝓡 X]

theorem reg (h : Span r f) (hr : 0 < r) (n : NearlyInternal f) : Regular f :=
  regular_of_rigOn_ball hr n h

theorem jet (h : Span r f) (hr : 0 < r) (n : NearlyInternal f)
    (hb : ∀ x, ‖f x‖ ≤ A) (x : X) :
    JetBound {v | ‖v‖ ≤ r} f x A :=
  cjet_of_rigOn_ball hr (h x) (n.mono (subset_univ _)) (fun y _ => hb y)

end

end Span

section
variable {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
variable {x y : E} {r s : ℝ}

omit [Scale]
theorem uball (hy : ‖y‖ ≤ r) (hs : s ≤ r) (hx : x ∈ ball y s) : ‖x‖ ≤ r :=
  um_transfer hy (mem_ball_iff_norm.mp hx).le hs

theorem uout (hy : r < ‖y‖) (hs : s ≤ r) (hx : x ∈ ball y s) : r < ‖x‖ :=
  lt_of_not_ge (fun h => hy.not_ge (uball h hs (mem_ball'.mpr hx)))

end

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Bound for two points x,y, using rigidity around y only. -/
theorem lip_of_rig
    [IsUltrametricDist X] [IsUltrametricDist Y] [CompleteSpace Y]
    {x y : X} {R A : ℝ} {f : X → Y} (hr : 0 < R)
    (h : RigOn f (ball y R⁻¹))
    (hb : ∀ x ∈ ball y R⁻¹, ‖f x‖ ≤ A) (hx : ‖f x‖ ≤ A) :
    ‖f x - f y‖ ≤ A * R * ‖x - y‖ := by
  have r := inv_pos.mpr hr
  have hy := mem_ball_self (x := y) r
  rw [mul_right_comm A, mul_assoc, ← div_inv_eq_mul _ R, mul_comm A]
  rcases lt_or_ge ‖x - y‖ R⁻¹ with lt | ge
  · exact WDisc.norm_sub_of_line (fun _ hv => .of_bdisc
      (h.discMap hb (discRegion_ball r le_rfl) hy hv) (by simp)) lt
  · exact (um_sub hx (hb y hy)).trans (le_mul_of_one_le_left
      ((norm_nonneg _).trans hx) ((one_le_div r).mpr ge))

theorem Span.lip [IsUltrametricDist X] [IsUltrametricDist Y] [CompleteSpace Y]
    {R A : ℝ} {f : X → Y} (h : Span R⁻¹ f) (hr : 0 < R) (hb : ∀ x, ‖f x‖ ≤ A) (x y : X) :
    ‖f x - f y‖ ≤ A * R * ‖x - y‖ :=
  lip_of_rig hr (h y) (fun z _ => hb z) (hb x)

end HarmonicTransfer.Tip.PrescribedStep

namespace HarmonicTransfer.Tip

open Function Set Analysis.AsymptoticField Metric
open scoped FastCol

variable [Scale]

/-! ## Poses -/

/-- Analytic-disc family of imposed charts, with relative separation
condition used for the singular kernel. -/
structure PosePlot (p : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  disc : ∀ x, ‖x‖ ≤ 1 → Disc (fun z => p z x)
  pair : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ z, ‖z‖ < 1 →
    ‖p z x - p z y‖ = ‖p 0 x - p 0 y‖

def conjugate (g : O2) (p : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 := g.act (p (g⁻¹.act x))

namespace PrescribedStep

abbrev Map3 := AsymptoticVector3 → AsymptoticVector3

structure Clean (p : Map3) : Prop where
  reg : Regular p
  bijective : Bijective p
  det : ∀ x, (jacobianWithin univ p x).det = 1

/-- The conjugating angle may move in the unit disc, with arbitrary base O2 label. -/
def Wander (g : 𝓡 → O2) : Prop :=
  ∃ h θ, Disc θ ∧ (∀ z, ‖z‖ < 1 → ‖θ z‖ < 1) ∧
    g = fun z => O2.proper (θ z) * h

variable [params : Params]

abbrev cabin := Real.exp (params.S 217)

structure Shell (p : Map3) : Prop where
  drift : ∀ {x}, 1 < ‖x‖ → ‖p x - x‖ ≤ te 1
  rig_far : ∀ {x}, 1 < ‖x‖ → RigOn p (ball x (te (-1)))
  outer_norm : ∀ {x}, 1 < ‖x‖ → ‖p x‖ = ‖x‖

end PrescribedStep

open PrescribedStep

/-- Imposed chart bounds.

We work on the sharp unit ball (includes subpower radii). On this ball we
want spatial scale `r⁻¹`. Elsewhere we have a global coarse cap.

For trimming, `r` may be strictly greater than one, because the high
twists are used. The orbit clause retains inverse Lipschitz modulo rotation
(including away from the tips themselves). -/
structure Pose [Params] (r : ℝ) (p : Map3) : Prop extends Clean p, Shell p where
  one : 1 ≤ r
  upper : r ≤ te 1
  stays x : ‖p x‖ ≤ 1 ↔ ‖x‖ ≤ 1
  rig : ∀ {x}, ‖x‖ ≤ 1 → RigOn p (ball x r⁻¹)
  back : ∀ {x y}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ r * ‖p x - p y‖
  orbit : ∀ {x y}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∃ θ, ‖x - O2.rotate θ y‖ ≤ ‖p x - p y‖
  turn {g} : Wander g → PosePlot (fun z => conjugate (g z) p)

theorem PosePlot.const (p : Map3) : PosePlot (fun _ => p) :=
  ⟨fun _ _ => Disc.const _, fun _ _ _ _ _ _ => rfl⟩

/-! ## Rotation and spatial estimates -/

theorem conjugate_act (g : O2) (p x) : conjugate g p (g.act x) = g.act (p x) := by
  rw [conjugate, O2.inv_act_cancel]

theorem jacobianWithin_conjugate (g : O2) (p x) :
    jacobianWithin univ (conjugate g p) x = g.conjugate (jacobianWithin univ p (g⁻¹.act x)) := by
  obtain ⟨y, rfl⟩ := g.surjective_act x
  rw [O2.inv_act_cancel]
  exact g.jacobianWithin_cov (Filter.Eventually.of_forall (conjugate_act g p))

namespace PrescribedStep

section
variable {p q : Map3} (g h : O2)

theorem rotate_id : conjugate g id = id := by
  funext x
  exact g.act_inv_cancel _

theorem rotate_comp (p q) :
    conjugate g (p ∘ q) = conjugate g p ∘ conjugate g q := by
  ext
  simp only [conjugate, comp_apply, O2.inv_act_cancel]

theorem rotate_mul (p) :
    conjugate (g * h) p = conjugate g (conjugate h p) := by
  funext
  simp only [conjugate, mul_inv_rev, O2.mul_act]

theorem rotate_one (p) : conjugate 1 p = p := by
  funext x
  simp only [conjugate, inv_one, O2.one_act]

theorem rotate_shift (p) :
    conjugate (O2.proper 1 * g) p = conjugate g p := by
  rw [rotate_mul]
  funext x
  rw [conjugate, O2.act_proper_int (one_mem _), ← O2.proper_neg,
    O2.act_proper_int (neg_mem (one_mem _))]

theorem gap_rotate (p) (x y) :
    ‖conjugate g p x - conjugate g p y‖ = ‖p (g⁻¹.act x) - p (g⁻¹.act y)‖ :=
  O2.norm_sub_act ..

theorem rig_rotate {r} {x} (hp : RigOn p (ball (g⁻¹.act x) r)) :
    RigOn (conjugate g p) (ball x r) := by
  refine (hp.comp (RigOn.id.map g⁻¹.act) ?_).map g.act
  exact fun y hy => mem_ball.mpr ((O2.dist_act ..).trans_lt (mem_ball.mp hy))

theorem Clean.comp (cp : Clean p) (cq : Clean q) : Clean (p ∘ q) where
  reg := cp.reg.after cq.reg
  bijective := cp.bijective.comp cq.bijective
  det _ := det_jacobianWithin_comp_one (cp.det _) (cq.det _)

theorem Clean.rotate (cp : Clean p) : Clean (conjugate g p) where
  reg := (cp.reg.after (RegularOn.id.clm g⁻¹.act)).clm g.act
  bijective :=
    have b (h : O2) : Bijective h.act := ⟨h.injective_act, h.surjective_act⟩
    (b g).comp (cp.bijective.comp (b _))
  det x := by rw [jacobianWithin_conjugate, O2.conjugate_det, cp.det]

end

namespace Wander
variable {g : 𝓡 → O2}

theorem right (wg : Wander g) (k : O2) : Wander (fun z => g z * k) := by
  obtain ⟨h, θ, d, b, rfl⟩ := wg
  exact ⟨h * k, θ, d, b, funext fun z => mul_assoc ..⟩

theorem act {x} (wg : Wander g) (dx : Disc x) : Disc (fun z => (g z).act (x z)) := by
  obtain ⟨h, θ, d, b, rfl⟩ := wg
  simp only [O2.mul_act]
  exact Disc.rotate d (dx.map h.act) (fun z hz => um_sub (b z hz).le (b 0 (by simp)).le)

theorem inv_act {x} (wg : Wander g) (dx : Disc x) : Disc (fun z => (g z)⁻¹.act (x z)) := by
  obtain ⟨h, θ, d, b, rfl⟩ := wg
  simp only [mul_inv_rev, O2.mul_act, ← O2.proper_neg]
  have b' z hz : ‖-θ z‖ ≤ 1 := (norm_neg _).trans_le (b z hz).le
  exact (Disc.rotate d.neg dx (fun z hz => um_sub (b' z hz) (b' 0 (by simp)))).map _

end Wander

section
variable [Params] [FarApart]

omit [Scale] in theorem te_one : 1 ≤ te 1 :=
  Real.one_le_exp_iff.mpr (by separate)

omit [Scale] [FarApart] in theorem width_eq : te (-1) = (te 1)⁻¹ := by
  unfold te
  rw [mul_neg, Real.exp_neg]

omit [Scale] in theorem width_le : te (-1) ≤ 1 :=
  width_eq.trans_le (inv_le_one_of_one_le₀ te_one)

namespace Shell

variable {p q : Map3}

/-- Changing only in the handling region. -/
theorem congr (sh : Shell p) (e : ∀ x, 1 < ‖x‖ → q x = p x) : Shell q where
  drift hx := by rw [e _ hx]; exact sh.drift hx
  rig_far hx := (sh.rig_far hx).congr (fun _ hy => (e _ (uout hx width_le hy)).symm)
  outer_norm hx := by rw [e _ hx]; exact sh.outer_norm hx

end Shell
end

theorem rotate_drift (g : O2) (p) (x) :
    ‖conjugate g p x - x‖ = ‖p (g⁻¹.act x) - g⁻¹.act x‖ := by
  rw [← O2.norm_sub_act g (p _), O2.act_inv_cancel]
  rfl

variable [Params] {r : ℝ} {p : Map3}

theorem Shell.rotate (g : O2) (sh : Shell p) : Shell (conjugate g p) where
  drift hx := (rotate_drift ..).trans_le (sh.drift (by rwa [O2.norm_act]))
  rig_far hx := rig_rotate _ (sh.rig_far (by rwa [O2.norm_act]))
  outer_norm hx := by
    rw [conjugate, O2.norm_act, sh.outer_norm (by rwa [O2.norm_act]), O2.norm_act]

end PrescribedStep

namespace Pose

variable [Params] {r : ℝ} {p : Map3}

theorem rotate (g : O2) (d : Pose r p) : Pose r (conjugate g p) where
  toClean := d.toClean.rotate g
  toShell := d.toShell.rotate g
  one := d.one
  upper := d.upper
  stays x := by rw [conjugate, O2.norm_act, d.stays, O2.norm_act]
  rig hx := rig_rotate _ (d.rig (by rwa [O2.norm_act]))
  back hx hy := by
    rw [gap_rotate, ← O2.norm_sub_act g⁻¹]
    exact d.back (by rwa [O2.norm_act]) (by rwa [O2.norm_act])
  orbit {x y} hx hy := by
    obtain ⟨θ, hθ⟩ := d.orbit (x := g⁻¹.act x) (y := g⁻¹.act y)
      (by rwa [O2.norm_act]) (by rwa [O2.norm_act])
    rw [← O2.norm_sub_act g, O2.act_rotate, O2.act_inv_cancel, O2.act_inv_cancel] at hθ
    exact ⟨_, by rw [gap_rotate]; exact hθ⟩
  turn {k} wk := by
    simpa only [rotate_mul] using d.turn (wk.right g)

theorem radial (d : Pose r p) (x) : max 1 ‖p x‖ = max 1 ‖x‖ := by
  rcases lt_or_ge 1 ‖x‖ with h | h
  · rw [d.outer_norm h]
  · rw [max_eq_left h, max_eq_left ((d.stays x).mpr h)]

theorem pos (d : Pose r p) : 0 < r := zero_lt_one.trans_le d.one

theorem lips {x y} (d : Pose r p) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖p x - p y‖ ≤ r * ‖x - y‖ := by
  rw [← one_mul r]
  exact lip_of_rig d.pos (d.rig hy)
    (fun _ hz => (d.stays _).mpr (uball hy (inv_le_one_of_one_le₀ d.one) hz))
    ((d.stays x).mpr hx)

theorem iso {x y} (d : Pose 1 p) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖p x - p y‖ = ‖x - y‖ :=
  le_antisymm ((d.lips hx hy).trans_eq (one_mul _)) ((d.back hx hy).trans_eq (one_mul _))

theorem span (d : Pose r p) : Span (te (-1)) p := by
  intro x
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact (d.rig hx).mono
      (ball_subset_ball (width_eq.trans_le (inv_anti₀ d.pos d.upper)))
  · exact d.rig_far hx

theorem here (d : Pose r p) (x) (hx : ‖x‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ r⁻¹} p x 1 :=
  cjet_of_rigOn_ball (inv_pos.mpr d.pos) (d.rig hx) (d.reg.ni.mono (subset_univ _))
    (fun y hy => (d.stays y).mpr (uball hx (inv_le_one_of_one_le₀ d.one) hy))

variable [FarApart]

theorem fee (d : Pose r p) (x) : ‖p x - x‖ ≤ te 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact (um_sub ((d.stays x).mpr hx) hx).trans te_one
  · exact d.drift hx

theorem coarse (d : Pose r p) (x) :
    JetBound {v | ‖v‖ ≤ de (-1)} (p - id) x (de 1) := by
  have h₁ : de (-1) ≤ te (-1) := Real.exp_le_exp.mpr (by separate)
  have h₂ : te 1 ≤ de 1 := Real.exp_le_exp.mpr (by separate)
  exact ((d.span.mono h₁).sub Span.id).jet (Real.exp_pos _)
    (d.reg.ni.sub NearlyInternalOn.id) (fun y => (d.fee y).trans h₂) x

theorem outer_jet (d : Pose r p) {x R} (h : ‖x‖ ≤ R) (le : te 1 ≤ R) :
    JetBound (closedBall 0 R⁻¹) p x R := by
  have one := te_one.trans le
  have wide := (inv_anti₀ (Real.exp_pos _) le).trans_eq width_eq.symm
  refine (cjet_of_rigOn_ball (inv_pos.mpr (zero_lt_one.trans_le one)) (d.span.mono wide x)
    (d.reg.ni.mono (subset_univ _)) ?_).to_closedBall
  exact fun y hy => (le_max_right ..).trans ((d.radial y).trans_le
    (max_le one (uball h ((wide.trans width_le).trans one) hy)))

end Pose

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
