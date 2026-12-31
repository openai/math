module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Collar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ZoomAt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Move

/-!
# Jets for short fronts

This is some bookkeeping for our analysis of the short-time
parametrix. We have low-order estimates, high-order weighted
estimates, differentiability in parameters (through restricted orders),
and in some cases smoothness to all orders. We package all versions
together here to avoid repeating the inductive arguments.

`Hue c k a f x` controls the k-jet at exponent `c.p` and cost a,
and when `c.gloss` holds also records smoothness at x.
`Edge c k f x` sharpens the bounds for derivatives
(so at order one we've budgeted no loss), but doesn't control values.
For example an Edge estimate can be composed on the right into
either kind of estimate without loss.

Here k is a standard integer at the year level. To reduce bookkeeping
we phrase many definitions and lemmas for arbitrary k by implicitly
passing to standard orders.

* Coefficient hypotheses (`Palette`, `Cast`): a possible parameter is
  included in the jets. We look on slabs of arbitrary limited duration.
  We only have to vary this parameter in a tiny neighbourhood (`Glint`).
* For the ray plus transport, the vector field has Edge estimates along
  the trajectory: the pointwise keys are themselves of Edge type and
  stay in a compactum of smoothness. A general ODE lemma then suffices.
  See `Loop`, `flow_edge`, `Cast.evolve`. This is the tameness from the
  opening of Ch4.1, for use in Ch4.2.
* By making subpower estimates valid for arbitrary choice of scale,
  we recover low-order estimates with no losses.
* We also include some Taylor error estimates to be used along lines
  in the space of coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open WJ Filter Set WJ.LC
open scoped ContDiff Topology

structure Tint where
  p : Hy ℝ
  gloss : Prop
  nonneg : Ev (0 ≤ p)

/-- No loss, finite differentiability. -/
def ivory : Tint := ⟨0, False, .of_forall le_rfl⟩

local notation "sm" => Budget.level YY

section
variable [Scale] {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Hue (c : Tint) (k : Hy ℕ) (a : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  through {j : Hy ℕ} : Std YY j → Ev (j ≤ k) → Jet j c.p a f x
  gloss : c.gloss → Ev (ContDiffAt ℝ ∞ f x)

structure Edge (c : Tint) (k : Hy ℕ) (f : Hy (E → F)) (x : Hy E) : Prop where
  center : Hue c k c.p (fun y => f y - f x) x

variable {c d : Tint} {j k : Hy ℕ} {a b : Hy ℝ}
  {f g : Hy (E → F)} {x y : Hy E} {P : Hy (E → Prop)}

namespace Hue

lemma of_jet (h : Jet k c.p a f x)
    (g : c.gloss → Ev (ContDiffAt ℝ ∞ f x)) :
    Hue c k a f x :=
  ⟨fun _ => h.of_le, g⟩

lemma plain (h : Jet k 0 a f x) : Hue ivory k a f x :=
  of_jet h False.elim

lemma jet (h : Hue c k a f x) (s : Std YY k) : Jet k c.p a f x :=
  h.through s (.of_forall le_rfl)

lemma lower (h : Hue c k a f x) (e : Ev (j ≤ k)) : Hue c j a f x :=
  ⟨fun s l => h.through s (filter_all _ => (¡l).trans ¡e), h.gloss⟩

lemma val (h : Hue c k a f x) : ‖f x‖ ≲[sub] hh ^ a :=
  (h.through (.const _) (.of_forall (Nat.zero_le _))).val

lemma cd (h : Hue c k a f x) (s : Std YY k) : Ev (ContDiffAt ℝ k f x) :=
  (h.jet s).cd

lemma point (h : Hue c k a f x) (e : Ev (x = y)) : Hue c k a f y :=
  ⟨fun s l => (h.through s l).congr_point e,
   fun t => filter_all _ => by rw [← ¡e]; exact ¡(h.gloss t)⟩

lemma congr (h : Hue c k a f x) (e : Ev (g =ᶠ[𝓝 x] f)) : Hue c k a g x :=
  ⟨fun s l => (h.through s l).congr e,
   fun t => filter_all _ => (¡(h.gloss t)).congr_of_eventuallyEq ¡e⟩

lemma eq (h : Hue c k a f x) (e : Ev (∀ y, g y = f y)) : Hue c k a g x :=
  h.congr (e.mono fun h => Eventually.of_forall h)

lemma cost (h : Hue c k a f x) (e : Ev (a = b)) : Hue c k b f x :=
  ⟨fun s l => (h.through s l).congr_cost e, h.gloss⟩

protected lemma fderiv (h : Hue c (k + 1) a f x) :
    Hue c k (a - c.p) (fderiv ℝ f) x :=
  ⟨fun s l => (h.through (s.map _) (l.mono fun e => Nat.add_le_add_right e 1)).fderiv,
   fun t => (h.gloss t).mono fun hi => hi.fderiv_right le_rfl⟩

end Hue

namespace Edge

lemma gloss (h : Edge c k f x) (t : c.gloss) : Ev (ContDiffAt ℝ ∞ f x) :=
  (h.center.gloss t).mono fun hi => by
    simpa only [sub_add_cancel] using hi.add (contDiffAt_const (c := f x))

lemma lower (h : Edge c k f x) (e : Ev (j ≤ k)) : Edge c j f x :=
  ⟨h.center.lower e⟩

lemma point (h : Edge c k f x) (e : Ev (x = y)) : Edge c k f y :=
  ⟨(h.center.point e).eq (e.mono fun e _ => by rw [e])⟩

lemma congr (h : Edge c k f x) (e : Ev (g =ᶠ[𝓝 x] f)) : Edge c k g x :=
  ⟨h.center.congr (e.mono fun e => e.sub (Eventually.of_forall fun _ => e.eq_of_nhds))⟩

lemma eq (h : Edge c k f x) (e : Ev (∀ y, g y = f y)) : Edge c k g x :=
  h.congr (e.mono fun h => Eventually.of_forall h)

protected lemma fderiv (h : Edge c (k + 1) f x) : Hue c k 0 (fderiv ℝ f) x :=
  (h.center.fderiv.cost (.of_forall (sub_self _))).eq
    (.of_forall (fun _ => (fderiv_sub_const (f := f) _).symm))

end Edge

variable [Fact Scale.Ok]

namespace Hue

lemma mono (h : Hue c k a f x) (e : Ev (b ≤ a)) : Hue c k b f x :=
  ⟨fun s l => (h.through s l).mono_cost e, h.gloss⟩

lemma const {z : Hy F} (h : ‖z‖ ≲[sub] hh ^ a) : Hue c k a (fun _ => z) x :=
  ⟨fun _ _ => .const h, fun _ => .of_forall contDiffAt_const⟩

lemma const' {z : Hy F} (h : ‖z‖ ≲[sub] 1) : Hue c k 0 (fun _ => z) x :=
  const (by simpa only [Real.rpow_zero])

lemma zero : Hue c k a (fun _ => (0 : F)) x :=
  ⟨fun _ _ => .zero, fun _ => .of_forall contDiffAt_const⟩

lemma neg (h : Hue c k a f x) : Hue c k a (fun y => -f y) x :=
  ⟨fun s l => (h.through s l).neg, fun t => (h.gloss t).mono fun hi => hi.neg⟩

lemma add (h : Hue c k a f x) (h' : Hue c k a g x) :
    Hue c k a (fun y => f y + g y) x :=
  ⟨fun s l => (h.through s l).add (h'.through s l),
   fun t => filter_all _ => (¡(h.gloss t)).add ¡(h'.gloss t)⟩

protected lemma sub (h : Hue c k a f x) (h' : Hue c k a g x) :
    Hue c k a (fun y => f y - g y) x :=
  ⟨fun s l => (h.through s l).sub (h'.through s l),
   fun t => filter_all _ => (¡(h.gloss t)).sub ¡(h'.gloss t)⟩

lemma prod {g : Hy (E → G)} (h : Hue c k a f x) (h' : Hue c k a g x) :
    Hue c k a (fun y => (f y, g y)) x :=
  ⟨fun s l => (h.through s l).prodMk (h'.through s l),
   fun t => filter_all _ => (¡(h.gloss t)).prodMk ¡(h'.gloss t)⟩

lemma clm {L : Hy (F →L[ℝ] G)} (h : Hue c k a f x) (hL : ‖L‖ ≲[sub] 1) :
    Hue c k a (fun y => L (f y)) x :=
  ⟨fun s l => (h.through s l).clm hL,
   fun t => (h.gloss t).mono fun hi => L.contDiff.comp_contDiffAt _ hi⟩

lemma map (m : F →L[ℝ] G) (h : Hue c k a f x) :
    Hue c k a (fun y => m (f y)) x :=
  h.clm (.const _)

lemma fst {f : Hy (E → F × G)} (h : Hue c k a f x) :
    Hue c k a (fun y => (f y).1) x :=
  h.map (.fst ..)

lemma snd {f : Hy (E → F × G)} (h : Hue c k a f x) :
    Hue c k a (fun y => (f y).2) x :=
  h.map (.snd ..)

lemma clm_apply {f : Hy (E → F →L[ℝ] G)}
    (h : Hue c k a f x) (h' : Hue c k b g x) :
    Hue c k (a + b) (fun y => f y (g y)) x :=
  ⟨fun s l => (h.through s l).clm_apply (h'.through s l) s,
   fun t => filter_all _ => (¡(h.gloss t)).clm_apply ¡(h'.gloss t)⟩

lemma bilinear {g : Hy (E → G)} (m : F →L[ℝ] G →L[ℝ] H)
    (h : Hue c k a f x) (h' : Hue c k b g x) :
    Hue c k (a + b) (fun y => m (f y) (g y)) x :=
  (h.map m).clm_apply h'

lemma smul {f : Hy (E → ℝ)} (h : Hue c k a f x) (h' : Hue c k b g x) :
    Hue c k (a + b) (fun y => f y • g y) x :=
  h.bilinear (.lsmul ℝ ℝ) h'

lemma smul' {f : Hy (E → ℝ)} (h : Hue c k 0 f x) (h' : Hue c k a g x) :
    Hue c k a (fun y => f y • g y) x :=
  (h.smul h').cost (.of_forall (zero_add _))

lemma edge (h : Hue c k c.p f x) : Edge c k f x :=
  ⟨h.sub (.const h.val)⟩

lemma comp {g : Hy (F → G)} (h : Hue c k a g (f x)) (h' : Edge c k f x) :
    Hue c k a (fun y => g (f y)) x :=
  ⟨fun s l => (h.through s l).comp_centered (h'.center.through s l) s,
   fun t => filter_all _ => (¡(h.gloss t)).comp x ¡(h'.gloss t)⟩

end Hue

namespace Edge

lemma comp {g : Hy (F → G)} (h : Edge c k g (f x)) (h' : Edge c k f x) :
    Edge c k (fun y => g (f y)) x :=
  ⟨h.center.comp h'⟩

lemma hue (h : Edge c k f x) (v : ‖f x‖ ≲[sub] 1) :
    Hue c k 0 f x :=
  ((h.center.mono c.nonneg).add (.const' v)).eq
    (.of_forall fun _ => (sub_add_cancel ..).symm)

protected lemma id : Edge c k (fun y => y) x :=
  ⟨⟨fun _ _ => .id_sub, fun _ => .of_forall (contDiffAt_id.sub contDiffAt_const)⟩⟩

lemma const {z : Hy F} : Edge c k (fun _ => z) x :=
  ⟨by simp only [sub_self]; exact .zero⟩

lemma neg (h : Edge c k f x) : Edge c k (fun y => -f y) x :=
  ⟨h.center.neg.eq (.of_forall fun _ => by abel)⟩

lemma add (h : Edge c k f x) (h' : Edge c k g x) :
    Edge c k (fun y => f y + g y) x :=
  ⟨(h.center.add h'.center).eq (.of_forall fun _ => by abel)⟩

protected lemma sub (h : Edge c k f x) (h' : Edge c k g x) :
    Edge c k (fun y => f y - g y) x :=
  ⟨(h.center.sub h'.center).eq (.of_forall fun _ => by abel)⟩

lemma prod {g : Hy (E → G)} (h : Edge c k f x) (h' : Edge c k g x) :
    Edge c k (fun y => (f y, g y)) x :=
  ⟨h.center.prod h'.center⟩

lemma clm {L : Hy (F →L[ℝ] G)} (h : Edge c k f x) (hL : ‖L‖ ≲[sub] 1) :
    Edge c k (fun y => L (f y)) x :=
  ⟨(h.center.clm hL).eq (.of_forall fun _ => (map_sub L ..).symm)⟩

lemma map (m : F →L[ℝ] G) (h : Edge c k f x) : Edge c k (fun y => m (f y)) x :=
  h.clm (.const _)

lemma fst {f : Hy (E → F × G)} (h : Edge c k f x) : Edge c k (fun y => (f y).1) x :=
  h.map (.fst ..)

lemma snd {f : Hy (E → F × G)} (h : Edge c k f x) : Edge c k (fun y => (f y).2) x :=
  h.map (.snd ..)

lemma scale {r : Hy ℝ} (h : Edge c k f x) (hr : r ≲[sub] 1) :
    Edge c k (fun y => r • f y) x := by
  have v : ‖r‖ ≲[sub] 1 := hr.abs
  exact ⟨((Hue.const' v).smul' h.center).eq (.of_forall fun _ => (smul_sub ..).symm)⟩

end Edge

/-- As for `comp` but with slightly different elaboration. -/
lemma Hue.pull {g : Hy (F → G)} {z : Hy F} (h : Hue c k a g z) (h' : Edge c k f x)
    (e : Ev (z = f x) := by exact .of_forall rfl) : Hue c k a (fun y => g (f y)) x :=
  (h.point e).comp h'

lemma Edge.pull {g : Hy (F → G)} {z : Hy F} (h : Edge c k g z) (h' : Edge c k f x)
    (e : Ev (z = f x) := by exact .of_forall rfl) : Edge c k (fun y => g (f y)) x :=
  (h.point e).comp h'

/-! ### Improving Edge estimates and zooming -/

def Tint.grow (c : Tint) : Hy ℝ := hh ^ (-c.p)

lemma Tint.one_le_grow (c : Tint) : Ev (1 ≤ c.grow) :=
  filter_all _ => Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    ¡scaleOk.pos (¡scaleOk.lt_one).le (neg_nonpos.mpr ¡c.nonneg)

lemma Tint.grow_pow (c : Tint) (pos : Ev (j ≠ 0)) :
    Ev (max 1 c.grow ^ (j - 1) = hh ^ (c.p - j * c.p)) := by
  filter_upwards [scaleOk.pos, c.one_le_grow, pos] with i hp h hj
  rw [max_eq_right h, Tint.grow, ← Real.rpow_mul_natCast hp.le,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj), Nat.cast_one]
  congr 1
  ring

namespace Edge

lemma zoom_center (h : Edge c k f x) (s : Std YY k) :
    ZoomAt sub k c.grow (fun y => f y - f x) x :=
  .of_iter (h.center.cd s)
    (by simp only [sub_self, norm_zero]; exact .zero)
    (fun _ hj => ((h.center.jet s).iter hj.right).trans (.of_ev_eq
      ((c.grow_pow hj.left).mono fun e => e.symm)))

lemma zoom (h : Edge c k f x) (s : Std YY k) (v : ‖f x‖ ≲[sub] 1) :
    ZoomAt sub k c.grow f x := by
  simpa only [sub_add_cancel] using (h.zoom_center s).add (.const v)

private lemma jet_of_zoom (h : ZoomAt sub k c.grow (fun y => f y - f x) x) :
    Jet k c.p c.p (fun y => f y - f x) x := by
  refine ⟨h.cd, fun j hj => ?_⟩
  by_cases pos : Ev (j = 0)
  · exact Budget.Bound.trans (.of_ev_eq (pos.mono fun e => by
      rw [e, norm_iteratedFDeriv_zero]
      simp only [sub_self, norm_zero])) .zero
  · exact ((h.jet hj).iter (.of_forall le_rfl)).trans
      (.of_ev_eq (c.grow_pow (ev_not.mpr pos)))

lemma of_zoom_center (h : ZoomAt sub k c.grow (fun y => f y - f x) x)
    (g : c.gloss → Ev (ContDiffAt ℝ ∞ f x)) : Edge c k f x :=
  ⟨.of_jet (jet_of_zoom h) (fun t => (g t).mono fun h => h.sub contDiffAt_const)⟩

lemma of_zoom (h : ZoomAt sub k c.grow f x)
    (g : c.gloss → Ev (ContDiffAt ℝ ∞ f x)) : Edge c k f x :=
  of_zoom_center (h.sub (.const h.val)) g

lemma of_smooth (v : Typed 0 0 f x)
    (g : c.gloss → Ev (ContDiffAt ℝ ∞ f x)) : Edge c k f x := by
  refine ⟨⟨fun {j} s _ => ?_, fun t => (g t).mono fun h => h.sub contDiffAt_const⟩⟩
  have h : ZoomAt sub j c.grow f x := .of_jet (by
    simpa only [Real.rpow_zero] using Jet.zero_iff.mp (v j s))
  exact jet_of_zoom (h.sub (.const h.val))

end Edge

lemma Hue.smooth {g : Hy (F → G)}
    (h : Hue c k 0 f x) (v : Typed 0 0 g (f x))
    (g' : c.gloss → Ev (ContDiffAt ℝ ∞ g (f x))) :
    Hue c k 0 (fun y => g (f y)) x :=
  ⟨fun s l => (v _ s).comp (h.through s l) s,
   fun t => filter_all _ => (¡(g' t)).comp _ ¡(h.gloss t)⟩

lemma Edge.post {Q : Hy (F → Prop)} (g : F → G)
    (h : Edge c k f x) (hw : Warm Q (f x))
    (q : Ev (Q (f x))) (m : Ev (∀ z, Q z → ContDiffAt ℝ ∞ g z)) :
    Edge c k (fun y => g (f y)) x :=
  (of_smooth (hw.typed (.const g) m)
    (fun _ => filter_all _ => (¡m) _ ¡q)).comp h

lemma Hue.post {Q : Hy (F → Prop)} (g : F → G)
    (h : Hue c k 0 f x) (hw : Warm Q (f x))
    (q : Ev (Q (f x))) (m : Ev (∀ z, Q z → ContDiffAt ℝ ∞ g z)) :
    Hue c k 0 (fun y => g (f y)) x :=
  h.smooth (hw.typed (.const g) m) (fun _ => filter_all _ => (¡m) _ ¡q)

/-! ### Derivatives and integrals -/

omit [Fact Scale.Ok] in
lemma Hue.one (h : Hue c (k + 1) a f x) : Ev (ContDiffAt ℝ 1 f x) := by
  simpa only [Nat.cast_one] using
    (h.through (.const 1) (.of_forall (Nat.succ_pos _))).cd

lemma Hue.dright {f : Hy (E × F → G)} {x : Hy (E × F)}
    (h : Hue c (k + 1) a f x) :
    Hue c k (a - c.p) (fun z => fderiv ℝ (fun y => f (z.1, y)) z.2) x := by
  let m : (E × F →L[ℝ] G) →L[ℝ] (F →L[ℝ] G) :=
    (ContinuousLinearMap.inr ℝ E F).precomp G
  refine (h.fderiv.map m).congr (h.one.mono fun hi =>
    (hi.eventually (by simp)).mono fun z hz => ?_)
  exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun y => (z.1, y)) z.2 ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).fderiv

lemma Edge.dright {f : Hy (E × F → G)} {x : Hy (E × F)}
    (h : Edge c (k + 1) f x) :
    Hue c k 0 (fun z => fderiv ℝ (fun y => f (z.1, y)) z.2) x :=
  (h.center.dright.cost (.of_forall (sub_self _))).eq
    (.of_forall fun z => (fderiv_sub_const (f := fun y => f (z.1, y)) _).symm)

open MeasureTheory in
lemma Hue.integral {f : Hy (E → ℝ → F)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) →
      Hue c k a (fun z => f z.1 z.2) (x,t)) :
    Hue c k a (fun y => ∫ t in (0:ℝ)..1, f y t) x := by
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine ⟨fun {j} s l => Jet.of_zoom ?_, fun g => ?_⟩
  · refine (JetAt.setIntegral_compact'
      (f := fun y t => f (x + hh ^ c.p • y) t)
      (.of_forall (by intro; exact isCompact_Icc)) ?_ ?_).mono
        (show hh ^ a * volume.real (Icc (0:ℝ) 1) ≲[sub] hh ^ a by simp; exact .rfl)
    · intro t ht
      apply ((h t ht).through s l).cd.mono
      intro i hi
      refine ContDiffAt.comp (f := fun z : E × ℝ => (x + hh ^ c.p • z.1, z.2))
        (g := fun z => f z.1 z.2) _ ?_
        ((contDiffAt_const.add (contDiffAt_fst.const_smul _)).prodMk contDiffAt_snd)
      simpa only [smul_zero, add_zero]
    · intro t ht
      have ha : Hue c k a (fun y => f y t) x :=
        (h t ht).pull (.prod .id .const)
      exact (ha.through s l).zoom
  · have hc : Ev (∀ t ∈ Icc (0:ℝ) 1,
        ContDiffAt ℝ ∞ (fun z => f z.1 z.2) (x,t)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht => (h t ht).gloss g
    exact hc.mono fun hi => contDiffAt_setIntegral_compact isCompact_Icc hi (by simp)

lemma Hue.sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {f : Hy (I → E → F)}
    (h : ∀ i : Hy I, Ev (i ∈ s) → Hue c k a (f i) x)
    (v : ↑s.card ≲[sub] 1) : Hue c k a (fun z => ∑ i ∈ s, f i z) x := by
  refine ⟨fun s' l => (Jet.sum (b := 0) (fun i hi => (h i hi).through s' l)
    (by simpa only [Real.rpow_zero])).congr_cost (.of_forall (add_zero _)), fun g => ?_⟩
  have hc : Ev (∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).gloss g
  exact hc.mono fun hi => ContDiffAt.sum hi

end

/-! ### Low-order limits -/

lemma ensure_scale {P : Prop} (h : ∀ [Scale] [Fact Scale.Ok], P) : P := by
  obtain ⟨x,hx⟩ := (sm).proper
  let : Scale := ⟨|x|⁻¹⟩
  have e : Ev (hh = |x|⁻¹) := .of_forall rfl
  have ok : Scale.Ok := huge_iff.mpr (by ugrow [e,hx])
  have := ok.fact
  exact h

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {x : Hy E} {k : Hy ℕ}

lemma low_jet (h : ∀ [Scale] [Fact Scale.Ok], Hue ivory k 0 f x) (s : Std YY k) :
    JetAt sm k 1 f x := by
  refine ⟨ensure_scale fun [_] [_] => h.cd s, lim_of_arbitrary fun [_] ok => ?_⟩
  have := ok.fact
  simpa only [Real.rpow_zero] using (Jet.zero_iff.mp (h.jet s)).bound

lemma Hue.of_low [Scale] (h : JetAt sm k 1 f x) : Hue ivory k 0 f x :=
  .plain (Jet.zero_iff.mpr (by simpa only [Real.rpow_zero] using h.mono_budget level_le_sub))

lemma low_derivative (h : ∀ [Scale] [Fact Scale.Ok], Edge ivory 1 f x) :
    Ev (DifferentiableAt ℝ f x) ∧ ‖fderiv ℝ f x‖ ≲[sm] 1 := by
  have a := low_jet (fun [_] [_] => h.center) (.const _)
  constructor
  · apply a.cd.mono
    intro i hi
    simpa only [sub_add_cancel] using
      (hi.differentiableAt (by simp)).fun_add (differentiableAt_const (f x))
  · simpa only [fderiv_sub_const] using (a.fderiv (k := 0)).val

end

/-! ### Some bookkeeping for points -/

def Soon (s t : Hy ℝ) : Prop := t - s ≲[sm] 1

lemma Soon.refl {t : Hy ℝ} : Soon t t := by
  simp only [Soon, sub_self]; exact .zero

lemma Soon.symm {s t : Hy ℝ} (h : Soon s t) : Soon t s := by
  simpa only [Soon, neg_sub] using h.neg

lemma Soon.trans {s t u : Hy ℝ} (h : Soon s t) (h' : Soon t u) : Soon s u :=
  triangle h h'

section
variable [Scale] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A change strictly tiny even at the subpower budget. -/
def Glint (x y : Hy E) : Prop := ‖y-x‖ ≺[sub] 1

namespace Glint
variable {x y z : Hy E}

lemma refl : Glint x x := by
  simp only [Glint, sub_self, norm_zero]; ugrow []

lemma trans (h : Glint x y) (h' : Glint y z) : Glint x z := by
  unfold Glint at *
  vgrow [h,h',show Ev (z - y + (y - x) = z - x) from .of_forall (sub_add_sub_cancel ..)]

lemma fst {x y : Hy (E × F)} (h : Glint x y) : Glint x.1 y.1 :=
  (vbTiny h).1

lemma snd {x y : Hy (E × F)} (h : Glint x y) : Glint x.2 y.2 :=
  (vbTiny h).2

lemma tiny (h : Glint x y) : ‖y-x‖ ≺[sm] 1 :=
  fun a => h (a.mono level_le_sub)

lemma soon {s t : Hy ℝ} (h : Glint s t) : Soon s t := by
  unfold Soon; ugrow [h.tiny]

lemma warm (h : Glint x y) (a : ‖x‖ ≐[sm] 1) : ‖y‖ ≐[sm] 1 := by
  vgrow! [h.tiny,a]

lemma eventually {P : Hy (E → Prop)}
    (h : ∀ y : Hy E, Glint x y → Ev (P y)) : Ev (∀ᶠ y in 𝓝 x, P y) :=
  locally sub h

end Glint
end

/-! ## Coefficient families -/

section
variable [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficient estimates at one point in the parameter family. -/
structure Palette (c : Tint) (k : Hy ℕ)
    (L : Hy (E → Coeff)) (θ : Hy E) (z : Hy (V 4)) : Prop where
  first : First (L θ) z
  lc : Edge c k (fun w => L w.1 w.2) (θ,z)
  d : Edge c k (fun w => fderiv ℝ (fun z => (L w.1 z).a) w.2) (θ,z)

/-- Coefficient estimates on a slab. -/
structure Cast (c : Tint) (k : Hy ℕ)
    (L : Hy (E → Coeff)) (θ : Hy E) (o : Hy ℝ) : Prop where
  std : Std YY k
  pos : Ev (1 ≤ k)
  palette {θ' : Hy E} {z : Hy (V 4)} :
    Glint θ θ' → Soon o (z 0) → Palette c k L θ' z

variable {L : Hy (E → Coeff)} {θ θ' : Hy E}
  {c : Tint} {k : Hy ℕ} {z : Hy (V 4)} {o s : Hy ℝ}

lemma Cast.shift (h : Cast c k L θ o) (e : Soon o s) : Cast c k L θ s where
  std := h.std
  pos := h.pos
  palette a b := h.palette a (e.trans b)

lemma Cast.move (h : Cast c k L θ o) (e : Glint θ θ') : Cast c k L θ' o where
  std := h.std
  pos := h.pos
  palette a := h.palette (e.trans a)

lemma Cast.deck (h : Cast c k L θ o) : Deck (L θ) o :=
  fun _ e => (h.palette .refl e).first

lemma Cast.tx (h : Cast c k L θ s) {x : Hy (V 3)} :
    Palette c k L θ (tx s x) :=
  h.palette .refl (by simpa using (Soon.refl (t := s)))

variable [Fact Scale.Ok]

lemma Palette.ivory_plain (h : First (L θ) z)
    (a : Hue ivory (k + 1) 0 (fun w => L w.1 w.2) (θ,z)) :
    Palette ivory k L θ z where
  first := h
  lc := (a.lower (.of_forall (Nat.le_succ _))).edge
  d := (a.fst.dright.cost (.of_forall (sub_zero _))).edge

lemma First.palette {l : Hy Coeff} (h : First l z) :
    Palette ivory 6 (fun _ => l) θ z := by
  refine Palette.ivory_plain h ?_
  exact (Hue.of_low h.low).pull Edge.id.snd

lemma Deck.cast {l : Hy Coeff} (h : Deck l o) :
    Cast ivory 6 (fun _ => l) θ o where
  std := .const _
  pos := .of_forall (by intro; decide)
  palette _ hz := (h _ hz).palette

lemma Palette.raw (h : Palette c k L θ z) :
    Hue c k 0 (fun w => L w.1 w.2) (θ,z) :=
  h.lc.hue (h.first.low.val.mono level_le_sub)

lemma Palette.key' (h : Palette c k L θ z) (p : Hy (V 3)) :
    Edge c k (fun w => key (L w.1) w.2.1 w.2.2) (θ,z,p) := by
  let a : Edge c k (fun w => (w.1,w.2.1)) (θ,z,p) :=
    .prod Edge.id.fst Edge.id.snd.fst
  exact ((h.lc.pull a).fst.prod Edge.id.snd.snd).prod
    ((h.d.pull a).prod (h.lc.pull a).snd.fst)

end

lemma First.core_nice {l : Hy Coeff} {z : Hy (V 4)} {p : Hy (V 3)}
    (h : First l z) (hp : ‖p‖ ≐[sm] 1) : Ev ((core l z p).Nice) :=
  filter_all _ => ⟨¡h.good, ¡(norm_ne hp)⟩

section
variable [Scale] [Fact Scale.Ok] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Hy (E → Coeff)} {θ : Hy E} {s : Hy ℝ} {e : Hy Phase} {c : Tint} {k : Hy ℕ}

lemma Edge.tx {f : Hy (E → ℝ)} {g : Hy (E → V 3)}
    (h : Edge c k f θ) (g' : Edge c k g θ) :
    Edge c k (fun y => tx (f y) (g y)) θ :=
  (h.prod g').map (txCLE 3).toContinuousLinearMap

lemma Palette.core' (h : Palette c k L θ (tx s e.1)) :
    Edge c k (fun w => core (L w.1) (tx w.2.1 w.2.2.1) w.2.2.2) (θ,s,e) :=
  (h.key' e.2).fst.pull (.prod Edge.id.fst
    (.prod (.tx Edge.id.snd.fst Edge.id.snd.snd.fst) Edge.id.snd.snd.snd))

lemma Palette.speed' (h : Palette c k L θ (tx s e.1)) (he : ‖e.2‖ ≐[sm] 1) :
    Edge c k (fun w => speed (L w.1) w.2.1 w.2.2) (θ,s,e) := by
  simp only [speed_core]
  exact h.core'.post _ (h.first.warm_core he) (h.first.core_nice he)
    (.of_forall fun _ h => h.cd_spd)

lemma Palette.cov' (h : Palette c k L θ (tx s e.1)) (he : ‖e.2‖ ≐[sm] 1) :
    Edge c k (fun w => cov (met (L w.1)) w.2.1 w.2.2) (θ,s,e) := by
  have a := (h.core' (e := e)).post Core.cv (h.first.warm_core he) (h.first.core_nice he)
    (.of_forall fun _ h => h.cd_cv)
  unfold Core.cv at a
  exact a

end

/-! ## ODEs for ray and transport -/

/-- State for a joint ODE. -/
abbrev State := Phase × Matrix SymIx SymIx ℝ

namespace Loop

/-- Initial state of the ray plus transport. -/
def start (e : Phase) : State := (e,1)

abbrev Input := ℝ × FrameKey × Matrix SymIx SymIx ℝ

/-- Right hand side (factored out to expose smoothness). -/
def engine (p : Input) : State :=
  p.1 • (p.2.1.drive, p.2.1.fee * p.2.2)

/-- Unit-time parametrization. -/
def line (s t u : ℝ) := s + u * (t-s)

def rhs (l : Coeff) (s t u : ℝ) (x : State) :=
  engine (t-s, key l (tx (line s t u) x.1.1) x.1.2, x.2)

def atEnd (l : Coeff) (s t : ℝ) (e : Phase) : State :=
  (ray (met l) s e t, transportHalf l s e t)

lemma engine_cd {p : Input} (h : p.2.1.1.Nice) :
    ContDiffAt ℝ ∞ engine p :=
  have d : ContDiffAt ℝ ∞ (fun x : Input => x.2.1) p := contDiffAt_snd.fst
  have a := (FrameKey.cd_drive h).comp (f := fun x : Input => x.2.1) p d
  have b := (FrameKey.cd_fee h).comp (f := fun x : Input => x.2.1) p d
  contDiffAt_fst.smul (a.prodMk
    ((mulR.contDiff.comp_contDiffAt _ b).clm_apply contDiffAt_snd.snd))

lemma line_zero (s t : ℝ) : line s t 0 = s := by simp [line]
lemma line_one (s t : ℝ) : line s t 1 = t := by simp [line]

lemma line_mem {s t u : ℝ} (h : u ∈ Icc (0:ℝ) 1) : line s t u ∈ uIcc s t := by
  have a := (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
    (sub_nonneg.mpr h.2) h.1 (sub_add_cancel ..)
  rw [smul_eq_mul, smul_eq_mul] at a
  rwa [line, show s + u * (t - s) = (1 - u) * s + u * t by ring]

lemma line_deriv (s t u : ℝ) : HasDerivAt (line s t) (t - s) u := by
  have a := (((hasDerivAt_id' u).mul_const (t-s)).const_add s)
  rw [one_mul] at a
  exact a

def scene (l : Coeff) (s t : ℝ) (e : Phase) (u : ℝ) : State :=
  atEnd l s (line s t u) e

lemma scene_zero (l : Coeff) (s t : ℝ) (e : Phase) : scene l s t e 0 = start e := by
  simp [scene, atEnd, start, line_zero, transportHalf_self]

lemma scene_one (l : Coeff) (s t : ℝ) (e : Phase) : scene l s t e 1 = atEnd l s t e := by
  rw [scene,line_one]

variable {l : Hy Coeff} {s t u : Hy ℝ} {e : Hy Phase} {x : Hy State}

lemma soon (d : Soon s t) (hu : Ev (u ∈ Icc (0:ℝ) 1)) : Soon s (line s t u) :=
  between d (hu.mono fun h => line_mem h)

lemma solution (h : Deck l s) (d : Soon s t) (he : Ev (e.2 ≠ 0)) :
    Ev (∀ u ∈ Icc (0:ℝ) 1,
      HasDerivAt (scene l s t e) (rhs l s t u (scene l s t e u)) u) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  have D := soon d hu
  let τ : Hy ℝ := line s t u
  let f : Hy Phase := ray (met l) s e τ
  have a : Ev ((key l (tx τ f.1) f.2).drive = field (met l) (τ,f)) :=
    (h.tx_at D).drive (h.freq_ne he D)
  filter_upwards [a, h.along_ev he D] with i a b
  change HasDerivAt _ ((t-s) • ((key l (tx τ f.1) f.2).drive,
    (key l (tx τ f.1) f.2).fee * transportHalf l s e τ)) _
  rw [a,key_fee]
  exact (b.self_of_nhds.lives.deriv.prodMk (Along.deriv b)).scomp (h := line s t) u (line_deriv ..)

structure Ready (x : Hy State) : Prop where
  nonzero : ‖x.1.2‖ ≐[sm] 1
  bound : ‖x.2‖ ≲[sm] 1

lemma ready (h : Deck l s) (d : Soon s t) (he : ‖e.2‖ ≐[sm] 1)
    (hu : Ev (u ∈ Icc (0:ℝ) 1)) : Ready (scene l s t e u) :=
  have D := soon d hu
  have a := h.freq (norm_ne he) D
  ⟨⟨a.1.trans he.1, he.2.trans a.2⟩, h.transport (norm_ne he) D⟩

def input (l : Coeff) (s t u : ℝ) (x : State) : Input :=
  (t-s, key l (tx (line s t u) x.1.1) x.1.2, x.2)

lemma input_warm (d : Soon s t) (h : First l (tx (line s t u) x.1.1)) (hx : Ready x) :
    Warm (fun p : Input => p.2.1.1.Nice) (input l s t u x) ∧
    Ev ((input l s t u x).2.1.1.Nice) :=
  have a := (Warm.of_lim d.abs).prodMk ((h.warm_key hx.nonzero).prodMk (Warm.of_lim hx.bound))
  ⟨a.mono (.of_forall fun _ h => h.2.1), h.core_nice hx.nonzero⟩

lemma rhs_lim (d : Soon s t) (h : First l (tx (line s t u) x.1.1)) (hx : Ready x) :
    ‖rhs l s t u x‖ ≲[sm] 1 :=
  (input_warm d h hx).1.limited (.const engine)
    (.of_forall fun _ h => (engine_cd h).continuousAt)

section
variable [Scale] [Fact Scale.Ok] {c : Tint} {k : Hy ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Hy (E → Coeff)} {θ : Hy E}

lemma line_edge (d : Soon s t) (hu : u ≲[sm] 1) :
    Edge c k (fun v => line v.1 v.2.1 v.2.2) (s,t,u) :=
  have a : Edge c k (fun v => v) (s,t,u) := .id
  a.fst.add
    ((a.snd.snd.prod (a.snd.fst.sub a.fst)).post
      (fun w => w.1 * w.2) (Warm.of_lim (vbPair hu.abs d.abs))
      (.of_forall trivial) (.of_forall fun _ _ => contDiffAt_fst.mul contDiffAt_snd))

lemma rhs_edge (d : Soon s t) (hu : u ≲[sm] 1)
    (h : Palette c k L θ (tx (line s t u) x.1.1)) (hx : Ready x) :
    Edge c k (fun w => rhs (L w.1) w.2.1.1 w.2.1.2.1 w.2.1.2.2 w.2.2) (θ,(s,t,u),x) := by
  have a : Edge c k (fun w => w) (θ,(s,t,u),x) := .id
  have p := (h.key' x.1.2).pull (a.fst.prod
    ((((line_edge d hu).pull a.snd.fst).tx a.snd.snd.fst.fst).prod a.snd.snd.fst.snd))
  obtain ⟨w,m⟩ := input_warm d h.first hx
  exact ((a.snd.fst.snd.fst.sub a.snd.fst.fst).prod (p.prod a.snd.snd.snd)).post
    engine w m (.of_forall fun _ h => engine_cd h)

end

lemma rhs_low (d : Soon s t) (hu : u ≲[sm] 1)
    (h : First l (tx (line s t u) x.1.1)) (hx : Ready x) :
    JetAt sm 1 1 (fun w => rhs l s t w.1 w.2) (u,x) := by
  refine low_jet (fun [_] [_] => ?_) (.const _)
  have a := (rhs_edge d hu (h.palette (θ := (0 : Hy ℝ))) hx).lower
    (show Ev (1 ≤ (6 : ℕ)) from .of_forall (by intro; decide))
  exact (a.hue ((rhs_lim d h hx).mono level_le_sub)).pull
    (.prod .const (.prod (.prod .const (.prod .const Edge.id.fst)) Edge.id.snd))

lemma rhs_deriv (d : Soon s t) (hu : u ≲[sm] 1)
    (h : First l (tx (line s t u) x.1.1)) (hx : Ready x) :
    ‖fderiv ℝ (rhs l s t u) x‖ ≲[sm] 1 := by
  refine lim_of_arbitrary fun [_] ok => ?_
  have := ok.fact
  simpa only [ivory, sub_zero, Real.rpow_zero] using
    (Hue.of_low (rhs_low d hu h hx)).dright.val

attribute [irreducible] engine rhs

end Loop

/-- Generic theorem for solutions of ODEs depending on parameters. -/
lemma flow_edge {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Scale] [Fact Scale.Ok] {c : Tint} {k : Hy ℕ}
    {X : Hy (E → ℝ → F)} {f : Hy (E × ℝ × F → F)} {i : Hy (E → F)} {a : Hy E} :
    Std YY k → Ev (1 ≤ k) →
    Ev (∀ᶠ θ in 𝓝 a, X θ 0 = i θ ∧ ∀ u ∈ Icc (0:ℝ) 1,
      HasDerivAt (X θ) (f (θ,u,X θ u)) u) →
    Edge c k i a →
    (∀ u : Hy ℝ, Ev (u ∈ Icc (0:ℝ) 1) →
      Edge c k f (a,u,X a u) ∧
      ‖f (a,u,X a u)‖ ≲[sm] 1 ∧
      ‖fderiv ℝ (fun y => f (a,u,y)) (X a u)‖ ≲[sm] 1) →
    Edge c k (fun θ => X θ 1) a := by
  intro s p hx hi hf
  apply Edge.of_zoom_center
  · exact Move.zoom_param p (sub_powers s) hx (fun u hu =>
      (hf u hu).1.zoom s ((hf u hu).2.1.mono level_le_sub)) (hi.zoom_center s)
      (fun u hu => (lim_exp (hf u hu).2.2).mono level_le_sub)
  · intro g
    have d : Ev (∀ u ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (a,u,X a u)) :=
      ev_forall.mpr fun u => ev_imp.mpr fun hu => (hf u hu).1.gloss g
    exact filter_all _ => Move.contDiffAt_param ¡hx ¡d ¡(hi.gloss g)

lemma unitLim {u : Hy ℝ} (h : Ev (u ∈ Icc (0:ℝ) 1)) : u ≲[sm] 1 :=
  .of_le (h.mono fun h => h.1) (h.mono fun h => h.2)

section

namespace Cast
open Loop

variable [Scale] [Fact Scale.Ok] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {c : Tint} {k : Hy ℕ}
  {L : Hy (E → Coeff)} {θ : Hy E} {s t : Hy ℝ} {e : Hy Phase}

lemma evolve (h : Cast c k L θ s) (d : Soon s t) (he : ‖e.2‖ ≐[sm] 1) :
    Edge c k (fun w => atEnd (L w.1) w.2.1 w.2.2.1 w.2.2.2) (θ,s,t,e) := by
  simp only [← scene_one]
  refine flow_edge (E := E × ℝ × ℝ × Phase) (F := State)
    (X := fun w => scene (L w.1) w.2.1 w.2.2.1 w.2.2.2)
    (f := fun w => rhs (L w.1.1) w.1.2.1 w.1.2.2.1 w.2.1 w.2.2)
    (i := fun w => start w.2.2.2)
    h.std h.pos ?_ ?_ ?_
  · apply Glint.eventually
    intro y hy
    exact Ev.and (.of_forall (scene_zero ..))
      (solution ((h.move hy.fst).shift hy.snd.fst.soon).deck
        ((hy.snd.fst.soon.symm.trans d).trans hy.snd.snd.fst.soon)
        (norm_ne (hy.snd.snd.snd.snd.warm he)))
  · unfold start; exact .prod Edge.id.snd.snd.snd .const
  · intro u hu
    have p := ready h.deck d (e := e) he hu
    have m := h.shift (soon d hu)
    let x : Hy State := scene (L θ) s t e u
    exact ⟨(rhs_edge (x := x) d (unitLim hu) m.tx p).pull
      (.prod Edge.id.fst.fst
        (.prod (.prod Edge.id.fst.snd.fst (.prod Edge.id.fst.snd.snd.fst Edge.id.snd.fst))
          Edge.id.snd.snd)),
      rhs_lim (x := x) d m.deck.tx_now p,
      rhs_deriv (x := x) (l := L θ) (s := s) (t := t) (u := u) d (unitLim hu) m.deck.tx_now p⟩

lemma ray_edge (h : Cast c k L θ s) (d : Soon s t) (he : ‖e.2‖ ≐[sm] 1) :
    Edge c k (fun w => ray (met (L w.1)) w.2.1 w.2.2.2 w.2.2.1) (θ,s,t,e) :=
  (h.evolve d he).fst

lemma half_edge (h : Cast c k L θ s) (d : Soon s t) (he : ‖e.2‖ ≐[sm] 1) :
    Edge c k (fun w => transportHalf (L w.1) w.2.1 w.2.2.2 w.2.2.1) (θ,s,t,e) :=
  (h.evolve d he).snd

lemma amp_edge (h : Cast c k L θ s) (d : Soon s t) (he : ‖e.2‖ ≐[sm] 1) :
    Edge c k (fun w => transport0 (L w.1) w.2.1 w.2.2.2 w.2.2.1) (θ,s,t,e) := by
  let r : Hy Phase := ray (met (L θ)) s e t
  have hr : ‖r.2‖ ≐[sm] 1 :=
    have a := h.deck.freq (e := e) (norm_ne he) d
    ⟨a.1.trans he.1, he.2.trans a.2⟩
  have ht := h.shift d
  have w₁ := h.deck.tx_now.speed_unit (e := e) he
  have w₂ := ht.deck.tx_now.speed_unit (e := r) hr
  have w₃ := Warm.of_lim (h.deck.transport (e := e) (norm_ne he) d)
  have a : Edge c k (fun w => w) (θ,s,t,e) := .id
  have m₁ := (h.tx.speed' (e := e) he).pull (a.fst.prod (a.snd.fst.prod a.snd.snd.snd))
  have m₂ := (ht.tx.speed' (e := r) hr).pull (a.fst.prod
    (a.snd.snd.fst.prod (h.ray_edge (e := e) d he)))
  unfold transport0
  refine (m₁.prod (m₂.prod (h.half_edge (e := e) d he))).post
    (fun p => √(p.1 / p.2.1) • p.2.2) (w₁.prodMk (w₂.prodMk w₃)) ?_ ?_
  · exact (w₁.of_isOpen (.const _) (.of_forall isOpen_Ioi)).and
      ((w₂.of_isOpen (.const _) (.of_forall isOpen_Ioi)).and (.of_forall trivial))
  · exact .of_forall fun _ p =>
      ((contDiffAt_fst.div contDiffAt_snd.fst p.2.1.ne').sqrt (div_pos p.1 p.2.1).ne').smul
        contDiffAt_snd.snd

end Cast

lemma mild {l : Hy Coeff} : Mild l where
  ray {s t e} h d he := by
    apply low_derivative
    intro _ _
    unfold push
    exact (((h.cast (θ := (0 : Hy ℝ))).ray_edge (e := e) d he).lower
      (.of_forall (by intro; decide))).pull (f := fun w => (0,w)) (.prod .const .id)
  cov {s t e} h _ he := by
    apply low_derivative
    intro _ _
    unfold pushCov
    have a : Edge ivory 1 (fun w => w) (s,t,e) := .id
    have b := (h.cast (θ := (0 : Hy ℝ))).tx.cov' (e := e) he
    have c := (b.lower (show Ev (1 ≤ (6 : ℕ)) from .of_forall (by intro; decide))).pull
      (.prod (Edge.const (z := (0 : Hy ℝ))) (a.fst.prod a.snd.snd))
    exact c

end

/-! ## Obtaining an edge estimate from a higher-order type

The low jets are separately controlled, as above.
-/

section
variable [Scale] [Fact Scale.Ok] {c : Tint} {k : Hy ℕ} {p : Hy ℝ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Edge.improve {f : Hy (E → F)} {x : Hy E}
    (lo : Jet 1 0 0 f x)
    (hi : Typed p (-p) f x)
    (g : c.gloss → Ev (ContDiffAt ℝ ∞ f x))
    (small : Ev (0 ≤ p ∧ 4 * p ≤ c.p)) :
    Edge c k f x := by
  refine ⟨⟨fun {j} s _ => ?_, fun t => (g t).mono fun hi => hi.sub contDiffAt_const⟩⟩
  have zoom : ZoomAt sub j c.grow f x := by
    apply ZoomAt.of_iter (hi j s).cd
    · simpa only [Real.rpow_zero] using lo.val
    intro i e
    have h : ‖iteratedFDeriv ℝ i f x‖ ≲[sub] hh ^ (c.p - i * c.p) := by
      by_cases h : Ev (i ≤ 1)
      · apply (lo.iter h).trans
        apply scaleOk.rpow_le
        filter_upwards [e.left,h] with _ pos le
        simp only [show i = 1 by omega, Nat.cast_one, one_mul, sub_self, le_refl]
      · apply ((hi j s).iter e.right).trans
        apply scaleOk.rpow_le
        filter_upwards [ev_not.mpr h, small] with _ h small
        have d : 2 ≤ (i : ℝ) := by exact_mod_cast Nat.not_le.mp h
        nlinarith only [d, small.1, small.2]
    exact h.trans (.of_ev_eq ((c.grow_pow e.left).mono fun h => h.symm))
  exact jet_of_zoom (zoom.sub (.const zoom.val))

lemma Palette.fixed {l : Hy Coeff} {θ : Hy E} {z : Hy (V 4)}
    (h : First l z) (hi : Typed p 0 l z) (g : Ev (ContDiffAt ℝ ∞ l z))
    (small : Ev (0 ≤ p ∧ 4 * p ≤ c.p)) :
    Palette c k (fun _ => l) θ z := by
  have low : Jet 7 0 0 l z := (Hue.of_low h.low).jet (.const _)
  have a : Edge c k l z := .improve (low.of_le (.of_forall (by intro; decide)))
    (fun i s => (hi i s).mono_cost (small.left.mono fun p => neg_nonpos.mpr p))
    (fun _ => g) small
  have b : Edge c k (fderiv ℝ (fun z => (l z).a)) z :=
    .improve
      (((low.fst.fderiv (k := 6)).of_le (.of_forall (by intro; decide))).congr_cost
        (.of_forall (sub_zero _)))
      (by simpa only [zero_sub] using hi.fst.fderiv)
      (fun _ => g.mono fun g => g.fst.fderiv_right le_rfl)
      small
  have m : Edge c k (fun w => w.2) (θ,z) := Edge.id.snd
  exact ⟨h, a.pull m, b.pull m⟩

end

/-! ## Parameter differences

We use the fundamental theorem of calculus for estimates of the
difference and of the remainder after the linear term. The parameter
moves by a small amount; composing with this line segment doesn't
lose derivatives.
-/

def prime {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E → F) (w : ℝ × E) : F :=
  deriv (fun r => f (r,w.2)) w.1

section
variable [Scale] [Fact Scale.Ok]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : Hy ℕ} {a b : Hy ℝ} {x : Hy E}
  {f : Hy (ℝ × E → F)} {σ r : Hy ℝ}

lemma Hue.prime' (h : Hue ivory (k+1) a f (r,x)) : Hue ivory k a (prime f) (r,x) := by
  have d : Hue ivory (k+1) a (fun z => f (z.2,z.1)) (x,r) :=
    h.pull (.prod Edge.id.snd Edge.id.fst)
  let m := (ContinuousLinearMap.apply ℝ F) (1 : ℝ)
  have p := (d.dright.map m).cost (.of_forall (sub_zero _))
  exact p.pull (f := fun z : ℝ × E => (z.2,z.1)) (.prod Edge.id.snd Edge.id.fst)

omit [Fact Scale.Ok] in
lemma Hue.prime_has (h : Hue ivory (k+1) a f (r,x)) (u : Hy ℝ)
    (e : Ev (r = σ*u)) :
    Ev (∀ᶠ z in 𝓝 (x,u), HasDerivAt (fun t => f (σ*t,z.1)) (σ • prime f (σ*z.2,z.1)) z.2) := by
  filter_upwards [h.one,e] with i d e
  rw [e] at d
  have t : Tendsto (fun z => (σ*z.2,z.1)) (𝓝 (x,u)) (𝓝 (σ*u,x)) :=
    ((continuous_const.mul continuous_snd).prodMk continuous_fst).tendsto _
  filter_upwards [t.eventually (d.eventually (by simp))] with z dz
  have hz : DifferentiableAt ℝ (fun t => f (t,z.1)) (σ*z.2) :=
    (dz.differentiableAt (by simp)).comp (f := fun t => (t,z.1)) _
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hs : HasDerivAt (fun t => σ*t) σ z.2 := by
    simpa only [mul_one] using (hasDerivAt_id' z.2).const_mul σ
  exact hz.hasDerivAt.scomp (h := fun t => σ*t) z.2 hs

variable [CompleteSpace F]

lemma Hue.boundary {c : Tint} (g d : Hy (E → ℝ → F))
    (h : ∀ u : Hy ℝ, Ev (u ∈ Icc (0:ℝ) 1) →
      Hue c k a (fun z => d z.1 z.2) (x,u) ∧
      Ev (∀ᶠ z in 𝓝 (x,u), HasDerivAt (g z.1) (d z.1 z.2) z.2)) :
    Hue c k a (fun y => g y 1 - g y 0) x := by
  refine (integral (f := d) (fun u hu => (h u hu).1)).congr ?_
  have m : Ev (∀ u ∈ uIcc (0:ℝ) 1, ∀ᶠ z in 𝓝 (x,u),
      HasDerivAt (g z.1) (d z.1 z.2) z.2 ∧ ContinuousAt (d z.1) z.2) := by
    rw [uIcc_of_le zero_le_one]
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨v,w⟩ := h u hu
    filter_upwards [(v.through (.const _) (.of_forall (Nat.zero_le _))).cd, w] with i v w
    filter_upwards [w,v.eventually (by simp)] with z h d
    exact ⟨h, d.continuousAt.comp (f := fun t => (z.1,t)) (continuousAt_const.prodMk continuousAt_id)⟩
  filter_upwards [m] with i m
  filter_upwards [isCompact_uIcc.eventually_forall_of_forall_eventually
    (P := fun y u => HasDerivAt (g y) (d y u) u ∧ ContinuousAt (d y) u) m] with y hy
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => (hy u hu).1)
    (ContinuousOn.intervalIntegrable fun u hu => (hy u hu).2.continuousWithinAt)).symm

lemma Hue.difference (v : σ ≲[sub] 1) (p : σ ≲[sub] hh ^ b)
    (h : ∀ u : Hy ℝ, Ev (u ∈ Icc (0:ℝ) 1) →
      Hue ivory (k+1) a f (σ*u,x)) :
    Hue ivory k (b+a) (fun y => f (σ,y) - f (0,y)) x := by
  suffices Hue ivory k (b+a) (fun y => f (σ*1,y) - f (σ*0,y)) x by simpa
  refine boundary (fun y t => f (σ*t,y)) (fun y t => σ • prime f (σ*t,y)) ?_
  intro u hu
  have e : Edge ivory k (fun z => z) (x,u) := .id
  have v' : Edge ivory k (fun z => (σ*z.2,z.1)) (x,u) :=
    (e.snd.scale v).prod e.fst
  exact ⟨(const p.abs).smul ((h u hu).prime'.pull v'),
    (h u hu).prime_has u (.of_forall rfl)⟩

lemma Hue.second (v : σ ≲[sub] 1) (p : σ ≲[sub] hh ^ b)
    (h : ∀ u : Hy ℝ, Ev (u ∈ Icc (0:ℝ) 1) →
      Hue ivory (k+1+1) a f (σ*u,x)) :
    Hue ivory k (b+b+a)
      (fun y => f (σ,y) - f (0,y) - σ • prime f (0,y)) x := by
  let g : Hy (E → ℝ → F) := fun y t => f (σ*t,y) + (σ-σ*t) • prime f (σ*t,y)
  let d : Hy (E → ℝ → F) :=
    fun y t => (σ-σ*t) • σ • prime (prime f) (σ*t,y)
  suffices Hue ivory k (b+(b+a)) (fun y => g y 1 - g y 0) x by
    simpa only [g,mul_one,mul_zero,sub_self,zero_smul,add_zero,sub_zero,
      add_assoc, sub_add_eq_sub_sub] using this
  refine boundary g d ?_
  intro u hu
  have e : Edge ivory k (fun z => z) (x,u) := .id
  have v' : Edge ivory k (fun z => (σ*z.2,z.1)) (x,u) :=
    (e.snd.scale v).prod e.fst
  constructor
  · have r := e.snd.hue ((unitLim hu).abs.mono level_le_sub)
    have r' : Hue ivory k b (fun z => σ - σ*z.2) (x,u) :=
      (const p.abs).sub (((const p.abs).smul r).cost (.of_forall (add_zero _)))
    exact r'.smul ((const p.abs).smul ((h u hu).prime'.prime'.pull v'))
  · have eq : Ev (σ*u = σ*u) := .of_forall rfl
    filter_upwards [(h u hu).prime_has u eq, (h u hu).prime'.prime_has u eq] with i a a'
    filter_upwards [a,a'] with z a a'
    have l : HasDerivAt (fun t => σ-σ*t) (-σ) z.2 := by
      simpa only [mul_one] using ((hasDerivAt_id' z.2).const_mul σ).const_sub σ
    refine (a.add (l.smul a')).congr_deriv ?_
    simp only [d, neg_smul]
    abel

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
