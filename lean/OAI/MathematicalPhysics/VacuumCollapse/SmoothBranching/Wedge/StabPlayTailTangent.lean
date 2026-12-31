module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# First-order variations of smooth fields

`δ f = delta f` and `Teq f g` for honest differentiated curves through a
background. We don't require a solution at nonzero parameter.
`TJetAt B w a f x` means: base `f 0` costs `a`, tangent `δ f` costs
`w * a`, in all pointed jets with budget `B`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {X E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def delta {X : Type*} (f : ℝ → X → E) (x : X) : E := deriv (fun t => f t x) 0

structure Teq (f g : ℝ → E) : Prop where
  left : DifferentiableAt ℝ f 0
  right : DifferentiableAt ℝ g 0
  eq : f 0 = g 0
  deriv : deriv f 0 = deriv g 0

structure TJetAt (B : Budget) (w a : Hy ℝ) (f : Hy (ℝ → X → E)) (x : Hy X) : Prop where
  cd (k : ℕ) : Ev (ContDiffAt ℝ k (Function.uncurry f) (0,x))
  base : AllJetAt B a (f 0) x
  tan : AllJetAt B (w * a) (delta f) x

namespace Teq
variable {f g h i : ℝ → E}

theorem refl (hf : DifferentiableAt ℝ f 0) : Teq f f := ⟨hf, hf, rfl, rfl⟩

theorem const (e : E) : Teq (fun _ => e) (fun _ => e) := refl (differentiableAt_const _)

theorem symm (p : Teq f g) : Teq g f := ⟨p.right, p.left, p.eq.symm, p.deriv.symm⟩

theorem trans (p : Teq f g) (q : Teq g h) : Teq f h :=
  ⟨p.left, q.right, p.eq.trans q.eq, p.deriv.trans q.deriv⟩

instance : Trans (α := ℝ → E) Teq Teq Teq := ⟨trans⟩

theorem of_eventuallyEq (hf : DifferentiableAt ℝ f 0) (h : g =ᶠ[𝓝 0] f) : Teq f g :=
  ⟨hf, hf.congr_of_eventuallyEq h, h.symm.self_of_nhds, h.symm.deriv_eq⟩

theorem congr_left (p : Teq f g) (hh : h =ᶠ[𝓝 0] f) : Teq h g :=
  (of_eventuallyEq p.left hh).symm.trans p

theorem congr_right (p : Teq f g) (hh : h =ᶠ[𝓝 0] g) : Teq f h :=
  (p.symm.congr_left hh).symm

theorem zero_iff : Teq f (fun _ => 0) ↔ f 0 = 0 ∧ HasDerivAt f 0 0 := by
  constructor
  · intro h
    exact ⟨h.eq, h.deriv.trans (deriv_const _ _) ▸ h.left.hasDerivAt⟩
  · rintro ⟨hf,h⟩
    exact ⟨h.differentiableAt, differentiableAt_const _, hf, by rw [h.deriv, deriv_const]⟩

theorem of_hasDeriv {f' g' : E} (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (eq : f 0 = g 0) (dq : f' = g') : Teq f g :=
  ⟨hf.differentiableAt, hg.differentiableAt, eq, by rw [hf.deriv, hg.deriv, dq]⟩

theorem prodMk {h i : ℝ → F} (p : Teq f g) (q : Teq h i) :
    Teq (fun t => (f t, h t)) (fun t => (g t, i t)) :=
  of_hasDeriv (p.left.hasDerivAt.prodMk q.left.hasDerivAt)
    (p.right.hasDerivAt.prodMk q.right.hasDerivAt)
    (Prod.ext p.eq q.eq) (Prod.ext p.deriv q.deriv)

theorem comp {h : E → F} (p : Teq f g) (dh : DifferentiableAt ℝ h (f 0)) :
    Teq (fun t => h (f t)) (fun t => h (g t)) := by
  have dr : DifferentiableAt ℝ h (g 0) := p.eq ▸ dh
  exact of_hasDeriv (dh.hasFDerivAt.comp_hasDerivAt 0 p.left.hasDerivAt)
    (dr.hasFDerivAt.comp_hasDerivAt 0 p.right.hasDerivAt)
    (congrArg h p.eq) (by rw [p.eq, p.deriv])

theorem comp₂ {h : E → F → G} {u v : ℝ → F} (p : Teq f g) (q : Teq u v)
    (dh : DifferentiableAt ℝ (Function.uncurry h) (f 0, u 0)) :
    Teq (fun t => h (f t) (u t)) (fun t => h (g t) (v t)) :=
  (p.prodMk q).comp dh

theorem neg (p : Teq f g) : Teq (fun t => -f t) (fun t => -g t) :=
  p.comp differentiableAt_id.neg

theorem map (L : E →L[ℝ] F) (p : Teq f g) : Teq (fun t => L (f t)) (fun t => L (g t)) :=
  p.comp L.differentiableAt

theorem add (p : Teq f g) (q : Teq h i) :
    Teq (fun t => f t + h t) (fun t => g t + i t) :=
  (p.prodMk q).comp (differentiableAt_fst.add differentiableAt_snd)

theorem sub (p : Teq f g) (q : Teq h i) :
    Teq (fun t => f t - h t) (fun t => g t - i t) :=
  (p.prodMk q).comp (differentiableAt_fst.sub differentiableAt_snd)

theorem smul {f g : ℝ → ℝ} (p : Teq f g) (q : Teq h i) :
    Teq (fun t => f t • h t) (fun t => g t • i t) :=
  (p.prodMk q).comp (differentiableAt_fst.smul differentiableAt_snd)

theorem clm_apply {f g : ℝ → E →L[ℝ] F} (p : Teq f g) (q : Teq h i) :
    Teq (fun t => f t (h t)) (fun t => g t (i t)) :=
  (p.prodMk q).comp (differentiableAt_fst.clm_apply differentiableAt_snd)

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g h i : ℝ → R}
    (p : Teq f g) (q : Teq h i) :
    Teq (fun t => f t * h t) (fun t => g t * i t) :=
  (p.prodMk q).comp (h := fun z => z.1 * z.2) (differentiableAt_fst.mul differentiableAt_snd)

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {h i : ℝ → F}
    (p : Teq f g) (q : Teq h i) :
    Teq (fun t => L (f t) (h t)) (fun t => L (g t) (i t)) :=
  (p.map L).clm_apply q

end Teq

section delta

open Function

variable {f g : ℝ → X → E} {x : X}

theorem hasDerivAt_delta (h : DifferentiableAt ℝ (uncurry f) (0,x)) :
    HasDerivAt (fun t => f t x) (delta f x) 0 :=
  (h.comp (f := fun t => (t,x)) (0:ℝ) (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt

theorem delta_eq (h : DifferentiableAt ℝ (uncurry f) (0,x)) :
    delta f x = fderiv ℝ (uncurry f) (0,x) (1,0) :=
  (h.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,x)) (0:ℝ)
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x))).deriv

theorem delta_apply {v : ℝ → X}
    (h : DifferentiableAt ℝ (uncurry f) (0,v 0)) (dv : DifferentiableAt ℝ v 0) :
    HasDerivAt (fun t => f t (v t))
      (delta f (v 0) + fderiv ℝ (f 0) (v 0) (deriv v 0)) 0 := by
  have hf : HasFDerivAt (f 0) _ (v 0) := h.hasFDerivAt.comp _ <|
    (hasFDerivAt_const (0:ℝ) _).prodMk (hasFDerivAt_id _)
  rw [delta_eq h, hf.fderiv]
  change HasDerivAt _ (_ + fderiv ℝ (uncurry f) _ (0, deriv v 0)) 0
  rw [← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  exact h.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,v t)) 0
    ((hasDerivAt_id' _).prodMk dv.hasDerivAt)

theorem delta_fderiv (hf : ContDiffAt ℝ 2 (uncurry f) (0,x)) :
    delta (fun t => fderiv ℝ (f t)) x = fderiv ℝ (delta f) x := by
  let V := fderiv ℝ (uncurry f)
  have cd : ContDiffAt ℝ 1 V (0,x) := hf.fderiv_right (by norm_num)
  have h := (cd.differentiableAt (by decide)).hasFDerivAt
  have ev := (hf.eventually (by decide)).mono fun _ hz => hz.differentiableAt (by norm_num)
  let L := ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × X)
  have right : HasFDerivAt (delta f)
      (L.comp ((fderiv ℝ V (0,x)).comp (ContinuousLinearMap.inr ℝ ℝ X))) x := by
    have g := h.comp (f := fun y => (0,y)) x <|
      (hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id _)
    refine (L.hasFDerivAt.comp _ g).congr_of_eventuallyEq ?_
    exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ev).mono fun _ => delta_eq
  let M := (ContinuousLinearMap.compL ℝ X (ℝ × X) E).flip
    (ContinuousLinearMap.inr ℝ ℝ X)
  have left : HasDerivAt (fun t => fderiv ℝ (f t) x) (M (fderiv ℝ V (0,x) (1,0))) 0 := by
    have g := h.comp_hasDerivAt (f := fun t => (t,x)) (0:ℝ) <|
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ x)
    refine (M.hasFDerivAt.comp_hasDerivAt _ g).congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ev] with t ht
    exact (ht.hasFDerivAt.comp (f := fun y => (t,y)) x <|
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id _)).fderiv
  rw [right.fderiv, delta, left.deriv]
  refine ContinuousLinearMap.ext fun u => ?_
  exact (hf.isSymmSndFDerivAt (by simp)).eq (1,0) (0,u)

theorem Teq.apply {u v : ℝ → X}
    (p : Teq u v) (hf : DifferentiableAt ℝ (uncurry f) (0,u 0))
    (hg : DifferentiableAt ℝ (uncurry g) (0,u 0))
    (q : ∀ᶠ y in 𝓝 (u 0), Teq (fun t => f t y) (fun t => g t y)) :
    Teq (fun t => f t (u t)) (fun t => g t (v t)) := by
  refine Teq.trans (h := fun t => g t (v t)) (g := fun t => g t (u t)) ?_ ?_
  · have eq : f 0 =ᶠ[𝓝 (u 0)] g 0 := q.mono fun _ hy => hy.eq
    refine Teq.of_hasDeriv (delta_apply hf p.left) (delta_apply hg p.left)
      q.self_of_nhds.eq ?_
    rw [eq.fderiv_eq]
    exact congrArg (· + _) q.self_of_nhds.deriv
  · exact ((Teq.refl differentiableAt_id).prodMk p).comp hg

theorem cd_fderiv {m n : ℕ∞ω} {t : ℝ}
    (hf : ContDiffAt ℝ n (uncurry f) (t,x)) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (uncurry (fun s => fderiv ℝ (f s))) (t,x) := by
  have h : ContDiffAt ℝ n (uncurry (fun p : ℝ × X => f p.1)) ((t,x),x) :=
    hf.comp (f := fun p => (p.1.1,p.2)) ((t,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact h.fderiv (g := Prod.snd) contDiffAt_snd hm

protected theorem Teq.fderiv
    (hf : ContDiffAt ℝ 2 (uncurry f) (0,x))
    (hg : ContDiffAt ℝ 2 (uncurry g) (0,x))
    (p : ∀ᶠ y in 𝓝 x, Teq (fun t => f t y) (fun t => g t y)) :
    Teq (fun t => fderiv ℝ (f t) x) (fun t => fderiv ℝ (g t) x) := by
  have eq : f 0 =ᶠ[𝓝 x] g 0 := p.mono fun _ hy => hy.eq
  have dq : delta f =ᶠ[𝓝 x] delta g := p.mono fun _ hy => hy.deriv
  have h := hasDerivAt_delta ((cd_fderiv hf (m := 1) (by norm_num)).differentiableAt (by decide))
  have k := hasDerivAt_delta ((cd_fderiv hg (m := 1) (by norm_num)).differentiableAt (by decide))
  exact Teq.of_hasDeriv h k eq.fderiv_eq ((delta_fderiv hf).trans <|
    dq.fderiv_eq.trans (delta_fderiv hg).symm)

end delta

open Function

theorem hasDerivAt_linearize (e d : E) :
    HasDerivAt (fun t : ℝ => e + t • d) d 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add e

theorem Teq.linearize {f : ℝ → E} (hf : DifferentiableAt ℝ f 0) :
    Teq f (fun t => f 0 + t • _root_.deriv f 0) :=
  Teq.of_hasDeriv hf.hasDerivAt (hasDerivAt_linearize ..) (by simp) rfl

namespace TJetAt
open scoped Ultra.Grow Ultra.JGrow

variable {B : Budget} {w a b : Hy ℝ} {x : Hy X} {f g : Hy (ℝ → X → E)}

attribute [local irreducible] AllJetAt

theorem mono (h : TJetAt B w a f x) (ha : a ≲[B] b) :
    TJetAt B w b f x :=
  ⟨h.cd, h.base.mono ha, h.tan.mono (.mul (.refl _) ha)⟩

theorem mono_w {v : Hy ℝ} (h : TJetAt B w a f x) (hw : w ≲[B] v) :
    TJetAt B v a f x :=
  ⟨h.cd, h.base, h.tan.mono (.mul hw (.refl _))⟩

theorem mono_budget {C : Budget} (h : TJetAt B w a f x) (le : B ≤ C) :
    TJetAt C w a f x :=
  ⟨h.cd, h.base.mono_budget le, h.tan.mono_budget le⟩

theorem diff (h : TJetAt B w a f x) :
    Ev (DifferentiableAt ℝ (uncurry f) (0,x)) := by
  filter_upwards [h.cd 1] with i hi
  exact hi.differentiableAt (by simp)

theorem ediff (h : TJetAt B w a f x) :
    Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (uncurry f) (0,y)) := by
  filter_upwards [h.cd 1] with i hi
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hi.eventually (by simp))).mono fun _ hz => hz.differentiableAt (by simp)

theorem congr_teq (h : TJetAt B w a f x)
    (cg : ∀ k : ℕ, Ev (ContDiffAt ℝ k (uncurry g) (0,x)))
    (e : Ev (∀ᶠ y in 𝓝 x, Teq (fun t => g t y) (fun t => f t y))) :
    TJetAt B w a g x := by
  refine ⟨cg, h.base.congr ?_, h.tan.congr ?_⟩
  · filter_upwards [e] with i hi
    exact hi.mono fun _ hz => hz.eq
  · unfold delta
    filter_upwards [e] with i hi
    exact hi.mono fun _ hz => hz.deriv

theorem congr (h : TJetAt B w a f x)
    (e : Ev (uncurry g =ᶠ[𝓝 (0,x)] uncurry f)) : TJetAt B w a g x := by
  refine h.congr_teq (fun k => ?_) ?_
  · filter_upwards [h.cd k, e] with i hi he using hi.congr_of_eventuallyEq he
  filter_upwards [h.ediff, e] with i hi he
  filter_upwards [hi, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    he.eventuallyEq_nhds] with y hy eq
  exact (Teq.of_eventuallyEq (hasDerivAt_delta hy).differentiableAt
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually eq)).symm

theorem congr_point {y : Hy X} (h : TJetAt B w a f x) (e : Ev (x = y)) :
    TJetAt B w a f y := by
  refine ⟨fun k => ?_, h.base.congr_point e, h.tan.congr_point e⟩
  filter_upwards [h.cd k, e] with i hi he
  rwa [← he]

theorem of_hasDeriv {v : Hy (X → E)}
    (cd : ∀ k : ℕ, Ev (ContDiffAt ℝ k (uncurry f) (0,x)))
    (hb : AllJetAt B a (f 0) x) (hv : AllJetAt B (w * a) v x)
    (hd : Ev (∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f t y) (v y) 0)) :
    TJetAt B w a f x := by
  refine ⟨cd, hb, hv.congr ?_⟩
  unfold delta
  filter_upwards [hd] with i h
  exact h.mono fun _ hy => hy.deriv

theorem linearize {u v : Hy (X → E)}
    (hu : AllJetAt B a u x) (hv : AllJetAt B (w * a) v x) :
    TJetAt B w a (fun t y => u y + t • v y) x := by
  refine of_hasDeriv (fun k => ?_) ?_ hv (.of_forall (.of_forall fun _ => hasDerivAt_linearize ..))
  · unfold AllJetAt at hu hv
    filter_upwards [(hu k).cd, (hv k).cd] with i hi hj
    exact (hi.comp (f := Prod.snd) _ contDiffAt_snd).add (contDiffAt_fst.smul (hj.comp (f := Prod.snd) _ contDiffAt_snd))
  · simpa only [zero_smul, add_zero] using hu

theorem stationary {u : Hy (X → E)} (hu : AllJetAt B a u x) :
    TJetAt B w a (fun _ => u) x := by
  simpa only [smul_zero, add_zero] using linearize (w := w) hu .zero

theorem const {c : Hy E} (hc : ‖c‖ ≲[B] a) :
    TJetAt B w a (fun _ _ => c) x := stationary (.const hc)

theorem zero : TJetAt B w a (fun _ _ => (0:E)) x := stationary .zero

theorem prodMk {g : Hy (ℝ → X → F)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w a g x) :
    TJetAt B w a (fun t y => (f t y, g t y)) x := by
  refine of_hasDeriv (fun k => ?_) (hf.base.prodMk hg.base) (hf.tan.prodMk hg.tan) ?_
  · filter_upwards [hf.cd k, hg.cd k] with i hi hj using hi.prodMk hj
  filter_upwards [hf.ediff, hg.ediff] with i hi hj
  filter_upwards [hi, hj] with y hy hz using (hasDerivAt_delta hy).prodMk (hasDerivAt_delta hz)

theorem clm_comp {L : Hy (E →L[ℝ] F)} (hf : TJetAt B w a f x) (hL : ‖L‖ ≲[B] b) :
    TJetAt B w (b * a) (fun t y => L (f t y)) x := by
  refine of_hasDeriv (fun k => ?_) (hf.base.clm_comp hL)
    ((hf.tan.clm_comp hL).mono ?_) ?_
  · filter_upwards [hf.cd k] with i hi
    exact ContinuousLinearMap.contDiff _ |>.contDiffAt |>.comp _ hi
  · ugrow []
  filter_upwards [hf.ediff] with i hi
  exact hi.mono fun _ hy =>
    (ContinuousLinearMap.hasFDerivAt _).comp_hasDerivAt _ (hasDerivAt_delta hy)

theorem map (L : E →L[ℝ] F) (hf : TJetAt B w a f x) :
    TJetAt B w a (fun t y => L (f t y)) x := by
  simpa only [one_mul] using hf.clm_comp (L := L) (b := 1) (by ugrow [])

theorem fst {f : Hy (ℝ → X → E × F)} (hf : TJetAt B w a f x) :
    TJetAt B w a (fun t y => (f t y).1) x := hf.map (.fst ..)

theorem snd {f : Hy (ℝ → X → E × F)} (hf : TJetAt B w a f x) :
    TJetAt B w a (fun t y => (f t y).2) x := hf.map (.snd ..)

theorem neg (hf : TJetAt B w a f x) : TJetAt B w a (fun t y => -f t y) x :=
  hf.map (-ContinuousLinearMap.id ℝ _)

theorem add (hf : TJetAt B w a f x) (hg : TJetAt B w a g x) :
    TJetAt B w a (fun t y => f t y + g t y) x :=
  (hf.prodMk hg).map (.fst _ _ _ + .snd _ _ _)

theorem sub (hf : TJetAt B w a f x) (hg : TJetAt B w a g x) :
    TJetAt B w a (fun t y => f t y - g t y) x := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → ℝ → X → E)}
    (hf : ∀ i ∈ s, TJetAt B w a (f i) x) :
    TJetAt B w a (fun t y => ∑ i ∈ s, f i t y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

section Pi
variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
  {p : Hy (ℝ → X → ∀ i, H i)}

theorem apply (hp : TJetAt B w a p x) (i : ι) :
    TJetAt B w a (fun t y => p t y i) x := hp.map (.proj i)

theorem pi (hp : ∀ i, TJetAt B w a (fun t y => p t y i) x) :
    TJetAt B w a p x := by
  classical
  have h : TJetAt B w a (fun t y => ∑ i, Pi.single (M := H) i (p t y i)) x :=
    sum (f := fun i t y => Pi.single (M := H) i (p t y i)) fun i _ => (hp i).map (.single ℝ H i)
  simpa only [Finset.univ_sum_single] using h

end Pi

theorem clm_apply {f : Hy (ℝ → X → E →L[ℝ] F)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w b g x) :
    TJetAt B w (a * b) (fun t y => f t y (g t y)) x := by
  refine of_hasDeriv (fun k => ?_) (hf.base.clm_apply hg.base)
    (((hf.tan.clm_apply hg.base).mono ?_).add ((hf.base.clm_apply hg.tan).mono ?_)) ?_
  · filter_upwards [hf.cd k, hg.cd k] with i hi hj using hi.clm_apply hj
  · ugrow []
  · ugrow []
  filter_upwards [hf.ediff, hg.ediff] with i hi hj
  filter_upwards [hi, hj] with y hy hz using (hasDerivAt_delta hy).clm_apply (hasDerivAt_delta hz)

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (ℝ → X → F)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w b g x) :
    TJetAt B w (a * b) (fun t y => L (f t y) (g t y)) x := (hf.map L).clm_apply hg

theorem smul {f : Hy (ℝ → X → ℝ)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w b g x) :
    TJetAt B w (a * b) (fun t y => f t y • g t y) x :=
  hf.bilinear (.lsmul ℝ ℝ) hg

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (ℝ → X → R)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w b g x) :
    TJetAt B w (a * b) (fun t y => f t y * g t y) x :=
  hf.bilinear (.mul ℝ R) hg

protected theorem fderiv (h : TJetAt B w a f x) :
    TJetAt B w a (fun t => fderiv ℝ (f t)) x := by
  refine ⟨fun k => ?_, h.base.fderiv, h.tan.fderiv.congr ?_⟩
  · filter_upwards [h.cd (k+1)] with i hi using cd_fderiv hi (by simp)
  · filter_upwards [h.cd 2] with i hi
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (hi.eventually (by decide))] with y hy using delta_fderiv hy

theorem comp_add_left (v : Hy X) (h : TJetAt B w a f (v+x)) :
    TJetAt B w a (fun t y => f t (v+y)) x := by
  refine ⟨fun k => ?_, h.base.comp_add_left v, ?_⟩
  · filter_upwards [h.cd k] with i hi
    exact hi.comp ((0:ℝ),x) (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd))
  · have := h.tan.comp_add_left v
    unfold delta at *
    exact this

theorem comp_left {g : Hy (ℝ → E → F)}
    (hf : TJetAt B w 1 f x) (hg : TJetAt B w a g (f 0 x)) :
    TJetAt B w a (fun t y => g t (f t y)) x := by
  refine of_hasDeriv (fun k => ?_) (hf.base.comp_left hg.base) ((hf.base.comp_left hg.tan).add
    (((hf.base.comp_left hg.base.fderiv).clm_apply hf.tan).mono (by ugrow []))) ?_
  · filter_upwards [hf.cd k, hg.cd k] with i hi hj
    exact hj.comp ((0:ℝ),x) (contDiffAt_fst.prodMk hi)
  · unfold delta
    filter_upwards [hf.ediff, hg.ediff] with i hi hj
    have c := hi.self_of_nhds.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id)
    filter_upwards [hi, c.eventually hj] with y hy hz
    exact delta_apply hz (hasDerivAt_delta hy).differentiableAt

theorem comp_centered {g : Hy (ℝ → E → F)}
    (hg : TJetAt B w a g (f 0 x)) (hf : TJetAt B w 1 (fun t y => f t y - f 0 x) x) :
    TJetAt B w a (fun t y => g t (f t y)) x := by
  simpa only [add_sub_cancel] using hf.comp_left (g := fun t z => g t (f 0 x + z))
    (comp_add_left (f 0 x) (by simpa only [sub_self, add_zero]))

theorem smooth {g : E → F} {z : E} (hf : TJetAt B w 1 f x)
    (hg : ContDiffAt ℝ ∞ g z) (hz : Near (𝓝 z) (f 0 x)) :
    TJetAt B w 1 (fun t y => g (f t y)) x :=
  hf.comp_left (stationary (.of_near hg hz))

theorem inv_one {f : Hy (ℝ → X → ℝ)} (hf : TJetAt B w 1 f x) (h : 1 ≲[B] f 0 x) :
    TJetAt B w 1 (fun t y => (f t y)⁻¹) x := by
  have hout : AllJetAt B 1 (fun z : ℝ => z⁻¹) (f 0 x) := by
    have hi : AllJetAt B 1 (fun z => z) (f 0 x) := .id hf.base.val
    jgrow [hi, h]
  exact hf.comp_left (stationary hout)

theorem ev (hf : TJetAt B w a f x) {c : E} {p : E → Prop}
    (hn : Near (𝓝 c) (f 0 x)) (h : ∀ᶠ z in 𝓝 c, p z) :
    Ev (∀ᶠ z in 𝓝 ((0:ℝ),x), p (f z.1 z.2)) := by
  filter_upwards [hn.ev h.eventually_nhds, hf.diff] with i hi hd
  exact hd.continuousAt.eventually hi

theorem smooth_sub [FiniteDimensional ℝ E] [CompleteSpace F]
    {ψ : E → F} {c : E} (hf : TJetAt B w 1 f x) (hg : TJetAt B w 1 g x)
    (hd : TJetAt B w a (fun t y => f t y - g t y) x)
    (hn : Near (𝓝 c) (f 0 x)) (hm : Near (𝓝 c) (g 0 x))
    (hψ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ ψ z) :
    TJetAt B w a (fun t y => ψ (f t y) - ψ (g t y)) x := by
  obtain ⟨U,hU,ho,hc⟩ := mem_nhds_iff.mp hψ
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hc)
  obtain ⟨S,hS,h,-⟩ := PDE.exists_smooth_secant (f := ψ) (isCompact_closedBall c r) ho hs
    (fun _ hz => (show ContDiffAt ℝ ∞ ψ _ from hU hz).contDiffWithinAt)
  refine ((hf.prodMk hg).smooth hS.contDiffAt (hn.prodMk hm) |>.clm_apply hd
    |>.mono (by ugrow [])).congr ?_
  have P : ∀ᶠ z in 𝓝 c, z ∈ Metric.closedBall c r := Metric.closedBall_mem_nhds _ hr
  filter_upwards [hf.ev hn P, hg.ev hm P] with i hi hj
  filter_upwards [hi, hj] with z hz hz' using h _ hz _ hz'

theorem exists_near [ProperSpace E] (hf : TJetAt .base w 1 f x) :
    ∃ c, Near (𝓝 c) (f 0 x) := by
  obtain ⟨C,hC⟩ := bound_one_iff.mp (Budget.bound_base.mp hf.base.val)
  exact exists_near_of_norm_le (hC.mono fun h => (le_abs_self _).trans h)

theorem near_zero (hf : TJetAt B w a f x) (ha : a ≺[B] 1) : Near (𝓝 0) (f 0 x) := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]
  ugrow [ha, hf.base.val]

end TJetAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
