module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Response
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Edge
import Mathlib.Analysis.Calculus.LineDeriv.Basic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Outer law

Pointwise outer expansions of stories.

* We introduce convenient bookkeepers `Drop` and `Cue`, on values alone.
* By regularity, these control the outer expansion of every jet slot.
  We compare unscaled tapes; the pole slot is flat, using outer silence,
  and the blend and base offsets don't depend on b here.
* This lets us read some especially useful traces of equations simply from
  outer expansions of their inputs. See `Turnout.swing` (general leading
  change), `Turnout.duet` (second order quadratic defect),
  `Turnout.volta` (when a third-order change contributes at fourth order).
* Finally we give a simpler identification of the actual deletion
  residual at points visible from outside; this includes through the axis.
  See `Ear`/ `Watch`.
* These expansions hold in both through-focus constructions.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 2048

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open scoped DeckInstances

namespace Tape

abbrev branchArgs (x : Tape) := (x.field, x.fork.1)

abbrev args (x : Tape) : QForm.Args Reduced.Param SymIx :=
  ((x.p, x.param, x.jet), x.phase, x.fast)

lemma clear {x : Tape} (h : x.s = 1) (p : x.pole = 0) :
    play x = (GlobalK.eik x.branchArgs, Reduced.qform.Del x.args) := by
  rw [play, h, p, smul_zero, sub_zero]
  rfl

lemma clear_diff {x y : Tape} (hx : x ∈ playable) (h : x.s = 1) (p : x.pole = 0)
    (k : y.s = 0) (q : y.pole = 0) :
    fderiv ℝ play x y =
      (dEik x.branchArgs y.branchArgs, Reduced.qform.dDel x.args y.args) := by
  have a : ContDiffAt ℝ ∞ GlobalK.eik x.branchArgs := eik_cd hx.1
  have b : ContDiffAt ℝ ∞ Reduced.qform.Del x.args :=
    QForm.cd_Del _ _ _ _ _ (Reduced.qform_smooth hx.1) (Reduced.qform_smooth hx.2)
  have e (t : ℝ) :
      play (x+t•y) = (GlobalK.eik (x.branchArgs + t • y.branchArgs),
        Reduced.qform.Del (x.args + t • y.args)) :=
    clear (by change x.s + t • y.s = _; rw [h,k,smul_zero,add_zero])
      (by change x.pole + t • y.pole = _; rw [p,q,smul_zero,add_zero])
  refine (((play_cd hx).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt y).unique ?_
  unfold HasLineDerivAt
  rw [funext e]
  exact (((a.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt y.branchArgs :
    HasDerivAt _ _ _)).prodMk ((b.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt y.args)

end Tape

namespace Cove

variable {n m : ℕ}

/-! ## Transmitting outer expansions to jets -/

section
variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def Rolled (f : ℝ → X → E) (x : X) := ∃ g, LogFamily f g x

namespace Rolled

variable {f g : ℝ → X → E} {x : X}

lemma congr (h : Rolled f x) (e : ∀ᶠ q : ℝ × X in 𝓝 (0,x), q.1 ≠ 0 → f q.1 q.2 = g q.1 q.2) :
    Rolled g x := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,(h.and e).mono fun _ a => ⟨fun hb ↦ (a.2 hb).symm.trans (a.1.1 hb), a.1.2⟩⟩

lemma pure (h : ∀ᶠ q : ℝ × X in 𝓝 (0,x),
    ContDiffAt ℝ ∞ (fun p : ℝ × X => f p.1 p.2) q) : Rolled f x :=
  ⟨fun b _ => f b, 0, h.mono fun _ a ↦ ⟨fun _ ↦ rfl, .const _, fun _ ↦ a⟩⟩

lemma add (h : Rolled f x) (k : Rolled g x) : Rolled (fun b y => f b y + g b y) x := by
  obtain ⟨F,d,h⟩ := h
  obtain ⟨G,e,k⟩ := k
  refine ⟨fun b l y => F b l y + G b l y, d ⊔ e, ?_⟩
  filter_upwards [h,k] with p a b
  exact ⟨fun hp => congrArg₂ _ (a.1 hp) (b.1 hp),
    (a.2.1.mono le_sup_left).add (b.2.1.mono le_sup_right),
    fun l => (a.2.2 l).add (b.2.2 l)⟩

lemma smul {f : ℝ → X → ℝ} (h : Rolled f x) (k : Rolled g x) :
    Rolled (fun b y => f b y • g b y) x := by
  obtain ⟨F,d,h⟩ := h
  obtain ⟨G,e,k⟩ := k
  refine ⟨fun b l y => F b l y • G b l y, d+e, ?_⟩
  filter_upwards [h,k] with p a b
  exact ⟨fun hp => congrArg₂ _ (a.1 hp) (b.1 hp),
    a.2.1.smul b.2.1, fun l => (a.2.2 l).smul (b.2.2 l)⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → X → E}
    (h : ∀ i, Rolled (f i) x) : Rolled (fun b y => ∑ i ∈ s, f i b y) x := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact pure (.of_forall fun _ => contDiffAt_const)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma through {p : Y → X} {y} (h : Rolled f (p y))
    (hp : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ p z) :
    Rolled (fun b z => f b (p z)) y :=
  ⟨_, h.choose_spec.precomp hp (.of_forall fun _ _ => rfl)⟩

end Rolled

structure Fade (n : ℕ) (f : ℝ → X → E) (x : X) : Prop where
  rolled : Rolled f x
  light : ∀ᶠ y in 𝓝 x, Weak n (fun b => f b y)

namespace Fade

lemma diff {f : ℝ → X → E} {x} (h : Fade n f x) (v : X) :
    Fade n (fun b y => fderiv ℝ (f b) y v) x where
  rolled := ⟨_, h.rolled.choose_spec.diff v⟩
  light := by
    filter_upwards [h.rolled.choose_spec.eventually, h.light.eventually_nhds] with y a b
    exact a.diff_weak v b

lemma val {f : ℝ → X → E} {x} (h : Fade n f x) : Weak n (fun b => f b x) :=
  h.light.self_of_nhds

lemma pi {ι : Type} [Fintype ι] {f : ι → ℝ → E} (h : ∀ i, Weak n (f i)) :
    Weak n (fun b i => f i b) := by
  classical
  refine (Weak.sum (s := Finset.univ) (fun i _ =>
    (h i).clm (ContinuousLinearMap.single ℝ (fun _ => E) i))).congr (.of_forall fun b => ?_)
  ext i
  simp [Finset.sum_apply, ContinuousLinearMap.single_apply, Pi.single_apply]

lemma jet {f : ℝ → V 4 → E} {x} (h : Fade n f x) :
    Weak n (fun b => j2 (f b) x) :=
  (h.val.prodMk (pi fun i => (h.diff (Pi.single i 1)).val)).prodMk
    (pi fun i => pi fun j => ((h.diff (Pi.single j 1)).diff (Pi.single i 1)).val)

lemma cov {f : ℝ → V 4 → ℝ} {x} (h : Fade n f x) :
    Weak n (fun b => jCov (f b) x) :=
  (pi fun i => (h.diff (Pi.single i 1)).val).prodMk
    (pi fun i => pi fun j => ((h.diff (Pi.single j 1)).diff (Pi.single i 1)).val)

lemma fast {f : ℝ → V 4 × ℝ → E} {x} (h : Fade n f x) :
    Weak n (fun b => jFast (f b) x) :=
  let s (i : Fin 4) : V 4 × ℝ := (Pi.single i 1, 0)
  let t : V 4 × ℝ := (0,1)
  ((h.val.prodMk (pi fun i => (h.diff (s i)).val)).prodMk
    (pi fun i => pi fun j => ((h.diff (s j)).diff (s i)).val)).prodMk
    (((h.diff t).val.prodMk (pi fun i => ((h.diff t).diff (s i)).val)).prodMk
      ((h.diff t).diff t).val)

end Fade
end

variable {c : Cove} {d d' : ℝ} {z : V 4}

lemma spun (b : ℝ) (hz : punct d z) : 0 < rho b z :=
  hz.2.trans_le (rz_le_rho ..)

lemma spun_cd (b : ℝ) (hz : punct d z) :
    ContDiffAt ℝ ∞ (fun x : ℝ × V 4 ↦ rho x.1 x.2) (b,z) :=
  (contDiffAt_kap (spun b hz)).comp (f := fun q : ℝ × V 4 => (q.1^4,q.2)) (b,z)
    ((contDiffAt_fst.pow 4).prodMk contDiffAt_snd)

structure Folded (d : ℝ) (H : Story) : Prop where
  slow (z : V 4) : punct d z → Rolled (fun b => (H b).1) z
  phase (z : V 4) (i : Half) : punct d z → Rolled (fun b => (H b).2.1 i) z
  wave (z : V 4) (θ : ℝ) : punct d z → Rolled (fun b => (H b).2.2) (z,θ)

structure Sketch (d : ℝ) (u : State) : Prop where
  slow (z : V 4) : punct d z → ContDiffAt ℝ ∞ u.1 z
  phase (z : V 4) (i : Half) : punct d z → ContDiffAt ℝ ∞ (u.2.1 i) z
  wave (z : V 4) (θ : ℝ) : punct d z → ContDiffAt ℝ ∞ u.2.2 (z,θ)

/-- Each field drops out through order n-1 on the outer face. -/
structure Drop (d : ℝ) (n : ℕ) (H : Story) : Prop where
  slow (z : V 4) : punct d z → Weak n (fun b => (H b).1 z)
  phase (z : V 4) (i : Half) : punct d z → Weak n (fun b => (H b).2.1 i z)
  wave (z : V 4) (θ : ℝ) : punct d z → Weak n (fun b => (H b).2.2 (z,θ))

def note (m : ℕ) (u : State) : Story := fun b => b^m • u

/-- Through order n-1 we see just the given profile at order m. -/
def Cue (d : ℝ) (m n : ℕ) (H : Story) (u : State) := Drop d n (H - note m u)

variable {u v : State} {H K : Story}

lemma Folded.sub (h : Folded d H) (s : Sketch d u) (m) : Folded d (H - note m u) := by
  rw [sub_eq_add_neg]
  refine ⟨fun z hz => (h.slow z hz).add (.pure ?_), fun z i hz =>
    (h.phase z i hz).add (.pure ?_), fun z θ hz => (h.wave z θ hz).add (.pure ?_)⟩
  · filter_upwards [continuous_snd.continuousAt.eventually hz.eventually] with q a
    exact ((contDiffAt_fst.pow m).smul
      ((s.slow _ a).comp (f := Prod.snd) q contDiffAt_snd)).neg
  · filter_upwards [continuous_snd.continuousAt.eventually hz.eventually] with q a
    exact ((contDiffAt_fst.pow m).smul
      ((s.phase _ i a).comp (f := Prod.snd) q contDiffAt_snd)).neg
  · filter_upwards [continuous_snd.fst.continuousAt.eventually hz.eventually] with q a
    exact ((contDiffAt_fst.pow m).smul
      ((s.wave _ q.2.2 a).comp (f := Prod.snd) q contDiffAt_snd)).neg

namespace Shell

variable (g : c.Shell d)
include g

lemma touch (hz : punct d z) : punct d (c.toChart (c.chart z)) := by rwa [g.left hz.1]

lemma touches (hz : punct d z) :
    ∀ᶠ x in 𝓝 (c.chart z), punct d (c.toChart x) :=
  (g.core.loc_cd (g.dia hz.1)).continuousAt.eventually (g.touch hz).eventually

lemma touched (hz : punct d z) :
    ∀ᶠ x in 𝓝 (c.chart z), ContDiffAt ℝ ∞ c.toChart x := by
  filter_upwards [g.touches hz, g.core.right_germ (g.dia hz.1)] with x p e
  have h := g.core.loc_cd (g.dia p.1)
  change c.chart (c.toChart x) = x at e
  rwa [e] at h

end Shell

lemma frac₀_cd (z) : ContDiffAt ℝ ∞ (frac 0) z := by
  unfold frac; simp
  exact contDiffAt_const

lemma bend₀_cd (g : c.Shell d) (hz : punct d z)
    (hu : ∀ i, ContDiffAt ℝ ∞ (c.fork i u) (c.chart z)) :
    ContDiffAt ℝ ∞ (c.bend 0 u) (c.chart z) :=
  let hl := g.core.loc_cd (g.dia hz.1)
  cd_blend ((frac₀_cd _).comp _ hl) (contDiff_sp.contDiffAt.comp _ hl)
    (fun h => False.elim (rad_pos_iff.mp (g.touch hz).2 h)) hu

lemma Smooth.zero_at {b} (h : c.Smooth b z u) (g : c.Shell d) (hz : punct d z) :
    c.Smooth 0 z u :=
  ⟨h.slow, h.fork, bend₀_cd g hz h.fork, h.wave⟩

lemma Sketch.smooth (s : Sketch d u) (g : c.Shell d) (hz : punct d z) :
    c.Smooth 0 z u :=
  let hl := g.core.loc_cd (g.dia hz.1)
  let f (i) : ContDiffAt ℝ ∞ (c.fork i u) (c.chart z) :=
    (s.phase _ i (g.touch hz)).comp _ hl
  ⟨(s.slow _ (g.touch hz)).comp _ hl, f, bend₀_cd g hz f,
   fun θ => (s.wave _ θ (g.touch hz)).comp
     (f := fun x : V 4 × ℝ => (c.toChart x.1,x.2)) (c.chart z,θ)
     ((hl.comp (c.chart z,θ) contDiffAt_fst).prodMk contDiffAt_snd)⟩

lemma Folded.bend (h : Folded d H) (g : c.Shell d) (hz : punct d z) :
    Rolled (fun b => c.bend 0 (H b)) (c.chart z) := by
  have e (i) : Rolled (fun _ y => mix i (frac 0 y) (sp y)) (c.toChart (c.chart z)) :=
    .pure ((continuous_snd.continuousAt.eventually (g.touch hz).eventually).mono fun _ y =>
      cd_mix i ((frac₀_cd _).comp _ contDiffAt_snd)
        (contDiff_sp.contDiffAt.comp _ contDiffAt_snd)
        (fun a => False.elim (rad_pos_iff.mp y.2 a)))
  have k (i) := (e i).smul (h.phase _ i (g.touch hz))
  exact ((k .out).add (k .back)).through (g.touched hz)

lemma Drop.plates (h : Drop d n H) (f : Folded d H) (g : c.Shell d) (hz : punct d z)
    (i θ) : Weak n (fun b => c.dPlates i 0 z θ (H b)) := by
  have a := g.touch hz
  have l := g.touched hz
  have s : Fade n (fun b => c.slow (H b)) (c.chart z) :=
    ⟨(f.slow _ a).through l, (g.touches hz).mono fun _ y => h.slow _ y⟩
  have t : Fade n (fun b => c.fork i (H b)) (c.chart z) :=
    ⟨(f.phase _ i a).through l, (g.touches hz).mono fun _ y => h.phase _ i y⟩
  have u : Fade n (fun b => c.bend 0 (H b)) (c.chart z) :=
    ⟨f.bend g hz, (g.touches hz).mono fun _ y =>
      ((h.phase _ .out y).const_smul _).add ((h.phase _ .back y).const_smul _)⟩
  have v : Fade n (fun b => c.wave (H b)) (c.chart z,θ) :=
    ⟨(f.wave _ θ a).through (p := fun x : V 4 × ℝ => (c.toChart x.1,x.2)) (y := (c.chart z,θ))
     ((continuous_fst.continuousAt.eventually l).mono fun x k =>
       (k.comp x contDiffAt_fst).prodMk contDiffAt_snd),
     (continuous_fst.continuousAt.eventually (g.touches hz)).mono fun x y =>
       h.wave _ x.2 y⟩
  exact (s.jet.prodMk t.cov).prodMk (u.cov.prodMk v.fast)

lemma Cue.plates (h : Cue d m n H u) (s : Sketch d u) (f : Folded d H)
    (g : c.Shell d) (hz : punct d z)
    (q : ∀ᶠ b in 𝓝[≠] (0:ℝ), c.Smooth b z (H b)) (i θ) :
    Weak n (fun b => c.dPlates i 0 z θ (H b) - b^m • c.dPlates i 0 z θ u) := by
  refine (Drop.plates h (f.sub s m) g hz i θ).congr (q.mono fun b qb => ?_)
  dsimp only
  rw [Pi.sub_apply, note, sub_eq_add_neg, ← neg_smul,
    (qb.zero_at g hz).plates_add ((s.smooth g hz).smul _), dPlates_smul, neg_smul]
  rfl

/-! ## Unscaled tape. The pole slot is flat. -/

def needlework (z : V 4) (b : ℝ) := (1 - mask (frac b z) (sp z)) / b^4

def foil (c : Cove) (z : V 4) (θ b : ℝ) (u : State) :=
  needlework z b • dTheta (dTheta (c.wave u)) (c.chart z,θ)

structure Turnout (c : Cove) (d : ℝ) (H : Story) : Prop where
  folded : Folded d H
  smooth (z : V 4) : punct d z → ∀ᶠ b in 𝓝[≠] (0:ℝ), c.Smooth b z (H b)
  sheen (z : V 4) : punct d z → ∀ θ n, Weak n (fun b => c.foil z θ b (H b))

lemma thread_cd (hz : punct d z) : Weak 0 (fun b => (rho b z)⁻¹) :=
  .of_tendsto (((spun_cd 0 hz).continuousAt.tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))).inv₀
    (spun _ hz).ne')

lemma sheen_if (g : c.Shell d) (hz : punct d z) (f : Folded d H)
    (q : ∀ᶠ b in 𝓝[≠] (0:ℝ), c.Smooth b z (H b))
    (w : ∀ θ n, Weak n (fun b => rho b z • (H b).2.2 (z,θ))) (θ n) :
    Weak n (fun b => c.foil z θ b (H b)) := by
  have a : Fade (4+n) (fun b τ => (H b).2.2 (z,τ)) θ :=
    ⟨(f.wave z θ hz).through (p := Prod.mk z)
      (.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id),
     .of_forall fun τ => by
       have := (thread_cd hz).smul (w τ (4+n))
       rw [zero_add] at this
       exact this.congr (.of_forall fun _ => inv_smul_smul₀ (spun _ hz).ne' _)⟩
  have e : Weak 0 (fun b => 1 - mask (frac b z) (sp z)) :=
    .of_tendsto (tendsto_const_nhds.sub
      ((cd_mask contDiffAt_id contDiffAt_const
        (fun h => False.elim (rad_pos_iff.mp hz.2 h))).continuousAt.tendsto.comp (frac_lim hz.2)))
  have := e.smul ((a.diff 1).diff 1).val
  rw [zero_add] at this
  refine (weak_div_pow this).congr (q.mono fun b qb => ?_)
  have h := Pier.theta_deriv₂ qb.wave 1 θ
  simp only [one_smul, wave, g.left hz.1] at h
  change (b^4)⁻¹ • (_ : ℝ) • deriv (deriv (fun τ => (H b).2.2 (z,τ))) θ = c.foil _ _ _ _
  rw [h, foil, needlework, div_eq_inv_mul, mul_smul]

def sail (z : V 4) (b : ℝ) : Prop := b ≠ 0 ∧ frac b z < 7/10

lemma sail_on (hz : punct d z) : ∀ᶠ b in 𝓝[≠] (0:ℝ), sail z b :=
  Eventually.and self_mem_nhdsWithin ((frac_lim hz.2).eventually (gt_mem_nhds (by norm_num)))

variable {b : ℝ}

lemma fringe₀ (z) : fringe (frac 0 z) = 1 := fringe_eq_one (by simp [frac]; norm_num)

namespace sail

variable (h : sail z b) (g : c.Shell d) (hz : punct d z)
include h g hz

lemma fringe_one : ∀ᶠ y in 𝓝 (c.chart z), fringe (frac b (c.toChart y)) = 1 :=
  ((g.core.lim (g.dia hz.1)).eventually ((frac_cd h.1 z).continuousAt.eventually
    (ge_mem_nhds h.2))).mono fun _ a => fringe_eq_one a

lemma phase (u) : c.phase b u =ᶠ[𝓝 (c.chart z)] c.phase 0 u :=
  (h.fringe_one g hz).mono fun _ k => by simp only [Cove.phase, offset, blend, mix, k, fringe₀]

lemma bend (u) : c.bend b u =ᶠ[𝓝 (c.chart z)] c.bend 0 u :=
  (h.fringe_one g hz).mono fun _ k => by simp [Cove.bend, blend, mix, k, fringe₀]

lemma branch (i) : c.branch b 0 i =ᶠ[𝓝 (c.chart z)] c.φ i := by
  simpa using g.core.branch_germ (g.dia hz.1) h.1 h.2 0 i

end sail

lemma plain_play [Reduced.ReducedAPI] (hb : b ≠ 0) (i z θ u) :
    hear i z θ (c.error b u) = play
      ((1,b^4,c.param (c.chart z)), c.plates i b z θ u, c.foil z θ b u) := by
  let j := j2 (c.media u) (c.chart z)
  let ν := jCov (c.branch b u i) (c.chart z)
  let ξ := jCov (c.phase b u) (c.chart z)
  let v := jFast (c.wave u) (c.chart z,θ)
  let μ := mask (frac b z) (sp z)
  have e : (c.plates i b z θ u, c.foil z θ b u) =
      spool 1 ((1-μ)/b^4) ((j,ν),ξ,v) := by
    change (((j,ν),ξ,v), ((1-μ)/b^4) • v.2.2) = _
    simp [spool, dial, scaleJ, scaleCov, scaleFast]
  rw [e, play_spool one_ne_zero (pow_ne_zero _ hb), one_mul, one_pow, one_smul]
  rfl

section
variable (c : Cove) (i : Half) (z : V 4) (θ : ℝ)

/-- Exterior tape centered at pure input. -/
def shoal (p : ℝ) : Tape :=
  let x := c.chart z
  ((1,p,c.param x),
   ((j2 c.base x, jCov (c.φ i) x), jCov (c.phase 0 0) x, 0), 0)

def boat (b : ℝ) (u : State) : Tape :=
  (0, c.dPlates i 0 z θ u, c.foil z θ b u)

def port (b : ℝ) (u : State) :=
  c.shoal i z (b^4) + c.boat i z θ b u

def probeTape (u : State) : Tape :=
  (0, c.dPlates i 0 z θ u, 0)

lemma boat_smul (b t : ℝ) (u : State) :
    c.boat i z θ b (t • u) = t • c.boat i z θ b u := by
  have e (v : State) : c.foil z θ b v =
      needlework z b • (c.dPlates i 0 z θ v).2.2.2.2 := rfl
  unfold boat
  rw [e, e, dPlates_smul]
  exact Prod.ext (smul_zero t).symm (Prod.ext rfl (smul_comm ..))

end

lemma Smooth.boat_add (hu : c.Smooth 0 z u) (hv : c.Smooth 0 z v) (i θ b) :
    c.boat i z θ b (u+v) = c.boat i z θ b u + c.boat i z θ b v := by
  have e (v : State) : c.foil z θ b v =
      needlework z b • (c.dPlates i 0 z θ v).2.2.2.2 := rfl
  unfold boat
  rw [e, e, e, hu.plates_add hv]
  exact Prod.ext (zero_add _).symm (Prod.ext rfl (smul_add ..))

namespace sail

variable [Reduced.ReducedAPI] (h : sail z b) (g : c.Shell d) (hz : punct d z)
include h g hz

lemma error (hu : c.Smooth b z u) (i θ) :
    hear i z θ (c.error b u) = play (c.port i z θ b u) := by
  rw [plain_play h.1, hu.plates_eq g.core (g.dia hz.1) h.1, plates_zero, dPlates,
    jCov_congr (h.branch g hz i), jCov_congr (h.phase g hz 0), jCov_congr (h.bend g hz u)]
  exact congrArg play (Prod.ext (add_zero _).symm (Prod.ext rfl (zero_add _).symm))

lemma variation (hu : c.Smooth b z u) (hv : c.Smooth b z v) {i θ}
    (hp : c.port i z θ b u ∈ playable) :
    hear i z θ (c.dError 0 b u v) =
      fderiv ℝ play (c.port i z θ b u) (c.boat i z θ b v) := by
  have e (t : ℝ) :
      hear i z θ (c.error b (u+t•v)) =
        play (c.port i z θ b u + t • c.boat i z θ b v) := by
    rw [h.error g hz (hu.add (hv.smul _)), port,
      (hu.zero_at g hz).boat_add ((hv.zero_at g hz).smul _), boat_smul, ← add_assoc]
    rfl
  have ht : HasDerivAt (fun t : ℝ => hear i z θ (c.error b (u+t•v)))
      (fderiv ℝ play (c.port i z θ b u) (c.boat i z θ b v)) 0 := by
    simp only [e]
    exact ((play_cd hp).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _
  apply Prod.ext
  · exact ((ContinuousLinearMap.fst ℝ ℝ (Ten ℝ)).hasFDerivAt.comp_hasDerivAt 0 ht).deriv
  · change deriv _ _ - b^4 • (0 : Ten ℝ) = _
    rw [smul_zero, sub_zero]
    exact ((ContinuousLinearMap.snd ℝ ℝ (Ten ℝ)).hasFDerivAt.comp_hasDerivAt 0 ht).deriv

end sail

lemma shoal_still (c : Cove) (i z) :
    Weak 4 (fun b => c.shoal i z (b^4) - c.shoal i z 0) := by
  simpa [shoal] using (Weak.zero (E := ℝ)).prodMk
    ((Weak.mon 4).prodMk (Weak.zero (E := Reduced.Param))) |>.prodMk
      (Weak.zero (E := Plates × Ten ℝ))

lemma Shell.safe_shoal (g : c.Shell d) (hz : punct d z) (i) :
    c.shoal i z 0 ∈ playable :=
  ⟨g.core.base_good (g.zone hz.1), by
    change Reduced.Good (c.base _ + (0:ℝ) • _)
    simpa using g.core.base_good (g.zone hz.1)⟩

namespace Turnout

variable (t : c.Turnout d H) (g : c.Shell d) (hz : punct d z)
include t g hz

lemma sail (p : Cue d m n H u) (s : Sketch d u) (i θ) :
    Weak n (fun b => c.boat i z θ b (H b) - b^m • c.probeTape i z θ u) := by
  simpa [boat, probeTape] using (Weak.zero (E := ℝ × ℝ × Reduced.Param)).prodMk
    ((p.plates s t.folded g hz (t.smooth z hz) i θ).prodMk (t.sheen z hz θ n))

lemma port_cue (p : Cue d m n H u) (s : Sketch d u) (hn : n ≤ 4) (i θ) :
    Weak n (fun b => c.port i z θ b (H b) - (c.shoal i z 0 + b^m • c.probeTape i z θ u)) :=
  (((c.shoal_still i z).mono hn).add (t.sail g hz p s i θ)).congr
    (.of_forall fun _ => (add_sub_add_comm ..).symm)

lemma drift (p : Drop d 1 H) (i θ) :
    Weak 1 (fun b => c.port i z θ b (H b) - c.shoal i z 0) := by
  have w : Weak 1 (fun b => c.boat i z θ b (H b)) :=
    Weak.zero.prodMk ((p.plates t.folded g hz i θ).prodMk (t.sheen z hz θ 1))
  exact (((c.shoal_still i z).mono (by decide : 1 ≤ 4)).add w).congr
    (.of_forall fun _ => sub_add_eq_add_sub ..)

variable [Reduced.ReducedAPI]

lemma change_eq (p : Drop d 1 H) (k : c.Turnout d K) (i θ) :
    (fun b => hear i z θ (c.dResidual 0 H K b)) =ᶠ[𝓝[≠] (0:ℝ)]
      (fun b => fderiv ℝ play (c.port i z θ b (H b)) (c.boat i z θ b (K b))) := by
  have e : Tendsto (fun b => c.port i z θ b (H b)) (𝓝[≠] 0) (𝓝 (c.shoal i z 0)) := by
    simpa using ((t.drift g hz p i θ).tendsto.add_const (c.shoal i z 0))
  filter_upwards [e.eventually (playable_open.mem_nhds (g.safe_shoal hz i)),
    t.smooth z hz, k.smooth z hz, sail_on hz] with b a u v s
  exact s.variation g hz u v a

lemma error_eq (i θ) :
    (fun b => hear i z θ (c.residual H b)) =ᶠ[𝓝[≠] (0:ℝ)]
      (fun b => play (c.port i z θ b (H b))) := by
  filter_upwards [t.smooth z hz, sail_on hz] with b u s
  exact s.error g hz u i θ

end Turnout

/-! ### Order bookkeeping -/

namespace Drop

lemma mono (h : Drop d n H) (hd : d' ≤ d) : Drop d' n H where
  slow z a := h.slow z (a.mono hd)
  phase z i a := h.phase z i (a.mono hd)
  wave z θ a := h.wave z θ (a.mono hd)

lemma down (h : Drop d n H) (hm : m ≤ n) : Drop d m H where
  slow z a := (h.slow z a).mono hm
  phase z i a := (h.phase z i a).mono hm
  wave z θ a := (h.wave z θ a).mono hm

lemma congr (h : Drop d n H) (e : H =ᶠ[𝓝[≠] (0:ℝ)] K) : Drop d n K where
  slow z a := (h.slow z a).congr (e.mono fun _ h => by simp only [h])
  phase z i a := (h.phase z i a).congr (e.mono fun _ h => by simp only [h])
  wave z θ a := (h.wave z θ a).congr (e.mono fun _ h => by simp only [h])

lemma zero : Drop d n 0 := ⟨fun _ _ => .zero, fun _ _ _ => .zero, fun _ _ _ => .zero⟩

lemma plain (u : State) : Drop d 0 (fun _ => u) :=
  ⟨fun _ _ => .const _, fun _ _ _ => .const _, fun _ _ _ => .const _⟩

lemma add (h : Drop d n H) (k : Drop d n K) : Drop d n (H+K) where
  slow z a := (h.slow z a).add (k.slow z a)
  phase z i a := (h.phase z i a).add (k.phase z i a)
  wave z θ a := (h.wave z θ a).add (k.wave z θ a)

lemma scale (h : Drop d n H) {f : ℝ → ℝ} (hf : Weak m f) :
    Drop d (m+n) (fun b => f b • H b) where
  slow z a := hf.smul (h.slow z a)
  phase z i a := hf.smul (h.phase z i a)
  wave z θ a := hf.smul (h.wave z θ a)

lemma smul (h : Drop d n H) {f : ℝ → ℝ} (hf : Weak 0 f) :
    Drop d n (fun b => f b • H b) := by simpa using h.scale hf

lemma sub (h : Drop d n H) (k : Drop d n K) : Drop d n (H-K) := by
  rw [sub_eq_add_neg]
  apply h.add
  simpa using! k.smul (.const (-1))

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Story} (h : ∀ i, Drop d n (f i)) :
    Drop d n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma of_sub (h : Drop d n H) (k : Drop d n (K-H)) : Drop d n K := by simpa using k.add h

lemma of_lower (h : Drop d 0 (lower n H)) : Drop d n H :=
  (h.scale (.mon n)).congr
    ((eventually_mem_nhdsWithin).mono fun _ hb => smul_inv_smul₀ (pow_ne_zero _ hb) _)

end Drop

lemma Folded.drop (h : Folded d H) : Drop d 0 H where
  slow z a := (h.slow z a).choose_spec.jet.leading.weak
  phase z i a := (h.phase z i a).choose_spec.jet.leading.weak
  wave z θ a := (h.wave z θ a).choose_spec.jet.leading.weak

namespace Cue

lemma mono (h : Cue d m n H u) (hd : d' ≤ d) : Cue d' m n H u :=
  Drop.mono h hd

lemma down {j} (h : Cue d m n H u) (hj : j ≤ n) : Cue d m j H u :=
  Drop.down h hj

lemma drop (h : Cue d m n H u) (hm : m ≤ n) : Drop d m H :=
  ((Drop.plain u).scale (.mon m)).of_sub (h.down hm)

lemma add_drop (h : Cue d m n H u) (k : Drop d n K) : Cue d m n (H+K) u := by
  rw [Cue, ← sub_add_eq_add_sub]
  exact Drop.add h k

lemma exact_note (h : ∀ z, punct d z → ∀ᶠ b in 𝓝[≠] (0:ℝ),
      (H b).1 z = b^m • u.1 z ∧ (∀ i, (H b).2.1 i z = b^m * u.2.1 i z) ∧
      ∀ θ, (H b).2.2 (z,θ) = b^m • u.2.2 (z,θ)) :
    Cue d m n H u where
  slow z a := Weak.zero.congr ((h z a).mono fun _ e => (sub_eq_zero.mpr e.1).symm)
  phase z i a := Weak.zero.congr ((h z a).mono fun _ e => (sub_eq_zero.mpr (e.2.1 i)).symm)
  wave z θ a := Weak.zero.congr ((h z a).mono fun _ e => (sub_eq_zero.mpr (e.2.2 θ)).symm)

end Cue

/-! ### Three outer laws on residuals -/

section
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma track_weak (z u : X) : Weak 1 (fun b => z + b^1 • u - z) := by
  simpa using (Weak.mon 1).smul (.const u)

lemma special {f : X → Y} {z u w : X} {x v : ℝ → X} {k : Y}
    (hf : ContDiffAt ℝ ∞ f z)
    (hx : Weak 2 (fun b => x b - (z + b^1 • u)))
    (hv : Weak 5 (fun b => v b - b^3 • w))
    (he : ∀ b : ℝ, fderiv ℝ f (z + b • u) w = b • k) :
    Trace 4 (fun b => fderiv ℝ f (x b) (v b)) (fun _ => k) := by
  simpa using Trace.tangent_special hf (track_weak z u) hx
    (ContinuousLinearMap.toSpanSingleton ℝ w)
    (ContinuousLinearMap.toSpanSingleton ℝ k)
    (P1.const (d := 0) (1 : ℝ)) (by simpa) (n := 3) (c := fun _ => 0) (v := v)
    (Trace.trace_zero_iff.mpr (by simpa))

end

namespace Turnout

variable [Reduced.ReducedAPI] (t : c.Turnout d H)
  (g : c.Shell d) (hz : punct d z) {i : Half} {θ : ℝ} {k : Readout}
include t g hz

lemma primary (p : Drop d 1 H) (q : c.Turnout d K)
    (r : Cue d n (n+1) K u) (s : Sketch d u)
    (e : fderiv ℝ play (c.shoal i z 0) (c.probeTape i z θ u) = k) :
    Trace n (fun b => hear i z θ (c.dResidual 0 H K b)) (fun _ => k) := by
  have h : Trace n (fun b => c.boat i z θ b (K b)) (fun _ => c.probeTape i z θ u) :=
    ⟨⟨0, .const _⟩, q.sail g hz r s i θ⟩
  rw [← e]
  exact (h.tangent (play_cd (g.safe_shoal hz i)) (t.drift g hz p i θ)).congr
    (t.change_eq g hz p q i θ).symm

lemma quartic (p : Cue d 1 2 H u) (s : Sketch d u) (q : c.Turnout d K)
    (r : Cue d 3 5 K v) (l : Sketch d v)
    (e : ∀ b : ℝ, fderiv ℝ play (c.shoal i z 0 + b • c.probeTape i z θ u)
      (c.probeTape i z θ v) = b • k) :
    Trace 4 (fun b => hear i z θ (c.dResidual 0 H K b)) (fun _ => k) :=
  (special (play_cd (g.safe_shoal hz i)) (t.port_cue g hz p s (by decide) i θ)
    (q.sail g hz r l i θ) e).congr (t.change_eq g hz (p.drop (by decide)) q i θ).symm

lemma secondary (p : Cue d 1 3 H u) (s : Sketch d u)
    (e : ∀ b : ℝ, play (c.shoal i z 0 + b • c.probeTape i z θ u) = b^2 • k) :
    Trace 2 (fun b => hear i z θ (c.residual H b)) (fun _ => k) := by
  have w := (t.port_cue g hz p s (by decide) i θ).comp_sub (play_cd (g.safe_shoal hz i))
    (t.drift g hz (p.drop (by decide)) i θ) (track_weak ..)
  simp only [pow_one, e] at w
  exact Trace.congr ⟨⟨0,.const _⟩, w⟩ (t.error_eq g hz i θ).symm

end Turnout

/-! ### Identification of the exterior readouts -/

section
variable (c)

/-- Linear exterior operator (absolute base). -/
def emanate (u : State) : Res :=
  (fun i z => c.D (c.φ i) (c.fork i u) (c.chart z) +
    c.h (c.φ i) (c.slow u) (c.chart z),
   fun (z,θ) => c.mean (c.slow u) (c.chart z) + c.W (c.phase 0 0) (c.wave u) (c.chart z,θ))

/-- The amplitude-only state. -/
def song (v : WaveFn) : State := (0,0,v)

abbrev voice (v : WaveFn) := c.wave (song v)

def duoResult (v : WaveFn) : Res :=
  (0, fun (z,θ) =>
    let x := c.chart z
    Reduced.qform.fastQuad (c.param x, c.base x) (grad (c.phase 0 0) x)
      (jFast (c.voice v) (x,θ)))

def voltaResult (v w : WaveFn) : Res :=
  (0, fun (z,θ) =>
    let x := c.chart z
    Reduced.qform.cross (c.param x, c.base x) (grad (c.phase 0 0) x)
      (jFast (c.voice v) (x,θ)) (jFast (c.voice w) (x,θ)))

def Unison (d : ℝ) (v : WaveFn) := ∀ z, punct d z →
  ∀ θ, c.W (c.phase 0 0) (c.voice v) (c.chart z, θ) = 0

end

namespace Shell

variable (g : c.Shell d) (hz : punct d z)
include g hz

lemma emanation [Reduced.ReducedAPI] (i θ u) :
    fderiv ℝ play (c.shoal i z 0) (c.probeTape i z θ u) =
      hear i z θ (c.emanate u) := by
  rw [Tape.clear_diff (g.safe_shoal hz i) rfl rfl rfl rfl]
  have hb : Reduced.Good (c.state (c.chart z)).2.1.1 := g.core.base_good (g.zone hz.1)
  apply Prod.ext
  · change dEik (c.base (c.chart z), grad (c.φ i) (c.chart z))
        (c.slow u (c.chart z), grad (c.fork i u) (c.chart z)) = c.D .. + c.h ..
    rw [dEik_formula (g.core.base_good (g.zone hz.1)), D, LC.vec, neg_dotProduct, neg_neg]
    rfl
  change Reduced.qform.dDel ((0, c.state (c.chart z)), jCov (c.phase 0 0) (c.chart z), 0)
      (c.probeTape i z θ u).args =
    (Reduced.form.lin _).resid _ + _
  rw [QForm.dDel_origin _ _ _ _ (Reduced.qform_smooth hb), Reduced.qform_one,
    Reduced.lin_resid hb]
  rfl

lemma fork_null (i) : GlobalK.eik (c.base (c.chart z), grad (c.φ i) (c.chart z)) = 0 := by
  have hm := rad_pos_iff.mp hz.2
  have hs := signed_mem i (g.dia hz.1) hm
  have ha := g.core.star
  have e := ha.grad_φ hs (signed_pos i hm)
  have h := (ha.wav hs).null
  rw [Cove.image, point_signed] at e h
  change symb (Reduced.psym (c.base (c.chart z))) _ = 0
  rw [e, symb_eq, Reduced.psym_decode, ← g.core.metric (g.zone hz.1),
    Matrix.smul_mulVec, dotProduct_smul, ← bil, h, smul_zero]

end Shell

section

variable (c : Cove) (i : Half) (z : V 4) (θ : ℝ)

abbrev rushJet (v : WaveFn) := jFast (c.voice v) (c.chart z, θ)

lemma song_probeTape (v : WaveFn) :
    c.probeTape i z θ (song v) = (0, ((0,0),0,c.rushJet z θ v), 0) := by
  have h : c.bend 0 (song v) = 0 := by ext; simp [bend, blend, song]
  rw [probeTape, dPlates, h, show c.fork i (song v) = 0 from rfl, jCov_zero,
    show c.slow (song v) = 0 from rfl, jet_zero]

def geyser (B : Fast (Ten ℝ)) : Tape :=
  let x := c.chart z
  ((1,0,c.param x),
   ((j2 c.base x, jCov (c.φ i) x), jCov (c.phase 0 0) x, B), 0)

lemma shoal_add_song (b : ℝ) (v : WaveFn) :
    c.shoal i z 0 + b • c.probeTape i z θ (song v) = c.geyser i z (b • c.rushJet z θ v) := by
  simp [shoal, song_probeTape, geyser]

end

namespace Shell

variable (g : c.Shell d) (hz : punct d z)
include g hz

lemma safe_geyser (i B) : c.geyser i z B ∈ playable :=
  ⟨g.core.base_good (g.zone hz.1), by
    change Reduced.Good (c.base _ + (0:ℝ) • _)
    simpa using g.core.base_good (g.zone hz.1)⟩

variable [Reduced.ReducedAPI]

lemma duet {v} (h : c.Unison d v) (i θ) (b : ℝ) :
    play (c.shoal i z 0 + b • c.probeTape i z θ (song v)) =
      b^2 • hear i z θ (c.duoResult v) := by
  rw [shoal_add_song, Tape.clear rfl rfl]
  refine Prod.ext ((g.fork_null hz i).trans (smul_zero (b^2)).symm) ?_
  have hb : Reduced.Good (c.state (c.chart z)).2.1.1 := g.core.base_good (g.zone hz.1)
  have h' : (Reduced.form.lin (c.state (c.chart z))).transport
      (jCov (c.phase 0 0) (c.chart z)) (c.rushJet z θ v).2.1 = 0 := h z hz θ
  change Reduced.qform.Del ((0, c.state (c.chart z)), jCov (c.phase 0 0) (c.chart z),
      b • c.rushJet z θ v) = _
  rw [QForm.Del_zero_smul _ _ _ _ (Reduced.qform_smooth hb), Reduced.qform_one,
    g.core.wave (g.zone hz.1), h', smul_zero, add_zero, zero_add]
  rfl

lemma volta (v) {w} (h : c.Unison d w) (i θ) (b : ℝ) :
    fderiv ℝ play (c.shoal i z 0 + b • c.probeTape i z θ (song v)) (c.probeTape i z θ (song w)) =
      b • hear i z θ (c.voltaResult v w) := by
  rw [shoal_add_song, song_probeTape, Tape.clear_diff (g.safe_geyser hz i _) rfl rfl rfl rfl]
  apply Prod.ext
  · change dEik _ 0 = b • (0 : ℝ)
    rw [map_zero, smul_zero]
  have hb : Reduced.Good (c.state (c.chart z)).2.1.1 := g.core.base_good (g.zone hz.1)
  have h' : (Reduced.form.lin (c.state (c.chart z))).transport
      (jCov (c.phase 0 0) (c.chart z)) (c.rushJet z θ w).2.1 = 0 := h z hz θ
  change Reduced.qform.dDel ((0, c.state (c.chart z)), jCov (c.phase 0 0) (c.chart z),
      b • c.rushJet z θ v) (0, 0, c.rushJet z θ w) = _
  rw [QForm.dDel_fast _ _ _ _ _ (Reduced.qform_smooth hb), Reduced.qform_one,
    h', zero_add, map_smul]
  rfl

end Shell

lemma hear_image {R S : ℝ → Res} (h : ∀ z, punct d z → ∀ i θ,
    Trace n (fun b => hear i z θ (R b)) (fun L => hear i z θ (S L))) :
    Image d .ext n R S :=
  .full (fun i z hz => (h z hz i 0).clm (.fst ..))
    (fun z θ hz => (h z hz .out θ).clm (.snd ..))

namespace Turnout

variable [Reduced.ReducedAPI] (t : c.Turnout d H) (g : c.Shell d)
include t g

/-- Standard swing, any order, any input profile. -/
theorem swing (p : Drop d 1 H) (q : c.Turnout d K) (r : Cue d n (n+1) K u) (s : Sketch d u) :
    Image d .ext n (c.dResidual 0 H K) (fun _ => c.emanate u) :=
  hear_image fun _ hz _ _ => t.primary g hz p q r s (g.emanation hz ..)

/-- The first quadratic residual of the leading wave. -/
theorem duet {w} (p : Cue d 1 3 H (song w)) (s : Sketch d (song w)) (h : c.Unison d w) :
    Image d .ext 2 (c.residual H) (fun _ => c.duoResult w) :=
  hear_image fun _ hz _ _ => t.secondary g hz p s (g.duet hz h _ _)

/-- Quartic residue due to an outgoing wave of order three. -/
theorem volta {w z} (p : Cue d 1 2 H (song w)) (s : Sketch d (song w))
    (q : c.Turnout d K) (r : Cue d 3 5 K (song z)) (l : Sketch d (song z)) (h : c.Unison d z) :
    Image d .ext 4 (c.dResidual 0 H K) (fun _ => c.voltaResult w z) :=
  hear_image fun _ hz _ _ => t.quartic g hz p s q r l (g.volta hz w h _ _)

end Turnout

end Cove

namespace Pier

open Cove hiding diamond
variable {n : ℕ} {d : ℝ} {c : Pier}

lemma Reg.folded {H : Hy Story} (h : c.Reg d H) : Ev (Folded d H) := by
  have p : Ev (∀ i : Half, BShape d (fun b z => (H b).2.1 i z / rho b z)) :=
    eventually_all.mpr fun i ↦ (h.phase i).shape c.a_pos
  have w : Ev (∀ θ, BShape d (fun b z => rho b z • (H b).2.2 (z,θ))) :=
    ev_forall.mpr fun θ => (h.wave θ).shape c.a_pos
  obtain ⟨m,t⟩ := h.trig
  filter_upwards [p,w,t,c.a_pos,h.mean.shape c.a_pos] with k p w t a s
  refine ⟨fun z hz => ⟨_, s.outer.choose_spec z hz⟩, fun z i hz ↦ ?_, fun z θ hz ↦ ?_⟩
  · have e : Rolled rho z :=
      .pure ((continuous_snd.continuousAt.eventually hz.eventually).mono fun _ h => spun_cd _ h)
    refine (e.smul ⟨_, (p i).outer.choose_spec z hz⟩).congr (.of_forall fun q hq ↦ ?_)
    simp [mul_div_cancel₀, (rho_pos hq q.2).ne']
  · have e : Rolled (fun b y => (rho b y)⁻¹) z :=
      .pure ((continuous_snd.continuousAt.eventually hz.eventually).mono fun _ h =>
        (spun_cd _ h).inv (spun _ h).ne')
    have u (τ) : Rolled (fun b y => (H b).2.2 (y,τ)) z :=
      (e.smul ⟨_, (w τ).outer.choose_spec z hz⟩).congr
        (.of_forall fun q hq => inv_smul_smul₀ (rho_pos hq q.2).ne' _)
    have l (i : Trig.Index m) :
        Rolled (fun _ (q : V 4 × ℝ) => Trig.wt i q.2) (z,θ) :=
      .pure (.of_forall fun _ => ((Trig.trig_wt i).contDiff.comp contDiff_snd.snd).contDiffAt)
    refine (Rolled.sum (s := Finset.univ) (fun i => (l i).smul
      ((u (Trig.node i)).through (p := Prod.fst) (y := (z,θ))
        (.of_forall fun _ => contDiffAt_fst)))).congr ?_
    have hb : ∀ᶠ b in 𝓝 (0 : ℝ), |b| < min c.a 1 :=
      (continuous_abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using lt_min a zero_lt_one)))
    filter_upwards [continuous_fst.continuousAt.eventually hb,
      continuous_snd.fst.continuousAt.eventually hz.eventually] with q a y hq
    exact (t _ ⟨hq,a.le⟩ _ y.1).1.reconstruct _

lemma Reg.turnout {H : Hy Story} (r : c.Reg d H) (g : c.Hall d) : Ev (c.c.Turnout d H) := by
  have q : Ev (∀ z, punct d z → ∀ᶠ b in 𝓝[≠] (0:ℝ), c.c.Smooth b z (H b)) := by
    filter_upwards [c.a_pos, r.smooth g] with i a h z hz
    exact (eventually_bOK a).mono fun b hb => h b hb z hz.1
  have w : Ev (∀ z, punct d z → ∀ θ n, Weak n (fun b => c.c.foil z θ b (H b))) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    by_cases t : c.Cold z
    · have : Ev (∀ θ n, Weak n (fun b => rho b z • (H b).2.2 (z,θ))) :=
        ev_forall.mpr fun θ => r.silent θ z hz t
      filter_upwards [g.shell, this, q, r.folded, hz] with i g h q f z'
      exact sheen_if g z' f (q _ z') h
    · filter_upwards [g.mask_end hz t] with i h θ n
      exact Weak.zero.congr (h.mono fun b e => by simp [foil, needlework, e])
  filter_upwards [r.folded, q, w] with i f q w using ⟨f,q,w⟩

lemma Reg.drop {H : Hy Story} (h : c.Reg d (lower n H)) : Ev (Drop d n H) :=
  h.folded.mono fun a => a.drop.of_lower

lemma Fit.drop {H : Hy Story} (h : c.Fit d 2 H) : Ev (Drop d 1 H) := h.first.drop

end Pier

/-! ## Radar

Shared mechanism for comparing with exterior readings. -/

namespace Cove

variable (c : Cove)

def ping (z : V 4) (i : Half) (u : State) :=
  (c.media u (c.chart z), grad (c.φ i + c.fork i u) (c.chart z))

def dPing (z : V 4) (i : Half) (u : State) :=
  (c.slow u (c.chart z), grad (c.fork i u) (c.chart z))

def scope (z : V 4) (a : Option Half) (b θ : ℝ) (u : State) : QForm.Args Reduced.Param SymIx :=
  ((b^4, c.param (c.chart z), j2 (c.media u) (c.chart z)),
    a.elim 0 (fun i ↦ jCov (c.φ i + c.fork i u) (c.chart z)),
    jFast (c.wave u) (c.chart z,θ))

def dScope (z : V 4) (a : Option Half) (θ : ℝ) (u : State) : QForm.Args Reduced.Param SymIx :=
  ((0, 0, j2 (c.slow u) (c.chart z)),
    a.elim 0 (fun i ↦ jCov (c.fork i u) (c.chart z)),
    jFast (c.wave u) (c.chart z,θ))

/-- Overlap observations for a story and its variation. -/
structure Watch (z : V 4) (a : Option Half) (f : MeanFn) (H D : Story) : Prop where
  phase (i) : a = some i → ∀ᶠ b in 𝓝[≠] (0:ℝ),
    (c.residual H b).1 i z = GlobalK.eik (c.ping z i (H b))
  wave (θ) : ∀ᶠ b in 𝓝[≠] (0:ℝ),
    (c.residual H b).2 (z,θ) = Reduced.qform.Del (c.scope z a b θ (H b))
  phaseD (i) : a = some i → ∀ᶠ b in 𝓝[≠] (0:ℝ),
    (c.dResidual f H D b).1 i z = dEik (c.ping z i (H b)) (c.dPing z i (D b))
  waveD (θ) : ∀ᶠ b in 𝓝[≠] (0:ℝ),
    (c.dResidual f H D b).2 (z,θ) =
      Reduced.qform.dDel (c.scope z a b θ (H b)) (c.dScope z a θ (D b)) -
        b^4 • f (c.chart z)

variable {c} {z : V 4} {a : Option Half} {b d : ℝ} {u v : State} {i : Half} {H : Story}

structure Bright (c : Cove) (b : ℝ) (z : V 4) (θ : ℝ) (u : State) : Prop where
  slow : Reduced.Good (c.media u (c.chart z))
  physical : Reduced.Good (c.media u (c.chart z) + b^4 • c.wave u (c.chart z,θ))

lemma bright_of_tape {θ} (hb : b ≠ 0) (h : c.tape i b z θ u ∈ playable) :
    c.Bright b z θ u := by
  refine ⟨h.1, ?_⟩
  rw [← rho_mul_frac hb z, mul_comm, mul_smul]
  exact h.2

lemma fixed_site (hz : Polar.diamond d z) :
    ∃ s : Face, s.Site d z ∧ ∀ b, s.path z b = z := by
  by_cases h : sp z = 0
  · exact ⟨.int,Ray.dia_time hz,fun b => by simpa [Face.path,sh,h] using tx_sp z⟩
  · exact ⟨.ext,⟨hz,rad_pos_iff.mpr h⟩,fun _ => rfl⟩

lemma Runs.bright (r : c.Runs d 1 H) (g : c.Shell d) (hz : Polar.diamond d z) (θ) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), c.Bright b z θ (H b) := by
  obtain ⟨s,a,e⟩ := fixed_site hz
  obtain ⟨x,p,w⟩ := r.limit g a .out θ
  filter_upwards [self_mem_nhdsWithin,
    w.tendsto_of_sub.eventually (playable_open.mem_nhds p)] with b hb h
  change c.tape _ _ _ _ _ ∈ playable at h
  rw [e] at h
  exact bright_of_tape hb h

structure Listening (c : Cove) (z : V 4) (a : Option Half) (b : ℝ) : Prop where
  core : c.Core
  hz : Polar.diamond c.maxT z
  ne : b ≠ 0
  target (i : Half) : a = some i → frac b z ≤ 1/4 ∧ 1/2 ≤ aim i (sp z)

def Rest (c : Cove) (z : V 4) (a : Option Half) (u : State) : Prop :=
  a = none → ∀ θ, c.wave u =ᶠ[𝓝 (c.chart z,θ)] 0

lemma Rest.line (h : c.Rest z a u) (k : c.Rest z a v) (t : ℝ) : c.Rest z a (u+t•v) := by
  intro n θ
  filter_upwards [h n θ,k n θ] with y h k
  change c.wave u y + t • c.wave v y = 0
  rw [h,k,Pi.zero_apply,smul_zero,add_zero]

lemma Rest.quiet (p : c.Rest z none u) (θ) : jFast (c.wave u) (c.chart z,θ) = 0 := by
  rw [jFast_congr (p rfl θ), jFast_zero]

namespace Listening

section
variable (s : c.Listening z (some i) b)
include s

lemma small : frac b z < 7/10 := (s.target i rfl).1.trans_lt (by norm_num)

lemma blend (u) : c.branch b u i =ᶠ[𝓝 (c.chart z)] c.φ i + c.fork i u :=
  s.core.branch_germ s.hz s.ne s.small u i

lemma phase (u) : c.phase b u =ᶠ[𝓝 (c.chart z)] c.φ i + c.fork i u :=
  (s.core.phase_branch s.hz s.ne s.small
    (lt_of_lt_of_le (by norm_num) (s.target i rfl).2) u).trans (s.blend u)

lemma read_phase (u) : c.eik b u i z = GlobalK.eik (c.ping z i u) := by
  unfold Cove.eik; dsimp only
  rw [grad_congr (s.blend u)]
  rfl

variable (hu : c.Smooth b z u) (hv : c.Smooth b z v)
include hu hv

lemma phased_line (t : ℝ) :
    jCov (c.φ i + c.fork i (u+t•v)) (c.chart z) =
      jCov (c.φ i + c.fork i u) (c.chart z) + t • jCov (c.fork i v) (c.chart z) := by
  rw [map_add,map_smul, ← add_assoc, ← jCov_smul]
  exact reads_jCov.add
    (cd2 ((hu.branch s.core s.hz s.ne i).congr_of_eventuallyEq (s.blend u).symm))
    (cd2 ((hv.fork i).const_smul t))

lemma signal_line (t : ℝ) :
    c.ping z i (u+t•v) = c.ping z i u + t • c.dPing z i v :=
  Prod.ext (add_assoc _ _ _).symm (congrArg Prod.fst (s.phased_line hu hv t))

lemma read_phase_diff (h : c.Bright b z 0 u) (f) :
    (c.dError f b u v).1 i z = dEik (c.ping z i u) (c.dPing z i v) := by
  have a : ContDiffAt ℝ ∞ GlobalK.eik (c.ping z i u) := eik_cd h.slow
  simp only [dError, s.read_phase, s.signal_line hu hv]
  exact HasDerivAt.deriv ((a.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _)

end

variable (s : c.Listening z a b)
include s

lemma scope_line (hu : c.Smooth b z u) (hv : c.Smooth b z v) (t θ : ℝ) :
    c.scope z a b θ (u+t•v) = c.scope z a b θ u + t • c.dScope z a θ v := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · exact (by simp : b^4 = b^4 + t • (0 : ℝ))
  · exact (by simp : c.param (c.chart z) = c.param (c.chart z) + t • (0 : Reduced.Param))
  · change j2 (c.media (u+t•v)) (c.chart z) =
      j2 (c.media u) (c.chart z) + t • j2 (c.slow v) (c.chart z)
    have e : c.media (u+t•v) = c.media u + t • c.slow v := by
      rw [media_eq, media_eq, map_add, map_smul, add_assoc]
    rw [e, ← jet_smul]
    exact jet_add (hu.mean s.core s.hz) (hv.slow.const_smul t)
  · cases a
    · simp [scope,dScope]
    · exact s.phased_line hu hv t
  · change jFast (c.wave u + t • c.wave v) (c.chart z,θ) =
      jFast (c.wave u) (c.chart z,θ) + t • jFast (c.wave v) (c.chart z,θ)
    rw [← jFast_smul]
    exact jFast_add (cd2 (hu.wave θ)) (cd2 ((hv.wave θ).const_smul t))

lemma foil_edge (p : c.Rest z a u) (θ) : c.foil z θ b u = 0 := by
  change needlework z b • (jFast (c.wave u) (c.chart z,θ)).2.2 = _
  cases a
  · rw [p.quiet]
    exact smul_zero _
  · obtain ⟨hp,hc⟩ := s.target _ rfl
    simp [needlework,mask_eq_one hp hc]

lemma read_wave [Reduced.ReducedAPI] (p : c.Rest z a u) (θ) :
    c.defect b u (z,θ) = Reduced.qform.Del (c.scope z a b θ u) := by
  change (hear .out z θ (c.error b u)).2 = _
  rw [plain_play s.ne, Tape.clear rfl (s.foil_edge p θ)]
  let x := c.chart z
  let J := (b^4, c.param x, j2 (c.media u) x)
  change Reduced.qform.Del (J, jCov (c.phase b u) (c.chart z), jFast (c.wave u) (c.chart z,θ)) = _
  cases a
  · simp only [scope, p.quiet, x, J, QForm.Del_no_amp]
  · rw [jCov_congr (s.phase u)]
    rfl

lemma read_wave_diff [Reduced.ReducedAPI] (hu : c.Smooth b z u) (hv : c.Smooth b z v)
    (p : c.Rest z a u) (q : c.Rest z a v) (θ)
    (h : c.Bright b z θ u) (f) :
    (c.dError f b u v).2 (z,θ) =
      Reduced.qform.dDel (c.scope z a b θ u) (c.dScope z a θ v) -
        b^4 • f (c.chart z) := by
  have a : ContDiffAt ℝ ∞ Reduced.qform.Del (c.scope z a b θ u) :=
    QForm.cd_Del _ _ _ _ _ (Reduced.qform_smooth h.slow) (Reduced.qform_smooth h.physical)
  simp only [dError, s.read_wave (p.line q _), s.scope_line hu hv]
  exact congrArg (· - _) (HasDerivAt.deriv
    ((a.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _))

end Listening

end Cove

namespace Pier

/-- Can safely listen to these radar readings, even without restricting to
a literal overlap. -/
def Ear (p : Pier) (z : Hy (V 4)) : Option Half → Prop
  | none => p.Cold z
  | some i => Ev (0 < rz z ∧ 1/2 ≤ aim i (sp z))

variable {p : Pier} {z : Hy (V 4)} {a : Option Half} {d : ℝ} {H D : Hy Story}

lemma Ear.listening (e : p.Ear z a) (g : p.Hall d) (hz : Ev (diamond d z)) :
    Ev (∀ᶠ b in 𝓝[≠] (0:ℝ), p.c.Listening z a b) := by
  cases a with
  | none =>
    exact (g.shell.and hz).mono fun h ↦ eventually_mem_nhdsWithin.mono fun _ hb ↦
      ⟨h.1.core,h.1.dia h.2,hb,by simp⟩
  | some i =>
    unfold Ear at e
    filter_upwards [g.shell,hz,e] with k g hz e
    filter_upwards [self_mem_nhdsWithin, (frac_lim e.1).eventually
      (ge_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with b hb hp
    exact ⟨g.core,g.dia hz,hb,by rintro i e'; cases e'; exact ⟨hp,e.2⟩⟩

lemma Ear.rest (e : p.Ear z a) (g : p.Hall d) (h : p.Reg d H)
    (hz : Ev (diamond d z)) (ha : Away z) :
    Ev (∀ b, bOK p.a b → p.c.Rest z a (H b)) := by
  cases a
  · filter_upwards [g.shell,hz,g.hush_germ h hz ha e] with k g hz t b hb _ θ
    filter_upwards [(g.core.lim (g.dia hz)).comp
      (continuous_fst.continuousAt (x := (p.c.chart z,θ))) |>.eventually t] with y e
    exact e b hb y.2
  · exact .of_forall (by simp [Cove.Rest])

theorem Ear.watch [Reduced.ReducedAPI] (e : p.Ear z a) (g : p.Hall d)
    (h : p.Fit d 2 H) (k : p.Reg d D) (hz : Ev (diamond d z)) (ha : Away z) :
    Ev (∀ f, p.c.Watch z a f H D) := by
  filter_upwards [g.shell,hz,p.ω.a_pos,e.listening g hz,
    e.rest g h.reg hz ha,e.rest g k hz ha,
    h.reg.smooth g,k.smooth g,h.first.runs g] with t g hz ap s u v h k r f
  have b := eventually_bOK ap
  refine ⟨?_,?_,?_,?_⟩
  · rintro i rfl
    filter_upwards [s] with b s using s.read_phase _
  · intro θ
    filter_upwards [s,b] with b s hb using s.read_wave (u b hb) θ
  · rintro i rfl
    filter_upwards [s,b,r.bright g hz 0] with b s hb a
    exact s.read_phase_diff (h b hb _ hz) (k b hb _ hz) a f
  · intro θ
    filter_upwards [s,b,r.bright g hz θ] with b s hb a
    exact s.read_wave_diff (h b hb _ hz) (k b hb _ hz) (u b hb) (v b hb) θ a f

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
