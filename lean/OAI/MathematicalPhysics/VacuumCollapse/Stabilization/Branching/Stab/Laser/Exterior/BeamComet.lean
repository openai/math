module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Wedge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamSignal
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Medium
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailAdapter
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Beam decoding: the gain at the tip

See Hl, [V] K. We finish the proof of the beam decoding contract
(`BeamDecoderAPI`) by checking the estimate precisely at tiny
lens radii. This file supplies the regularity, LC-field criterion
and coordinate transfer called for at the end of `Beam.Signal`.

* `Climate`: general consequence of the zoom expansions, through
  first variation. Crucial to take it in the moving frame.
* Criteria for the actual fields, working with linear paths in the
  Eulerian variables, making spacetime field recharting exact.
* `Orbit`: concluding gain in Eulerian coordinates, assuming
  joint smoothness and the comoving criteria.
* `Breeze`: joint smoothness from the moving-chart bounds
  (no need to apply a joint implicit function theorem here).
* Assembly (`Flood.comet`, license below).
-/

set_option autoImplicit false

noncomputable section

section
namespace Board
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open _root_.Filter _root_.Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology Real _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genInjectivity false
set_option genSizeOf false
attribute [local irreducible] AllJetAt

/-!
## From joint zoom expansions to indicial gains

For points in the comoving frame satisfying the zoom criterion,
we can read joint zoom expansions pointwise along smooth paths,
including external parameter derivatives.

No differentiated expansion at nonzero variation parameter is
necessary: only joint local differentiability (through finite
orders) and the expansion to order one in the variation parameter.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

section
variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint differentiability criterion at a point. -/
def Frost (f : Hy (ℝ → P → X → E)) (p : Hy P) (x : Hy X) :=
  ∀ k : ℕ, Ev (ContDiffAt ℝ k (fun q => f q.1 q.2.1 q.2.2) (0, p, x))

variable {x : Hy X} {f g : Hy (ℝ → P → X → E)}

namespace Frost

lemma slope (h : Frost f p x) :
    Ev (∀ᶠ q in 𝓝 (p, x), HasDerivAt (fun s => f s q.1 q.2) (deriv (fun s => f s q.1 q.2) 0) 0) := by
  filter_upwards [h 1] with _ h
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (h.eventually (by decide))] with q h
  exact ((h.comp (f := fun s => (s, q)) 0 (by fun_prop)).differentiableAt (by decide)).hasDerivAt

lemma cong (h : Frost f p x)
    (e : Ev (∀ᶠ q in 𝓝 (0, p, x), g q.1 q.2.1 q.2.2 = f q.1 q.2.1 q.2.2)) :
    Frost g p x := fun n => ((h n).and e).mono fun ⟨h, e⟩ => h.congr_of_eventuallyEq e

lemma comp {F : Hy (ℝ → P → Y → E)} {G : Hy (ℝ → P → X → Y)}
    (h : Frost F p (G 0 p x)) (k : Frost G p x) :
    Frost (fun s q => F s q ∘ G s q) p x := by
  intro n
  filter_upwards [h n, k n] with _ h k
  exact h.comp (0, p, x) (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk k))

lemma point (h : Frost f p x) {y : Hy X} (e : Ev (x = y)) :
    Frost f p y := by
  intro n
  filter_upwards [h n, e] with _ h e using (by rwa [← e])

lemma comp' {F : Hy (ℝ → P → Y → E)} {G : Hy (ℝ → P → X → Y)} {y : Hy Y}
    (h : Frost F p y) (k : Frost G p x) (e : Ev (G 0 p x = y)) :
    Frost (fun s q => F s q ∘ G s q) p x :=
  comp (h.point (e.mono Eq.symm)) k

lemma stationary {G : Hy (X → E)}
    (h : Ev (ContDiffAt ℝ ∞ G x)) :
    Frost (fun _ _ => G) p x := by
  intro n
  filter_upwards [h] with _ h
  exact (h.of_le (WithTop.coe_le_coe.mpr le_top)).comp ((0:ℝ), p, x) contDiffAt_snd.snd

end Frost
end

open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
local notation "Field" => LC SymIx ℝ
local notation "Mist" => ℝ → P → Sp → Field

private def leadL (r : Rates) : Field →L[ℝ] Field :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.leading r
    map_add' := by
      simp [LC.leading, LC.w, LC.a, LC.b, Matrix.single_add, mul_add, add_smul, add_sub_add_comm,
        Pi.single_add]
      intros
      abel
    map_smul' := by
      simp [LC.leading, LC.w, LC.a, LC.b]
      intro m a b
      rw [← Pi.single_smul, smul_sub, smul_smul, mul_left_comm m]
  }

private def pushL (j : Jet2 Sp) : Field →L[ℝ] Field :=
  LinearMap.toContinuousLinearMap {
    toFun := (·.push j)
    map_add' _ _ := LC.add_push ..
    map_smul' _ _ := LC.smul_push ..
  }

def tangentField (f : Mist) (p) (y) := deriv (fun s => f s p y) 0

/-- Inputs at the point only. -/
structure Climate (U : Set P) (S : Sector) (A : Hy (ℝ → ℝ)) (δ : ℝ)
    (f : Hy Mist) (p : Hy P) (k : Hy ℝ) (x : Hy Sp) : Prop where
  hp : Ev (p ∈ U)
  point : ZoomAt S k x
  base : JointZoom .base U S 1 δ (f 0)
  tangent : JointZoom .base U S A δ (tangentField f)
  unit : indC (f 0 p) (x 0) ≐ 1
  field : Frost f p (S.r.roll k x)
  ray : Frost (fun s q => redLC (f s q)) p (x 0)

namespace Climate

variable {S : Sector} {A : Hy (ℝ → ℝ)} {δ : ℝ} {f : Hy (ℝ → P → Sp → Field)} {k : Hy ℝ} {x : Hy Sp}
    (h : Climate U S A δ f p k x)
include h

lemma red :
    Reel (A (x 0)) 1 (fun s q => redLC (f s q)) p (x 0) := by
  have a := h.tangent.red _ _ h.hp h.point.time
  refine .of_hasDeriv h.ray (h.base.red _ _ h.hp h.point.time) ?_ h.ray.slope
  simpa only [mul_one] using! a

private lemma ne :
    1 ≲[Budget.base] (redLC (f 0 p) (x 0)).w :=
  Budget.base.of_bound (h.unit.2.trans (by
    simpa only [one_mul] using! Bound.mul (.const (-2 : ℝ))
      (.refl (redLC (f 0 p) (x 0)).w)))

lemma rate :
    Reel (A (x 0)) 1 (fun s q => indR S.r (f s q)) p (x 0) :=
  h.red.redR (.const (.const _)) h.ne

private lemma red_x :
    Reel (A (x 0)) 1 (fun s q (y : Sp) => redLC (f s q) (y 0)) p x :=
  (JetRoute.clm (ContinuousLinearMap.proj (φ := fun _ : Fin 4 => ℝ) 0)).roll h.red

private lemma top :
    Reel (A (x 0)) 1 (fun s q => topLC S.r (f s q)) p x :=
  h.red_x.map (leadL S.r)

private lemma zfrost : Frost (fun s q => S.r.zLC k (f s q)) p x := by
  have g := h.field.comp (G := fun _ _ => S.r.roll k)
    (.stationary (.of_forall (S.r.contDiff_roll _).contDiffAt))
  intro n
  filter_upwards [g n] with _ g
  have e : ContDiffAt ℝ n (j2 (S.r.unroll k)) (S.r.roll k x) :=
    j2_cd (S.r.contDiff_unroll k).contDiffAt le_rfl
  have d : ContDiffAt ℝ n (fun z => S.r.d k (z.2.2 0)) ((0:ℝ), p, x) :=
    (S.r.contDiff_d k).contDiffAt.comp _ (by fun_prop)
  have u := e.comp ((0:ℝ), p, x) ((S.r.contDiff_roll k).contDiffAt.comp
    ((0:ℝ), p, x) contDiffAt_snd.snd)
  have t := LC.push_cd.contDiffAt.comp ((0:ℝ), p, x) (g.prodMk u)
  exact d.smul t

lemma error :
    Reel (A (x 0)) (S.r.d k (x 0) ^ δ)
      (fun s q y => S.r.zLC k (f s q) y - topLC S.r (f s q) y) p x := by
  refine .of_hasDeriv (fun n => ((h.zfrost n).and (h.top.cd n)).mono fun ⟨a, b⟩ => a.sub b)
    ?_ (h.tangent.error h.hp h.point) ?_
  · simpa only [Pi.one_apply, one_mul] using! h.base.error h.hp h.point
  · filter_upwards [h.field.slope, h.ray.slope] with _ g r
    have n := (continuous_fst.prodMk ((S.r.contDiff_roll (k := 0) k).continuous.comp
      continuous_snd)).tendsto (p, x)
    have e : Continuous (fun z : P × Sp => (z.1, z.2 0)) := by fun_prop
    filter_upwards [n.eventually g, (e.tendsto _).eventually r] with z g r
    exact (((pushL (j2 (S.r.unroll k) (S.r.roll k z.2))).hasFDerivAt.comp_hasDerivAt _ g
      ).const_smul (S.r.d k (z.2 0))).sub ((leadL S.r).hasFDerivAt.comp_hasDerivAt _ r)

lemma fair {η : Hy ℝ} (gain : S.r.d k (x 0) ^ δ ≲ η) (bd : η ≲ 1) :
    Fair (A (x 0)) η (fun s q => S.r.zLC k (f s q))
      (fun s q => indR S.r (f s q)) p x :=
  Nice.of_leading (r := fun _ _ => S.r) h.red_x (.const (.const _)) h.ne
    (h.error.mono (Budget.base.of_bound gain)) (Budget.base.of_bound bd)

end Climate
end

/-!
## Smooth spacetime operators with parameters

For joint smoothness through first variation (joint smoothness
of *a path realizing* the variation), we only need to assume
smoothness and validity at base points.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

namespace Frost

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x : Hy X} {f : Hy (ℝ → P → X → E)} {g : Hy (ℝ → P → X → F)}

lemma prod (h : Frost f p x) (k : Frost g p x) :
    Frost (fun s q y => (f s q y, g s q y)) p x :=
  fun n => ((h n).and (k n)).mono fun ⟨h, k⟩ => h.prodMk k

lemma pi {ι : Type} [Fintype ι] {g : Hy (ℝ → P → X → ι → E)}
    (h : ∀ i, Frost (fun s q y => g s q y i) p x) :
    Frost g p x :=
  fun n => (eventually_all.mpr (fun i => h i n)).mono fun _ h => contDiffAt_pi.mpr h

lemma dir (h : Frost f p x) (v : X) :
    Frost (fun s q => trackD v (f s q)) p x := by
  intro n
  filter_upwards [h (n+1)] with _ h
  refine (ContDiffAt.fderiv (𝕜 := ℝ) (n := ↑(n+1:ℕ))
    (f := fun q => f q.1 q.2.1)
    ?_ contDiffAt_snd.snd ?_).clm_apply contDiffAt_const
  · exact h.comp (((0:ℝ), p, x), x) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  · simp

lemma line {a b : Hy ℝ} {F G : Hy (P → X → E)}
    (hf : AllJetAt .base a (Function.uncurry F) (p, x))
    (hg : AllJetAt .base b (Function.uncurry G) (p, x)) :
    Frost (fun s q y => F q y + s • G q y) p x := by
  intro n
  filter_upwards [all_cd hf n, all_cd hg n] with _ h k
  exact (h.comp ((0:ℝ), p, x) contDiffAt_snd).add (contDiffAt_fst.smul (k.comp ((0:ℝ), p, x) contDiffAt_snd))

variable {x : Hy Sp} {f : Hy (ℝ → P → Sp → E)}

lemma one (h : Frost f p x) :
    Frost (fun s q => j1 (f s q)) p x :=
  h.prod (pi fun i => h.dir (Pi.single i 1))

lemma two (h : Frost f p x) :
    Frost (fun s q => j2 (f s q)) p x :=
  h.one.prod (pi fun i => pi fun j => (h.dir (Pi.single j 1)).dir (Pi.single i 1))
end Frost

open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame

structure Track (a : ℕ) (f : Hy (ℝ → P → ℝ → Slot a)) (p : Hy P) (t : Hy ℝ) : Prop where
  slot : Frost f p t
  ok : Ev ((f 0 p t).OK)

variable {x : Hy Sp}

namespace Track

variable {a : ℕ} {f : Hy (ℝ → P → ℝ → Slot a)}

private lemma via (h : Track a f p (x 0)) :
    Frost (fun s q (y : Sp) => f s q (y 0)) p x :=
  h.slot.comp (x := x) (G := fun _ _ y => y 0) (.stationary (.of_forall (by fun_prop)))

lemma chart_frost (h : Track a f p (x 0)) :
    Frost (fun s q => chart (f s q)) p x := by
  intro n
  filter_upwards [h.via n] with _ h
  exact ContDiffAt.tx (by fun_prop) (Slot.cd_X h contDiffAt_snd.snd.sp)

lemma inv_frost (h : Track a f p (x 0)) :
    Frost (fun s q => unchart (f s q)) p x := by
  intro n
  filter_upwards [h.via n, h.ok] with _ h e
  exact ContDiffAt.tx (by fun_prop) (Slot.cd_inv h contDiffAt_snd.snd.sp e)

lemma right {t : Hy ℝ} (h : Track a f p t) (n : ℕ) :
    Ev (∀ᶠ q in 𝓝 (0, p, t), (f q.1 q.2.1 q.2.2).OK ∧
      ContDiffAt ℝ n (f q.1 q.2.1) q.2.2) := by
  filter_upwards [h.slot n, h.ok] with _ h e
  filter_upwards [h.continuousAt.eventually e.eventually, h.eventually (by simp)] with q e h
  exact ⟨e, h.comp (f := fun s => (q.1, q.2.1, s)) q.2.2 (by fun_prop)⟩

end Track

variable {θ : Turf} {f : Hy (ℝ → P → Cusp.Input θ)}

/-- Smoothness inputs for a family. Point is in aligned coordinates. -/
structure Rink (f : Hy (ℝ → P → Cusp.Input θ)) (p : Hy P) (x : Hy Sp) : Prop where
  rail : Track θ.a (fun s q => (f s q).frame) p (x 0)
  setting : Frost (fun s q => (f s q).s.uncurry) p (chart (f 0 p).frame x)
  field : Frost (fun s q => (f s q).u.uncurry) p (chart (f 0 p).frame x)
  good : Ev (Reduced.Good ((f 0 p).u.uncurry (chart (f 0 p).frame x)))

namespace Rink

variable (h : Rink f p x)
include h

lemma env : Frost (fun s q => (f s q).env) p (chart (f 0 p).frame x) :=
  h.setting.one.prod (fun _ => .of_forall contDiffAt_const)

lemma lc : Frost (fun s q => (f s q).lc) p (chart (f 0 p).frame x) := by
  have a : Frost (fun _ _ => Reduced.form.lin) p
      ((f 0 p).env (chart (f 0 p).frame x), j2 (f 0 p).u.uncurry (chart (f 0 p).frame x)) :=
    .stationary (h.good.mono fun g => Form.smoothAt.lin (Reduced.form_smoothAt g))
  exact a.comp (h.env.prod h.field.two)

lemma alc : Frost (fun s q => (f s q).alc) p x := by
  have i := (Track.inv_frost (x := chart (f 0 p).frame x) h.rail).two
  have c := (h.lc.prod i).comp (x := x) h.rail.chart_frost
  intro n
  filter_upwards [c n] with _ c
  have t := LC.push_cd.contDiffAt.comp ((0:ℝ), p, x) c
  exact t

end Rink
end

/-!
## The indicial gain for the actual sector operator

The comoving LC field and its leading rate satisfy the hypotheses
of the indicial gain. We need no bound across the red ray: it's
enough to use the stem for the ray evaluation and treat sector
and ray separately.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame

variable {θ : Turf} {B : Board θ}

section
variable (B) (l v : Lilt θ)

def gLine (s : ℝ) := B.gInput l + s • B.dgInput v

def lcLine (s : ℝ) : Sp → LC SymIx ℝ :=
  withRay (B.gLine l v s).alc (B.stemLine l v s).alc

def chill (shift s : ℝ) :=
  B.S.r.zLC shift (B.gLine l v s).alc

def glass (s : ℝ) := (B.gLine l v s).frame

lemma gLine_zero : B.gLine l v 0 = B.gInput l := by simp [gLine]
lemma stemLine_zero : B.stemLine l v 0 = B.stem l := by simp [stemLine]

lemma glass_zero : B.glass l v 0 = l.frame := by rw [glass, gLine_zero]; rfl

lemma lcLine_zero : B.lcLine l v 0 = B.actualLC l := by
  rw [lcLine, gLine_zero, stemLine_zero]
  rfl

lemma lcLine_deriv (x) :
    deriv (fun s => B.lcLine l v s x) 0 = B.dActualLC l v x := by
  by_cases h : sp x = 0 <;> simp [lcLine, withRay, h, dActualLC] <;> rfl

lemma line_rate (s) : indR B.S.r (B.lcLine l v s) = B.tapeRate l v s := by
  have e : (B.stemLine l v s).r = B.S.r := by
    change B.S.r + s • 0 = _
    rw [smul_zero, add_zero]
  funext t
  rw [indR, lcLine, rayLC, tapeRate, Cusp.Input.redR, e]
  rfl

end
variable {l : Hy (P → Lilt θ)} {v : Hy (P → Duo (Lilt θ))} {z : Hy ℂ}
variable [Cusp.Engine]

lemma MediumPair.track (h : B.Medium U l) (d : B.MediumPair z U l v) (i : Bool)
    (hp : Ev (p ∈ U)) (t : Hy ℝ) :
    Track θ.a (fun s q => B.glass (l q) (v q i) s) p t where
  slot := Frost.line (h.ready.slots p hp t).fst ((d.variation i).slots p hp t).fst
  ok := by
    simp only [glass_zero]
    exact (hp.and h.ready.well).mono fun ⟨hp, h⟩ => (h p hp).ok t trivial

omit [Cusp.Engine] in
lemma line_settings (B : Board θ) (l v s) :
    (B.gLine l v s).s.uncurry = B.τ.tip.s.uncurry := by
  have e : (B.gLine l v s).s = B.τ.tip.s := by
    change B.τ.tip.s + s • 0 = _
    simp
  rw [e]

lemma Medium.setting_frost (h : B.Medium U l) (hp : Ev (p ∈ U))
    (i : Bool) (x : Hy Sp) :
    Frost (fun s q => (B.gLine (l q) (v q i) s).s.uncurry) p x := by
  simp only [line_settings]
  exact .stationary (.of_forall (h.setting_cd hp).contDiffAt)

lemma MediumPair.tip_rink (h : B.Medium U l) (d : B.MediumPair z U l v)
    (hp : Ev (p ∈ U)) (i : Bool) (t : Hy ℝ) :
    Rink (fun s q => B.stemLine (l q) (v q i) s) p (tx t 0) where
  rail := d.track h i hp _
  setting := h.setting_frost hp (v := v) i _
  field := Frost.line (h.ready.stem _ hp _ (.of_forall trivial))
    ((d.variation i).stem _ hp _ (.of_forall trivial))
  good := by
    simp only [stemLine_zero]
    obtain ⟨K, _, g, b⟩ := h.ready.safe
    exact (hp.and b).mono fun ⟨hp, b⟩ => g _ (b _ hp _ (.inr (sp_tx ..)))

namespace Remote

variable {c : Hy Sp} (r : B.Remote c)

local notation "δ" => (0.44 * θ.α)

/-- Estimates for one tangent component that suffice for indicial gain.
As stated these include estimates at all zoom points, not just the
one under consideration. -/
structure Snow (r : B.Remote c) (U : Set P) (z : Hy ℂ)
    (l v : Hy (P → Lilt θ)) (p : Hy P) : Prop where
  base : JointZoom .base U B.S 1 δ (B.actualLC ∘ l)
  tangent : JointZoom .base U B.S (fare B.P z) δ (fun q => B.dActualLC (l q) (v q))
  rink : Rink (fun s q => B.gLine (l q) (v q) s) p (B.S.r.roll r.shift r.x)

namespace Snow

variable [Capsule.ForwardAPI]
variable {r} (h : B.Medium U l) (d : B.MediumPair z U l v)
  (hp : Ev (p ∈ U)) {i : Bool}
  (s : r.Snow U z l (fun q => v q i) p)
include h d hp s

lemma climate :
    Climate U B.S (fare B.P z) δ (fun u q => B.lcLine (l q) (v q i) u) p r.shift r.x where
  hp := hp
  point := r.zoomAt
  base := by simpa only [lcLine_zero] using! s.base
  tangent := by
    have e : ∀ (l v : P → Lilt θ), tangentField (fun u q => B.lcLine (l q) (v q) u) =
        fun q => B.dActualLC (l q) (v q) := fun _ _ => funext fun _ => funext (B.lcLine_deriv _ _)
    simp only [e]
    exact s.tangent
  unit := by
    simpa only [lcLine_zero, actualLC, indC, rayLC] using!
      h.ready.forward.unit _ hp (r.x 0)
  field := by
    refine s.rink.alc.cong ?_
    filter_upwards [r.zoomAt.domain] with _ e
    filter_upwards [continuous_snd.snd.continuousAt.eventually
      (h.ready.sector.isOpen_domain.eventually_mem e)] with q e
    exact off_rayLC e
  ray := by
    simp only [lcLine, rayLC]
    exact (d.tip_rink h hp i _).alc.comp (G := fun _ _ t => tx t 0)
      (.stationary (.of_forall (contDiffAt_id.tx contDiffAt_const)))

lemma rate :
    Reel (r.w z) 1 (fun u q => B.tapeRate (l q) (v q i) u) p (r.x 0) := by
  simpa only [line_rate] using! (s.climate h d hp).rate

lemma fair :
    Fair (r.w z) r.η (fun u q => B.chill (l q) (v q i) r.shift u)
      (fun u q => B.tapeRate (l q) (v q i) u) p r.x := by
  have a := (s.climate h d hp).fair (r.gain (by
    unfold beamGain Turf.α; gcongr; norm_num)) r.η_bound
  simp only [line_rate] at a
  refine a.congr ?_ (.of_forall .rfl)
  filter_upwards [r.zoomAt.domain] with _ e
  have t := (B.S.r.contDiff_roll (k := 0) _).continuous.continuousAt.eventually
    (r.globe.sector_valid.isOpen_domain.eventually_mem e)
  filter_upwards [(continuous_snd.snd.tendsto _).eventually t] with q e
  simp only [Function.uncurry, chill, lcLine, Rates.zLC, off_rayLC e]

end Snow
end Remote
end

/-!
## Pulling a comoving computation back to Eulerian space

The shift of a zoom is constant; it plays no role in the gain.
The scalar multiplier on the operator has to be taken into account.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

structure Cast (χ ζ : Endo) (x : Sp) (d : ℝ) (r : Rep) (m : EnvFn) (l : LC SymIx ℝ) : Prop
    extends Rechart ζ (χ x) x d (echoLC m r (χ x)) l where
  right : χ ∘ ζ =ᶠ[𝓝 (χ x)] id

def viaA (χ : Endo) (r : Rep) := r.amp ∘ Prod.map χ id

namespace Cast

variable {x : Sp} {t : ℝ}

lemma slow_slice {a : Carrier} (h : ContDiffAt ℝ 2 a (x, t)) :
    (jFast a (x, t)).1 = j2 (fun y => a (y, t)) x := by
  refine Prod.ext (Prod.ext rfl (funext (dSpace_slice (h.differentiableAt (by decide))))) ?_
  funext i j
  change dSpace i (dSpace j a) _ = _
  rw [dSpace_slice ((cd_dSpace h _ (m := 1) (by decide)).differentiableAt (by decide))]
  refine Filter.EventuallyEq.pd_eq ?_
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (h.eventually (by decide))] with y h using dSpace_slice (h.differentiableAt (by decide)) j

lemma fast_slice {a : Carrier} (h : ContDiffAt ℝ 2 a (x, t)) :
    (jFast a (x, t)).2.1 = j1 (fun y => dTheta a (y, t)) x :=
  Prod.ext rfl (funext (dSpace_slice
    ((cd_dTheta h (m := 1) (by decide)).differentiableAt (by decide))))

variable {χ ζ : Endo} {d : ℝ} {r : Rep} {m : EnvFn} {l : LC SymIx ℝ}
  (h : Cast χ ζ x d r m l)
include h

private lemma phase : (r.φ ∘ χ) ∘ ζ =ᶠ[𝓝 (χ x)] r.φ :=
  h.right.mono fun _ e => congrArg r.φ e

lemma eikonal (hp : ContDiffAt ℝ 2 (r.φ ∘ χ) x) :
    eik r (χ x) = d⁻¹ • symb l.a (grad (r.φ ∘ χ) x) := by
  rw [h.symbol hp, grad_congr h.phase, smul_eq_mul, inv_mul_cancel_left₀ h.ne]
  rfl

variable (a : ContDiffAt ℝ 2 (viaA χ r) (x, t))
include a

private lemma cd_amp : ContDiffAt ℝ 2 r.amp (χ x, t) := by
  have b : ContDiffAt ℝ 2 (viaA χ r) (ζ (χ x), t) := by rwa [h.eq]
  refine (b.comp (χ x, t)
    ((h.cd.comp (χ x, t) contDiffAt_fst).prodMk contDiffAt_snd)).congr_of_eventuallyEq ?_
  exact ((continuous_fst.tendsto (χ x, t)).eventually h.right).mono fun y e =>
    congrArg (fun x => r.amp (x, y.2)) e.symm

lemma slow :
    echo1 m r (χ x, t) = d⁻¹ • l.resid (jFast (viaA χ r) (x, t)).1 := by
  have b : ContDiffAt ℝ 2 (fun y => viaA χ r (y, t)) x :=
    a.comp (f := fun y => (y, t)) x (contDiffAt_id.prodMk contDiffAt_const)
  rw [slow_slice a, h.resid b,
    inv_smul_smul₀ h.ne, echo1, slow_slice (h.cd_amp a)]
  exact congrArg _ (j2_congr (h.right.mono fun _ e =>
    congrArg (fun x => r.amp (x, t)) e.symm))

lemma fast (hp : ContDiffAt ℝ 2 (r.φ ∘ χ) x) :
    echoT m r (χ x, t) =
      d⁻¹ • l.transport (jCov (r.φ ∘ χ) x) (jFast (viaA χ r) (x, t)).2.1 := by
  have c := h.cd_amp a
  have b : ContDiffAt ℝ 1 (fun y => dTheta (viaA χ r) (y, t)) x :=
    (cd_dTheta a (by decide)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  rw [fast_slice a, h.transport hp (b.differentiableAt (by decide)),
    inv_smul_smul₀ h.ne, echoT, fast_slice c, jCov_congr h.phase]
  congr 1
  apply j1_congr
  have k : Tendsto ζ (𝓝 (χ x)) (𝓝 x) := by simpa only [h.eq] using h.cd.continuousAt.tendsto
  filter_upwards [h.right,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (c.eventually (by decide)),
    (k.prodMk_nhds tendsto_const_nhds).eventually (a.eventually (by decide))] with y e c a
  have v := dTheta_slice (a.differentiableAt (by decide))
  simp only [viaA, Function.comp_apply, Prod.map, show χ (ζ y) = y from e] at v
  exact (dTheta_slice (c.differentiableAt (by decide))).unique v

end Cast

open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame

section
variable {θ : Turf} (B : Board θ) (l v : Lilt θ) (k s : ℝ)

def reach := chart (B.glass l v s) ∘ B.S.r.roll k
def returnMap := B.S.r.unroll k ∘ unchart (B.glass l v s)

lemma line_lc {r : Rep} (g : r.g = l.g + s • v.g) :
    (B.gLine l v s).lc = echoLC B.τ.tip.env r := by
  have e : (B.gLine l v s).u.uncurry = r.g := by
    rw [g, ← B.gInput_u, ← B.dgInput_u]
    rfl
  funext x
  simp only [Cusp.Input.lc, echoLC, e, Cusp.Input.env, B.line_settings]

lemma casts {r : Rep} (g : r.g = l.g + s • v.g) {x : Sp}
    (ho : (B.glass l v s (x 0)).OK) (cd : ContDiffAt ℝ 2 (B.glass l v s) (x 0)) :
    Cast (B.reach l v k s) (B.returnMap l v k s) x (B.S.r.d k (x 0)) r B.τ.tip.env
      (B.chill l v k s x) := by
  let y := B.reach l v k s x
  let ζ := B.returnMap l v k s
  have c : ContDiffAt ℝ 2 (unchart (B.glass l v s)) y := cd_unchart cd ho
  have u := B.S.r.contDiff_unroll (k := 2) k
  have d : ContDiffAt ℝ 2 ζ y := u.contDiffAt.comp _ c
  have e : unchart (B.glass l v s) y = B.S.r.roll k x := unchart_chart ho
  refine ⟨⟨?_, d, ?_, (B.S.r.d_pos ..).ne', ?_⟩, ?_⟩
  · rw [returnMap, Function.comp_apply, e, Rates.unroll_roll]
  · intro w
    let pr : Sp →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    exact DFunLike.congr_fun ((pr.hasFDerivAt.comp y
      (d.differentiableAt (by decide)).hasFDerivAt).unique pr.hasFDerivAt) w
  · rw [returnMap, j2_comp u.contDiffAt c, e, LC.push_comp,
      ← B.line_lc l v s g]
    rfl
  · have n : Tendsto (fun z : Sp => B.glass l v s (z 0))
        (𝓝 y) (𝓝 (B.glass l v s (x 0))) :=
      cd.continuousAt.tendsto.comp ((continuous_apply 0).tendsto y)
    filter_upwards [n.eventually ho.eventually] with z hz
    simp only [Function.comp_apply, reach, returnMap, Rates.roll_unroll, id_eq]
    exact chart_unchart hz

end
end

/-!
## Finishing the indicial gain

This file does the last pullback, assuming estimates in the
comoving frame.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

namespace Remote

variable {θ : Turf} {B : Board θ} {c : Hy Sp} (r : B.Remote c)
variable (e v : Hy (P → Scroll θ))

def exitMap : Hy (Sp → Sp) := B.S.r.unroll r.shift ∘ B.S.zoom c

def path : Hy (ℝ → P → Endo) := fun s q => B.reach (e q).l (v q).l r.shift s

def phiPath : Hy (ℝ → P → Scalar) := fun s q => (beamLine e v s q).φ ∘ r.path e v s q

def ampPath : Hy (ℝ → P → Carrier) := fun s q => viaA (r.path e v s q) (beamLine e v s q)

/-- Hypotheses at a remote point (and tangent). -/
structure Orbit (e v : Hy (P → Scroll θ)) (z : Hy ℂ) (p : Hy P) : Prop where
  track : Track θ.a (fun s q => B.glass (e q).l (v q).l s) p (r.x 0)
  cue : Cue (r.w z) r.η (r.phiPath e v) p r.x
  chord (t : Hy ℝ) : Chord (r.w z) r.η r.mass (fun s q => B.tapeRate (e q).l (v q).l s)
    (r.ampPath e v) p r.x t
  fair : Fair (r.w z) r.η (fun s q => B.chill (e q).l (v q).l r.shift s)
    (fun s q => B.tapeRate (e q).l (v q).l s) p r.x
  link : Ev (∀ᶠ q in 𝓝 (0, p, (0:Sp)),
    trackLine e v (B.cam c) q.1 q.2.1 q.2.2 = r.path e v q.1 q.2.1 (r.exitMap q.2.2))

variable {z : Hy ℂ}

private lemma back :
    Reel (r.w z) r.d⁻¹ (fun _ (_ : P) (y : Sp) => (B.S.r.d r.shift (y 0))⁻¹) p r.x := by
  have j : JetRoute (fun y : P × Sp => y.2 + -r.x) (p, r.x) 0 :=
    (JetRoute.snd.plus _).target (.of_forall (add_neg_cancel _))
  let f : Sp → ℝ := fun y => Real.exp (-(y 0 * B.S.r.κ))
  have b : AllJetAt .base 1 f 0 := .of_near (by unfold f; fun_prop) tendsto_const_nhds
  have a := j.pull b
  have k : AllJetAt .base r.d⁻¹ (fun y => f (y.2 + -r.x) * r.d⁻¹) (p, r.x) := by
    simpa only [one_mul] using! a.mul (AllJetAt.const (A := r.d⁻¹) (c := r.d⁻¹)
      (.of_ev_eq (r.d_pos.mono fun h => Real.norm_of_nonneg (inv_pos.mpr h).le)))
  refine .stationary (k.congr (.of_forall (.of_forall fun y => ?_)))
  simp only [d, f, Frame.Rates.d_eq, ←Real.exp_neg, ←Real.exp_add, Pi.add_apply, Pi.neg_apply]
  ring_nf

private lemma pay {a : Hy ℝ} {m : ℝ}
    (e : Ev (a = r.d ^ m)) :
    a ≲[Budget.base] B.S.ρ (sp c) ^ m :=
  (.of_ev_eq e : a ≲[Budget.base] r.d ^ m).trans
    (Budget.base.of_bound (rpow_same r.d_scale r.d_pos
      (r.band.mono r.globe.sector_valid.ρ_pos) (.const _)).1)

private lemma pay_phase :
    r.d⁻¹ * r.η ≲[Budget.base] B.S.ρ (sp c) ^ B.phaseShine :=
  r.pay (r.d_pos.mono fun h => by
    rw [phaseShine, Real.rpow_sub h, Real.rpow_one, div_eq_inv_mul]; rfl)

private lemma pay_wave :
    r.d⁻¹ * (r.η * r.mass) ≲[Budget.base] B.S.ρ (sp c) ^ B.waveShine :=
  r.pay (r.d_pos.mono fun h => by
    rw [waveShine, Real.rpow_add h, mul_comm (r.d ^ B.S.r.m),
      phaseShine, Real.rpow_sub h, Real.rpow_one, div_eq_inv_mul, mul_assoc]
    rfl)

namespace Orbit

variable {r e v}
variable (h : r.Orbit e v z p)
include h

private lemma change :
    Ev (∀ᶠ q in 𝓝 (0, p, r.x),
      Cast (r.path e v q.1 q.2.1) (B.returnMap (e q.2.1).l (v q.2.1).l r.shift q.1) q.2.2
        (B.S.r.d r.shift (q.2.2 0)) (beamLine e v q.1 q.2.1) B.τ.tip.env
        (B.chill (e q.2.1).l (v q.2.1).l r.shift q.1 q.2.2) ∧
      ContDiffAt ℝ 2 (r.phiPath e v q.1 q.2.1) q.2.2) := by
  filter_upwards [h.track.right 2, h.cue.cost.slice 2] with _ g a
  have t : Continuous (fun q : ℝ × P × Sp => (q.1, q.2.1, q.2.2 0)) := by fun_prop
  filter_upwards [(t.tendsto (0, p, r.x)).eventually g, a] with q g a
  exact ⟨B.casts _ _ _ _ rfl g.1 g.2, a⟩

private lemma phase :
    Reel (B.fee z c) (B.S.ρ (sp c) ^ B.phaseShine)
      (fun s q => eik (beamLine e v s q) ∘ trackLine e v (B.cam c) s q) p 0 := by
  have a : Reel (r.w z) _
      (fun s q => eik (beamLine e v s q) ∘ r.path e v s q) p r.x :=
    ((r.back.smul (h.fair.eikonal h.cue)).mono r.pay_phase).congr
      (h.change.mono fun g => g.mono fun _ g => g.1.eikonal g.2)
  exact (r.zoom_route.roll a).congr
    (h.link.mono fun g => g.mono fun _ g => congrArg (eik _) g)

private lemma wave {echo : Hy (ℝ → P → Carrier)} {t : Hy ℝ} {gain : Hy (ℝ → P → Carrier)}
    (a : Reel (r.w z) (r.η*r.mass) gain p (r.x, t))
    (g : Ev (∀ᶠ q in 𝓝 (0, p, r.x, t), echo q.1 q.2.1 (r.path e v q.1 q.2.1 q.2.2.1, q.2.2.2) =
      (B.S.r.d r.shift (q.2.2.1 0))⁻¹ • gain q.1 q.2.1 q.2.2)) :
    Reel (B.fee z c) (B.S.ρ (sp c) ^ B.waveShine)
      (fun s q => echo s q ∘ trackLineA e v (B.cam c) s q) p (0, t) := by
  have b : Reel (r.w z) _
      (fun s q => echo s q ∘ Prod.map (r.path e v s q) id) p (r.x, t) :=
    (((JetRoute.fst.roll r.back).smul a).mono r.pay_wave).congr g
  refine ((r.zoom_route.withRight t).roll b).congr ?_
  have n : Continuous (fun q : ℝ × P × Pad => (q.1, q.2.1, q.2.2.1)) := by fun_prop
  exact h.link.mono fun g => ((n.tendsto (0, p, 0, t)).eventually g).mono fun q e =>
    congrArg (fun x => echo q.1 q.2.1 (x, q.2.2.2)) e

lemma streak : B.Streak z e v p c := by
  have n : Continuous (fun q : ℝ × P × Pad => (q.1, q.2.1, q.2.2.1)) := by fun_prop
  refine ⟨h.phase, fun t => ?_, fun t => ?_⟩
  · refine h.wave (echo := fun s q => echo1 B.τ.tip.env (beamLine e v s q))
      (h.fair.slow_gain (h.chord t)) ?_
    filter_upwards [h.change, (h.chord t).cost.slice 2] with _ g a
    filter_upwards [(n.tendsto (0, p, r.x, t)).eventually g, a] with q g a
    exact g.1.slow a
  · refine h.wave (echo := fun s q => echoT B.τ.tip.env (beamLine e v s q))
      (h.fair.fast_gain h.cue (h.chord t)) ?_
    filter_upwards [h.change, (h.chord t).cost.slice 2] with _ g a
    filter_upwards [(n.tendsto (0, p, r.x, t)).eventually g, a] with q g a
    exact g.1.fast a g.2

end Orbit
end Remote
end

/-!
## Through the lens

Producing all the local joint smoothness inputs from the
moving-chart calculus.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
namespace Remote

variable {θ : Turf} {B : Board θ} {c : Hy Sp}

lemma Axle_slide (a : B.Axle) {l v : Lilt θ}
    (m : B.Fitted l) (n : B.FitVar l v)
    {x} (hx : x ∈ B.S.domain) (s : ℝ) :
    chart (B.glass l v s) x = l.Y (B.X x) + s • v.ξ (B.X x) := by
  rw [a.Y_sector m hx, a.pvar_sector n hx v.pages]
  change tx (x 0) (((l.frame (x 0) + s • v.frame (x 0))).X _) =
    tx _ _ + s • tx 0 ((v.frame (x 0)).X _)
  rw [(Slot.lin_X _).map_add, (Slot.lin_X _).map_smul, ← tx_smul, mul_zero, ← tx_add, add_zero]

/-- External joint estimates from both the slow and fast estimates. -/
structure Breeze [Cusp.Engine] (U : Set P) (z : Hy ℂ)
    (e : Hy (P → Scroll θ)) (v : Hy (P → Duo (Scroll θ))) (B : Board θ) (p : Hy P) : Prop where
  hp : Ev (p ∈ U)
  med : B.Medium U (fun q => (e q).l)
  duo : B.MediumPair z U (fun q => (e q).l) (fun q i => (v q i).l)
  fast : B.Spark U (fun q => (e q).l) (fun q => (e q).w)
  fastD : B.SparkPair z U (fun q => (e q).l) (fun q i => (v q i).l)
    (fun q => (e q).w) (fun q i => (v q i).w)

variable (r : B.Remote c)
variable [Cusp.Engine] {e : Hy (P → Scroll θ)} {v : Hy (P → Duo (Scroll θ))} {z : Hy ℂ}

namespace Breeze

variable (h : Breeze U z e v B p)
include h

lemma slide (i : Bool) :
    Ev (∀ᶠ q : P × Sp in 𝓝 (p, r.x), q.1 ∈ U ∧ r.cabin q.2 ∈ B.E ∧
      ∀ s, r.path e (fun q => v q i) s q.1 q.2 =
        (e q.1).l.Y (r.cabin q.2) + s • (v q.1 i).l.ξ (r.cabin q.2)) := by
  filter_upwards [r.zoomAt.domain, h.hp, h.med.proper, h.duo.proper] with _ x p0 m n
  have t := (B.S.r.contDiff_roll (k := 0) r.shift).continuous.continuousAt.eventually
    (r.globe.sector_valid.isOpen_domain.eventually_mem x)
  filter_upwards [(h.med.open_U.eventually_mem p0).prodMk_nhds t] with q b
  exact ⟨b.1, r.globe.X_sector b.2, fun s =>
    Axle_slide r.globe.toAxle (m _ b.1).fit ((n _ b.1).fit i) b.2 s⟩

lemma link (i : Bool) :
    Ev (∀ᶠ q in 𝓝 (0, p, (0:Sp)),
      trackLine e (fun q => v q i) (B.cam c) q.1 q.2.1 q.2.2 =
        r.path e (fun q => v q i) q.1 q.2.1 (r.exitMap q.2.2)) := by
  filter_upwards [r.zoom_route.tendsto, h.slide r i] with _ n a
  have t : Tendsto (fun q => (q.2.1, r.exitMap q.2.2)) (𝓝 ((0:ℝ), p, (0:Sp))) (𝓝 (p, r.x)) :=
    (continuous_snd.fst.tendsto _).prodMk_nhds (n.comp (continuous_snd.snd.tendsto _))
  filter_upwards [t.eventually a] with q b
  have g : r.cabin (r.exitMap q.2.2) = B.cam c q.2.2 :=
    congrArg B.X (Rates.roll_unroll ..)
  simpa only [g, trackLine] using (b.2.2 q.1).symm

private def ride (e : Hy (P → Scroll θ)) (v : Hy (P → Duo (Scroll θ)))
    (c : Hy Sp) (i : Bool) (B : Board θ) : Hy (ℝ → P → Endo) :=
  (B.focus c).ride (fun q => (e q).l) (fun q => (v q i).l)

private lemma site (i : Bool) :
    Ev (ride e v c i B 0 p 0 = r.path e (fun q => v q i) 0 p r.x) := by
  filter_upwards [h.slide r i, r.cabin_x] with _ a g
  simpa only [ride, Lens.ride_zero, focus, cam_zero, g, zero_smul, add_zero]
    using (a.self_of_nhds.2.2 0).symm

lemma rail (i : Bool) :
    Track θ.a (fun s q => B.glass (e q).l (v q i).l s) p (r.x 0) :=
  h.duo.track h.med i h.hp _

lemma path_frost (i : Bool) :
    Frost (r.path e (fun q => v q i)) p r.x :=
  (Track.chart_frost (x := B.S.r.roll r.shift r.x) (h.rail r i)).comp
    (G := fun _ _ => B.S.r.roll r.shift)
    (.stationary (.of_forall (B.S.r.contDiff_roll _).contDiffAt))

include r in
private lemma mic (i : Bool) :
    B.Mic .base U z (fun q => (e q).l) (fun q => (v q i).l) p (B.focus c) :=
  h.med.mic r.globe.toAxle h.duo i h.hp (r.band.mono uses_focus)

variable [FiniteDimensional ℝ P]

lemma wave_frost (i : Bool) :
    Frost (fun s q => (e q).l.g + s • (v q i).l.g) p
      (r.path e (fun q => v q i) 0 p r.x) := by
  have j := h.med.j2_g r.globe.toAxle h.duo i h.hp (r.band.mono uses_focus)
  apply Frost.point _ (h.site r i)
  intro n
  filter_upwards [(h.mic r i).warp.cd j n] with _ j using j.fst.fst

lemma snow [Capsule.ForwardAPI] (i : Bool) :
    r.Snow U z (fun q => (e q).l) (fun q => (v q i).l) p where
  base := h.med.actual_zoom r.globe.toAxle
  tangent := h.med.dactual_zoom r.globe.toAxle h.duo i
  rink := by
    refine ⟨h.rail r i, h.med.setting_frost h.hp (v := fun q i => (v q i).l) i _, ?_, ?_⟩
    · refine (h.wave_frost r i).cong (.of_forall ?_)
      intro
      exact .of_forall fun y => by rw [← B.gInput_u, ← B.dgInput_u]; rfl
    · obtain ⟨K, _, g, b⟩ := h.med.valid
      filter_upwards [b, h.slide r i] with _ b a
      obtain ⟨hp, m, bx⟩ := a.self_of_nhds
      change Reduced.Good ((B.gLine (e p).l (v p i).l 0).u.uncurry
        (r.path e (fun q => v q i) 0 p r.x))
      rw [gLine_zero, gInput_u, bx, zero_smul, add_zero]
      exact g _ (b _ hp _ ⟨_, m, rfl⟩)

lemma phi_frost (i : Bool) :
    Frost (r.phiPath e (fun q => v q i)) p r.x := by
  have m := h.mic r i
  have j := m.sound (f := fun q => (e q).w.φ) (df := fun q => (v q i).w.φ)
    h.fast.phase (h.fastD.phase i)
  have f : Frost (fun s q => (e q).w.φ + s • (v q i).w.φ) p (ride e v c i B 0 p 0) :=
    m.warp.cd j
  exact (f.point (h.site r i)).comp (h.path_frost r i)

lemma amp_frost (i : Bool) (t : Hy ℝ) :
    Frost (r.ampPath e (fun q => v q i)) p (r.x, t) := by
  have m := h.mic r i
  have j := m.soundA (g := fun q => (e q).w.amp) (dg := fun q => (v q i).w.amp)
    h.fast.amp (h.fastD.amp i) t
  have f : Frost (fun s q => (e q).w.amp + s • (v q i).w.amp) p (ride e v c i B 0 p 0, t) :=
    (m.warp.pad t).cd j
  refine f.comp' (G := fun s q => Prod.map (r.path e (fun q => v q i) s q) id) ?_
    ((h.site r i).mono fun e => Prod.ext e.symm rfl)
  exact ((h.path_frost r i).comp (x := (r.x, t)) (G := fun _ _ => Prod.fst)
    (.stationary (.of_forall contDiffAt_fst))).prod (.stationary (.of_forall contDiffAt_snd))

omit h [Cusp.Engine] in
private lemma moving
    {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {Y ξ : X → X} {f df : X → R} {x : X}
    (a : ContDiffAt ℝ ∞ f (Y x)) (b : ContDiffAt ℝ ∞ df (Y x))
    {u : ℝ → X} (e : u 0 = Y x) (d : HasDerivAt u (ξ x) 0) :
    HasDerivAt (fun s => f (u s) + s • df (u s)) (along Y ξ f df x) 0 := by
  have i := (a.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _ d e.symm
  have j := (b.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _ d e.symm
  rw [along, add_comm]
  simpa only [zero_smul, zero_add, one_smul, Function.comp_apply, e] using!
    i.add ((hasDerivAt_id' _).smul j)

lemma read_phi (i : Bool) {F G : Hy (P → Scalar)}
    (g : Ev (∀ q ∈ U, (e q).w.φ ∘ (e q).l.Y = F q ∧
      (e q).l.follow (v q i).l (e q).w.φ (v q i).w.φ = G q)) :
    Readout (r.phiPath e (fun q => v q i)) (fun q => F q ∘ r.cabin)
      (fun q => G q ∘ r.cabin) p r.x := by
  refine ⟨h.phi_frost r i, ?_⟩
  filter_upwards [g, h.slide r i, h.fast.flash, h.fastD.flash] with _ g a f d
  filter_upwards [a] with q a
  have n : (e q.1).l.Y (r.cabin q.2) ∈ B.now (e q.1).l := ⟨_, a.2.1, rfl⟩
  have b : r.path e (fun q => v q i) 0 q.1 q.2 = (e q.1).l.Y (r.cabin q.2) := by
    rw [a.2.2, zero_smul, add_zero]
  rw [← (g _ a.1).1, ← (g _ a.1).2]
  constructor
  · simp only [phiPath, Function.comp_apply, b, beamLine, zero_smul, add_zero]; rfl
  · refine moving (ξ := (v q.1 i).l.ξ) (u := fun s => r.path e (fun q => v q i) s q.1 q.2)
       ((f _ a.1).φ _ n) ((d _ a.1 i).φ _ n) b ?_
    simp only [a.2.2]
    exact hasDerivAt_linearize ..

lemma read_amp (i : Bool) {F G : Hy (P → Carrier)} (t : Hy ℝ)
    (g : Ev (∀ q ∈ U, (e q).w.amp ∘ (e q).l.YA = F q ∧
      (e q).l.followA (v q i).l (e q).w.amp (v q i).w.amp = G q)) :
    Readout (r.ampPath e (fun q => v q i)) (fun q => F q ∘ r.cabinA)
      (fun q => G q ∘ r.cabinA) p (r.x, t) := by
  refine ⟨h.amp_frost r i t, ?_⟩
  filter_upwards [g, h.slide r i, h.fast.flash, h.fastD.flash] with _ g a f d
  filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto
    (p, r.x, t)).eventually a] with q a
  have n : (e q.1).l.Y (r.cabin q.2.1) ∈ B.now (e q.1).l := ⟨_, a.2.1, rfl⟩
  have b : (r.path e (fun q => v q i) 0 q.1 q.2.1, q.2.2) =
      (e q.1).l.YA (r.cabinA q.2) := by rw [a.2.2, zero_smul, add_zero]; rfl
  rw [← (g _ a.1).1, ← (g _ a.1).2]
  constructor
  · simp only [ampPath, viaA, Prod.map, id_eq, b, beamLine, zero_smul, add_zero, Function.comp_apply]; rfl
  · refine moving (Y := (e q.1).l.YA) (ξ := (v q.1 i).l.ξA) (x := r.cabinA q.2)
      (u := fun s => (r.path e (fun q => v q i) s q.1 q.2.1, q.2.2))
      ((f _ a.1).amp _ n q.2.2) ((d _ a.1 i).amp _ n _) b ?_
    simp only [a.2.2]
    exact (hasDerivAt_linearize ..).prodMk (hasDerivAt_const ..)

end Breeze
end Remote
end

/-!
## The indicial gain

Combining the zoom calculus, slot lift and signal estimates yields
the gain criterion for raw data.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P} {p : Hy P}

variable [Cusp.Engine] [Cusp.TransportAPI] [Cusp.LiftAPI] [Capsule.ForwardAPI]
variable {θ : Turf} {B : Board θ} {j : Beam}

namespace Flood

variable [FiniteDimensional ℝ P]
variable {l : Hy (P → Lilt θ)} {dl : Hy (P → Duo (Lilt θ))}
variable {f : Hy (P → FlashRaw B.count)} {df : Hy (P → Duo (FlashRaw B.count))}
variable {pin silent : Bool} {z : Hy ℂ}

lemma comet (F : B.Flood j) (ho : IsOpen U) (hz : B.Allowed pin z)
    (h : B.Medium U l) (hd : B.MediumPair z U l dl)
    (a : (B.weakFlash false false 1).FamilyOk .base 1 U (fun p _ => f p))
    (b : (B.weakFlash pin silent z).FamilyOk .base 1 U df) (i : Bool) :
    B.Comet z U (fun p => ⟨l p, B.reveal j.φ (l p) (f p)⟩)
      (fun p => ⟨dl p i, B.dReveal j.φ (l p) (dl p i) (f p) (df p i)⟩) := by
  intro p hp c hc hr ht
  obtain ⟨r⟩ := F.remote hc hr ht
  have n := hz.twist_ne
  let e : Hy (P → Scroll θ) := fun q => ⟨l q, B.reveal j.φ (l q) (f q)⟩
  let v : Hy (P → Duo (Scroll θ)) := fun q i =>
    ⟨dl q i, B.dReveal j.φ (l q) (dl q i) (f q) (df q i)⟩
  have u : Remote.Breeze U z e v B p :=
    ⟨hp, h, hd, F.spark ho h a, F.spark_pair ho n h hd a b⟩
  have s : r.Snow U z l (fun q => dl q i) p := u.snow r i
  obtain ⟨pa, aa⟩ := flash_bounds a.hi
  obtain ⟨pb, ab⟩ := flash_bounds b.hi
  suffices g : r.Orbit e (fun q => v q i) z p from g.streak
  refine ⟨u.rail r i, r.cue F.wears ho hp n
    (f := fun q => (f q).1) (i := i) pa pb ?_, ?_, s.fair h hd hp, u.link r i⟩
  · exact u.read_phi r i (h.proper.mono fun m q k =>
      ⟨(m q k).fit.reveal_phase .., (m q k).fit.dReveal_phase ..⟩)
  · intro t
    exact r.chord ho hp n (f := fun q => (f q).2) (i := i) aa ab
      (r.pipe ho hp h hd (s.rate h hd hp))
      (u.read_amp r i t (h.proper.mono fun m q k =>
        ⟨(m q k).fit.reveal_amp .., (m q k).fit.dReveal_amp ..⟩))

lemma decodes (F : B.Flood j) : B.Decodes j.φ where
  base := F.flashes
  pair ho hz h d a b := F.pair ho hz h d a b (F.comet ho hz h d a b)
  radio := F.radio

end Flood
end

end Board
end

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Ray.Layout Optics Branching.Wedge SmoothBranching.Wedge

variable [Requested] [Keys] [Album.Base] [Port.Control.Base] [Layout] [Plan] [Mount]
variable [Plan.API] [Mount.API] [Layout.Wedges] [Suit] [Threats] [Layout.World]

lemma flood {e} (he : Requested.valid e) :
    (board e).Flood (Suit.beam e) where
  toGlobe := globe he
  wears := (Layout.World.valid he).safe.jacket.toWears
  per := by
    rw [← (globe he).period]
    exact (Layout.World.valid he).safe.jacket.toBeamPer

public lemma makeBeamDecoderAPI [Cusp.Engine] [Cusp.TransportAPI] [Cusp.LiftAPI]
    [Capsule.ForwardAPI] : BeamDecoderAPI where
  decodes he := (flood he).decodes

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeBeamDecoderAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
