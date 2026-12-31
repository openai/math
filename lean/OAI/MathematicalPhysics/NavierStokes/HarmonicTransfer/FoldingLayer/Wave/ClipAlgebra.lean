module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
public import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffDisc

/-!
# Clip algebra: phase, width and stitching
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer

open Analysis.AsymptoticField Set Filter Topology
open scoped Matrix.Norms.Elementwise FastCol

namespace Wave

variable [Scale]

section

/-!
## Clip algebra

Maintaining widths and joint near-internality as we splice and
rotate motion pieces. Every piece ("clip") has its command, map
and inverse. The command moves the map within the workspace
(irrespective of what happens inside/outside the layer there).
-/

abbrev directions {X : Type} [Norm X] (k : ℝ) := {v : X | ‖v‖ ≤ k⁻¹}

/-! ### Global positive-jet cost -/

section

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Global control by positive-index jets on a ball. -/
structure Reach (k : ℝ) (f : X → Y) : Prop where
  one : 1 ≤ k
  reg : Regular f
  jet (x) : CJetOffset (directions k) f x 1

namespace Reach

variable {k l : ℝ} {f : X → Y}

lemma pos (h : Reach k f) : 0 < k := one_pos.trans_le h.one

lemma mono (h : Reach k f) (hl : k ≤ l) : Reach l f :=
  ⟨h.one.trans hl, h.reg, fun x =>
    (h.jet x).mono_set fun _ hv => le_trans hv (inv_anti₀ h.pos hl)⟩

lemma fst {g : X → Y × Z} (h : Reach k g) : Reach k (fun x => (g x).1) :=
  ⟨h.one, h.reg.fst, fun x => (h.jet x).fst⟩

lemma snd {g : X → Y × Z} (h : Reach k g) : Reach k (fun x => (g x).2) :=
  ⟨h.one, h.reg.snd, fun x => (h.jet x).snd⟩

lemma prod {g : X → Z} (h : Reach k f) (hg : Reach k g) :
    Reach k (fun x => (f x, g x)) :=
  ⟨h.one, h.reg.prod hg.reg, fun x => (h.jet x).prod_same (hg.jet x)⟩

lemma id [ModelVectorSpace X X₀] : Reach 1 (fun x : X => x) :=
  ⟨le_rfl, .id, fun x => by
    rw [directions, inv_one]
    exact varJet x⟩

lemma const (c : Y) : Reach 1 (fun _ : X => c) :=
  ⟨le_rfl, .const c, fun _ => .const_unit c⟩

variable [ModelVectorSpace Y Y₀]

lemma add {g : X → Y} (h : Reach k f) (hg : Reach k g) :
    Reach k (fun x => f x + g x) :=
  ⟨h.one, h.reg.add hg.reg, fun x => (h.jet x).add_same (hg.jet x)⟩

lemma from_cost (hf : Regular f) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hj : ∀ x, CJetOffset (directions k) f x l) : Reach (k * l) f := by
  refine ⟨one_le_mul_of_one_le_of_one_le hk hl, hf, fun x => ?_⟩
  have hp := one_pos.trans_le hl
  have j := (hj x).toMap.shrink_ball (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hl)
  rw [inv_mul_cancel₀ hp.ne', ← mul_inv_rev] at j
  exact j.toOffset zero_le_one

lemma smul (h : Reach k f) (hl : 1 ≤ l) {a : 𝓡} (ha : ‖a‖ ≤ l) :
    Reach (k * l) (fun x => a • f x) :=
  from_cost ((RegularOn.const a).smul h.reg) h.one hl fun x =>
    ((h.jet x).const_smul a).mono (by simpa using ha)

lemma shrink (h : Reach k f) (hl : 1 ≤ l) (x) :
    PositiveOrderJetBound (directions (k * l)) f x (directions l) := by
  have j := (h.jet x).toMap.shrink_ball (inv_pos.mpr (one_pos.trans_le hl))
    (inv_le_one_of_one_le₀ hl)
  rwa [mul_one, ← mul_inv_rev] at j

variable [ModelVectorSpace Z Z₀]

lemma comp {g : Y → Z} (hg : Reach l g) (h : Reach k f) :
    Reach (k * l) (fun x => g (f x)) :=
  ⟨one_le_mul_of_one_le_of_one_le h.one hg.one, hg.reg.after h.reg,
    fun x => (hg.jet _).comp (h.shrink hg.one x)⟩

lemma pre {g : Y → Z} (hg : Reach l g) (h : Reach 1 f) :
    Reach l (fun x => g (f x)) :=
  (hg.comp h).mono (one_mul _).le

lemma clm [FiniteDimensional 𝓡 Y] (h : Reach k f) (L : Y →L[𝓡] Z) (hL : ‖L‖ ≤ 1) :
    Reach k (fun x => L (f x)) :=
  ⟨h.one, h.reg.clm L, fun x => ((h.jet x).clm L).mono (by simpa using hL)⟩

end Reach
end

/-! ### Clips -/

abbrev Cmd := Col (VJet 2)

/-- A snapshot: map, inverse, command. -/
@[ext (iff := false)] structure Frame where
  f : AsymptoticVector3 → AsymptoticVector3
  b : AsymptoticVector3 → AsymptoticVector3
  p : Cmd

def Frame.cube (q : Frame) (x : AsymptoticVector3) := (q.p, q.f x, q.b x)

def Frame.tempo (a : 𝓡) (q : Frame) : Frame :=
  { q with p := a • q.p }

abbrev Clip := 𝓡 → Frame

def cube (u : Clip) (q : 𝓡 × AsymptoticVector3) := (u q.1).cube q.2

abbrev arena [Params] := TwoRegionControl.e 218

/-- Invariants of a clip. The radial bound is in both directions.
The "sites" S need cheap spatial motion even during a large
excursion elsewhere. -/
structure Ready [Params] (R : ℝ) (S : Set AsymptoticVector3) (k : ℝ) (u : Clip) : Prop where
  reach : Reach k (cube u)
  cost (t) : ‖(u t).p‖ ≤ k
  left (t x) : (u t).b ((u t).f x) = x
  right (t x) : (u t).f ((u t).b x) = x
  radial (t x) : max R ‖(u t).f x‖ = max R ‖x‖
  det (t x) : (jacobianWithin univ (u t).f x).det = 1
  site (t) {x} : x ∈ S → JetBound {v | ‖v‖ ≤ 1} (u t).f x 1
  ode {t x} : ‖(u t).f x‖ ≤ arena → HasDerivAt (fun s => (u s).f x)
    (VJet.ceval (u t).p ((u t).f x)) t

abbrev Map := AsymptoticVector3 → AsymptoticVector3

/-- Resting at a pose. -/
structure Frame.Cue (q : Frame) (a : Map) : Prop where
  map : q.f = a
  mute : q.p = 0

lemma Frame.Cue.tempo {q : Frame} {a} (h : q.Cue a) (z) : (q.tempo z).Cue a :=
  ⟨h.map, by simp [Frame.tempo, h.mute]⟩

/-- A ready clip with designated endpoints. -/
structure Between [Params] (s t : 𝓡) (R : ℝ) (S : Set AsymptoticVector3) (k : ℝ)
    (a b : Map) (u : Clip) : Prop where
  ready : Ready R S k u
  first {r} : r ≤ s → (u r).Cue a
  last {r} : t ≤ r → (u r).Cue b

abbrev Take [Params] := Between 0 1

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

/-- Joint near-internality of a family. -/
def Film (u : X → Clip) (s : Set X) :=
  NearlyInternalOn (fun p => cube (u p.1) p.2) (s ×ˢ univ)

namespace Film

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  {s : Set X} {d : Set Y} {u : X → Clip} {i : Y → X}

lemma eval (h : Film u s) (hi : NearlyInternalOn i d) (hs : MapsTo i d s)
    {t : Y → 𝓡} {x : Y → AsymptoticVector3} (ht : NearlyInternalOn t d) (hx : NearlyInternalOn x d) :
    NearlyInternalOn (fun y => (u (i y) (t y)).cube (x y)) d :=
  without_expected_type NearlyInternalOn.comp h (hi.prod (ht.prod hx)) fun _ hy => ⟨hs hy, trivial⟩

lemma reindex (h : Film u s) (hi : NearlyInternalOn i d) (hs : MapsTo i d s) :
    Film (fun y => u (i y)) d :=
  h.eval (hi.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)) (fun _ hp => hs hp.1)
    NearlyInternalOn.id.snd.fst NearlyInternalOn.id.snd.snd

end Film

variable {R : ℝ} {S : Set AsymptoticVector3} {k l : ℝ} {u : Clip}

namespace Ready

variable [Params] (h : Ready R S k u)
include h

lemma film (s : Set X) : Film (fun _ => u) s :=
  h.reach.reg.ni.after NearlyInternalOn.id.snd

lemma mono (hl : k ≤ l) : Ready R S l u :=
  { h with reach := h.reach.mono hl, cost := fun t => (h.cost t).trans hl }

lemma pulse : Reach k (fun t => (u t).p) :=
  h.reach.fst.pre (Reach.id.prod (Reach.const 0))

lemma motion (t) : Reach k (u t).f :=
  h.reach.snd.fst.pre ((Reach.const t).prod Reach.id)

lemma back (t) : Reach k (u t).b :=
  h.reach.snd.snd.pre ((Reach.const t).prod Reach.id)

lemma radial_back (t x) : max R ‖(u t).b x‖ = max R ‖x‖ := by
  rw [← h.radial t ((u t).b x), h.right]

lemma det_back (t x) : (jacobianWithin univ (u t).b x).det = 1 := by
  rw [← det_jacobianWithin_comp_left (h.det t _) (h.back t).reg.atPoint.diff,
    show _ ∘ _ = id from funext (h.right t), jacobianWithin_id, Matrix.det_one]

lemma at_eq {v t a} (g : Ready R S k v) (x : (u t).Cue a)
    (y : (v t).Cue a) : u t = v t := by
  have e := x.map.trans y.map.symm
  refine Frame.ext e ?_ (x.mute.trans y.mute.symm)
  funext z
  rw [← h.left t ((v t).b z), e, g.right]

end Ready

/-! ### Change of tempo -/

/-- Play at a signed speed. -/
def run (a : 𝓡) (τ : 𝓡 → 𝓡) (u : Clip) : Clip :=
  fun t => (u (τ t)).tempo a

lemma Ready.run [Params] [HarmCol] (h : Ready R S k u)
    {a : 𝓡} {τ : 𝓡 → 𝓡} (he : ∀ t, τ t = τ 0 + a * t)
    (hl : 1 ≤ l) (ha : ‖a‖ ≤ l) :
    Ready R S (k * l ^ 2) (run a τ u) := by
  have pos := zero_le_one.trans hl
  have high : l * k ≤ k * l ^ 2 :=
    (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) h.reach.pos.le)
  refine ⟨?_, ?_, fun _ => h.left _, fun _ => h.right _, fun _ => h.radial _,
    fun _ => h.det _, fun _ => h.site _, ?_⟩
  · have i := Reach.id (X := 𝓡 × AsymptoticVector3)
    have m : Reach l (fun p : 𝓡 × AsymptoticVector3 => τ p.1) := by
      rw [funext he]
      exact ((Reach.const _).mono hl).add ((i.fst.smul hl ha).mono (one_mul _).le)
    have q := h.reach.comp (m.prod (i.snd.mono hl))
    exact ((q.fst.smul hl ha).mono (by rw [mul_comm l k, mul_assoc, sq])).prod (q.snd.mono high)
  · intro t
    change ‖a • (u (τ t)).p‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul ha (h.cost _) (norm_nonneg _) pos).trans high
  · intro t x hx
    have d : HasDerivAt τ a t := by
      rw [funext he]
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).const_add (τ 0)
    simp only [Wave.run, Frame.tempo, Analysis.Harmonic.SolidHarmonic.VJet.ceval_smul]
    exact (h.ode hx).scomp t d

lemma Film.run {s : Set X} {v : X → Clip} (h : Film v s)
    {a : X → 𝓡} {τ : X → 𝓡 → 𝓡} (ha : NearlyInternalOn a s)
    (ht : NearlyInternalOn (Function.uncurry τ) (s ×ˢ univ)) :
    Film (fun i => run (a i) (τ i) (v i)) s := by
  have i : NearlyInternalOn (fun p => p) (s ×ˢ (univ : Set (𝓡 × AsymptoticVector3))) := .id
  have t := ht.comp (i.fst.prod i.snd.fst) (fun _ hp => ⟨hp.1, trivial⟩)
  have q := h.eval i.fst (fun _ hp => hp.1) t i.snd.snd
  exact ((ha.comp i.fst (fun _ hp => hp.1)).smul q.fst).prod q.snd

namespace Between

variable [Params] {s t a b} (h : Between s t R S k a b u)
include h

lemma mono (hl : k ≤ l) : Between s t R S l a b u := { h with ready := h.ready.mono hl }

lemma start : (u s).f = a := (h.first le_rfl).map

lemma finish : (u t).f = b := (h.last le_rfl).map

end Between

/-! ### Including the motion-so-far -/

/-- A constant-in-time previous map. -/
structure Previous (R : ℝ) (l : ℝ) (c d : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reach : Reach l c
  reach_back : Reach l d
  left (x) : d (c x) = x
  right (x) : c (d x) = x
  radial (x) : max R ‖c x‖ = max R ‖x‖
  det (x) : (jacobianWithin univ c x).det = 1

def after (c d : AsymptoticVector3 → AsymptoticVector3) (u : Clip) : Clip :=
  fun t => ⟨(u t).f ∘ c, d ∘ (u t).b, (u t).p⟩

lemma Ready.after [Params] (h : Ready R S k u) {c d} (p : Previous R l c d)
    (site : ∀ x ∈ S, c =ᶠ[𝓝 x] id) :
    Ready R S (k * l) (after c d u) := by
  have le := le_mul_of_one_le_right h.reach.pos.le p.reach.one
  refine ⟨?_, fun t => (h.cost t).trans le, ?_, ?_,
    fun t x => (h.radial t (c x)).trans (p.radial x), ?_, ?_, fun hx => h.ode hx⟩
  · have i := Reach.id (X := 𝓡 × AsymptoticVector3)
    have f := h.reach.snd.fst.comp ((i.fst.mono p.reach.one).prod (p.reach.pre i.snd))
    exact (h.reach.fst.mono le).prod ((f.mono (mul_comm l k).le).prod
      (p.reach_back.comp h.reach.snd.snd))
  · intro t x
    simp only [Wave.after, Function.comp_apply, h.left, p.left]
  · intro t x
    simp only [Wave.after, Function.comp_apply, p.right, h.right]
  · exact fun t x => without_expected_type det_jacobianWithin_comp_one (h.det t (c x)) (p.det x)
  · intro t x hx
    refine (h.site t hx).congr ?_
    filter_upwards [site _ hx] with y hy
    exact congrArg (u t).f hy

lemma Take.after [Params] {b} (h : Take R S k id b u)
    {c d} (p : Previous R l c d) (site : ∀ x ∈ S, c =ᶠ[𝓝 x] id) :
    Take R S (k * l) c (b ∘ c) (after c d u) where
  ready := h.ready.after p site
  first l := ⟨by simp [Wave.after, (h.first l).map], (h.first l).mute⟩
  last l := ⟨by simp [Wave.after, (h.last l).map], (h.last l).mute⟩

lemma Film.after {s : Set X} {v : X → Clip} (h : Film v s)
    {c d : X → AsymptoticVector3 → AsymptoticVector3}
    (hc : NearlyInternalOn (Function.uncurry c) (s ×ˢ univ))
    (hd : NearlyInternalOn (Function.uncurry d) (s ×ˢ univ)) :
    Film (fun i => after (c i) (d i) (v i)) s := by
  have i : NearlyInternalOn (fun p => p) (s ×ˢ (univ : Set (𝓡 × AsymptoticVector3))) := .id
  have e := hc.comp (i.fst.prod i.snd.snd) (fun _ hp => ⟨hp.1, trivial⟩)
  have f := h.eval i.fst (fun _ hp => hp.1) i.snd.fst e
  unfold Film at h
  have g := hd.comp (i.fst.prod h.snd.snd) (fun _ hp => ⟨hp.1, trivial⟩)
  exact h.fst.prod (f.snd.fst.prod g)

namespace Film

variable {s t : Set X} {v w : X → Clip}

lemma mono (h : Film v s) (hs : t ⊆ s) : Film v t :=
  NearlyInternalOn.mono h fun _ hp => ⟨hs hp.1, hp.2⟩

lemma ite {p : X → Prop} [DecidablePred p]
    (hp : NearlyInternalOn p s)
    (hv : Film v {i ∈ s | p i})
    (hw : Film w {i ∈ s | ¬ p i}) :
    Film (fun i => if p i then v i else w i) s := by
  unfold Film at *
  refine ((hp.comp NearlyInternalOn.id.fst fun _ h => h.1).ni_ite .mv
    (hv.mono fun _ h => ⟨⟨h.1.1, h.2⟩, trivial⟩)
    (hw.mono fun _ h => ⟨⟨h.1.1, h.2⟩, trivial⟩)).congr ?_
  intro x _
  beta_reduce
  split <;> rfl

end Film

end

/-!
## Stitching clips

Two protections against the number of pieces:

* prescribe accumulated poses (clips ready *after* taking
  the running product), not just incremental motions;
* allow hyperfinite timelines, but require a positive width
  fitting all segment durations. Pieces pause through collars.

Analytically, this gives a uniform radius on which the piece
formula applies. Coupled with near-internality and uniform
directional widths, this gives global regularity on the entire
time axis. It also gives back *the full jet widths of the pieces*.
-/

open Metric

namespace Reach
attribute [local instance] ModelVectorSpace.ultraDist ModelVectorSpace.complete

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  [FiniteDimensional 𝓡 X] {k r : ℝ} {f : X → Y}

omit [FiniteDimensional 𝓡 X] in
lemma width (h : Reach k f) {x} {p : 𝓡 → X} (hp : WDisc x k⁻¹ p) :
    WDisc (f x) 1 (fun z => f (p z)) :=
  hp.of_cjet_offset (inv_pos.mpr h.pos) (h.reg.mono (subset_univ _)) fun y _ =>
    by rw [← um_box_eq]; exact (h.jet y).offset

omit [FiniteDimensional 𝓡 X] in
lemma hold (h : Reach k f) {x y c} (w : f =ᶠ[𝓝 x] fun _ => c) (d : ‖y - x‖ < k⁻¹) :
    f y = c := by
  have r : RigOn f (ball x k⁻¹) := by
    intro p hp m
    rw [IsUltrametricDist.ball_eq_of_mem (m 0 (by simp))] at m
    exact (h.width ⟨rfl, hp, fun _ hz => (mem_ball_iff_norm.mp (m _ hz)).le⟩).disc
  exact r.extend (.const _) (mem_ball_self (inv_pos.mpr h.pos)) w (mem_ball_iff_norm.mpr d)

/-- Uniform reach on uniform patches. No loss. -/
lemma patch (hn : NearlyInternal f) (hr : 0 < r)
    (locality : ∀ x, ∃ g, Reach k g ∧ EqOn f g (ball x r)) : Reach k f := by
  have hk := (locality 0).choose_spec.1
  refine ⟨hk.one, ?_, fun x => ?_⟩
  · have hp := lt_min hr (inv_pos.mpr hk.pos)
    refine regular_of_line_disc hp hn fun x v hv => ?_
    obtain ⟨g, h, e⟩ := locality x
    have w := WDisc.line x hv
    exact (h.width (w.mono (min_le_right ..))).disc.congr fun _ hz =>
      (e (mem_ball_iff_norm.mpr ((w.lt hp hz).trans_le (min_le_left ..)))).symm
  · obtain ⟨_, h, e⟩ := locality x
    exact (h.jet x).congr (e.eventuallyEq_of_mem (ball_mem_nhds x hr))

end Reach

/-! ### Synchronized pieces -/

/-- Matching all through a collar. -/
structure Match {Y : Type} (T : Timeline) (r : ℝ) (U : Hyper ℕ → 𝓡 → Y) : Prop where
  fits : T.Fits r
  seam (i) : i + 1 < T.n → ∀ t, ‖t - T.t (i + 1)‖ < r → U i t = U (i + 1) t

namespace Match

variable {Y : Type} {T : Timeline} {r : ℝ} {U : Hyper ℕ → 𝓡 → Y}
  {i : Hyper ℕ} {t : 𝓡} (h : Match T r U)
include h

lemma exact_seam (hi : i + 1 < T.n) : U i (T.t (i + 1)) = U (i + 1) (T.t (i + 1)) :=
  h.seam i hi _ (by simpa using h.fits.pos)

lemma row (hi : i < T.n) (ht : t ∈ T.row i) : T.glue U t = U i t :=
  T.idx_eq (fun j => U j t) (by rintro j hj rfl; exact h.exact_seam hj) hi ht

lemma collar (hi : i < T.n) (ht : t ∈ thicken r (T.seg i)) :
    T.glue U t = U i t :=
  h.fits.glue_eq h.seam hi ht

lemma near (hi : i < T.n) (ht : t ∈ T.row i) : EqOn (T.glue U) (U i) (ball t r) := by
  intro s hs
  exact h.fits.idx_eq_row (fun j => U j s) (fun j hj => h.seam j hj s)
    hi ⟨_, ht, mem_ball_iff_norm.mp hs⟩

lemma reach {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {k : ℝ} (hn : NearlyInternalOn (Function.uncurry U) (Iio T.n ×ˢ univ))
    (hk : ∀ j, j < T.n → Reach k (U j)) :
    Reach k (T.glue U) := by
  refine Reach.patch ?_ h.fits.pos
    (fun t => ⟨_, hk _ (T.idx_lt t), h.near (T.idx_lt t) (T.row_idx t)⟩)
  refine T.niOn_idx_row (s := id) (f := U) .id
    (hn.mono fun _ hp => ⟨hp.1, trivial⟩) ?_
  rintro j hj t _ e
  rw [id_eq] at e
  rw [e]
  exact h.exact_seam hj

end Match

variable {T : Timeline} {r : ℝ} {U : Hyper ℕ → Clip}

/-! ### Timeline of clips -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {R : ℝ} {S : Set AsymptoticVector3} {k : ℝ}

lemma Film.glue {d : Set X} {v : X → Hyper ℕ → Clip}
    (hn : Film (Function.uncurry v) (d ×ˢ Iio T.n))
    (hm : ∀ x ∈ d, Match T r (v x)) :
    Film (fun x => T.glue (v x)) d := by
  refine T.niOn_idx_row (s := fun p : X × 𝓡 × AsymptoticVector3 => p.2.1)
    (f := fun i p => cube (v p.1 i) p.2) NearlyInternalOn.id.snd.fst ?_ ?_
  · exact without_expected_type hn.eval (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst)
      (fun _ hp => ⟨hp.2.1.1, hp.1⟩) NearlyInternalOn.id.snd.snd.fst NearlyInternalOn.id.snd.snd.snd
  · rintro i hi ⟨x, t, y⟩ hp e
    change t = _ at e
    exact congrArg (fun z : Frame => z.cube y) (e.symm ▸ (hm x hp.1).exact_seam hi)

lemma Match.cube_ni (h : Match T r U) (hn : Film U (Iio T.n)) : NearlyInternal (cube (T.glue U)) := by
  let d : Set 𝓡 := univ
  have f : Film (fun _ => T.glue U) d :=
    (hn.reindex NearlyInternalOn.id.snd (fun _ hp => hp.2)).glue (fun _ _ => h)
  exact f.eval (.const 0) (fun _ _ => trivial) NearlyInternalOn.id.fst NearlyInternalOn.id.snd

lemma Match.ready [Params] (h : Match T r U)
    (hn : Film U (Iio T.n)) (hu : ∀ i, i < T.n → Ready R S k (U i)) :
    Ready R S k (T.glue U) := by
  have at_idx (t) := hu _ (T.idx_lt t)
  refine ⟨Reach.patch (h.cube_ni hn) h.fits.pos ?_, fun t => (at_idx t).cost t,
    fun t => (at_idx t).left t, fun t => (at_idx t).right t, fun t => (at_idx t).radial t,
    fun t => (at_idx t).det t, fun t => (at_idx t).site t, ?_⟩
  · intro p
    refine ⟨_, (at_idx p.1).reach, fun q hq => ?_⟩
    have d := h.near (T.idx_lt p.1) (T.row_idx p.1)
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
    rw [cube, cube, d hq.1]
  · intro t x hx
    refine ((at_idx t).ode hx).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds t h.fits.pos] with s hs
    rw [h.near (T.idx_lt t) (T.row_idx t) hs]

/-- Play on segment i. -/
def stage (T : Timeline) (U : Hyper ℕ → Clip) (i : Hyper ℕ) : Clip :=
  run (T.dur i)⁻¹ (T.phase i) (U i)

/-- Play consecutive clips. -/
def stitch (T : Timeline) (U : Hyper ℕ → Clip) : Clip :=
  T.glue (stage T U)

/-! ### Automatic collars

Using continuation on balls, a cue on one side implies the
same cue through a collar given by the reach.
-/

variable [Params]

lemma Ready.extend {u} (h : Ready R S k u)
    {a : Map} {v w} (steady : ∃ᶠ z in 𝓝 w, ∀ᶠ t in 𝓝 z, (u t).Cue a)
    (close : ‖v - w‖ < k⁻¹) : (u v).Cue a := by
  have op : IsOpen {z | ‖v - z‖ < k⁻¹} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨_, steady, close⟩ := (steady.and_eventually (op.eventually_mem close)).exists
  exact ⟨funext fun x => (h.reach.snd.fst.pre (Reach.id.prod (Reach.const x))).hold
    (steady.mono fun _ c => congrFun c.map x) close,
    h.pulse.hold (steady.mono fun _ c => c.mute) close⟩

namespace Between

variable {u s t a b} (h : Between s t R S k a b u) {v : 𝓡}
include h

lemma near_start (close : ‖v - s‖ < k⁻¹) : (u v).Cue a := by
  apply h.ready.extend _ close
  exact (frequently_lt_nhds _).mono fun _ p => (gt_mem_nhds p).mono fun _ q => h.first q.le

lemma near_end (close : ‖v - t‖ < k⁻¹) : (u v).Cue b := by
  apply h.ready.extend _ close
  exact (frequently_gt_nhds _).mono fun _ p => (lt_mem_nhds p).mono fun _ q => h.last q.le

end Between

/-! ### Sequencing

Prescribe start and finish poses of all clips.
-/

structure Sequence (T : Timeline) (d R : ℝ) (S : Set AsymptoticVector3) (k : ℝ)
    (a b : Hyper ℕ → Map) (U : Hyper ℕ → Clip) : Prop where
  fits : T.Fits d
  size : d ≤ 1
  start : T.start = 0
  stop : T.stop = 1
  piece {i} : i < T.n → Take R S k (a i) (b i) (U i)
  seam {i} : i + 1 < T.n → b i = a (i + 1)

variable [HarmCol] {d : ℝ}

namespace Sequence

variable {a b} (s : Sequence T d R S k a b U) {i : Hyper ℕ} {t : 𝓡}
include s

lemma row (hi : i < T.n) :
    Between (T.t i) (T.t (i + 1)) R S (k * (d⁻¹) ^ 2) (a i) (b i) (stage T U i) where
  ready := (s.piece hi).ready.run
    (fun _ => by simp only [Timeline.phase, div_eq_mul_inv]; ring)
    ((one_le_inv₀ s.fits.pos).mpr s.size)
    (by rw [norm_inv]; exact inv_anti₀ s.fits.pos (s.fits.le i hi))
  first h := ((s.piece hi).first
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (T.dur_pos hi).le)).tempo _
  last h := ((s.piece hi).last ((one_le_div (T.dur_pos hi)).mpr (sub_le_sub_right h _))).tempo _

lemma synch : Match T (min d (k * (d⁻¹) ^ 2)⁻¹) (stage T U) where
  fits := ⟨lt_min s.fits.pos (inv_pos.mpr (s.row T.pos).ready.reach.pos),
    fun _ hi => (min_le_left ..).trans (s.fits.le _ hi)⟩
  seam i hi t ht := by
    have p := s.row ((Hyper.lt_hsucc i).trans hi)
    have q := s.row hi
    have d := ht.trans_le (min_le_right ..)
    exact p.ready.at_eq q.ready (p.near_end d) (by rw [s.seam hi]; exact q.near_start d)

lemma at_stamp (hi : i < T.n) (ht : t ∈ Icc 0 1) :
    stitch T U (T.stamp i t) = (U i t).tempo (T.dur i)⁻¹ := by
  rw [stitch, s.synch.row hi (T.seg_row (T.stamp_mem hi ht)), stage, run, T.phase_stamp hi]

lemma take (hn : Film U (Iio T.n)) :
    Take R S (k * (d⁻¹) ^ 2) (a 0) (b T.last) (stitch T U) where
  ready := s.synch.ready
    (hn.run (T.niOn_dur.inv fun _ hi => (T.dur_pos hi).ne')
      (T.niOn_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd fun _ hp => hp.1))
        (fun _ hi => (s.row hi).ready)
  first h := by
    rw [← s.start] at h
    rw [stitch, s.synch.row T.pos (T.row_left_of_le h)]
    exact (s.row T.pos).first h
  last h := by
    rw [← s.stop] at h
    rw [stitch, s.synch.row T.last_lt (T.row_right_of_ge h)]
    exact (s.row T.last_lt).last (by rw [T.last_add]; exact h)

end Sequence

omit [HarmCol] [Params] in
lemma Film.stitch {D : Set X} {v : X → Hyper ℕ → Clip}
    (hn : Film (Function.uncurry v) (D ×ˢ Iio T.n))
    (s : ∀ x ∈ D, Match T r (stage T (v x))) :
    Film (fun x => stitch T (v x)) D := by
  refine Film.glue ?_ s
  have hd := T.niOn_dur.inv fun _ hi => (T.dur_pos hi).ne'
  exact hn.run (hd.comp NearlyInternalOn.id.snd fun _ hp => hp.2)
    (T.niOn_phase NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd fun _ hp => hp.1.2)

end Wave
end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
