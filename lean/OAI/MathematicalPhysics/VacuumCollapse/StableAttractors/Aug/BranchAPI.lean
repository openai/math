module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.NearAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.NearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Chair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugParameter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearTrace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Join -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SpectralMemo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Periodic deformation theorem [V F5]

Output (end of file) after solving the periodic problem. At a host with
a working grid we get existence of a branch, local uniqueness,
regularity, its derivative (periodic linear solution with knobs), and
smooth dependence even of the linear return (with loss).

See `Branch` for definitions, `NearAPI` for robustness results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section

open Set Filter Topology
open Source (Config)

-- begin internal

section
open Scale
open scoped Accelerate FastAdditive BoardMemo SpectralMemo

/-! ## Selecting solutions

For existence and uniqueness we'll have a uniqueness zone (at
ordinary radius); then we show that on the monad any selection of
solutions within that zone is tracked by our return model. `Office`
holds the fixed choices (box, lift of controls; see `NearAPI`).
-/

variable {c : Config} [c.Ready] {n k : ℕ}
variable {p : Play c} {G : Grid c n} {m : Bool} {B : Set (X 3)}

abbrev Grid.Tries (G : Grid c n) (p : Play c) (m : Bool) (d : Param p n B) :=
  G.Trial p (d.1.send m) d.2

namespace Office
variable (o : Office p G m B)

def submit : Param p n B →L[ℝ] o.C.Ask :=
  o.inject.prodMap (ContinuousLinearMap.id ..)

omit [c.Ready] in
theorem submit_apply (d : Param p n B) : o.submit d = (o.inject d.1, d.2) := rfl

theorem solution (K : Scale) :
    ∃ F f, o.C.Solution K p F f := by
  obtain ⟨F, h⟩ := o.model K
  exact ⟨F, (o.setup h.toVenue.refl h).solution⟩

variable {K : Scale} {d : ℋ (Param p n B)} {q : ℋ (Play c)} {w : ℋ (X n)}

omit [c.Ready] in
theorem tries :
    o.C.Contest K p (o.submit d) w q ↔
      Ev (G.Tries p m d w q) ∧ K.Negl w ∧ K.Negl (p.delta q) := by
  constructor <;> rintro ⟨h, hk, hp⟩ <;>
    exact ⟨by simpa only [o.submit_apply, o.inject_eq] using h, hk, hp⟩

theorem trial (hd : K.Negl d) :
    ∃ w q, o.C.Contest K p (o.submit d) w q := by
  obtain ⟨_, _, h⟩ := o.solution K
  exact ⟨_, h.realize (hd.fixL o.submit) (by
    simp only [o.submit_apply, o.inject_eq]
    exact Ev.all (d.1.periodic m))⟩

abbrev InBall (_o : Office p G m B) (δ : ℝ) (d : Param p n B) (w : X n) (q : Play c) :=
  G.Tries p m d w q ∧ ‖w‖ < δ ∧ p.delta q < δ

def Zone (δ : ℝ) :=
  ∀ᶠ d in 𝓝 0, ∀ w q, o.InBall δ d w q →
    ∀ w' q', o.InBall δ d w' q' → w = w' ∧ q.Twin q'

theorem zone : ∃ δ, 0 < δ ∧ o.Zone δ := by
  suffices h : ∀ᶠ δ in 𝓝 0, o.Zone δ from
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
  refine eventually_of_follows fun δ hc => ?_
  obtain ⟨K, hδ⟩ := slow_negl hc
  apply monad_nhds (K := K)
  intro d hd
  have small (w : ℋ (X n)) (q : ℋ (Play c)) (h : Ev (o.InBall δ d w q)) :
      o.C.Contest K p (o.submit d) w q :=
    o.tries.mpr ⟨h.mono And.left, hδ.mono_norm (h.mono fun e => e.2.1.le),
      hδ.mono_norm (h.mono fun e => (Real.norm_of_nonneg dist_nonneg).le.trans e.2.2.le)⟩
  obtain ⟨_, _, h⟩ := o.solution K
  simp only [Ev.forall_iff, Ev.imp_iff]
  exact fun _ _ hw _ _ hw' =>
    h.twins ((negl_sub_origin.mp hd).fixL o.submit) (small _ _ hw) (small _ _ hw')

include o

omit [c.Ready] in
theorem delta_eq {d : Param p n B} {w w' : X n} {q r : Play c}
    (hq : G.Tries p m d w q) (hr : G.Tries p m d w' r) (e : q.Twin r) :
    p.delta q = p.delta r := by
  have he := (hq.candidate.solves.twin_iff (hq.stage.symm ▸ o.hp.stage)
    hr.candidate.solves e.stage.symm e.feed.symm).mp e
  unfold Play.delta at *
  rw [hq.stage, dist_eq_zero] at he
  rw [he]

variable {δ : ℝ}

/-- On the monad: a trial exists in the ball, so any selection
("if possible") produces one; in fact it is a contest. -/
theorem selected (hδ : 0 < δ) (hz : o.Zone δ) (hd : K.Negl d)
    (hs : Ev ((∃ v r, o.InBall δ d v r) → o.InBall δ d w q)) :
    o.C.Contest K p (o.submit d) w q := by
  obtain ⟨v, r, h⟩ := o.trial hd
  obtain ⟨ht, hv, hr⟩ := o.tries.mp h
  have key : Ev (G.Tries p m d w q ∧ v = w ∧ p.delta r = p.delta q) := by
    evt [hd.cv.eventually hz, hs, ht, hv.norm.cv.eventually (gt_mem_nhds hδ),
      hr.cv.eventually (gt_mem_nhds hδ)] with hu hs ht hv hr
    have h : o.InBall δ d v r := ⟨ht, hv, hr⟩
    have g := hs ⟨_, _, h⟩
    have e := hu _ _ h _ _ g
    exact ⟨g.1, e.1, o.delta_eq ht g.1 e.2⟩
  exact o.tries.mpr ⟨key.mono And.left, hv.congr (key.mono fun e => e.2.1),
    hr.congr (key.mono fun e => e.2.2)⟩

theorem center : G.Tries p m (0 : Param p n B) 0 p := by
  have hz : G.control 0 = 0 := by rw [Grid.control, map_zero]; rfl
  refine ⟨rfl, ?_, o.hp.candidate, ?_⟩
  · rw [Prod.fst_zero, Dose.send_zero, hz, add_zero, add_zero]
  · rw [sub_self]
    exact (o.C.see_apply Chair.atHigh 0).symm.trans (map_zero _)

variable (b : Branch p G m B)

omit [c.Ready] in
theorem inside (hδ : 0 < δ) :
    ∀ᶠ d in 𝓝 0, o.InBall δ d (b.knob d) (b.play d) := by
  filter_upwards [b.trial, Metric.tendsto_nhds.mp b.cont_knob δ hδ,
    Metric.tendsto_nhds.mp b.cont δ hδ] with d ht hk hc
  rw [b.origin.1, dist_zero_right] at hk
  rw [b.origin.2, dist_comm] at hc
  exact ⟨ht, hk, hc⟩

theorem contest (hd : K.Negl d) : o.C.Contest K p (o.submit d) (b.knob d) (b.play d) := by
  obtain ⟨δ, hδ, hz⟩ := o.zone
  exact o.selected hδ hz hd ((hd.cv.eventually (o.inside b hδ)).mono fun _ h _ => h)

end Office

/-! ## Infinitesimal and nonlinear return identities on a neighborhood

We extract ordinary smooth return maps for each pair of levels with
enough gap. We need them only at the points of the branch: they give the
branch output, and their differentials give the forced linear propagation
(in all directions of interest). In particular the latter then varies
smoothly.
-/

namespace Branch
variable (b : Branch p G m B)

/-- State as an element of the complex Hilbert space. -/
abbrev data (d : Param p n B) := ((b.play d).state 0).bundle (workHi c)

/-- Trace on the block. -/
def journal (d : Param p n B) := (b.play d).trace p.toStage p.block (2*c.W)

/-- Global trace. -/
def log (k : ℕ) (d : Param p n B) := (b.play d).trace p.toStage univ k

end Branch

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {df dg : E →L[ℝ] F}

private theorem tangent_congr (hf : HasFDerivAt f df 0) (hg : HasFDerivAt g dg 0)
    (e : f =ᶠ[𝓝 0] g) : ∀ w, df w = dg w :=
  DFunLike.congr_fun (hf.unique (hg.congr_of_eventuallyEq e))

private theorem tangent_of (hf : CAt 11 f 0) (hd : HasFDerivAt f df 0) (e : g =ᶠ[𝓝 0] f) :
    CAt 11 g 0 ∧ ∀ w, fderiv ℝ g 0 w = df w :=
  ⟨hf.congr_of_eventuallyEq e, DFunLike.congr_fun (hd.congr_of_eventuallyEq e).fderiv⟩
end

variable {j : ℕ} (o : Office p G m B) (b : Branch p G m B)

namespace Office

/-- IVP input at level k. -/
def startMap (le : k ≤ workHi c) :
    Param p n B × Chair.Unknown c n →L[ℝ] o.C.game.Entry k :=
  (o.C.game.lower le).comp (o.C.launch.comp (o.submit.prodMap (ContinuousLinearMap.id ..)))

/-- Solution for the unknown vector (`stroke`) and slab return
(`page`), with their smoothness. In particular, via the start map,
stroke produces branch inputs to the slab; at these, the page has
the correct value and derivative (`Shows`). -/
structure Chart (k j : ℕ) (I : Set ℝ) where
  le : k ≤ workHi c
  drop : j ≤ k
  stroke : Param p n B → Chair.Unknown c n
  page : o.C.game.Entry k → Board c j × Record c ℝ p.toStage I (2*c.W)
  reg : CAt 11 stroke 0
  zero : stroke 0 = 0
  smooth : CAt 11 page 0
  spec : ∀ᶠ d in 𝓝 0,
    b.knob d = (stroke d).2 ∧
    (stroke d).1.val = (b.play d).state 0 - p.state 0 ∧
    o.C.game.Shows page (o.startMap le (d, stroke d)) (b.play d)

theorem chart (hk : Working c k) (hj : Working c j) (gap : j+20 ≤ k) :
    Nonempty (o.Chart b k j p.block) := by
  rw [show p.block = o.C.game.I 0 by simp [Game.I, Stage.block]]
  obtain ⟨F, f, h⟩ := o.solution Ep.K
  have v : o.C.game.View k j (2*c.W) :=
    ⟨hk.1, by costs c [hj], by costs c [hj], by omega, by omega, by omega⟩

  have hs := h.smooth.preL_zero o.submit
  have hz : Ev (f (o.submit 0) = 0) := by
    simp only [ContinuousLinearMap.map_zero]; exact h.start_zero
  have both := ((hs.reg 11 (by decide)).and hz).and ((h.display h.here v).reg 11 (by decide))

  refine Ev.const_iff.mp (Ev.mp ?_ (both.mono fun w spec =>
    ⟨⟨hk.2, v.le, _, _, w.1.1, w.1.2, w.2, spec⟩⟩))
  refine monad_nhds (K := Ep.K) fun d hd => ?_
  have hd := negl_sub_origin.mp hd
  obtain ⟨hit, hw⟩ := h.catches (hd.fixL o.submit) (o.contest b hd)
  exact hw.and (hit.state.and (h.shows (hit.lower hk.2) v))

/-- Fix one choice of levels. -/
def typical : o.Chart b (workHi c) (work c) p.block :=
  (o.chart b workHi_working work_working (by costs c [])).some

/-! ### Differentiating along the branch -/

theorem feed (le : k ≤ workHi c) (d : Param p n B) (x : Chair.Unknown c n) :
    (o.startMap le (d, x)).1.send m = d.1.send m + G.control x.2 :=
  (o.C.move_send (o.submit d) x).trans (congrArg (· + G.control x.2) (o.inject_eq d.1))

omit [c.Ready] in
theorem seam (le : k ≤ workHi c) (d : Param p n B) (x : Chair.Unknown c n) :
    (o.startMap le (d, x)).2.val = x.1.val :=
  Leaf.lower_val x.1 le

namespace Chart

variable {o b} (r : o.Chart b k j p.block)
include r

section
omit [c.Ready]

def start (d : Param p n B) := o.startMap r.le (d, r.stroke d)

theorem start_reg : CAt 11 r.start 0 :=
  (o.startMap r.le).contDiff.comp_contDiffAt _ (contDiffAt_id.prodMk r.reg)

theorem page_reg : CAt 11 r.page (r.start 0) := by
  have h : r.start 0 = 0 := by rw [start, r.zero]; exact (o.startMap r.le).map_zero
  rw [h]
  exact r.smooth

theorem shows : ∀ᶠ d in 𝓝 0, o.C.game.Shows r.page (r.start d) (b.play d) :=
  r.spec.mono fun _ h => h.2.2

theorem hosted : ∀ᶠ d in 𝓝 0, (b.play d).Host ∧ (b.play d).toStage = p.toStage :=
  r.shows.mono fun _ h => ⟨h.host, h.stage⟩

abbrev dx := fderiv ℝ r.stroke 0

theorem ds : HasFDerivAt r.stroke r.dx 0 := (r.reg.differentiableAt (by decide)).hasFDerivAt

theorem knob :
    CAt 11 b.knob 0 ∧ ∀ e, fderiv ℝ b.knob 0 e = (r.dx e).2 :=
  tangent_of r.reg.snd r.ds.snd (r.spec.mono fun _ h => h.1)

end

theorem read (e : Param p n B) :
    G.read (r.dx e).1.val (r.dx e).2 = e.2 := by
  let snd : Param p n B →L[ℝ] X n := ContinuousLinearMap.snd ..
  have h : (o.C.see Chair.atHigh ∘ r.stroke) =ᶠ[𝓝 0] snd := by
    filter_upwards [r.spec, b.trial] with d hd ht
    rw [Function.comp_apply, Chair.see_apply, hd.2.1, ← hd.1]
    exact ht.read
  exact (o.C.see_apply Chair.atHigh _).symm.trans
    (tangent_congr ((o.C.see Chair.atHigh).hasFDerivAt.comp _ r.ds) snd.hasFDerivAt h e)

theorem data :
    CAt 11 b.data 0 ∧ ∀ e, fderiv ℝ b.data 0 e = Leaf.inc (r.dx e).1 := by
  let x := (p.state 0).bundle (workHi c)
  have he : x.val = p.state 0 :=
    State.val_bundle (((o.hp.data_high 0).holds o.hp.stage (by costs c [])).lower (by costs c [])).has
  have h : b.data =ᶠ[𝓝 0] fun d => Leaf.inc (r.stroke d).1 + x := by
    filter_upwards [r.spec] with d hd
    let y := Leaf.inc (r.stroke d).1 + x
    have hy : (b.play d).state 0 = y.val :=
      (sub_eq_iff_eq_add.mp hd.2.1.symm).trans (congrArg (_ + ·) he.symm)
    rw [Branch.data, hy]
    exact HScale.Space.ext (State.val_bundle y.property)
  exact tangent_of ((Leaf.inc.contDiff.comp_contDiffAt _ r.reg.fst).add contDiffAt_const)
    ((Leaf.inc.hasFDerivAt.comp _ r.ds.fst).add_const x) h

/-- Linearize the seam equation and the record. -/
theorem track :
    CAt 11 b.journal 0 ∧ ∀ e,
      let u := e.1.send m + G.control (r.dx e).2
      let v := (r.dx e).1.val
      p.stepR u v = v ∧
      fderiv ℝ b.journal 0 e =
        p.linTrace p.toStage p.block (2*c.W) (p.responseR false 0 p.L u v) := by
  have hd : HasFDerivAt r.start _ 0 :=
    (o.startMap r.le).hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk r.ds)
  have diff := (r.page_reg.differentiableAt (by decide)).hasFDerivAt.comp _ hd

  have tr : b.journal =ᶠ[𝓝 0] fun d => (r.page (r.start d)).2 :=
    r.shows.mono fun _ h => h.trace.symm
  have t := tangent_of (r.page_reg.comp _ r.start_reg).snd diff.snd tr
  refine ⟨t.1, fun e => ?_⟩
  let w := o.startMap r.le (e, r.dx e)
  have dseam : (fderiv ℝ r.page (r.start 0) w).1 = Leaf.lower r.drop w.2 :=
    tangent_congr diff.fst ((Leaf.lower r.drop).hasFDerivAt.comp _ hd.snd)
      (r.shows.mono fun _ h => Leaf.ext h.seam) e

  have h := r.shows.self_of_nhds
  rw [b.origin.2] at h
  obtain ⟨hs, ht⟩ := h.push w
  rw [dseam, Leaf.lower_val] at hs
  dsimp only
  rw [← o.feed r.le, ← o.seam r.le e]
  exact ⟨hs.symm, (t.2 e).trans ht⟩

end Chart

/-! ### Joint smoothness of the linear flow -/

def forced (k : ℕ) :
    Force (forceReg c) × Board c k →L[ℝ] o.C.game.Entry k :=
  let f : Force (forceReg c) →L[ℝ] Drive c o.box (forceReg c) :=
    Drive.view.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ..).comp (ContinuousLinearMap.inr ..))
  f.prodMap (ContinuousLinearMap.id ..)

omit [c.Ready] in
theorem forced_send (y : Force (forceReg c) × Board c k) :
    (o.forced k y).1.send m = Feed.ofForce y.1.val := by
  cases m <;> rfl

omit [c.Ready] in
theorem Chart.step {o : Office p G m B} {b} (r : o.Chart b k j p.block)
    (f : Force (forceReg c)) (v : Board c k) :
    CAt 10 (fun x : Param p n B × Force (forceReg c) × Board c k =>
      let q := b.play x.1
      let u := Feed.ofForce x.2.1.val
      let y := q.responseR false 0 q.L u x.2.2.val
      ((q.stepR u x.2.2.val).bundle j, q.linTrace p.toStage p.block (2*c.W) y))
      (0, f, v) := by
  have dp := r.page_reg.fderiv_right (m := 10) le_rfl
  have h := ((dp.comp _ (r.start_reg.of_le (by decide))).comp (0, f, v)
    contDiffAt_fst).clm_apply ((o.forced k).contDiff.comp_contDiffAt _ contDiffAt_snd)
  refine ((Leaf.inc.contDiff.comp_contDiffAt _ h.fst).prodMk h.snd).congr_of_eventuallyEq ?_
  refine (continuousAt_fst.eventually r.shows).mono fun x h => ?_
  obtain ⟨hs, ht⟩ := h.push (o.forced k x.2)
  rw [o.forced_send] at hs ht
  exact Prod.ext ((congrArg (State.bundle · j) hs.symm).trans
    (HScale.Space.ext (State.val_bundle (Leaf.has _)))) ht.symm

end Office

/-! ## The global trace

On periodic fields it suffices to analyze one block. Extend regularity
by testing jets; the extension also applies to the derivative.
-/

section
open StableAttractors.Extensions
variable {X E F ι : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {D T : Set E} {e : E} {i : ℕ}
    {f : X → CKSpace i D F} {g : X → CKSpace i T F}

private theorem unroll
    (fold : ∀ x ∈ T, ∃ m : ℤ, x + m • e ∈ D)
    (h : ∀ᶠ y in 𝓝 0, ∃ G, Function.Periodic G e ∧ Depicts (f y) G ∧ Depicts (g y) G)
    (hf : CAt 11 f 0) :
    CAt 10 g 0 ∧
    (∀ {df dg}, HasFDerivAt (𝕜 := ℝ) f df 0 → HasFDerivAt (𝕜 := ℝ) g dg 0 →
      ∀ v G, Function.Periodic G e → Depicts (df v) G → Depicts (dg v) G) := by
  have compat : ∀ᶠ y in 𝓝 0, ∀ x ∈ T, ∀ m : ℤ, x + m • e ∈ D →
      ∀ w : List ι, w.length ≤ i →
        (f y).jet w (x + m • e) = (g y).jet w x :=
    h.mono (by
      rintro y ⟨G, h, a, b⟩ x hx m hm w hw
      rw [a.jet w hw hm, b.jet w hw hx, (h.pds w).zsmul])
  constructor
  · let K := Ep.K
    have hp : K.PolyAt 11 f 0 := PolyAt.of_cv hf tendsto_const_nhds
    suffices hg : K.PolyAt 10 g 0 from Ev.const_iff.mp (hg.reg 10 (by decide))
    refine poly_ck fun w hw x hx => ?_
    have hx : Ev (x ∈ T) := hx.mono (fun h => interior_subset h)
    obtain ⟨m, hm⟩ := Ev.exists_iff.mp (hx.mono (fold x))
    have hl : K.Modt (CKSpace.eval (k := i) (s := D) (F := F) w (x + m • e)) :=
      modt_op fun u hu => (const_m _).mono_norm (hu.mono fun h => (CKSpace.bound u ..).trans h)
    refine (hp.clm hl).congr fun y hy => ?_
    evt [(negl_sub_origin.mp hy).cv.eventually compat, hx, hm] with h hx hm
    exact h _ hx _ hm w hw
  · intro df dg df' dg' v G per dep
    refine ⟨fun w hw x hx => ?_⟩
    obtain ⟨m, hm⟩ := fold _ hx
    rw [← (per.pds w).zsmul m x, ← dep.jet w hw hm]
    exact tangent_congr ((CKSpace.eval w x).hasFDerivAt.comp 0 dg')
      ((CKSpace.eval w (x + m • e)).hasFDerivAt.comp 0 df')
      (compat.mono fun _ h => (h x hx m hm w hw).symm) v

end

namespace Office.Chart

variable {o b} (r : o.Chart b k j p.block)
include r

omit [c.Ready] in
theorem logged : ∀ᶠ d in 𝓝 0, (b.play d).Logged p.toStage :=
  r.hosted.mono fun _ h => h.1.solves.logged h.2 o.hp.stage

theorem log :
    CAt 10 (b.log (2*c.W)) 0 ∧
    (∀ v g z, Cyl.Periodic g p.L → Function.Periodic z p.L →
      Reports (fderiv ℝ b.journal 0 v) g z →
      Reports (fderiv ℝ (b.log (2*c.W)) 0 v) g z) := by
  have hs := o.hp.stage
  have loop := r.hosted.mono fun _ h => h.1.solves.looped h.2 hs h.1.feed
  have lo : 2*c.W ≤ mid c := by costs c []
  have blk : 2*c.W ≤ 4*c.W := by omega

  have hr := r.track.1
  have f := unroll (g := fun d => (b.log (2*c.W) d).1) (fun _ hx => hs.roll_event hx.1)
    ((loop.and r.logged).mono fun _ h => ⟨_, h.1.G, (h.1.trace_block blk).field, (h.2 lo).field⟩)
    hr.fst
  have s := unroll (g := fun d => (b.log (2*c.W) d).2) (fun _ _ => hs.roll_time _)
    ((loop.and r.logged).mono fun _ h => ⟨_, h.1.slots, (h.1.trace_block blk).slots, (h.2 lo).slots⟩)
    hr.snd
  have hc : CAt 10 (b.log (2*c.W)) 0 := f.1.prodMk s.1
  have df := (hr.differentiableAt (by decide)).hasFDerivAt
  have dg := (hc.differentiableAt (by decide)).hasFDerivAt
  exact ⟨hc, fun v _ _ hg hz hr =>
    ⟨f.2 df.fst dg.fst v _ hg hr.field, s.2 df.snd dg.snd v _ hz hr.slots⟩⟩

end Office.Chart

end

-- end internal

/-! ## Results -/

public section
variable {c : Config} [c.Ready] {p : Play c}
variable {n : ℕ} {g : Grid c n} {move : Bool} {B : Set (X 3)}

/-- Periodic deformation with controls and readout. -/
theorem Play.Host.branch (hp : p.Host) (hg : g.Works p)
    (ho : move = true → p.CanTune) (hB : Box B) :
    Nonempty (Branch p g move B) := /-impl-/ by
  obtain ⟨o⟩ := office hp hg ho hB
  obtain ⟨δ, hδ, hz⟩ := o.zone
  classical
  let P (d) (z : X n × Play c) := o.InBall δ d z.1 z.2
  let : Nonempty (Play c) := ⟨p⟩
  let f (d) := if d = 0 then (0, p) else Classical.epsilon (P d)
  have f₀ : f 0 = (0, p) := ite_eq_left rfl
  have hf (d : ℋ (Param p n B)) (hc : Cv d 0) :
      Ev (g.Tries p move d (f d).1 (f d).2) ∧ Cv (f d).1 0 ∧ Cv (p.delta (f d).2) 0 := by
    obtain ⟨K, hd⟩ := slow_negl hc
    have h : o.C.Contest K p (o.submit d) (f d).1 (f d).2 := by
      refine o.selected hδ hz hd (Ev.all ?_)
      rintro _ ⟨v, r, hr⟩
      by_cases e : d = 0
      · rw [e, f₀]
        exact ⟨o.center, by simpa using hδ, by simpa [Play.delta] using hδ⟩
      · simpa only [f, ite_eq_right e] using Classical.epsilon_spec (p := P d) ⟨(v, r), hr⟩
    obtain ⟨ht, hv, hr⟩ := o.tries.mp h
    exact ⟨ht, hv.cv, hr.cv⟩
  refine ⟨⟨fun d => (f d).1, fun d => (f d).2, by rw [f₀]; exact ⟨rfl, rfl⟩,
    eventually_of_follows (fun _ h => (hf _ h).1), ?_, ?_⟩⟩
  · simp only [ContinuousAt, f₀]
    exact tendsto_of_follows fun _ h => (hf _ h).2.1
  · simp only [ContinuousAt, f₀]
    refine tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_follows fun _ h => ?_)
    exact (hf _ h).2.2.congr (fun _ => dist_comm ..)

namespace Branch

variable (b : Branch p g move B) (hp : p.Host) (hg : g.Works p)
    (ho : move = true → p.CanTune) (hB : Box B)
include b hp hg ho hB

/-- Following a branch gives continuation convergence (in particular
we indeed have hosts locally). -/
theorem near {d : ℋ (Param p n B)} (hd : Cv d 0) : Near p (b.play d) := /-impl-/ by
  obtain ⟨o⟩ := office hp hg ho hB
  obtain ⟨K, hd⟩ := slow_negl hd
  obtain ⟨_, _, h⟩ := o.solution K
  have q : Guest K p move (b.play d) :=
    h.guest (hd.fixL o.submit) (o.contest b hd)
  obtain ⟨_, _, hb, hr, hb'⟩ := q.changeFeed
  refine ⟨q.stage, q.candidate, q.path.cv, ?_, q.profile, _, _, hb, hr.cv, hb'⟩
  by_cases h : move = false
  · exact .inr (q.speed.mono fun hs => hs h)
  · exact .inl (ho (Bool.eq_true_of_not_eq_false h))

/-- Uniqueness radius. -/
theorem uniq :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d in 𝓝 0, ∀ z q, g.Trial p (d.1.send move) d.2 z q →
      ‖z‖ < δ → p.delta q < δ → z = b.knob d ∧ q.Twin (b.play d) := /-impl-/ by
  obtain ⟨o⟩ := office hp hg ho hB
  obtain ⟨δ, hδ, hz⟩ := o.zone
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hz, o.inside b hδ] with d hz hd
  exact fun _ _ h hw hq => hz _ _ ⟨h, hw, hq⟩ _ _ hd

theorem smooth_knob : CAt 10 b.knob 0 := /-impl-/
  ((office hp hg ho hB).some.typical b).knob.1.of_le (by decide)

theorem smooth_state :
    CAt 10 (fun d => ((b.play d).state 0).bundle (workHi c)) 0 := /-impl-/
  ((office hp hg ho hB).some.typical b).data.1.of_le (by decide)

theorem smooth_trace :
    CAt 10 (fun d => (b.play d).trace p.toStage univ (2*c.W)) 0 := /-impl-/
  ((office hp hg ho hB).some.typical b).log.1

/-- First variation at center. -/
theorem deriv (e : Param p n B) :
    let z := fderiv ℝ b.knob 0 e
    let u := e.1.send move + g.control z
    let v := fderiv ℝ (fun d => ((b.play d).state 0).bundle (workHi c)) 0 e
    ∃ x, p.LinOrbit u x ∧
      p.linState u x 0 = v.val ∧
      g.read v.val z = e.2 ∧
      Reports (fderiv ℝ (fun d => (b.play d).trace p.toStage univ (2*c.W)) 0 e)
        (p.linG x) x.slots := /-impl-/ by
  obtain ⟨o⟩ := office hp hg ho hB
  let r := o.typical b
  rw [r.knob.2, r.data.2]
  intro z u v
  obtain ⟨hstep, tr⟩ := r.track.2 e

  have hu : p.Admits (workHi c) u := by
    unfold u z
    rw [← o.feed r.le]
    exact Drive.admits ho (show _ ≤ forceReg c by costs c []) _
  have hf : Cyl.Periodic u.force p.L := by
    change Cyl.Periodic (_ + 0) _
    rw [add_zero]
    exact e.1.periodic _
  have hv : v.val.Has (workHi c) := (r.dx e).1.has
  have vr : v.val.Real := (r.dx e).1.real
  obtain ⟨x, hx, dx, sx, gx, rx⟩ := hp.cycle_high workHi_working hu hf hv vr hstep
  have ho : p.LinOrbit u x :=
    ⟨hx, dx.hasC.lower (by costs c []), sx, gx⟩
  refine ⟨x, ho, dx.encode_eq hp.stage (by costs c []), r.read e, ?_⟩

  have hxg : Cyl.Periodic (p.linG x) p.L := by
    have h := hp.linG_shift 1 x
    have e : x.shift p.L = x := Prod.ext (funext ho.g) (funext ho.slots)
    rw [Int.cast_one, one_mul, e] at h
    exact fun y => congrFun h.symm y
  apply r.log.2 e _ _ hxg sx
  have rx : p.Reg p.block (2*c.W) x := (rx.mono (subset_univ _)).lower (by omega)
  rw [tr.trans (hp.trace_response workHi_working (by omega) (by omega)
    hu hv vr (hx.mono (subset_univ _)) dx.agree rx).symm]
  exact hp.linTrace hp.stage.pos (by costs c []) rx

/-- Parameter-regular forced linear return. The field topology is at
low spacetime order; the state topology is high. -/
theorem smooth_step {k j : ℕ} (hk : Working c k) (hj : Working c j) (hl : j + 20 ≤ k)
    (f : Force (forceReg c)) (v : Space c k) :
    CAt 10 (fun (z : Param p n B × Force (forceReg c) × Space c k) =>
      let q := b.play z.1
      let u : Feed ℂ := (Feed.ofForce z.2.1.val).ofReal
      let x := q.response false 0 q.L u z.2.2.val
      ((q.step u z.2.2.val).bundle j, q.linTraceC p.toStage p.block (2*c.W) x))
      (0, f, v) := /-impl-/ by
  obtain ⟨r⟩ := (office hp hg ho hB).some.chart b hk hj hl
  exact smooth_step_of_real r.hosted hk r.drop r.step f v

/-- Moreover even in the watch topology, continuity persists on
a neighborhood of the center. -/
theorem continuous :
    ∀ᶠ d in 𝓝 0, ContinuousAt (fun e => (b.play e).monitor p.toStage) d := /-impl-/ by
  obtain ⟨o⟩ := office hp hg ho hB
  -- Upgrade the lower-order trace continuity, using local bounds above watch.
  let r := o.typical b
  obtain ⟨M, hm⟩ : ∃ M : ℝ, ∀ᶠ d in 𝓝 0, ‖b.log (mid c) d‖ ≤ M :=
    uniform_of_follows (fun _ _ le _ h => h.trans le)
      (fun _ hd => (b.near hp hg ho hB hd).super hp)
  have hv := hp.stage
  have he := r.logged
  have kle : 2*c.W ≤ mid c := by costs c []
  have hc := r.log.1
  filter_upwards [eventually_eventually_nhds.mpr hm, eventually_eventually_nhds.mpr he,
    hc.eventually (by decide)] with d hm he hc
  apply tendsto_of_follows
  intro y hy
  obtain ⟨K, hlo⟩ := slow_negl (x := b.log (2*c.W) y - b.log (2*c.W) d)
    (tendsto_sub_nhds_zero_iff.mpr (hc.continuousAt.tendsto.comp hy))
  have lm := (Scale.const_m (K := K) M).mono_norm (hy.eventually hm)
  have hd := he.self_of_nhds
  have hy' := hy.eventually he
  refine Scale.cv_transfer tendsto_const_nhds
    (Play.negl_monitor hv hy' (.all (fun h => hd h)) (lm.sub (Scale.const_m _)) ?_ ?_)
  · intro x hx
    refine hlo.fst.norm.mono_norm ?_
    evt [hx, hy']
    exact (congrArg norm ((hy'.diff hd kle).1 ⟨hx, trivial⟩)).symm.trans_le
      (CKSpace.bound _ [] _)
  · intro t
    refine hlo.snd.norm.mono_norm ?_
    evt [hy']
    exact (congrArg norm ((hy'.diff hd kle).2 (mem_univ t))).symm.trans_le
      (CKSpace.bound _ [] _)

end Branch
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
