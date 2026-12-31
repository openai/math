module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying.Watch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeOpenSky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

/-!
# Open sky by a first variation test

Second half (after `Watch`) of verifying the geometric tests for a
drawn tube: this time the `OpenSky` and `WaistRank` conclusions.
The input on limiting rays (`Forecast`) is obtained later.

We vary the launch **at fixed master stamp** (`w`). More precisely,
on a ruling (label u, tube clock T), use (0, w) at the actual `cue`
(master stamp possibly slid from T). The event variation can also
be read:

* In tube coordinates (`dx`). For an `Impulse`, killing displacement
  at the waist, we have precise Jacobi evolution.
* Through either cylinder chart: this is `Seat.chart` and, in limit,
  the "finite screen test". Also need variation by moving the ruling
  label instead (for the `first` column argument at crossings).
* At infinite depths through the deep-chart phase, `Past.compare`.

Key construction: take limits, use the reset identity at the waist,
then `make_pulse` lifts a vertical variation of the waist root
(`Z` = time, spatial position, momentum) to an exact impulse.
This `Z` and the launch-variable `Z` (master stamp and deep
phase label) are two copies of the same vector space.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying

set_option autoImplicit false
open scoped Accelerate
open Set Function Filter Topology

open scoped Dominance Price
open Ribbon Ribbon.Launch Gauge Wedge Cyl Rail ER
attribute [local instance] Wheel.sb Wheel.ready' Wheel.ladder Watch.wheel

variable [Epoch] [Watch]

namespace Book

def bandL : X 4 →L[ℝ] X 2 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (tx i)

variable {b : Book} {u T : ℋ ℝ} {w : ℋ (Ray.Phase 3)}

abbrev signal (b : Book) (u T : ℋ ℝ) : ℋ (Mat 2) :=
  b.tube.transfer b.span u T

lemma Post.slide_reg (h : b.Post u T) : Ev (CAt 2 (b.seed.slide b.span u) T) := by
  have i := b.pass.toRide.shift (b.ready.on_berth h).room
  have m : Ev (CAt 2 (fun y : X 4 => b.seed.slide b.span (y 0) (y 3) - y 3)
      (sheetL (u, T))) := i.base.uc 2 (by change _ ≤ 120; decide)
  evt [m] with g
  have p : CAt 2 (fun t => sheetL (u, t)) T :=
    sheetL.contDiff.comp_contDiffAt T (contDiffAt_const.prodMk contDiffAt_id)
  have f := g.comp T p
  change CAt 2 (fun t => b.seed.slide b.span u t - t) T at f
  simpa [CAt] using f.add contDiffAt_id

omit [Epoch] [Watch] in
lemma pull_tau {f g : X 4 → X 4} {x n : X 4}
    (h : LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x))
    (e : jac g (f x) 0 = -n) :
    (jac f x).tp.mv n = -dtCov := by
  have a : (jac g (f x)).mm (jac f x) = Mat.one 4 :=
    Mat.ext_mv fun v => by rw [Mat.mm_mv, Mat.one_mv, jac_mv, jac_mv, h v]
  rw [← neg_neg n, Mat.mv_neg, ← e, ← Mat.tp_mv_dtCov (jac g (f x)), ← Mat.mm_mv,
    ← Mat.tp_mm, a, Mat.tp_one, Mat.one_mv]

/-- A Live axis query. -/
def Seat (b : Book) (u T : ℋ ℝ) := b.Live (ixt u 0 T)

abbrev labelAt (b : Book) (u : ℋ ℝ) : ℋ (Ray.Phase 3) := b.seed.label u
abbrev timeAt (b : Book) (u : ℋ ℝ) : ℋ (ℝ → ℝ) := b.seed.slide b.span u

namespace Seat
variable (h : b.Seat u T)
include h

lemma post : b.Post u T := b.on_live h

lemma zero : b.Seat u 0 := h.post.live_zero

lemma interior :
    Ev (CAt 2 (b.timeAt u) T ∧
      b.act.Runs (b.timeAt u T) (b.labelAt u) ∧
      (∀ᶠ t in 𝓝 T, b.tube.emb (ixt u 0 t) = b.act.E (b.timeAt u t) (b.labelAt u)) ∧
      (jac b.tube.emb (ixt u 0 T)).tp.mv (b.act.N (b.timeAt u T) (b.labelAt u)) = -dtCov) := by
  evt [h.post.slide_reg, h.post.axes.coords, b.reverse h] with g i m
  obtain ⟨a, e, w⟩ := mem_of_mem_nhds i
  refine ⟨g, a, ?_, pull_tau m ?_⟩
  · have c : ContinuousAt (fun t => (b.D.p, u, t)) T :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact (c.eventually i).mono fun _ j => j.2.1
  · exact e.symm ▸ w

end Seat

abbrev dx (b : Book) (u T : ℋ ℝ) (w : ℋ (Ray.Phase 3)) : ℋ (X 4) :=
  b.act.deltaX b.tube (b.timeAt u T) (b.labelAt u) w

abbrev echoData (b : Book) (u T : ℋ ℝ) (w : ℋ (Ray.Phase 3)) : ℋ XP :=
  b.act.delta b.tube (ixt u 0 T) (b.timeAt u T) (b.labelAt u) w

abbrev kick (b : Book) (u : ℋ ℝ) (w : ℋ (Ray.Phase 3)) : ℋ (X 2) :=
  (b.echoData u 0 w).2

abbrev shake (b : Book) (u T : ℋ ℝ) : ℋ (Z →L[ℝ] X 4) :=
  fderiv ℝ (see b.act) (b.cue (u, T))

lemma Post.dx_eq (h : b.Post u T) (w : ℋ (Ray.Phase 3)) :
    Ev (b.dx u T w = b.reverseD (ixt u 0 T) (b.shake u T (0, w))) := by
  evt [h.event, h.see_act.2.uc.diff (by decide)] with i d
  unfold reverseD dx Launch.deltaX
  unfold shake
  rw [i, ← fderiv_right d]
  rfl

lemma Seat.shakes (h : b.Seat u T) (w : ℋ (Ray.Phase 3)) :
    Ev (fderiv ℝ b.tube.emb (ixt u 0 T) (b.dx u T w) = b.shake u T (0, w)) := by
  evt [h.post.dx_eq w, b.reverse h] with i m
  rw [i]; exact also_right m _

lemma Seat.chart (w : ℋ (Ray.Phase 3)) {s : Side} {t : ℋ ℝ} (h : b.Seat u T) (g : b.Sight u T s t) :
    Ev (fderiv ℝ (b.chart s) (ixt u 0 T) (b.dx u T w) = b.pane u T s (0, w)) := by
  evt [h.shakes w, g.local_glass.uc.diff (by decide), h.post.drift.uc.diff le_rfl] with i j k
  change fderiv ℝ (b.glass s ∘ b.tube.emb) _ _ = _
  rw [fderiv_comp _ j k, ContinuousLinearMap.comp_apply, i]
  rfl

omit [Epoch] [Watch] in
lemma jacobi_id (H : Quad) (u t : ℝ) (η : X 2) :
    (H.S u 0 t (0, η)).1 = (H.jacobi u 0 t).mv η := by
  let L := (ContinuousLinearMap.fst ℝ _ _).comp
    ((H.S u 0 t).comp (ContinuousLinearMap.inr ℝ _ _))
  exact (Mat.mv_ofCLM L η).symm

omit [Epoch] [Watch] in
lemma tiny_mv {M : ℋ (Mat 2)} {η : ℋ (X 2)} (v : Cv M 0) (i : ordinary.Dom η 1) :
    Cv (M.mv η) 0 := by
  have d : ordinary.Dom M ‖M‖ := by dominance
  exact (d.mv i).cv_zero (by simpa using v.norm)

/-- A bounded launch variation killing displacement at the waist. -/
structure Impulse (b : Book) (u : ℋ ℝ) (w : ℋ (Ray.Phase 3)) : Prop where
  seat : b.Seat u 0
  bd : ordinary.Dom w 1
  aimed : Ev (b.shake u 0 (0, w) = 0)

namespace Impulse
variable (p : b.Impulse u w)
include p

omit [Watch] in
lemma tangent_bd : ordinary.Dom ((0 : ℝ), w) 1 :=
  Dom.prodMk .zero p.bd

lemma rest : Ev (b.dx u 0 w = 0) := by
  evt [p.seat.post.dx_eq w, p.aimed] with i a
  rw [i, a, map_zero]

lemma transverse : Ev ((b.labelAt u).2 ⬝ᵥ w.1 = 0) := by
  evt [p.aimed, p.seat.post.see_act.1] with a h
  have q := h.taut (0, w)
  change _ ⬝ᵥ b.shake u 0 (0, w) = _ at q
  rw [a, dotProduct_zero] at q
  exact q.symm

/-- Delta test: tangential displacement, transverse part given exactly by
transfer matrix applied to momentum kick at the waist. -/
lemma signal_eq (h : b.Seat u T) :
    Ev (b.dx u T w 0 = 0 ∧ xx (b.dx u T w) = (b.signal u T).mv (b.kick u w)) := by
  have m : Ev (b.act.G = b.tube.base.metric) := by
    evt [b.pass.drawn.base] with i
    unfold tube; rw [i]; rfl
  have d := Test.Geo.delta (u := u) (t := T) (L := b.act) (slide := b.timeAt u)
    (w := b.labelAt u) b.pass.geometry.toGeo p.seat h m
    (fun _ h => Seat.interior (b := b) h)
  evt [d, p.transverse, p.rest] with d q i
  obtain ⟨e, a⟩ := d w q
  refine ⟨e, ?_⟩
  let H := Quad.mkOf (b.tube.A b.span)
  change b.echoData u T w = H.S u 0 T (b.echoData u 0 w) at a
  have f : b.echoData u 0 w = (0, b.kick u w) :=
    Prod.ext (show xx (b.dx u 0 w) = 0 by rw [i]; rfl) rfl
  rw [f] at a
  exact (congrArg Prod.fst a).trans (jacobi_id ..)

lemma kick_bd : ordinary.Dom (b.kick u w) 1 := by
  have a := p.seat.post
  have c : Ev (b.A.mast ≤ (b.cue (u, 0)).1) := by
    have m := a.cue_match.near.fst.ev (by norm_num : (0 : ℝ) < 1)
    evt [m, b.ready.pilot.order] with m i
    change ‖(b.cue (u, 0)).1 - 0‖ < 1 at m
    price only [i.2.1, m]
  have n : ordinary.Sym 2 (uncurry b.act.N) (b.cue (u, 0)) 1 1 :=
    (a.gazed.arc b.ready.eligible c).low.state.snd
  have nd := runDom (fdDom n.drift) p.tangent_bd
  have j : ordinary.Dom (jac b.tube.emb (ixt u 0 0)) 1 :=
    (fdDom a.drift).clm Mat.clmEquiv.symm.toContinuousLinearMap
  have k := (j.tp.mv nd).congr_right (Ev.all (mul_one 1))
  refine (k.neg.clm bandL).congr ?_
  evt [p.rest, n.uc.diff (by decide)] with i d
  symm
  unfold kick echoData Launch.delta
  dsimp only
  unfold dx at i
  rw [i, ← fderiv_right d, map_zero, Mat.tp_zero, Mat.zero_mv, zero_add]
  rfl

lemma dx_bd (h : b.Seat u T) (v : ordinary.Dom T 1) :
    ordinary.Dom (b.dx u T w) 1 :=
  (runDom (b.reverse_bd h v)
    (runDom (fdDom h.post.see_act.2) p.tangent_bd)).congr
    ((h.post.dx_eq w).mono Eq.symm)

lemma signal_tiny (h : b.Seat u T) (v : Cv (b.signal u T) 0) :
    Cv (xx (b.dx u T w)) 0 :=
  (tiny_mv v p.kick_bd).congr' ((p.signal_eq h).mono fun j => j.2.symm)

end Impulse

/-! ## Infinitely early times

Read the transverse displacement in deep coordinates. Master stamp
agrees here with tube clock. The exposure in deep coordinates has
the plane form in `map`; differentiate to see the impulse's time
and longitudinal tube displacements vanish (the latter by Delta),
the transverse ones remembered by the y-label (`markY`) up to
infinitesimals. Thus if transfer is tiny all impulses have tiny
y-component, later contradicted by `Past.responds`.
-/

/-- Transverse-tail observer on deep events. -/
def bandY : X 4 →L[ℝ] X 2 :=
  (X.tailL 2).comp (X.tailL 3)

/-- The part of phase never varied along the waist seed. -/
def markY : Ray.Phase 3 →L[ℝ] X 2 :=
  (X.tailL 2).comp (ContinuousLinearMap.fst ℝ _ _)

abbrev undersea (b : Book) : ℋ (X 4 → X 4) :=
  b.D.fwd b.A (b.D.draw b.A b.σ) b.D.p

abbrev arcZ (b : Book) (u T : ℋ ℝ) : ℋ Z :=
  (T, b.labelAt u)

abbrev point (b : Book) (u T : ℋ ℝ) : ℋ (X 4) :=
  eye b.act (b.arcZ u T)

structure Past (b : Book) (u T : ℋ ℝ) : Prop where
  seat : b.Seat u T
  far : ¬ ordinary.Dom T 1

namespace Past
variable (q : b.Past u T)
include q

lemma dawn : Tendsto @T (curU : Filter Cur) atBot := by
  refine tendsto_atBot.2 fun c => ?_
  have i : Ev (T ≤ b.A.c.hi) := q.seat.post.time.mono And.right
  change Ev (T ≤ c)
  by_contra e
  obtain ⟨d, a⟩ := b.ready.pilot.hi
  exact q.far ⟨d + |c|, by evt [i, a, Ev.not_iff.mpr e]; price⟩

lemma mast : Ev (T ≤ b.A.mast) := by
  rcases b.ready.pilot.mast with ⟨c, h⟩
  evt [q.dawn.eventually (eventually_le_atBot (-c)), h]
  price

lemma cue_eq : Ev (b.cue (u, T) = b.arcZ u T) := by
  evt [q.mast, b.ready.pilot.order, shutter_small] with i j k
  unfold cue
  refine Prod.ext ?_ rfl
  refine Deck.Slide.outside _ _ _ _ ?_ ?_
  · change 0 < b.A.c.s.r; rw [b.ready.r_eq]; exact k.1
  · change 2 * b.A.c.s.r ≤ T ^ 2; rw [b.ready.r_eq]; nlinarith [j.2.1, k.2]

lemma gaze : Gaze b.A (b.arcZ u T) :=
  q.seat.post.gazed.near (Fleck.of_eq (q.cue_eq.mono Eq.symm))

lemma early : Ev (T ≤ b.A.mast + 2) := q.mast.mono fun _ => by linarith

lemma low : DeepLow b.act T (b.labelAt u) :=
  q.gaze.act_low q.early b.ready.eligible

lemma tail : b.D.Tail b.A b.σ (b.D.draw b.A b.σ) (ixt u 0 T) :=
  b.pass.drawn.tail q.seat.post q.mast

lemma under_diff : Ev (DifferentiableAt ℝ b.undersea (ixt u 0 T)) :=
  q.tail.patch.fw.low.uc.diff (by decide)

lemma map :
    Ev (∀ᶠ x in 𝓝 (ixt u 0 T),
      b.tube.emb x = b.act.C (b.undersea x) ∧
      b.undersea x = X.cons (x 3)
        (plane (b.act.Z (x 3) (b.labelAt (x 0))) (xx x))) := by
  evt [q.tail.map] with i
  refine ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually i).mono fun x h => ?_
  have j := h.1
  exact ⟨(congrArg b.act.C j).symm ▸ h.2.1, j⟩

lemma under_point : Ev (b.undersea (ixt u 0 T) = b.point u T) := by
  evt [q.map] with i
  rw [(mem_of_mem_nhds i).2, xx_ixt]
  simp [plane, point, eye, Ray.event]
  rfl

abbrev shellD (b : Book) (u T : ℋ ℝ) : ℋ (Z →L[ℝ] X 4) :=
  fderiv ℝ (eye b.act) (b.arcZ u T)

lemma shell_diff : Ev (DifferentiableAt ℝ (eye b.act) (b.arcZ u T)) :=
  (Gaze.eye_drift (z := b.arcZ u T) q.low).uc.diff (by decide)

lemma compare (w : ℋ (Ray.Phase 3)) :
    Ev (fderiv ℝ b.undersea (ixt u 0 T) (b.dx u T w) = shellD b u T (0, w)) := by
  have e : Ev (see b.act =ᶠ[𝓝 (b.arcZ u T)] b.act.C ∘ eye b.act) :=
    Gaze.see_eye (z := b.arcZ u T) q.low
  evt [q.low.deep, q.seat.shakes w, q.map, q.under_diff, q.under_point, e, q.cue_eq,
    q.shell_diff] with d h m ud j i k sd
  have c : b.act.Chart (b.point u T) := d.chart _ right_mem_uIcc
  have cd := c.smooth.diff (by decide)
  have g : b.tube.emb =ᶠ[𝓝 (ixt u 0 T)] b.act.C ∘ b.undersea := m.mono fun _ a => a.1
  unfold shake at h
  unfold point at cd
  rw [k, g.fderiv_eq, i.fderiv_eq, fderiv_comp _ _ ud, j, fderiv_comp _ cd sd] at h
  · apply Mat.mv_injective c.det
    rw [jac_mv, jac_mv]; exact h
  · rwa [j]

omit [Epoch] [Watch] q in
lemma linear_push {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {x : E} (d : DifferentiableAt ℝ f x) (L : F →L[ℝ] G) (D : E →L[ℝ] G)
    (e : L ∘ f =ᶠ[𝓝 x] D) (v : E) :
    L (fderiv ℝ f x v) = D v := by
  have i := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ L.differentiableAt d, L.fderiv, D.fderiv] at i
  exact DFunLike.congr_fun i v

open ContinuousLinearMap in
lemma dx_time (w : ℋ (Ray.Phase 3)) : Ev (b.dx u T w 3 = 0) := by
  evt [q.shell_diff, q.under_diff, q.compare w, q.map] with d m c i
  let L : X 4 →L[ℝ] ℝ := proj 0
  have a := linear_push d L (fst ℝ _ _) (Eventually.of_forall fun _ => rfl) (0, w)
  have e : L ∘ b.undersea =ᶠ[𝓝 (ixt u 0 T)] (proj 3 : X 4 →L[ℝ] ℝ) :=
    i.mono fun _ j => congrArg L j.2
  have v := linear_push m L _ e (b.dx u T w)
  rw [c] at v
  exact v.symm.trans a

omit [Epoch] [Watch] q in
lemma plane_transverse {f : X 4 → X 4} {x v : X 4} {k : X 2}
    (d : DifferentiableAt ℝ f x)
    (e : ∀ᶠ y in 𝓝 x, y 0 = x 0 → y 3 = x 3 → bandY (f y) = k + xx y)
    (a : v 0 = 0) (z : v 3 = 0) :
    bandY (fderiv ℝ f x v) = xx v := by
  let path := fun t : ℝ => x + t • v
  have p : HasDerivAt path v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have m : path 0 = x := by simp [path]
  have u := (bandY.hasFDerivAt.comp _ d.hasFDerivAt).comp_hasDerivAt_of_eq 0 p m.symm
  have w := (bandL.hasFDerivAt.comp_hasDerivAt _ p).const_add k
  refine u.unique (w.congr_of_eventuallyEq ?_)
  filter_upwards [p.continuousAt.eventually (m.symm ▸ e)] with t i
  exact i (by simp [path, a]) (by simp [path, z])

lemma channel (p : b.Impulse u w) :
    Ev (bandY (shellD b u T (0, w)) = xx (b.dx u T w)) := by
  evt [q.compare w, q.dx_time w, q.under_diff, q.map, p.signal_eq q.seat] with c a d i v
  rw [← c]
  refine plane_transverse (k := markY (b.act.Z T (b.labelAt u))) d ?_ v.1 a
  filter_upwards [i] with y i
  intro m n
  rw [i.2]
  change y 0 = u at m
  change y 3 = T at n
  rw [m, n]
  simp [plane, bandY, markY]

lemma forgot (p : b.Impulse u w) :
    Cv (xx (b.dx u T w) - markY w) 0 := by
  let : Steering := (inferInstance : Wheel)
  have d := (b.ready.eligible.gain q.gaze.reach q.early q.gaze.key).2.2.2
  let L : Z →L[ℝ] X 2 := markY.comp (ContinuousLinearMap.snd ℝ _ _)
  have r : ordinary.Sym 1 (fun z => bandY (eye b.act z) - L z) (b.arcZ u T) 1
      (b.A.c.s.d T ^ (0.8 : ℝ)) := by
    refine d.congr (.all (Eventually.of_forall fun z => ?_))
    ext j
    rfl
  have m := runDom (fdDom r.drift) p.tangent_bd
  have e : ordinary.Dom (xx (b.dx u T w) - markY w) (b.A.c.s.d T ^ (0.8 : ℝ)) := by
    refine m.congr ?_
    evt [q.shell_diff, q.channel p] with d c
    change fderiv ℝ (fun z => (bandY ∘ eye b.act) z - L z) _ _ = _
    rw [fderiv_fun_sub (bandY.differentiableAt.comp _ d) L.differentiableAt,
      fderiv_comp _ bandY.differentiableAt d, bandY.fderiv, L.fderiv, ← c]
    rfl
  have t := q.dawn.const_mul_atBot Wheel.rg.pos
  have g : Cv (b.A.c.s.d T ^ (0.8 : ℝ)) 0 := by
    unfold Span.d
    have c := (Real.tendsto_exp_atBot.comp t).rpow_const
      (p := (0.8 : ℝ)) (.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at c
    refine c.congr' ?_
    evt []
    rw [b.ready.κ_eq]; rfl
  exact e.cv_zero g

lemma forgot_of_tiny (p : b.Impulse u w) (v : Cv (b.signal u T) 0) :
    Cv (markY w) 0 := by
  simpa using (p.signal_tiny q.seat v).sub (q.forgot p)
end Past

/-! ## Very short times -/

lemma Seat.between (h : b.Seat u T) {r : ℋ ℝ} (e : Ev (r ∈ uIcc 0 T)) :
    b.Seat u r := by
  constructor
  · evt [h.1] with i
    exact ⟨i.1, by simpa [xx_ixt] using i.2⟩
  by_cases m : Ev (0 ≤ T)
  · obtain ⟨n, v⟩ := h.2
    refine ⟨n, ?_⟩
    evt [v, e, m, b.at_zero] with i j p k
    rw [uIcc_of_le p] at j
    exact ⟨k.1.trans j.1, j.2.trans i.2⟩
  · obtain ⟨n, v⟩ := h.zero.2
    refine ⟨n, ?_⟩
    evt [v, e, Ev.not_iff.mpr m, h.post.time] with i j p k
    rw [uIcc_of_ge (le_of_not_ge p)] at j
    exact ⟨k.1.trans j.1, j.2.trans i.2⟩

lemma tiny_ti (b : Book) (v : Cv T 0) :
    ordinary.Dom (1 : ℋ ℝ) (b.span.ti T 0 ^ 2) := by
  have q := ((v.const_mul rates.κ).rexp.rpow_const
    (p := 0.5 - rates.α 0) (.inl (Real.exp_pos _).ne')).pow 2
  refine Cv.lower_dom (q.congr' ?_) (by positivity)
  evt []
  unfold Span.ti Span.d span
  rw [b.ready.κ_eq, b.ready.α_eq]

lemma Seat.short (h : b.Seat u T) (v : Cv T 0) :
    ordinary.Dom (min 1 |T|) ‖b.signal u T‖ := by
  have d : ¬ ordinary.Dom (1 : ℋ ℝ) T :=
    fun i => cv_zero_iff.mp v (i.mono (.all (by simp)))
  have p : ordinary.Dom T ‖b.signal u T‖ := by
    have q := Test.Geo.transfer_short ordinary (u := u) (t := T) b.pass.geometry.toGeo h.zero h d
    refine q fun r e => ?_
    have z : Cv r 0 := cv_segment cv_const v (by simpa only [segment_eq_uIcc])
    exact ⟨b.pass.more.ham (z := (u, r)) (h.between e), (b.tiny_ti z).trans
      (b.pass.more.M_lo (z := (u, r)) (h.between e) 0)⟩
  exact p.mono_left (.all (by intro; price))

end Book

section limits
omit [Epoch] [Watch]
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
  {x : ℋ E} {y : ℋ F} {x₀ : E} {y₀ : F}

-- Wrappers for convenience & elaboration while working with ultralimit linear maps.

lemma steady (x : E) : Cv x x := cv_const

@[elab_without_expected_type]
lemma cv_pair (i : Cv x x₀) (j : Cv y y₀) : Cv (x, y) (x₀, y₀) :=
  i.prodMk_nhds j

lemma cv_eq [T2Space E] {z : ℋ E} {z₀ : E}
    (i : Cv x x₀) (j : Cv z z₀) (h : Ev (x = z)) : x₀ = z₀ :=
  tendsto_nhds_unique_of_eventuallyEq i j h

lemma cv_det_ne {d : ℕ} {m : X d →L[ℝ] X d}
    (f : Injective m) : (Mat.clmEquiv.symm m).det ≠ 0 := by
  rw [Mat.det_ne_iff]
  change Injective (Mat.clmEquiv (Mat.clmEquiv.symm m))
  rwa [ContinuousLinearEquiv.apply_symm_apply]

lemma cv_raise {d : ℕ} {m : ℋ (X d →L[ℝ] X d)} {m₀ : X d →L[ℝ] X d}
    {z : ℋ (X d)}
    (i : Cv m m₀) (f : Injective m₀) (j : Cv z 0) :
    ∃ w : ℋ (X d), Cv w 0 ∧ Ev (m w = z) := by
  have g := i.post Mat.clmEquiv.symm.continuous.continuousAt
  have h : (Mat.clmEquiv.symm m₀).det ≠ 0 := cv_det_ne f
  have d := (g.post (Mat.continuousAt_inv h)).post Mat.clmEquiv.continuous.continuousAt
  have c := Cv.clm_apply d j
  rw [map_zero] at c
  refine ⟨_, c, ?_⟩
  evt [(g.post Mat.continuous_det.continuousAt).eventually (isOpen_ne_fun continuous_id
    continuous_const |>.mem_nhds h)] with p
  nth_rw 1 [← Mat.clmEquiv.apply_symm_apply m]
  exact Mat.mv_inv_mv p _

end limits

/-! ## Nominal reset at the waist

`Palette`: how the tail-label map reads a launch from the waist, to
first order. Later we'll instantiate this using zoom limits.

`Chord`: the identity traveling this variation back to the waist in the
nominal (and thence, to zeroth order in ultralimit, actual)
tube.
-/

open Book
open Ray (Phase)

abbrev Swatch := Z →L[ℝ] Phase 3
abbrev Surface := Z →L[ℝ] X 4

structure Palette (l : ℋ Kit.Lens) (S : Swatch) : Prop where
  ok : Ev l.Ok
  diff : Ev (DifferentiableAt ℝ (Moor.start l (Moor.factor l)) (Moor.base l))
  launch : Cv (fderiv ℝ (Moor.start l (Moor.factor l)) (Moor.base l)) S
  rank (q : X 3) : markY (S (0, 0, q)) = 0 → (S (0, 0, q)).2 0 = 0 → q = 0

def rise (S : Swatch) : Z →L[ℝ] Z :=
  (ContinuousLinearMap.fst ℝ _ _).prod S

def Chord (S : Swatch) (W : Surface) : Prop :=
  ∀ v, W (rise S v) = eventL v

abbrev desk (l : ℋ Kit.Lens) : ℋ (Z → X 4) := see (rail l).nominal
abbrev deskAt (l : ℋ Kit.Lens) : ℋ Z := (0, (rail l).key)
abbrev deskD (l : ℋ Kit.Lens) : ℋ Surface := fderiv ℝ (desk l) (deskAt l)

namespace Palette
variable {l : ℋ Kit.Lens} {S : Swatch} {W : Surface} (h : Palette l S)
include h

lemma journey : Moor.Journey l := Watch.moor.journey h.ok

lemma desk_reg : ordinary.Drift 2 (desk l) (deskAt l) 1 1 := by
  have p := h.journey.pilot.toPilot
  have z : Rail.Reach (rail l) 0 := reach_at (by evt [p.order]; price)
  have g : Gaze (rail l) (deskAt l) := ⟨p, z, .refl _⟩
  exact g.base.2

lemma chord (c : Cv (deskD l) W) : Chord S W := by
  intro v
  have m := Cv.clm_apply c (cv_pair (steady v.1) (Cv.clm_apply h.launch (steady v)))
  refine cv_eq m (steady (eventL v)) ?_
  evt [h.diff, h.journey.key, h.desk_reg.uc.diff (by decide),
    h.journey.returns (Moor.base l) (by simp), h.journey.positive]
    with d k g r p
  let seed := Moor.start l (Moor.factor l)
  let f : Z → Z := fun z => (z.1 - l.t, seed z)
  let a := Moor.base l
  have e : desk l ∘ f =ᶠ[𝓝 a] (fun z => eventL z - (album l).offset) :=
    (r _ p).mono fun _ i => congrArg Prod.fst i.2
  have j : f a = deskAt l := Prod.ext (sub_self _) k
  have w : DifferentiableAt ℝ (desk l) (f a) := by rwa [j]
  have n : HasFDerivAt f (rise (fderiv ℝ seed a)) a :=
    ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.sub_const _).prodMk d.hasFDerivAt
  have eq := (w.hasFDerivAt.comp _ n).unique
    ((eventL.hasFDerivAt.sub_const _).congr_of_eventuallyEq e)
  rw [j] at eq
  exact DFunLike.congr_fun eq v

lemma chord_some : ∃ W, Cv (deskD l) W ∧ Chord S W := by
  obtain ⟨W, c⟩ := (fdDom h.desk_reg).exists_cv
  exact ⟨_, c, h.chord c⟩

omit [Watch] in
lemma vanish (v : Z) (e : eventL v = 0) (m : markY (S v) = 0) (z : (S v).2 0 = 0) : v = 0 := by
  obtain ⟨t, x, q⟩ := v
  change X.cons t x = 0 at e
  have a : t = 0 := congrFun e 0
  have b : x = 0 := by simpa using congrArg X.tail e
  subst t x
  rw [h.rank _ m z]
  rfl

lemma reset : Surjective (rise S) := by
  obtain ⟨_, _, c⟩ := h.chord_some
  refine (LinearMap.injective_iff_surjective (f := (rise S).toLinearMap)).mp ?_
  rw [injective_iff_map_eq_zero]
  intro v e
  change rise S v = 0 at e
  have z : S v = 0 := congrArg Prod.snd e
  exact h.vanish v (by rw [← c v, e, map_zero]) (by rw [z, map_zero]) (by rw [z]; rfl)

lemma detect (c : Chord S W) (z : Z) (e : W z = 0) (m : markY z.2 = 0) (p : z.2.2 0 = 0) :
    z = 0 := by
  obtain ⟨v, rfl⟩ := h.reset z
  rw [h.vanish v ((c v).symm.trans e) m p, map_zero]

omit [Watch] in
lemma visible : ∃ q : X 3, markY (S (0, 0, q)) ≠ 0 := by
  let L : X 3 →ₗ[ℝ] ℝ :=
    (LinearMap.proj 0).comp ((LinearMap.snd ℝ _ _).comp (S.toLinearMap.comp
      ((LinearMap.inr ℝ _ _).comp (LinearMap.inr ℝ _ _))))
  by_contra! m
  have e : Injective L := by
    rw [injective_iff_map_eq_zero]; exact fun q => h.rank _ (m q)
  have := LinearMap.finrank_le_finrank_of_injective e
  simp [X] at this
end Palette

open ContinuousLinearMap in
/-- Variation for nominal aiming coordinates at the waist, in stamp-launch space:
(δu, δx, δT) ↦ (δT, (δu, 0), (0, -δx)). -/
def swivel : X 4 →L[ℝ] Z :=
  let put : ℝ × X 2 →L[ℝ] X 3 := (X.consEquiv 2).toContinuousLinearEquiv
  (proj 3).prod <| (put.comp ((proj 0).prod 0)).prod (-put.comp (ContinuousLinearMap.prod 0 bandL))

omit [Epoch] [Watch] in
@[elab_without_expected_type]
lemma cv_swivel {D : ℋ Surface} {W : Surface} (c : Cv D W) :
    Cv (D.comp swivel) (W.comp swivel) :=
  c.post (continuousAt_id.clm_comp continuousAt_const)

namespace Palette
variable {l : ℋ Kit.Lens} {S : Swatch} {W : Surface} (h : Palette l S)
include h

lemma axis (c : Chord S W) : Injective (W.comp swivel) := by
  rw [injective_iff_map_eq_zero]
  intro v e
  have y := h.detect c (swivel v) e
    (show X.tail (X.cons (v 0) 0) = 0 by simp)
    (show -(0 : ℝ) = 0 by simp)
  have t : v 3 = 0 := congrArg Prod.fst y
  have z : v 0 = 0 := congrFun (congrArg Prod.fst (congrArg Prod.snd y)) 0
  have w : -X.cons 0 (xx v) = 0 := congrArg Prod.snd (congrArg Prod.snd y)
  have x : xx v = 0 := by simpa using congrArg X.tail w
  rw [← ixt_xx v, t, z, x]
  exact ixt_xx 0

lemma chart_deriv :
    Ev (fderiv ℝ (waistAim l) (waistPt l) = (deskD l).comp swivel) := by
  evt [(Watch.moor.per h.ok).key.2, h.desk_reg.uc.diff (by decide)] with k d
  let p := (rail l).key
  let read := fun x : X 4 => ((x 3, X.cons (x 0) (X.tail p.1), -X.cons 1 (xx x)) : Z)
  have e : read (waistPt l) = deskAt l := by
    refine Prod.ext rfl (Prod.ext (show X.cons (p.1 0) (X.tail p.1) = p.1 by simp) ?_)
    change -X.cons 1 (xx (waistPt l)) = p.2
    unfold waistPt; rw [xx_ixt]
    ext i; cases i using Fin.cases
    · exact k.symm
    · simp [p, X.tail]
  have same : read = fun x => swivel x + read 0 := by
    funext x
    change read x = (x 3, X.cons (x 0) 0, -X.cons 0 (xx x)) + read 0
    refine Prod.ext (by simp [read]) (Prod.ext ?_ ?_) <;> ext i <;>
      cases i using Fin.cases <;> simp [read, xx]
  have m : HasFDerivAt read swivel (waistPt l) := by
    rw [same]
    exact swivel.hasFDerivAt.add_const _
  rw [← e] at d
  have i := (d.hasFDerivAt.comp _ m).fderiv
  rw [e] at i
  exact i

lemma steady_aim : ordinary.Dom (1 : ℋ ℝ) (jac (waistAim l) (waistPt l)).det := by
  obtain ⟨W, c, e⟩ := h.chord_some
  have d : Cv (fderiv ℝ (waistAim l) (waistPt l)) (W.comp swivel) :=
    (cv_swivel c).congr' (h.chart_deriv.mono Eq.symm)
  exact Cv.lower_dom ((d.post Mat.clmEquiv.symm.continuous.continuousAt).post
    Mat.continuous_det.continuousAt) (cv_det_ne (h.axis e))

end Palette

namespace Book
variable {b : Book} {u T : ℋ ℝ} {S : Swatch} {W : Surface}

lemma Post.shake_zero (a : b.Post u 0) (c : Cv (deskD b.l) W) :
    Cv (b.shake u 0) W := by
  apply a.fd_scene.near.cv_of
  refine c.congr' ?_
  evt []
  rw [nom_eq, key_eq]

lemma Post.clock_zero (a : b.Post u 0) :
    Ev (∀ v, b.shake u 0 v 0 = v.1) := by
  have j := b.pass.clocked a.cue_match.near.fst a.cue_match.near.snd
  evt [j, a.see_act.2.uc.diff (by decide)] with j d
  exact Past.linear_push d (ContinuousLinearMap.proj 0) (ContinuousLinearMap.fst ℝ _ _) j

/-- Correct an impulse to make the actual waist exactly stationary. -/
lemma make_pulse (h : Palette b.l S) (a : b.Post u 0) (q : X 3) :
    ∃ w : ℋ (Phase 3), Cv w (S (0, 0, q)) ∧ b.Impulse u w := by
  obtain ⟨W, c, m⟩ := h.chord_some
  have d := a.shake_zero c
  let v := rise S (0, 0, q)
  have e : W v = 0 := (m _).trans (show X.cons 0 0 = 0 by simp)
  have z := Cv.clm_apply d (steady v)
  rw [e] at z
  obtain ⟨x, i, k⟩ := cv_raise (cv_swivel d) (h.axis m) z
  let y : ℋ Z := v - swivel x
  have cv : Cv y v := by
    unfold y; simpa using (steady v).sub (i.post swivel.continuous.continuousAt)
  refine ⟨y.2, cv.post continuous_snd.continuousAt, ⟨a.live_zero, cv.dom.snd, ?_⟩⟩
  evt [k, a.clock_zero] with k t
  have z : b.shake u 0 y = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr k.symm)
  have e : y.1 = 0 := by rw [← t y, z]; rfl
  have j : ((0 : ℝ), y.2) = y := Prod.ext e.symm rfl
  rwa [j]

lemma Past.responds (h : Palette b.l S) (a : b.Past u T) :
    ¬ Cv (b.signal u T) 0 := by
  intro v
  obtain ⟨q, e⟩ := h.visible
  obtain ⟨_, c, p⟩ := make_pulse h a.seat.zero.post q
  exact e (tendsto_nhds_unique (c.post markY.continuous.continuousAt)
    (a.forgot_of_tiny p v))

end Book

/-! ## Finite screen tests

A `Photo` records root variation in chart at fixed time.
In limit, this is also the resection of the master variation at
fixed stamp. Crucially no derivative bound on the stamp germ as a
function of root data is needed here.

Vertical adjustments of root momenta lifted to actual waist
impulses have response in chart entirely explained by the
transverse Jacobi matrix. A rank-one test forces nonnegligible norm,
a rank-two test forces nonnegligible determinant. The latter proof
only needs boundedness of kicks, not *a priori* uniform bounds on
the response matrix.

We also test the full sheet column (variation of u-coordinate):
launch y-label is fixed; we can represent its launch variation by
a specific root variation at fan speed (first column of the sheet at
waist). The forecasted non-alignment with a certain vector V (the
exterior generator at a crossing) thus transfers to the first column.
-/

/-- Resect at chart velocity v. -/
def slice (v : X 3) : X 4 →L[ℝ] X 3 :=
  X.tailL 3 - (ContinuousLinearMap.proj 0).smulRight v

/-- Reported spatial point at fixed chart time. -/
abbrev target (s : Side) (t : ℋ ℝ) : ℋ (Z → X 3) :=
  fun z => X.tail (report s (z, t))

structure Photo (b : Book) (s : Side) (t : ℋ ℝ) (J : Z → X 3) (v : X 3) : Prop where
  root (z : Z) : Cv (fderiv ℝ (target s t) b.knot z) (J z)
  velocity : Cv (X.tail (ruleVel b.l s t)) v

def Rank (k : ℕ) (J : Z → X 3) :=
  ∃ q : Fin k → X 3, LinearIndependent ℝ (fun i => J (0, 0, q i))

abbrev Screen := X 4 →L[ℝ] X 4

namespace Book
variable {b : Book} {s : Side} {t T : ℋ ℝ}

abbrev legD (b : Book) (s : Side) (T : ℋ ℝ) : ℋ Surface :=
  fderiv ℝ (b.throughGlass s) (T, b.A.key)

abbrev resect (b : Book) (s : Side) (t : ℋ ℝ) : ℋ (X 4 →L[ℝ] X 3) :=
  slice (X.tail (ruleVel b.l s t))

lemma Moment.kill_head (m : b.Moment s t T) :
    Ev (b.resect s t (b.legD s T (1, 0)) = 0) := by
  evt [m.heading.2] with i
  change b.resect s t (b.head s T) = _
  have k : b.resect s t (ruleVel b.l s t) = 0 := by
    change _ - (1 : ℝ) • _ = (0 : X 3)
    rw [one_smul]; exact sub_self _
  rw [i, map_smul, k, smul_zero]

omit [Epoch] [Watch] in
lemma kill_add {P : Surface} {v : X 3} (h : slice v (P (1, 0)) = 0)
    (x y : ℝ) (w : Phase 3) :
    slice v (P (x, w)) = slice v (P (y, w)) := by
  nth_rw 1 [show (x, w) = (y, w) + (x - y) • (1, 0) from Prod.ext (by simp) (by simp)]
  rw [map_add, map_add, map_smul, map_smul, h, smul_zero, add_zero]

lemma Moment.scan (m : b.Moment s t T)
    (hf : Ev (DifferentiableAt ℝ b.seedling b.knot)) (z : Z) :
    Ev (fderiv ℝ (target s t) b.knot z =
      b.resect s t (b.legD s T (0, fderiv ℝ b.seedling b.knot z))) := by
  obtain ⟨_, c⟩ := m.reads
  evt [hf, c, m.drift.uc.diff (by decide), b.knot_key, m.kill_head] with hf g u k h
  obtain ⟨d, a, e, _, w⟩ := g
  let dv := fun y => d (y, t)
  have dv' : DifferentiableAt ℝ dv b.knot :=
    a.comp (f := fun y => (y, t)) b.knot (differentiableAt_id.prodMk (differentiableAt_const _))
  let f := fun y => (dv y, b.seedling y)
  have r : f b.knot = (T, b.A.key) := Prod.ext e k
  have match' : target s t =ᶠ[𝓝 b.knot] fun y =>
      b.resect s t (b.throughGlass s (f y)) + t • X.tail (ruleVel b.l s t) := by
    filter_upwards [w.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)] with y i
    change b.throughGlass s (f y) = report s (y, t) at i
    rw [i]
    exact (sub_add_cancel (target s t y) _).symm
  rw [← r] at u
  have p := (dv'.hasFDerivAt.prodMk hf.hasFDerivAt)
  have q := (b.resect s t).hasFDerivAt.comp _ (u.hasFDerivAt.comp _ p)
  have n := ((q.add_const _).congr_of_eventuallyEq match').fderiv
  rw [r] at n
  rw [n]
  exact kill_add h _ _ _

abbrev screen (b : Book) (u T : ℋ ℝ) (s : Side) : ℋ Screen :=
  fderiv ℝ (b.chart s) (ixt u 0 T)

/-- Derivative limits D (tube coordinates → chart) and P (stamp-label → chart),
for a finite clock query, together with the forecast data we'll compare them to. -/
structure Plate (b : Book) (u T : ℋ ℝ) (s : Side) (t : ℋ ℝ)
    (S : Swatch) (J : Z → X 3) (v : X 3) (D : Screen) (P : Surface) : Prop
    extends Sight b u T s t where
  seat : b.Seat u T
  bounded : ordinary.Dom T 1
  palette : Palette b.l S
  pic : Photo b s t J v
  viewD : Cv (b.screen u T s) D
  legP : Cv (b.legD s T) P

variable {u : ℋ ℝ} {S : Swatch} {J : Z → X 3} {v : X 3}

lemma plate (seat : b.Seat u T) (bounded : ordinary.Dom T 1)
    (palette : Palette b.l S) (m : b.Moment s t T) (pic : Photo b s t J v) :
    ∃ D P, b.Plate u T s t S J v D P := by
  have g : b.Sight u T s t := ⟨m, seat.post⟩
  have d := passing seat.post.drift (g.local_glass.lower (by decide))
  obtain ⟨_, c⟩ := (fdDom d).exists_cv
  obtain ⟨_, p⟩ := (fdDom m.drift).exists_cv
  exact ⟨_, _, g, seat, bounded, palette, pic, c, p⟩

namespace Plate
variable {D : Screen} {P : Surface}
  (h : b.Plate u T s t S J v D P)
include h

lemma plateP : Cv (b.pane u T s) P :=
  h.pane_match.near.cv_of h.legP

omit [Watch] in
lemma blade : Cv (b.resect s t) (slice v) := by
  let L := ContinuousLinearMap.smulRightL ℝ (X 4) (X 3) (ContinuousLinearMap.proj 0)
  exact (steady _).sub (h.pic.velocity.post L.continuous.continuousAt)

lemma normal : slice v (P (1, 0)) = 0 :=
  cv_eq (Cv.clm_apply h.blade (Cv.clm_apply h.legP (steady _))) (steady _) h.kill_head

lemma resection (z : Z) (r : ℝ) : J z = slice v (P (r, S z)) :=
  (cv_eq (h.pic.root z) (Cv.clm_apply h.blade
    (Cv.clm_apply h.legP (cv_pair (steady _) (Cv.clm_apply h.palette.launch (steady z)))))
    (h.scan h.palette.diff z)).trans (kill_add h.normal ..)

lemma last : slice v (D (axis _ 3)) = 0 := by
  obtain ⟨c, i⟩ := h.post.tick_bd.exists_cv
  have a := cv_eq (Cv.clm_apply h.viewD (steady (axis _ 3))) (Cv.clm_apply h.plateP
    (i.smul (steady ((1, 0) : Z)))) h.ticking
  rw [a, map_smul, map_smul, h.normal, smul_zero]

lemma slit (x : X 4) :
    slice v (D x) =
      x 0 • slice v (D (axis _ 0)) + slice v (D (ixt 0 (xx x) 0)) := by
  nth_rewrite 1 [show x = x 0 • axis (X 4) 0 + ixt 0 (xx x) 0 + x 3 • axis _ 3 from by
    rw [← sheet_u, ← sheet_t]
    change x = x 0 • packL (1, 0, 0) + packL (0, xx x, 0) + x 3 • packL (0, 0, 1)
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]
    simpa using! (ixt_xx x).symm]
  simp only [map_add, map_smul, h.last, smul_zero, add_zero]

def strip (D : Screen) (v : X 3) : X 2 →L[ℝ] X 3 :=
  (slice v).comp (D.comp (packL.comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))))

lemma response (q : X 3) :
    ∃ (η : ℋ (X 2)) (a : X 2),
      ordinary.Dom η 1 ∧ Cv ((b.signal u T).mv η) a ∧ strip D v a = J (0, 0, q) := by
  obtain ⟨w, c, p⟩ := make_pulse h.palette h.post.zero q
  obtain ⟨x, d⟩ := (p.dx_bd h.seat h.bounded).exists_cv
  have f := p.signal_eq h.seat
  have zero : x 0 = 0 :=
    cv_eq (d.post (continuous_apply 0).continuousAt) (steady _) (f.mono And.left)
  have k := cv_eq (Cv.clm_apply h.viewD d) (Cv.clm_apply h.plateP (cv_pair (steady _) c))
    (h.seat.chart w h.toSight)
  refine ⟨_, xx x, p.kick_bd, ?_, ?_⟩
  · exact (d.post bandL.continuous.continuousAt).congr' (f.mono And.right)
  · rw [h.resection _ 0, ← k, h.slit x, zero, zero_smul, zero_add]
    rfl

lemma rank_one (r : Rank 1 J) : ¬ Cv (b.signal u T) 0 := by
  intro tiny
  obtain ⟨q, i⟩ := r
  obtain ⟨_, a, e, c, j⟩ := h.response (q 0)
  rw [tendsto_nhds_unique c (tiny_mv tiny e), map_zero] at j
  exact i.ne_zero 0 j.symm

lemma rank_two (r : Rank 2 J) :
    ordinary.Dom (1 : ℋ ℝ) (b.signal u T).det ∧
      (∀ L : X 3 →ₗ[ℝ] ℝ, (∀ q, L (J (0, 0, q)) = 0) → ∀ x, L (strip D v x) = 0) := by
  obtain ⟨q, i⟩ := r
  choose η a e c j using fun k => h.response (q k)
  have li : LinearIndependent ℝ a := by
    refine LinearIndependent.of_comp (strip D v).toLinearMap ?_
    convert i using 1; exact funext j
  constructor
  · let M : ℋ (Mat 2) := fun r k => η k r
    let R : Mat 2 := fun r k => a k r
    have t : ordinary.Dom M.tp 1 := Dom.pi e
    have cr : Cv ((b.signal u T).mm M) R := tendsto_pi_nhds.mpr fun r =>
      tendsto_pi_nhds.mpr fun k => (c k).post (continuous_apply r).continuousAt
    have ne : R.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R.toMatrix).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp li)).ne_zero
    have m := t.tp.det
    simp only [Mat.tp_tp, one_pow] at m
    have e := Cv.lower_dom (cr.post Mat.continuous_det.continuousAt) ne
    simp only [Mat.det_mm] at e
    dominance only [m, e]
  · intro L g x
    suffices L.comp (strip D v).toLinearMap = 0 from DFunLike.congr_fun this x
    refine LinearMap.ext_on (li.span_eq_top_of_card_eq_finrank (by simp [X])) ?_
    rintro _ ⟨k, rfl⟩
    change L (strip D v (a k)) = 0
    rw [j, g]

end Plate

/-- Extra limiting inputs at crossings. After slicing out ray motion:

* root momenta give rank at least two;
* V is detected separately from this image;
* root variations fanning out with fixed y-label never align with V. -/
structure Outrun (l : ℋ Kit.Lens) (S : Swatch) (J : Z → X 3) (v : X 3) (V : X 4) : Prop where
  rank : Rank 2 J
  above : ∃ L : X 3 →ₗ[ℝ] ℝ, (∀ q, L (J (0, 0, q)) = 0) ∧ L (slice v V) ≠ 0
  fan (θ : ℋ ℝ) : Ev (θ ∈ Icc 0 1) → ∀ z, Cv (fanVel l θ) (eventL z) →
    markY (S z) = 0 → ∀ r : ℝ, J z ≠ r • slice v V

lemma unvarying (a : b.Post u T) : Ev (markY (b.finger u T).2 = 0) := by
  evt [a.finger_key, a.label_sym.uc.diff le_rfl] with i d
  rw [i]
  have k := markY.hasFDerivAt.comp_hasDerivAt u d.hasDerivAt
  refine k.unique ((hasDerivAt_const u b.seed.y).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => ?_))
  simp [markY, Seed.label]

lemma waist_finger (a : b.Post u 0) (e : b.sharp)
    {W : Surface} (d : Cv (deskD b.l) W) {w : Z}
    (c : Cv (b.finger u 0) w) :
    ∃ (θ : ℋ ℝ) (r : ℝ), Ev (θ ∈ Icc 0 1) ∧ Cv (fanVel b.l θ) (r • W w) := by
  obtain ⟨θ, ht, f⟩ := axis_fan a e
  let v : ℋ (X 4) := pd 0 b.tube.emb (ixt u 0 0)
  have m : Cv v (W w) := by
    refine (Cv.clm_apply (a.shake_zero d) c).congr' ?_
    evt [a.ribbon] with i; unfold v; rw [pd, ← sheet_u]; exact (i _).symm
  have x := f.aim.near.symm.cv_of m
  have z : Cv (v 0) (W w 0) := m.post (continuous_apply 0).continuousAt
  have n : W w 0 ≠ 0 := by
    intro j; rw [j] at z
    exact cv_zero_iff.mp z (f.fast.2.mono (.all (by simp [v])))
  refine ⟨θ, (W w 0)⁻¹, ht, ?_⟩
  refine ((z.inv₀ n).smul x).congr' ?_
  exact f.fast.1.mono fun i => inv_smul_smul₀ (ne_of_gt i) _

namespace Plate
variable {D : Screen} {P : Surface} {V : X 4}
  (h : b.Plate u T s t S J v D P)
include h

lemma first (e : b.sharp) (o : Outrun b.l S J v V) (r : ℝ) :
    slice v (D (axis _ 0)) ≠ r • slice v V := by
  -- Read the u-column back at the waist, lift to a root variation z.
  obtain ⟨w, c⟩ := h.post.zero.finger_bd.exists_cv
  obtain ⟨W, d, m⟩ := h.palette.chord_some
  obtain ⟨θ, k, ht, g⟩ := waist_finger h.post.zero e d c
  have y : markY w.2 = 0 :=
    cv_eq ((c.post continuous_snd.continuousAt).post markY.continuous.continuousAt)
      (steady _) (unvarying h.post.zero)
  obtain ⟨z, p⟩ := h.palette.reset (k • w)
  have q : S z = k • w.2 := congrArg Prod.snd p
  have a := o.fan θ ht z (by rw [← m z, p, map_smul]; exact g)
    (by rw [q, map_smul, y, smul_zero]) (k * r)
  obtain ⟨w', c'⟩ := h.post.finger_bd.exists_cv
  have ww : w.2 = w'.2 := cv_eq (c.post continuous_snd.continuousAt)
      (c'.post continuous_snd.continuousAt)
      (by evt [h.post.zero.finger_key, h.post.finger_key] with i j; rw [i, j])
  have i := cv_eq (Cv.clm_apply h.viewD (steady _)) (Cv.clm_apply h.plateP c') h.finger
  intro f
  apply a
  rw [h.resection z (k • w'.1), q, ww, ← smul_smul, ← f, i]
  change slice v (P (k • w')) = _
  rw [map_smul, map_smul]

lemma escape (e : b.sharp) (o : Outrun b.l S J v V) {x : X 4}
    (f : D x = V) : x 0 ≠ 0 ∧ xx x ≠ 0 := by
  have i : slice v V = x 0 • slice v (D (axis _ 0)) + strip D v (xx x) := by
    rw [← f]
    exact h.slit x
  obtain ⟨L, m, n⟩ := o.above
  have j : x 0 ≠ 0 := by
    intro z; apply n
    rw [i, z, zero_smul, zero_add]
    exact (h.rank_two o.rank).2 L m _
  refine ⟨j, fun z => h.first e o (x 0)⁻¹ ?_⟩
  rw [i, z, map_zero, add_zero, inv_smul_smul₀ j]

end Plate

/-! ## Combining the screen tests -/

structure Forecast (b : Book) (S : Swatch) : Prop where
  palette : Palette b.l S
  away {s : Side} {t T : ℋ ℝ} : b.Moment s t T → ordinary.Dom T 1 → ¬ Cv T 0 →
    ∃ J v, Photo b s t J v ∧ Rank 1 J
  crossing {t T : ℋ ℝ} {x : ℋ (X 4)} : b.Moment .outer t T →
    Fleck x (Ray.event t (b.l.line .outer t)) → Cv (gap (station.H .outer) x) 0 →
    ∃ J v V, Photo b .outer t J v ∧ Cv (exteriorGen x) V ∧ Outrun b.l S J v V

abbrev place (b : Book) (x : ℋ (X 4)) : ℋ (X 4) := b.chart .outer x
abbrev normal (b : Book) (x : ℋ (X 4)) : ℋ (X 4) :=
  exteriorNormal b.l b.tube (b.place x)
abbrev generator (b : Book) (x : ℋ (X 4)) : ℋ (X 4) := exteriorGen (b.place x)
abbrev Crosses (b : Book) := Ep.Crosses b.l b.A b.tube

lemma select {x : ℋ (X 4)} (h : b.Crosses x) :
    ∃ t : ℋ ℝ, b.Neighbor (x 0) (x 3) .outer t x ∧ ordinary.Dom (x 3) 1 := by
  obtain ⟨t, k⟩ := Ev.exists_iff.mp h.2.1
  have a := b.on_live h.1
  have w : b.Moment .outer t (x 3) := ⟨(post a).time, k⟩
  have d := w.outer.2
  exact ⟨t, neighbor_here a (Frost.not_of_finite b.ready.κ_bd d) k, d⟩

namespace Forecast
variable (h : b.Forecast S)
include h

lemma transfer (a : b.Seat u T) : ordinary.Dom (min 1 |T|) ‖b.signal u T‖ := by
  by_cases c : Cv T 0
  · exact a.short c
  have n : ¬ Cv (b.signal u T) 0 := by
    by_cases d : ordinary.Dom T 1
    · obtain ⟨_, _, m⟩ := b.cover a.post.time
      obtain ⟨_, _, i, r⟩ := h.away m d c
      obtain ⟨_, _, p⟩ := plate a d h.palette m i
      exact p.rank_one r
    · exact Past.responds h.palette ⟨a, d⟩
  rw [cv_zero_iff, not_not] at n
  exact n.mono_left (.all (by intro; price))

variable {x y : ℋ (X 4)}

/-- At a crossing the generator (limit pulled back into tube coordinates)
must have nonzero longitudinal AND transverse parts. This gives transversality
and rules out short secants along the generator on-axis; `pair` is a quantitative
version of the latter via linearizing between nearby points. -/
lemma exit (e : b.sharp) (a : b.Crosses x) :
    ordinary.Dom (1 : ℋ ℝ) (b.signal (x 0) (x 3)).det ∧
    ∃ V D, Cv (b.generator x) V ∧ Cv (b.screen (x 0) (x 3) .outer) D ∧
      ∀ v, D v = V → v 0 ≠ 0 ∧ xx v ≠ 0 := by
  obtain ⟨_, m, d⟩ := select a
  obtain ⟨_, _, _, i, c, o⟩ := h.crossing m.toMoment m.pos.near a.2.2
  obtain ⟨_, _, p⟩ := plate (b.seat a.1) d h.palette m.toMoment i
  exact ⟨(p.rank_two o.rank).1, _, _, c, p.viewD, fun _ => p.escape e o⟩

lemma transverse (e : b.sharp) (a : b.Crosses x) :
    ordinary.Dom (1 : ℋ ℝ) (b.normal x ⬝ᵥ b.generator x) := by
  obtain ⟨_, m, d⟩ := select a
  obtain ⟨_, V, D, c, q, escape⟩ := h.exit e a
  let v : ℋ (X 4) := b.returnD .outer x (b.generator x)
  obtain ⟨v₀, cv⟩ : ∃ v₀, Cv v v₀ :=
    (runDom (m.return_bd a.1 d) c.dom).exists_cv
  have r := cv_eq (Cv.clm_apply ((m.chart_fd (p := True)).near.cv_of q) cv) c
    ((m.return_left a.1).mono fun i => also_right i _)
  have n := (escape _ r).1
  have f : Cv (b.normal x ⬝ᵥ b.generator x) (v₀ 0) := by
    refine (cv.post (continuous_apply 0).continuousAt).congr' ?_
    evt []
    exact (congrFun (jac_mv (b.tube.back ∘ b.unchart .outer) (b.place x)
      (b.generator x)) 0).symm
  exact Cv.lower_dom f n

omit [Epoch] [Watch] h in
lemma unscale {δ : ℋ ℝ} {z : ℋ (X 4)} (n : Ev (δ ≠ 0)) :
    ordinary.Dom (δ⁻¹ • z) 1 ↔ ordinary.Dom z δ := by
  constructor <;> intro d <;> dominance only [d, n]

lemma pair (e : b.sharp) (a : b.Crosses x) (c : b.Crosses y)
    (sec : GeneratorSecant (b.place x) (b.place y)) :
    ordinary.Dom (b.place y - b.place x) (max ‖xx x‖ ‖xx y‖) := by
  obtain ⟨_, m, r⟩ := select a
  obtain ⟨_, n, t⟩ := select c
  obtain ⟨_, V, D, p, q, escape⟩ := h.exit e a
  let δ : ℋ ℝ := b.place y 0 - b.place x 0
  let z : ℋ (X 4) := b.place y - b.place x
  have tiny : K.g.Dom δ (shutter ^ 20) := by
    refine .of_le ?_
    evt [sec.1, shutter_small] with i j
    rw [Real.norm_eq_abs]
    refine i.trans ?_
    generalize shutter = w at *
    price +logs only [j.1, j.2]
  have k : Cv (δ⁻¹ • z - b.generator x) 0 := sec.2
  have g : Cv (δ⁻¹ • z) V := by simpa using k.add p
  have nz : Ev (δ ≠ 0) := by
    have j := k.post (continuous_apply 0).continuousAt
    evt [j.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with i
    intro w
    rw [w, inv_zero, zero_smul, zero_sub] at i
    exact (lt_irrefl (-1 : ℝ)) i
  have d := (unscale nz).mp g.dom
  obtain ⟨f, l⟩ := m.zoom_chord n r t tiny d
  obtain ⟨v, o⟩ := ((unscale nz).mpr f).exists_cv
  have nv := (escape _ (tendsto_nhds_unique (Cv.clm_apply q o) (l.symm.cv_of g))).2
  have lower := Cv.lower_dom (o.post bandL.continuous.continuousAt).norm (norm_ne_zero_iff.mpr nv)
  change ordinary.Dom _ ‖δ⁻¹ • (xx y - xx x)‖ at lower
  refine d.trans (by dominance only [lower, nz])

lemma conclusion (e : b.sharp) : OpenSky b.l b.A b.tube where
  transfer p := h.transfer p
  det a := (h.exit e a).1
  transverse a := h.transverse e a
  pair a c sec := h.pair e a c sec

end Forecast
end Book

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying
