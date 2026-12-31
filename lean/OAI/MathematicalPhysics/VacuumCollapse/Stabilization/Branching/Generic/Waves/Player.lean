module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Episode
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

open scoped Names

open_stabilization_methods

/-!
# Through the red curve

Cd3, Cf. Here we handle the interactions of the episodes with
the slot law and the playback remainder requirement. (We're
left then with the Eulerian PDE test.)

1. At the moving tip, propagate jet scores.
2. The slot-law test.
3. Playback.

Key idea: at the moving tip the probe jets, and likewise both
their mixed and first-variation versions, are zero through all
orders needed by the slot field and playback. Thus under these
evaluations there is no model contribution: on a cube coefficient,
just react to the top discrepancy. This works equally well when
the top discrepancy is itself a variation; the evaluation on the
tangent channel is affine in the variation.

In particular a playback coefficient resolves into:

* fixed-argument playback (`projected`), by linearity in tape:
  playback on the forecast page, plus playback on the column,
* reaction to argument discrepancy.

The column and reaction terms together are the playback component
of the discrepancy song (`dcusp_formula`). Altogether the playback
matches in exactly the same sense we already had for the fields,
without worrying about the singularity. Subtracting gives the
coset condition of `Borrow`. To finish, verify the regularities,
including high initial phase from playback (wide slab).

Most arguments for the field and voice channels are done at once,
following `Episode`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar

section
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Rhythm Branching.Cusp SmoothBranching.Cusp
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open scoped WaveFast Cusp.Fast

variable {θ : Turf} {s : Show θ} {M : Mold}

/-! ## Pinning the jet score at a point -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Pin (r : Rhythm) (x : Hy E) (m : ℕ)
    (f f' : HC (E → F)) (o o' e : Hy (E → F)) : Prop where
  hits : r.JStrikes x m f f' o o' 0 0 e
  val : LocalJ False r.axes m f x
  dot : LocalJ False r.axes m f' x

variable {r : Rhythm} {x : Hy E} {m n : ℕ}
    {f f' : HC (E → F)} {o o' e : Hy (E → F)}

lemma Pin.fixed (r : Rhythm) (h : Room m o x) (eq : Ev (OnCube r.axes (f = o))) :
    Pin r x m f 0 o 0 0 :=
  let j := JStrikes.fixed r h.jet
  ⟨⟨j.val.transport eq (.of_forall rfl) (.of_forall rfl) (.of_forall rfl), j.dot, j.dummy⟩,
    fun y hy => (h.localJ _ y hy).congr (eq.mono fun e _ ht => (e ht).eventuallyEq),
    fun _ _ => .of_JAt .zero⟩

lemma Pin.pair {g g' : HC (E → G)} {u u' a : Hy (E → G)}
    (h : Pin r x m f f' o o' e)
    (k : Pin r x m g g' u u' a) :
    Pin r x m (fun y => (f y, g y)) (fun y => (f' y, g' y))
      (fun y => (o y, u y)) (fun y => (o' y, u' y)) (fun y => (e y, a y)) :=
  ⟨h.hits.pair k.hits, fun _ hy => (h.val _ hy).pair (k.val _ hy),
    fun _ hy => (h.dot _ hy).pair (k.dot _ hy)⟩

lemma Pin.op {D : (E → F) → (E → G)} {k : ℕ}
    (h : Pin r x m f f' o o' e) (hd : Op k D) (le : n+k ≤ m) :
    Pin r x n (D f) (D f') (D o) (D o') (D e) :=
  ⟨h.hits.op hd le,
    fun _ hy => hd.regular r (h.val _ hy) le, fun _ hy => hd.regular r (h.dot _ hy) le⟩

lemma Pin.move {y y' : HC E} {x' b : Hy E}
    (h : Pin r x m f f' o o' e)
    (a : r.Strikes (y, y') (x, x') 0 b) (le : 4 ≤ m) :
    r.Strikes (f y, f' y + fderiv ℝ f y y')
      (o x, o' x + fderiv ℝ o x x') 0 (e x + fderiv ℝ o x b) :=
  a.move (h.val.of_le le) (h.dot.of_le (le_trans (by decide) le))
    h.hits.value (h.hits.op Op.ident.deriv (show 0+1 ≤ m by omega)).value

lemma Rhythm.Op.jar (n : ℕ) : Op n (jar n : (V 4 → F) → _) :=
  pi _ fun i => (pds i.val.toList).higher (by simpa using Taylor.mem_through.mp i.property)

namespace Rhythm.Strikes

variable {X X' : HC (Duo E)} {O O' : Hy (Duo E)} {a b : Hy E}
  {Y : HC (Duo F)} {U : Hy (Duo F)} {d : Hy F}

lemma stationary (r : Rhythm) (h : Modest x) : r.Strikes (x,0) (x,0) 0 0 :=
  .const (h.pair (.const 0)) (fun _ => .of_forall rfl)

lemma pair_zero (h : r.Strikes X O 0 a) (k : r.Strikes Y U 0 d) :
    r.Strikes (zip X Y) (zip O U) 0 (a,d) := h.pair k

lemma replace (h : r.Strikes X O 0 a) (hx : Ev (OnCube r.axes (X = X')))
    (ho : Ev (O = O')) (ha : Ev (a = b)) :
    r.Strikes X' O' 0 b :=
  h.congr hx ho (fun _ _ => .rfl) (.of_ev ha)

lemma transfer (h : r.Strikes X O 0 a) (L : E →L[ℝ] F) :
    r.Strikes (both L X) (both L O) 0 (L a) :=
  (h.map (.const L)).adjust fun _ _ => .of_ev (.of_forall <| Prod.ext (map_zero _) (map_zero _))

lemma seen_top (h : r.Strikes X O 0 a) :
    Generic.Close (coef r.axes (r.observe E X)) a := by simpa using h.seen.top

lemma align (h : r.Strikes X O 0 a) (k : r.Strikes X' O' 0 b)
    (hx : Ev (OnCube r.axes (X = X'))) :
    Generic.Close a b :=
  h.seen_top.symm.trans (.trans (.of_ev <| hx.mono fun e =>
    coef_congr (fun _ ht => congrArg _ (e ht))) k.seen_top)

end Rhythm.Strikes
end

/-! ## Through the slot law -/

open ContinuousLinearMap in
def red (θ : Turf) : ℝ × Slots θ →L[ℝ] V 4 :=
  let L : Frame.Slot θ.a →L[ℝ] V 3 :=
    (IsLinearMap.mk' _ (Frame.Slot.lin_X 0)).toContinuousLinearMap
  (txCLE 3).toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ ℝ).prodMap (L.comp (fst ..)))

def redDot (i : Input θ) (t : ℝ) : V 4 := (i.frame t).pt 0

lemma buffer_exceeds_depth (hθ : θ.Valid) : depth θ + 1 ≤ buffer θ := by
  unfold depth buffer N; upar at hθ.tower

variable [Engine]

lemma depth_g {τ : Take θ} (h : τ.Basic) (t : ℝ) :
    ContDiffAt ℝ (depth θ + 1 : ℕ) τ.tip.g (τ.tip.tip t) :=
  (h.reg.base.tip trivial).of_le (by exact_mod_cast buffer_exceeds_depth h.valid)

lemma lens_cont {τ : Take θ} (h : τ.Basic) (t : ℝ) :
    ContinuousAt (τ.tip.lens (depth θ)) t :=
  (Input.cd_lens (k := 0)
    ((depth_g h t).of_le (by simp))
    ((h.slots t trivial).of_le (by simp))).continuousAt

lemma dlens {τ : Take θ} (h : τ.Basic) (v : Input θ) (t : ℝ) :
    (v.r, v.q t, jar (depth θ) v.g (τ.tip.tip t) +
      fderiv ℝ (jar (depth θ) τ.tip.g) (τ.tip.tip t) (redDot v t)) =
    τ.tip.dlens v (depth θ) t := by
  rw [Jar.fd_jar (depth_g h t)]; rfl

lemma view_cont {τ : Take θ} (h : τ.Basic) (t : ℝ) :
    ContinuousAt τ.tip.view t := by
  have e : τ.tip.view = Lens.viewL ∘ τ.tip.lens (depth θ) :=
    funext fun _ => (Input.view_lens _).symm
  rw [e]
  exact Lens.viewL.continuous.continuousAt.comp (lens_cont h t)

variable [Tracks]

namespace Note

variable {τ σ : Take θ} {v : Voice} {w : ℂ} {o : Song θ}
  (h : Note τ σ v w o)
include h

lemma touch : o.rates = 0 := by rw [Song.rates, h.drive]; rfl

lemma unforced : o.force = 0 := by rw [Song.force, h.drive]; rfl

variable [LawAPI]

lemma tune : σ.TuneOn true univ o :=
  h.plays.1.tune h.on.toBasic

lemma slot_eq [LocatorAPI] (t : ℝ) :
    (deriv σ.slots t, deriv o.slots t) =
      Rhythm.lift cook (σ.tip.lens (depth θ) t, σ.tip.dlens o.tip (depth θ) t) := by
  have lo : depth θ ≤ θ.xt / 100 := by
    unfold depth N Turf.xt; upar at h.on.valid.tower
  have hv : ContDiffAt ℝ (depth θ) o.tip.g (σ.tip.tip t) :=
    (contDiffAt_const.prodMk ((h.tune.smooth.of_le lo).at trivial))
  exact Prod.ext ((h.on.law t trivial).deriv.trans (LocatorAPI.field ..))
    ((h.tune.law t trivial).deriv.trans (LocatorAPI.dfield hv))

end Note

variable [Gear.Climate]

namespace Episode

variable (c : Episode s M) {t : Hy ℝ}

include c in
lemma basic : s.Basic := c.g.base_on.toBasic

lemma rate_hit :
    c.r.Strikes (c.σ.tip.r, c.song.tip.r) (s.tip.r, c.cue.tip.r) 0 c.error.tip.r :=
  (Strikes.stationary c.r (.const s.rates)).replace
    (c.notes.mono fun h _ ht => Prod.ext (h ht).rates.symm (h ht).touch.symm)
    (.of_forall (Prod.ext rfl c.note.touch.symm)) (.of_forall rfl)

lemma slot_hit (ht : Now s.P t) :
    c.r.Strikes (c.σ.tip.q t, c.song.tip.q t)
      (s.tip.q t, c.cue.tip.q t) 0 (c.error.tip.q t) :=
  (c.score_slots ht).value

lemma tip_hit (ht : Now s.P t) :
    c.r.Strikes (c.σ.tip.tip t, redDot c.song.tip t) (s.tip.tip t, redDot c.cue.tip t)
      0 (redDot c.error.tip t) :=
  let ⟨_, _, b⟩ := ht
  ((Strikes.stationary c.r (modest_near b)).pair_zero (c.slot_hit ht)).transfer (red θ)

lemma pin (ht : Now s.P t) :
    Pin c.r (s.tip.tip t) (precision θ)
      c.σ.u.uncurry c.song.u.uncurry s.u.uncurry c.cue.u.uncurry c.error.u.uncurry :=
  ⟨c.red_score ht,
   fun _ e => (c.first.field ((c.g.red ht).now.close_spacetime e)).of_le (Nat.le_succ _),
   fun _ e => (c.second.field ((c.g.red ht).now.close_spacetime e)).of_le (Nat.le_succ _)⟩

lemma view_hit (ht : Now s.P t) :
    c.r.Strikes (c.σ.tip.view t, c.σ.tip.dview c.song.tip t)
      (s.tip.view t, s.tip.dview c.cue.tip t) 0 (s.tip.dview c.error.tip t) :=
  c.rate_hit.pair_zero <| (c.slot_hit ht).pair_zero <|
    (c.pin ht).move (c.tip_hit ht) (by have := c.high; omega)

lemma g_pin (ht : Now s.P t) :
    Pin c.r (s.tip.tip t) (precision θ)
      c.σ.tip.g c.song.tip.g s.tip.g c.cue.tip.g c.error.tip.g := by
  obtain ⟨_, _, a⟩ := (c.g.red ht).anchor
  have h : ContDiff ℝ (precision θ) s.tip.s.uncurry :=
    c.g.shape.smooth.setup.localS.cd.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (Pin.fixed (f := c.σ.tip.s.uncurry) c.r (room_near a h.contDiffAt)
    (c.rows.mono fun h _ hu =>
      congrArg (fun u => u.localS.uncurry) (h hu).setup)).pair (c.pin ht)

include c in
lemma deep_le : 4 + depth θ ≤ precision θ := by
  have := c.high; have := buffer_exceeds_depth c.g.valid; omega

lemma lens_hit (ht : Now s.P t) :
    c.r.Strikes (c.σ.tip.lens (depth θ) t, c.σ.tip.dlens c.song.tip (depth θ) t)
      (s.tip.lens (depth θ) t, s.tip.dlens c.cue.tip (depth θ) t) 0
      (s.tip.dlens c.error.tip (depth θ) t) :=
  (c.rate_hit.pair_zero <| (c.slot_hit ht).pair_zero <|
    ((c.g_pin ht).op (Op.jar _) c.deep_le).move (c.tip_hit ht) le_rfl).replace
      (c.rows.mono fun h _ hu => Prod.ext rfl (dlens (h hu).on.toBasic ..))
      (.of_forall (Prod.ext rfl (dlens c.basic ..)))
      (.of_forall (dlens c.basic ..))

lemma slots_ok [LawAPI] [LocatorAPI] : c.Slots := by
  intro t ht
  have now := c.g.now ht
  obtain ⟨u, _, a⟩ := now
  have smooth : Room 4 cook (s.tip.lens (depth θ) t) :=
    room_near (a.map (lens_cont c.basic u))
      ((LocatorAPI.smooth c.g.valid (c.basic.reg.toFine.lens trivial)).of_le
        (WithTop.coe_le_coe.mpr le_top))
  have d : c.r.Strikes (deriv c.σ.slots t, deriv c.song.slots t)
      (deriv s.slots t, deriv c.cue.slots t) 0 (deriv c.error.slots t) :=
    ((c.score_slots (c.g.now ht)).op Op.time (show 0+1 ≤ _ by have := c.high; omega)).value
  refine (d.align ((c.lens_hit (c.g.now ht)).push_zero smooth)
    (c.notes.mono fun h _ hu => (h hu).slot_eq t)).trans (.of_ev ?_)
  filter_upwards [c.class_error (show depth θ ≤ _ by have := c.deep_le; omega), ht] with i hi ht
  exact (LocatorAPI.dfield (contDiffAt_const.prodMk (hi.at ht))).symm

end Episode

end

section
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open Set Filter SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Rhythm Branching.Cusp SmoothBranching.Cusp
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open scoped WaveFast Cusp.Fast

variable {θ : Turf} {s : Show θ} {M : Mold}

/-!
## The two tapes of a voice

For a page `q`, work with two emitters, for the constant tape
and the voice-tagged tape from `q`.
-/

def steady : Page →ₗ[ℝ] (ℤ → Page) :=
  .pi fun _ => .id

def motif (θ : Turf) (v : Voice) (w : ℂ) : Page →ₗ[ℝ] (ℤ → Page) :=
  .pi fun j => (v.word (w * v.z ^ j)).turn θ.L

lemma motif_eq (θ : Turf) (v : Voice) (w : ℂ) (q : Page) :
    motif θ v w q = (Drive.wind v.z (v.tag θ q) w).tape :=
  (Drive.tape_wind v.z (v.tag θ q) w).symm

lemma motif_zero (θ : Turf) (v : Voice) (q : Page) :
    motif θ v 0 q = 0 := by simp [motif_eq]

lemma Note.tape [Engine] [Tracks] {τ σ : Take θ} {v : Voice} {w : ℂ} {o : Song θ}
    (h : Note τ σ v w o) :
    o.tape = motif θ v w σ.tape := by rw [Song.tape, h.drive, motif_eq]; rfl

/-! ## Cost of the two tapes for a probe page -/

def PeriodCost (τ : Take θ) (a : Hy (ℤ → Page)) :=
  ∃ R, 0 < R ∧ a ≲g[poly, tape θ τ.P 0.001 R] 1

namespace PeriodCost

open SmoothBranching.Weyl

lemma tag {R : ℝ} {q : Hy Page} (h : Ev (Page.In R q))
    (m : ∀ k, size k q ≲[poly] 1) {v : Voice} (hd : v.m.depth ≤ θ.μ)
    (k : ℕ) :
    v.tag θ (Page.long θ q) ≲g[poly, (Page.ink k R).cx] 1 := by
  have thick : Thick (Page.ann R) := Thick.angular {y | R⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ R}
  obtain ⟨C, p, b⟩ := WOp.size_turn (Fin 2) (Fin 2) k θ.μ θ.L
  have h1 (w : ℂ) : v.tag θ (Page.long θ q) w ≲g[poly, Page.ink k R] 1 := by
    let W := v.word w
    have l : W.depth ≤ θ.μ := (WOp.depth_single ..).trans hd
    refine ⟨_, h.mono ?_, Budget.Bound.mul_left (.const (C * ‖W‖))
      (m (k + 2 * θ.μ + 3 * θ.L + θ.μ))⟩
    intro i hi
    have a : Mom W.depth (Page.long θ q) := ((mom_none _).dv _).mono l
    exact ⟨W.support_turn _ (Page.isClosed_ann R) thick a (hi.long θ),
      (b W _ l a).trans (mul_le_mul_of_nonneg_left (size_Dv ..)
        (mul_nonneg p (norm_nonneg _)))⟩
  obtain ⟨_, a, ma⟩ := h1 1
  obtain ⟨_, b, mb⟩ := h1 (-Complex.I)
  exact ⟨_, (a.and b).mono (by
    intro i e
    beta_reduce
    rw [← Cx.pair_self (v.tag θ (Page.long θ q))]
    exact (Page.ink_valid ..).cx_pair e.1 e.2),
    ma.add mb⟩

variable [Engine] {τ : Take θ}

lemma voice {v : Voice} {n} (hv : v.OK τ n) (g : τ.Basic) :
    v.m.depth ≤ θ.μ ∧ |v.ν * τ.rates.κ| ≤ 0.001 := by
  have t := g.valid.tower
  constructor
  · have : θ.B ≤ θ.μ := by upar at t
    have := hv.depth
    omega
  have b : |v.ν| ≤ θ.B := abs_le.mpr ⟨(le_trans (by unfold Turf.α; upar at t) hv.lower),
    hv.upper.trans (by upar at t)⟩
  have p : 0 < τ.rates.κ := g.reg.bright.valid.κ_pos
  have h : -(0.01 : ℝ) ≤ τ.rates.κ⁻¹ + 1 / 2 - θ.Splan :=
    (abs_lt.mp g.reg.bright.near).1.le
  rw [abs_mul, abs_of_pos p, ← le_div_iff₀ p, div_eq_mul_inv]
  have a : (θ.B : ℝ) ≤ 0.001 * (θ.Splan - 0.51) := by unfold Turf.Splan; upar at t
  linarith only [b, h, a]

lemma probe {v : Voice} (hv : ∃ n, v.OK τ n) (g : τ.Basic)
    {a : Hy Single} (h : Test.Clear τ M a) (w : ℂ) :
    PeriodCost τ (steady (Page.long θ a.1)) ∧
      PeriodCost τ (motif θ v w (Page.long θ a.1)) := by
  obtain ⟨_, hv⟩ := hv
  obtain ⟨d, b⟩ := voice hv g
  obtain ⟨R, r, p⟩ := h.page
  have supp : Ev (Page.In R a.1) := p.mono fun e _ hy => (e hy).1
  constructor
  · exact ⟨R, r, _, supp.mono (fun e => (tape_valid ..).mono
      (tape_const (e.long _) (by norm_num)) (size_Dv ..)), h.size _⟩
  obtain ⟨_, e, m⟩ := tag supp h.size d (θ.S ^ 4)
  simp only [motif_eq]
  exact ⟨R, r, _, e.mono (fun e =>
    (loudGauge_local (Gauge.cx_apply (loudGauge_wind (j := 0) hv.rate b e) w)).2.1),
    m.mul_right (.const ‖w‖)⟩

end PeriodCost

/-! ## Emitter estimates

Only need through 10, so smoothness on arbitrary tapes comes for free.
We can estimate by gauge for the two tapes of a probe;
for fixed columns, use ordinary estimates, since we'll be
at bounded arguments.
-/

variable [Engine] {τ : Take θ} {z : Hy (Sample θ)}

def output (τ : Take θ) := Cusp.emit θ τ.cut τ.P

def Usable (τ : Take θ) (z : Hy (Sample θ)) :=
  ∃ w : Sample θ, w.2.Well τ.cut ∧ Near (𝓝 w) z

def Cost (τ : Take θ) (p : Hy (ℤ → Page)) :=
  ∀ z : Hy (Sample θ), Usable τ z → JetAt poly 10 1 (output τ p) z

omit [Engine] in
lemma Usable.well (h : Usable τ z) : Ev (z.2.Well τ.cut) :=
  let ⟨_, g, a⟩ := h
  (a.map continuousAt_snd).ev g.eventually

omit [Engine] in
lemma Usable.close {w : Hy (Sample θ)} (h : Usable τ z) (e : Generic.Close w z) :
    Usable τ w :=
  let ⟨_, g, a⟩ := h
  ⟨_, g, near_close a e⟩

lemma reach (g : τ.Basic) : Reach θ 10 0.001 :=
  ⟨by norm_num, le_rfl, by upar at g.valid.tower⟩

lemma cd_output [EmitAPI] (g : τ.Basic) {w : Sample θ} (h : w.2.Well τ.cut) (p) :
    ContDiffAt ℝ 10 (output τ p) w :=
  EmitAPI.cd g.valid g.pos (.inl (reach g)) h _

omit [Engine] in
lemma raw_modest {c : Hy ℝ} (h : Modest c) : c ≲[poly] 1 :=
  .trans (.of_abs_le (.of_forall (abs_abs _).ge)) h

namespace Cost

variable {p q : Hy (ℤ → Page)}

lemma const [EmitAPI] (g : τ.Basic) (p : ℤ → Page) : Cost τ p :=
  fun _ ⟨_, h, a⟩ => JetAt.of_near (cd_output g h p) a

lemma of_period [EmitAPI] (g : τ.Basic) (h : PeriodCost τ p) : Cost τ p := by
  obtain ⟨R, r, _, e, m⟩ := h
  rintro w ⟨z, u, a⟩
  obtain ⟨d, pos, f⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u.eventually
  obtain ⟨C, b⟩ := EmitAPI.bound g.valid g.pos r (isCompact_closedBall z.2 d)
    (fun _ hv => f hv) (reach g)
  have v : Ev (w.2 ∈ Metric.closedBall z.2 d) :=
    (a.map continuousAt_snd).ev (Metric.closedBall_mem_nhds _ pos)
  have l : Modest (C * Real.exp (0.001 * |w.1 0|)) :=
    modest_near <| a.map <| continuousAt_const.mul <| ContinuousAt.rexp <|
      continuousAt_const.mul <| ((continuous_apply (0 : Fin 4)).continuousAt.comp continuousAt_fst).abs
  have m' : (C * Real.exp (0.001 * |w.1 0|)) ≲[poly] 1 := raw_modest l
  exact JetAt.of_bound (m'.mul_left m)
    ((e.and v).mono fun h => ⟨cd_output g (f h.2) p, jnorm_le_iff.mpr (b _ h.2 _ _ _ h.1)⟩)

lemma zero : Cost τ 0 := by
  intro z _; simp only [map_zero]; exact .zero

lemma add (h : Cost τ p) (k : Cost τ q) : Cost τ (p+q) := by
  intro z u; simp only [map_add]; exact (h z u).add (k z u)

lemma smul (h : Cost τ p) {c : Hy ℝ} (m : Modest c) : Cost τ (c • p) := by
  have b : c ≲[poly] 1 := raw_modest m
  intro z u
  simpa only [map_smul, one_mul] using! (h z u).const_smul b

lemma congr (h : Cost τ p) (e : Ev (q = p)) : Cost τ q :=
  fun z u => (h z u).congr (e.mono fun a => (congrArg _ a).eventuallyEq)

end Cost

omit [Engine] in
lemma pi_modest {n : ℕ} {x : Hy (V n)} (m : Modest x) (i : Fin n) :
    Modest (x i) :=
  by
    have h := Modest.app (.const (.proj i)) m
    exact h

lemma Cost.columns [EmitAPI] {n : ℕ} {x : Hy (V n)}
    (g : τ.Basic) (cols : Fin n → Page) (J : Page →ₗ[ℝ] ℤ → Page) (m : Modest x) :
    Cost τ (J (Pure.wind cols x)) := by
  simp only [Pure.wind_apply]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero]; exact .zero
  | @insert i _ h ih =>
    simp only [Finset.sum_insert h, map_add, map_smul]
    exact ((Cost.const g _).smul (pi_modest m i)).add ih

lemma cost_local [EmitAPI] (g : τ.Basic) {r : Finset ℕ} {a : HC (ℤ → Page)}
    (h : ∀ t ⊆ r, Cost τ (coef t a)) (u : Usable τ z) :
    LocalJ False r 10 (output τ a) z := by
  intro _ e
  refine ⟨((u.close e).well).mono (fun f _ _ => cd_output g f _), fun t ht => ?_⟩
  simp only [coef_map]
  exact .of_jet (h t ht _ (u.close e))

namespace Episode

variable [Tracks] [Gear.Climate] (c : Episode s M)

/-- The page forecast. -/
def pageAt (t : Finset ℕ) : Hy Page := Page.long θ (c.page t)

lemma page_formula {t} (ht : c.r.Part t) :
    Ev (coef t c.σ.tape = c.pageAt t + Pure.wind c.cols (coef t c.d)) := by
  refine c.cast.tape.mono ?_
  intro i h
  rw [coef_congr (h.subset (ht.subset.trans c.r.subset)), coef_add, coef_add,
    coef_const ht.nonempty, zero_add, coef_map, coef_map, pages_coef ht]
  rfl

lemma cost_forecast (J : Page →ₗ[ℝ] ℤ → Page)
    (hc : ∀ a : Hy Single, Test.Clear s.toTake M a → Cost s.toTake (J (Page.long θ a.1))) (t) :
    Cost s.toTake (J (c.pageAt t)) := by
  by_cases h : t = {0}
  · simpa only [pageAt, page, stem, ite_eq_left h] using hc _ c.pair.left
  by_cases k : t = {1}
  · simpa only [pageAt, page, stem, ite_eq_right h, ite_eq_left k] using hc _ c.pair.right
  · simp only [pageAt, page, stem, ite_eq_right h, ite_eq_right k, map_zero]; exact .zero

variable [EmitAPI]

lemma localBoth (J : Page →ₗ[ℝ] ℤ → Page)
    (hc : ∀ a : Hy Single, Test.Clear s.toTake M a → Cost s.toTake (J (Page.long θ a.1)))
    (u : Usable s.toTake z) :
    LocalJ False c.r.axes 10 (output s.toTake (J c.σ.tape)) z := by
  refine cost_local c.basic (fun t ht => ?_) u
  simp only [coef_map]
  rcases t.eq_empty_or_nonempty with rfl|e
  · exact (Cost.const c.basic (J s.tape)).congr (c.root.mono <| by
      intro i h; rw [coef_empty]; exact congrArg J (congrArg Take.tape h))
  · exact ((c.cost_forecast J hc t).add (.columns c.basic c.cols J
      (c.cast.regular t (ht.trans c.r.subset)))).congr
        ((c.page_formula ⟨ht,e⟩).mono fun e => (congrArg J e).trans (map_add ..))

lemma local_steady (u : Usable s.toTake z) :
    LocalJ False c.r.axes 10 (output s.toTake (steady c.σ.tape)) z :=
  c.localBoth steady (fun _ h => Cost.of_period c.basic
    (PeriodCost.probe c.wind.ok c.basic h c.w).1) u

lemma local_motif (u : Usable s.toTake z) :
    LocalJ False c.r.axes 10 (output s.toTake (motif θ c.v c.w c.σ.tape)) z :=
  c.localBoth _ (fun _ h => Cost.of_period c.basic
    (PeriodCost.probe c.wind.ok c.basic h c.w).2) u

end Episode

end

section
namespace Rhythm
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Evaluating in a selected channel -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def pick (r : Rhythm) {A : Type} (a b : A) := if r.voice then b else a

lemma pick_map (r : Rhythm) {A B : Type} (f : A → B) (a b : A) :
    f (r.pick a b) = r.pick (f a) (f b) := by unfold pick; split <;> rfl

lemma pick_sub (r : Rhythm) {A : Type} [Sub A] (a b x y : A) :
    r.pick a b - r.pick x y = r.pick (a - x) (b - y) := by unfold pick; split <;> rfl

lemma observe_pair (r : Rhythm) (a b : E) :
    r.observe E (a, b) = r.pick a b := by unfold observe pick; split <;> rfl

def audition (r : Rhythm) (u v : E → F) (z : Duo E) : F :=
  r.pick (u z.1) (fderiv ℝ u z.1 z.2 + v z.1)

lemma audition_deriv (r : Rhythm) {u v : E → F} {z : Duo E}
    (hu : ContDiffAt ℝ 2 u z.1) (hv : ContDiffAt ℝ 2 v z.1) (a : E) :
    fderiv ℝ (audition r u v) z (r.inject a) = fderiv ℝ u z.1 a := by
  unfold audition
  cases b : r.voice
  · simp only [pick, b, inject, main, echo, Bool.false_eq_true, ite_false]
    exact congrArg (fun L : Duo E →L[ℝ] F => L (a,0))
      ((hu.differentiableAt (by decide)).hasFDerivAt.comp z (hasFDerivAt_id z).fst).fderiv
  · have d : ContDiffAt ℝ 1 (fderiv ℝ u) z.1 := hu.fderiv_right (by decide)
    have h := (((d.differentiableAt one_ne_zero).hasFDerivAt.comp z
      (hasFDerivAt_id z).fst).clm_apply (hasFDerivAt_id z).snd).add
      ((hv.differentiableAt (by decide)).hasFDerivAt.comp z (hasFDerivAt_id z).fst)
    simp only [pick, b, inject, main, echo, ite_true]
    refine (congrArg (fun L : Duo E →L[ℝ] F => L (0,a)) h.fderiv).trans ?_
    change (fderiv ℝ u z.1 a + fderiv ℝ (fderiv ℝ u) z.1 0 z.2) + fderiv ℝ v z.1 0 = _
    simp

lemma Strikes.audition {r : Rhythm} {u v : HC (E → F)} {X : HC (Duo E)}
    {O : Hy (Duo E)} {a : Hy E}
    (h : r.Strikes X O 0 a)
    (hu : LocalJ False r.axes 10 u O.1)
    (hv : LocalJ False r.axes 10 v O.1) :
    Close (coef r.axes (audition r u v X))
      (coef r.axes (audition r u v O) + fderiv ℝ (vertex ∅ u) O.1 a) := by
  have := r.card
  have f : LocalJ False r.axes 3 (Rhythm.audition r u v) O := by
    intro y e
    have b : JRegular r.axes 3 id y :=
      .of_JAt (.of_jet (.id (e.modest h.together.base)))
    have x := b.map (.fst ..)
    have g := Close.app_right (.const (.fst ..)) e
    change Close y.1 O.1 at g
    unfold Rhythm.audition pick
    cases r.voice
    · exact x.comp ((hu.of_le (by omega)).move g)
    · exact ((x.comp ((hu.deriv.of_le (by omega)).move g)).app (b.map (.snd ..))).add
        (x.comp ((hv.of_le (by omega)).move g))

  let Y : HC F := Rhythm.audition r u v O
  have k : r.Score Y (vertex ∅ Y) (fun t => coef t Y) 0 :=
    ⟨(f _ .rfl).val, .of_forall rfl, .const _, by simp; exact .rfl, fun _ _ => .rfl⟩
  refine (h.together.move k f).top.trans (.of_ev ?_)
  filter_upwards [((hu _ .rfl).of_le (by decide : 2 ≤ 10)).cd,
    ((hv _ .rfl).of_le (by decide : 2 ≤ 10)).cd] with i hi hj
  rw [zero_add]
  exact congrArg (coef r.axes Y + ·) (audition_deriv r
    (hi.vertex (Finset.empty_subset _)) (hj.vertex (Finset.empty_subset _)) _)

/-- A score in both channels gives a score of the selected one. -/
lemma Strikes.picked {r : Rhythm} {X : HC (Duo E)} {O : Hy (Duo E)}
    {p : Hy (Model (Duo E))} {a : Hy E}
    (h : r.Strikes X O p a) :
    r.Score (r.pick X.1 X.2) (r.pick O.1 O.2) (fun t => r.pick (p t).1 (p t).2) a :=
  h.seen.congr (.of_forall fun _ => observe_pair ..) (.of_forall (observe_pair ..))
    (fun _ _ => .of_ev (.of_forall (observe_pair ..))) .rfl

end Rhythm
end

section
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open Set Filter SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Rhythm Branching.Cusp SmoothBranching.Cusp
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open scoped WaveFast Cusp.Fast

variable {θ : Turf} {s : Show θ} {M : Mold}

/-! ## Emitter identities and the playback forecast -/

def arg (τ : Take θ) (x : V 4) : Sample θ := (x, τ.tip.view (x 0))

def δarg (τ : Take θ) (o : Song θ) (x : V 4) : Sample θ :=
  (0, τ.tip.dview o.tip (x 0))

variable [Engine] {τ : Take θ}

lemma arg_usable (g : τ.Basic) {x : Hy (V 4)} {y} (a : Near (𝓝 y) x) :
    Usable τ (arg τ x) :=
  ⟨_, g.reg.toWell.view trivial, near_pair a
    (a.map ((view_cont g _).comp (continuous_apply (0 : Fin 4)).continuousAt))⟩

lemma play_out [EmitAPI] (τ : Take θ) (p) (x : V 4) :
    output τ p (arg τ x) = (τ.tip.play τ.cut τ.P p).uncurry x := by
  rw [Ground.uncurry, EmitAPI.play, tx_sp]
  rfl

lemma dplay_out [EmitAPI] (g : τ.Basic) (o : Song θ) (p v) (x : V 4) :
    fderiv ℝ (output τ p) (arg τ x) (δarg τ o x) + output τ v (arg τ x) =
      (τ.tip.dplay o.tip τ.cut τ.P p v).uncurry x := by
  rw [Ground.uncurry, EmitAPI.dplay g.valid g.pos _ _ (g.reg.toWell.view trivial), tx_sp]
  rfl

/-- Playback for a base page. -/
def readPage (τ : Take θ) : Page →ₗ[ℝ] Field :=
  (τ.tip.play τ.cut τ.P).comp steady

/-- Playback of a page in the voice channel. -/
def answer (τ : Take θ) (v : Voice) (w : ℂ) (o : Song θ) : Page →ₗ[ℝ] Field :=
  (τ.tip.dplay₁ τ.cut τ.P o.tip).comp steady + (τ.tip.play τ.cut τ.P).comp (motif θ v w)

def hear (r : Rhythm) (τ : Take θ) (v : Voice) (w : ℂ) (o : Song θ) : Page →ₗ[ℝ] Field :=
  r.pick (readPage τ) (answer τ v w o)

lemma hear_apply (r : Rhythm) (τ : Take θ) (v : Voice) (w : ℂ) (o : Song θ) (p) :
    hear r τ v w o p = r.pick (readPage τ p) (answer τ v w o p) := by unfold hear pick; split <;> rfl

lemma hear_out [EmitAPI] (g : τ.Basic) (r : Rhythm) (v : Voice) (w : ℂ)
    (o : Song θ) (p : Page) (x : V 4) :
    r.audition (output τ (steady p)) (output τ (motif θ v w p))
      (arg τ x, δarg τ o x) = (hear r τ v w o p).uncurry x := by
  simp only [hear_apply, audition]
  rw [play_out, dplay_out g]
  exact (pick_map r (fun f => f.uncurry x) (readPage τ p) (answer τ v w o p)).symm

/-- Playback with common `P,cut`. -/
lemma actual_out [EmitAPI] {σ : Take θ} (g : σ.Basic) (hP : σ.P = τ.P)
    (hc : σ.cut = τ.cut) (o : Song θ) {p q} (hp : p = steady σ.tape) (hq : q = o.tape)
    (x : V 4) :
    output τ p (arg σ x) = σ.cusp.uncurry x ∧
    fderiv ℝ (output τ p) (arg σ x) (δarg σ o x) + output τ q (arg σ x) =
      (σ.dcusp o).uncurry x := by
  rw [show output τ = output σ by unfold output; rw [hP, hc], hp, hq]
  exact ⟨play_out .., dplay_out g ..⟩

variable [Tracks]

lemma Note.audition [EmitAPI] {σ : Take θ} {v : Voice} {w : ℂ} {o : Song θ}
    (h : Note τ σ v w o) (r : Rhythm) (x : V 4) :
    r.audition (output τ (steady σ.tape)) (output τ (motif θ v w σ.tape))
      (arg σ x, δarg σ o x) =
        r.pick (σ.cusp.uncurry x) ((σ.dcusp o).uncurry x) :=
  let e := actual_out h.on.toBasic h.P h.cut o rfl h.tape.symm x
  congrArg₂ r.pick e.1 e.2

namespace Episode

variable [Gear.Climate] (c : Episode s M)

def forecastPage : Page →ₗ[ℝ] Field :=
  hear c.r s.toTake c.v c.w c.cue

def forecast (t : Finset ℕ) : Hy Field :=
  c.r.pick (c.wave t) (c.echo t)

def forecastCusp (t : Finset ℕ) : Hy Field :=
  c.forecastPage (c.pageAt t)

lemma forecast_long (p : Page) :
    c.forecastPage (Page.long θ p) = c.r.pick (Test.play s.toTake p)
      (Test.dplay s.toTake c.v c.w p) := by
  simp only [forecastPage, hear_apply, Test.dplay, ← motif_eq]
  rfl

lemma silk (t) : Test.Silk θ M (c.forecast t - c.forecastCusp t) := by
  by_cases h : t = {0}
  · simp only [forecast, wave, echo, forecastCusp, pageAt, page, stem, ite_eq_left h, forecast_long, pick]
    cases c.r.voice
    · exact c.pair.left.silk
    · exact c.tag.left.silk c.w

  by_cases k : t = {1}
  · simp only [forecast, wave, echo, forecastCusp, pageAt, page, stem, ite_eq_right h,
      ite_eq_left k, forecast_long, pick]
    cases c.r.voice
    · exact c.pair.right.silk
    · exact c.tag.right.silk c.w
  · simp only [forecast, wave, echo, forecastCusp, pageAt, page, stem, ite_eq_right h, ite_eq_right k, map_zero,
      sub_zero, pick]
    cases c.r.voice
    · exact c.pair.both.silk
    · exact c.tag.both.silk c.w

variable {x : Hy (V 4)}

lemma arg_hit (hx : c.g.Lit x) :
    c.r.Strikes (arg c.σ x, δarg c.σ c.song x) (arg s.toTake x, δarg s.toTake c.cue x)
      0 (δarg s.toTake c.error x) :=
  let ⟨_, _, a⟩ := hx.anchor
  (Strikes.stationary c.r (modest_near a)).pair_zero (c.view_hit hx.now)

lemma at_arg (hx : c.g.Lit x) : Usable s.toTake (arg s.toTake x) :=
  let ⟨_, _, a⟩ := hx.anchor
  arg_usable c.basic a

variable [EmitAPI]

lemma modest_page (hx : c.g.Lit x) (p : Page) :
    Modest ((c.forecastPage p).uncurry x) := by
  have v := Cost.const c.basic (steady p) _ (c.at_arg hx)
  have w := Cost.const c.basic (motif θ c.v c.w p) _ (c.at_arg hx)
  simp only [forecastPage, ← hear_out c.basic, audition, pick]
  cases c.r.voice
  · exact v.val
  · exact Modest.add (Modest.app (v.fderiv (k := 9)).val (c.arg_hit hx).dot.base) w.val

omit [Engine] [Tracks] [Gear.Climate] [EmitAPI] in
lemma tiny_multiple {n} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Hy (V n)} (e : Generic.Close a b) (i : Fin n) {u : Hy E} (m : Modest u) :
    Generic.Close (a i • u) (b i • u) := by
  have h := Close.app_right (.const (.proj i)) e
  change (‖a i - b i‖ ≺[poly] 1) at h
  unfold Generic.Close
  simp only [← sub_smul, norm_smul]
  unfold Modest at m
  simpa only [one_mul] using h.mul_bound m (.of_forall one_ne_zero)

lemma column_close (hx : c.g.Lit x) {a b : Hy (V c.n)} (e : Generic.Close a b) :
    Generic.Close ((c.forecastPage (Pure.wind c.cols a)).uncurry x)
      ((c.forecastPage (Pure.wind c.cols b)).uncurry x) := by
  simp only [Pure.wind_apply]
  generalize (Finset.univ : Finset (Fin c.n)) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .rfl
  | @insert i _ h ih =>
    simp only [Finset.sum_insert h, map_add, map_smul]
    exact (tiny_multiple e i (c.modest_page hx (c.cols i))).add ih

def cylinder (x : Hy (V 4)) : Hy (Ten ℝ) :=
  fderiv ℝ (output s.toTake (steady s.tape)) (arg s.toTake x) (δarg s.toTake c.error x)

omit [EmitAPI] in
lemma column_read : Ev (c.forecastPage c.column = readPage s.toTake c.column) := by
  simp only [forecastPage, hear_apply, pick]
  cases h : c.r.voice
  · exact .of_forall rfl
  · filter_upwards [c.off h] with i e
    simp [column, e]

lemma dcusp_formula :
    Ev ((s.dcusp c.error).uncurry x = c.cylinder x + (c.forecastPage c.column).uncurry x) := by
  filter_upwards [c.column_read] with i e
  rw [e]
  conv => lhs; rw [Take.dcusp_apply, ← dplay_out c.basic]
  rw [play_out]
  rfl

-- explicit noncomputable avoids ExplicitBoxing panic

noncomputable def sceneEye (x : V 4) : Field →ₗ[ℝ] Ten ℝ :=
  ⟨⟨fun f => f.uncurry x, by intros; rfl⟩, by intros; rfl⟩

lemma projected (hx : c.g.Lit x) :
    Generic.Close (coef c.r.axes ((c.forecastPage c.σ.tape).uncurry x))
      ((c.forecastCusp c.r.axes).uncurry x + (c.forecastPage c.column).uncurry x) := by
  change Generic.Close (coef c.r.axes (((sceneEye x).comp c.forecastPage) c.σ.tape)) _
  refine Close.trans (.of_ev ?_)
    (Close.add .rfl (c.column_close hx c.near))
  filter_upwards [c.page_formula c.r.top] with i h
  rw [coef_map, h, map_add]
  rfl

lemma paid (hx : c.g.Lit x) :
    Generic.Close (coef c.r.axes
        (c.r.pick (c.σ.cusp.uncurry x) ((c.σ.dcusp c.song).uncurry x)))
      ((c.forecastCusp c.r.axes).uncurry x + (s.dcusp c.error).uncurry x) := by
  let h := (c.arg_hit hx).audition (c.local_steady (c.at_arg hx))
    (c.local_motif (c.at_arg hx))
  refine Close.trans (.of_ev (c.notes.mono fun f =>
    (coef_congr (fun _ ht => (f ht).audition c.r x)).symm)) (h.trans ?_)
  simp only [hear_out c.basic]
  refine ((c.projected hx).add .rfl).trans (.of_ev ?_)
  filter_upwards [c.dcusp_formula (x := x), c.root] with i e a
  rw [e, add_assoc]
  congr 1
  rw [add_comm (c.cylinder x)]
  congr 1
  exact congrArg
    (fun t : Take θ =>
      fderiv ℝ (output s.toTake (steady t.tape)) (arg s.toTake x) (δarg s.toTake c.error x)) a

def heightField : Hy Field :=
  coef c.r.axes (c.r.pick c.σ.rem (c.σ.drem c.song))

lemma coset (hx : c.g.Lit x) :
    Generic.Close ((s.drem c.error).uncurry x)
      (c.heightField.uncurry x -
        (c.forecast c.r.axes - c.forecastCusp c.r.axes).uncurry x) := by
  have a := (c.score hx).value.picked.top
  have b : Generic.Close (c.heightField.uncurry x)
      (((c.forecast c.r.axes).uncurry x + c.error.u.uncurry x) -
        ((c.forecastCusp c.r.axes).uncurry x + (s.dcusp c.error).uncurry x)) := by
    change Generic.Close (sceneEye x c.heightField)
      ((sceneEye x (c.forecast c.r.axes) + _) - _)
    have e (z : V 4) (u v : Field) :
        sceneEye z (c.r.pick u v) = c.r.pick (u.uncurry z) (v.uncurry z) :=
      pick_map c.r (sceneEye z) u v
    simp only [heightField, Take.rem, Take.drem_apply, forecast, ← coef_map,
      e,
      map_sub, ← pick_sub, coef_sub]
    exact a.sub (c.paid hx)
  simp only [add_sub_add_comm] at b
  refine Close.trans (.of_ev ?_) (b.symm.sub .rfl)
  exact .of_forall <| (add_sub_cancel_left ..).symm

end Episode
end

open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open Set Filter SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Rhythm Branching.Cusp SmoothBranching.Cusp SmoothBranching.PDE Branching.Ground SmoothBranching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open scoped WaveFast Cusp.Fast

/-! ## Regularity of the playback remainders -/

variable {θ : Turf} {s : Show θ} {M : Mold}

lemma window {x : Hy (V 4)} {P : ℝ} (ht : Now P (x 0)) :
    ∃ y, ∃ W : Hy (V 4 → V 4), Near (𝓝 y) (W x) ∧ Now P (W x 0) ∧
      JetAt poly 2 1 W x ∧ Ev (∀ f : Field, f.Per univ → ∀ z,
        f.uncurry (W z) = f.uncurry z) := by
  obtain ⟨n, e⟩ := ev_exists.mp (.of_forall (exists_reduce4 x))
  obtain ⟨y, _, a⟩ := near_of_isCompact (isCompact_slabReps (I := wide P) isCompact_Icc)
    (ht.wide.mono fun h => reduce4_mem_slabReps h)
  have k : Near (𝓝 y) (latt4 n + x) := near_ev a (e.mono fun h => h.trans (add_comm ..))
  refine ⟨y, fun z => latt4 n + z, k, by simpa [latt4] using ht,
    JetAt.comp_add_left _ (JetAt.id (modest_near k)), .of_forall fun f h z => ?_⟩
  beta_reduce
  rw [add_comm]
  simp only [Ground.uncurry, latt4, Pi.add_apply, tx_zero, add_zero, sp_add, sp_tx]
  exact h _ trivial _ _

variable [Engine] {τ : Take θ}

structure Leg (τ : Take θ) (r : Rhythm)
    (σ : HC (Take θ)) (o : HC (Song θ)) (q : HC (ℤ → Page)) : Prop where
  root : Ev (vertex ∅ σ = τ)
  row : Ev (OnCube r.axes (Row τ σ))
  variation : Ev (OnCube r.axes (o.rates = 0 ∧ q = o.tape))
  field {x : Hy (V 4)} : Now τ.P (x 0) →
    JRegular r.axes 10 σ.u.uncurry x ∧ JRegular r.axes 10 o.u.uncurry x
  slots {t : Hy ℝ} : Now τ.P t →
    JRegular r.axes 10 σ.slots t ∧ JRegular r.axes 10 o.slots t
  cost {z : Hy (Sample θ)} : Usable τ z →
    LocalJ False r.axes 10 (output τ (steady σ.tape)) z ∧
    LocalJ False r.axes 10 (output τ q) z
  basic : τ.Basic

namespace Leg

variable {r : Rhythm} {σ : HC (Take θ)} {o : HC (Song θ)} {q : HC (ℤ → Page)}
    {x : Hy (V 4)} (g : Leg τ r σ o q)
include g

lemma args {W : Hy (V 4 → V 4)} (ht : Now τ.P (W x 0)) (jet : JetAt poly 2 1 W x) :
    JRegular r.axes 2 (arg σ ∘ W) x ∧ JRegular r.axes 2 (δarg σ o ∘ W) x := by
  have w : JRegular r.axes 2 W x := .of_JAt (.of_jet jet)
  have t := w.map (.proj 0)
  have lo : r.axes.card + 2 ≤ 9 := by have := r.card; omega
  have low := lo.trans (by decide : 9 ≤ 10)
  have a : JRegular r.axes 2 (fun y => σ.slots (W y 0)) x :=
    t.comp fun _ e => (g.slots (ht.close e)).1.of_le low
  have b : JRegular r.axes 2 (fun y => o.slots (W y 0)) x :=
    t.comp fun _ e => (g.slots (ht.close e)).2.of_le low
  have zero : JRegular r.axes 2 (fun _ => (0 : ℝ)) x := .of_JAt .zero
  have pos := (t.pair a).map (red θ)
  have dot := (zero.pair b).map (red θ)
  let u : Hy (V 4) := vertex ∅ (σ.tip.tip (W x 0))
  have n : Now τ.P (u 0) := ht
  have f : LocalJ False r.axes 10 σ.u.uncurry u :=
    fun _ e => (g.field (n.close_spacetime e)).1
  have h : LocalJ False r.axes 10 o.u.uncurry u :=
    fun _ e => (g.field (n.close_spacetime e)).2

  have v : JRegular r.axes 2 (fun _ => τ.rates) x :=
    .of_JAt (.of_jet (.const (.const _)))
  have r₁ : JRegular r.axes 2 (fun _ => σ.rates) x :=
    v.congr (g.row.mono fun e _ ht => .of_forall fun _ => (e ht).rates)
  have r₂ : JRegular r.axes 2 (fun _ => o.rates) x :=
    JBound.congr (.of_JAt .zero) (g.variation.mono fun e _ ht =>
      .of_forall fun _ => (e ht).1)
  exact ⟨w.pair (r₁.pair (a.pair (pos.comp (f.of_le low)))),
    JBound.pair (.of_JAt .zero)
      (r₂.pair (b.pair ((pos.comp (h.of_le low)).add
        ((pos.comp (f.deriv.of_le lo)).app dot))))⟩

lemma cusps [EmitAPI] (ht : Now τ.P (x 0)) :
    JRegular r.axes 2 σ.cusp.uncurry x ∧
    JRegular r.axes 2 (σ.dcusp o).uncurry x := by
  obtain ⟨_, W, a, n, j, e⟩ := window ht
  obtain ⟨p, d⟩ := g.args n j
  have u : Usable τ (vertex ∅ (arg σ (W x))) :=
    (arg_usable g.basic a).close (.of_ev (g.root.mono fun he =>
      congrArg (fun t => arg t (W x)) he))
  obtain ⟨f,h⟩ := g.cost u
  have lo : r.axes.card + 2 ≤ 9 := by have := r.card; omega
  have low := lo.trans (by decide : 9 ≤ 10)
  refine ⟨(p.comp (f.of_le low)).congr ?_,
    (((p.comp (f.deriv.of_le lo)).app d).add (p.comp (h.of_le low))).congr ?_⟩ <;>
    filter_upwards [e, g.row, g.variation] with i hi b v <;>
    intro k hk <;>
    apply Eventually.of_forall <;>
    intro z <;>
    have h := b hk <;>
    have feet := EmitAPI.foot h.on.valid h.on.pos h.on.reg.toWell
      o.tip (steady σ.tape) o.tape <;>
    have out := actual_out h.on.toBasic h.P h.cut o rfl (v hk).2 (W z)
  · exact ((out.1).trans (hi σ.cusp feet.1.per z)).symm
  · exact ((out.2).trans (hi (σ.dcusp o) feet.2.per z)).symm

lemma remainders [EmitAPI] (ht : Now τ.P (x 0)) :
    JRegular r.axes 2 σ.rem.uncurry x ∧
    JRegular r.axes 2 (σ.drem o).uncurry x :=
  ⟨((g.field ht).1.of_le (by decide)).sub (g.cusps ht).1,
   ((g.field ht).2.of_le (by decide)).sub (g.cusps ht).2⟩

end Leg

namespace Episode

variable [Tracks] [Gear.Climate] [EmitAPI] (c : Episode s M)

lemma act : Leg s.toTake c.r c.σ c.song (motif θ c.v c.w c.σ.tape) where
  root := c.root
  row := c.rows
  variation := c.notes.mono fun e _ ht => ⟨(e ht).touch, (e ht).tape.symm⟩
  field h :=
    let lo : 10 ≤ precision θ + 1 := by have := c.high; omega
    ⟨(c.first.field h).of_le lo, (c.second.field h).of_le lo⟩
  slots h :=
    let lo : 10 ≤ precision θ + 1 := by have := c.high; omega
    ⟨(c.first.slots h).of_le lo, (c.second.slots h).of_le lo⟩
  cost u := ⟨c.local_steady u, c.local_motif u⟩
  basic := c.basic

lemma patch : Leg s.toTake c.r s.toTake c.error (steady c.column) where
  root := .of_forall rfl
  row := .of_forall fun _ => c.note.toRow
  variation := .of_forall fun _ => ⟨rfl,rfl⟩

  field h :=
    ⟨.of_JAt ((c.act.field h).1.base.congr (c.root.mono fun he =>
      (congrArg (fun t => t.u.uncurry) he.symm).eventuallyEq)),
     .of_JAt (.of_jet (c.field_m (by have := c.high; omega) h))⟩
  slots h :=
    ⟨.of_JAt ((c.act.slots h).1.base.congr (c.root.mono fun he =>
      (congrArg Take.slots he.symm).eventuallyEq)),
     .of_JAt (.of_jet (c.slots_m (by have := c.high; omega) h))⟩
  cost u :=
    ⟨fun _ e => .of_JAt (.of_jet (Cost.const c.basic _ _ (u.close e))),
     fun _ e => .of_JAt (.of_jet (Cost.columns c.basic c.cols steady c.modest _ (u.close e)))⟩
  basic := c.basic

lemma soft_patch : Soft s.toTake (s.drem c.error) :=
  fun _ h => (c.patch.remainders h).2.base.jet

lemma soft_height : Soft s.toTake c.heightField := by
  intro x hx
  change JetAt poly 2 1 (wall c.heightField) x
  simp only [heightField, ← coef_map]
  unfold pick
  cases c.r.voice
  · exact (c.act.remainders hx).1.coeff _ (Finset.Subset.refl _)
  · exact (c.act.remainders hx).2.coeff _ (Finset.Subset.refl _)

omit [EmitAPI] in
lemma tall : Height θ (coef c.r.axes c.σ.rem) := by
  let L : Take.Image θ →ₗ[ℝ] Field := ⟨⟨fun x => x.2.2, by intros; rfl⟩, by intros; rfl⟩
  obtain ⟨_, h, m⟩ := unbox_coef c.cast.table c.r.subset
  change Height θ (coef c.r.axes (L c.σ.image))
  simp only [coef_map]
  have a : Suppress.high θ ≤ θ.crown := by
    unfold Suppress.high Turf.crown
    upar at c.g.valid.tower
  refine ⟨_, h.mono ?_, m⟩
  intro i hi
  have b := waveBall (Wave_of_le hi.2.2 a)
  have e := b.pair 0 trivial
  rw [← b.smooth.trace_eq trivial] at e
  exact e

lemma vertex_cd {t} (ht : t ⊆ c.r.axes) :
    Ev ((vertex t (c.σ.drem c.song)).Class 1 s.slab) := by
  unfold Ground.Class
  rw [ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  rw [ev_forall]
  intro y
  have g := (c.act.remainders (x := tx x y) (c.g.now hx)).2
  exact (g.of_le (by decide : 1 ≤ 2)).cd.mono fun a => a.vertex ht

variable [LawAPI]

lemma slice_pair :
    Ev (OnCube c.r.axes
      (Ground.trace 0 (c.σ.drem c.song) = (c.σ.slice 0 c.song).pair)) :=
  ev_cube.mpr fun _ ht =>
    let z : 0 ∈ s.slab := ⟨le_rfl, c.g.pos.le⟩
    (c.vertex_cd ht).mono fun h => (h.trace_eq z).trans (LawAPI.slice_pair h z).symm

lemma tall_voice : Height θ (coef c.r.axes (c.σ.drem c.song)) := by
  unfold Height
  simp only [← coef_map]
  obtain ⟨_, h, m⟩ := unbox_coef (c.wind.high c.w) c.r.subset
  have l : Suppress.high θ ≤ θ.S + (2000 : ℝ) * θ.B := by
    unfold Suppress.high; upar at c.g.valid.tower
  refine ⟨_, (c.slice_pair.and h).mono ?_, m⟩
  intro i hi
  beta_reduce
  rw [coef_congr hi.1, coef_map]
  exact Phase.gauge_of_le (LawAPI.st_iff.mp hi.2).1.2 l

lemma height : Height θ c.heightField := by
  unfold heightField pick
  cases c.r.voice
  · exact c.tall
  · exact c.tall_voice

lemma playback_ok : c.Playback :=
  ⟨_, _, c.height, c.soft_height, c.silk _, c.soft_patch, fun _ => c.coset⟩

end Episode

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
