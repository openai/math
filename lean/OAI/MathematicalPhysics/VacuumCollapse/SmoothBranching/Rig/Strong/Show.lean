module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Beat

/-!
# Projection and momentum at the addresses

We vary a socket state in bank coordinates. At the observation time,
the spatial projection is submersive. The proof is the cone argument
started at the neck and propagated along the path. For observation on
a link this uses a nondegeneracy test for the last leg of this argument
(`Clear`, verified from mid-leg optics elsewhere).

We also reduce address reading to tracking estimates, including the
verification of exact frequency at the mark.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Show

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix
open Act

def Clear (a : Show) : Prop :=
  ∀ l ∈ a.s.c.links, ∀ s q, a.X.Tight s q → let t := a.chair (.link l)
    (fderiv ℝ (a.p.state a.g t (a.seat l)) (a.X.chord t) q).1 = 0 → q = 0

variable {a : Show} {x : Socket} {v : Pos} {t : Tick} {i : ℤ} {s : End}

theorem Ready.tame (h : a.Ready) : a.κ ≤ 1/2 :=
  le_of_mul_le_mul_left (h.K_tilt.trans (by linarith only [h.K_lower])) h.K_pos

theorem Ready.tame' (h : a.Ready) : a.X.ε * a.K ≤ 1 := by
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ h.ε_pos.le).trans h.K_gain
  nlinarith only [h.K_lower]

/-- A variation at the mark corresponding to unit change in label. -/
def flash (a : Show) (x : Socket) : Phase :=
  fderiv ℝ (a.escort x) (a.X.pick x) (1,0)

namespace Done
variable [Lasso.API] (h : a.Done)
include h

theorem escort_flux (hx : x ∈ a.s.c.sockets) (v) :
    flux (a.escort x) (a.X.pick x) v =
      a.unit * a.bid x * slip (a.dock x) (a.X.pick x) v := by
  unfold Show.escort
  rw [flux_ray (h.embark hx).lives
    ((h.cd_bidState hx (h.pick_mem x)).differentiableAt one_ne_zero)]
  rw [← flux_slip ((h.pier_global hx).there _)
    ((h.cd_dock hx (h.pick_mem x)).fst.differentiableAt one_ne_zero)]
  apply flux_scale
  · exact Eventually.of_forall fun _ => rfl
  · rfl

theorem flash (hx : x ∈ a.s.c.sockets) :
    taut (a.cord x.cord) (a.flash x) =
      a.speed (x.bridge a.s.c) * (a.s.P * a.density (x.bridge a.s.c) x.side) := by
  have hj := h.socket_node hx
  have hw : slip (a.dock x) (a.X.pick x) (1,0) = a.wind x :=
    (h.spindle hj).slip_longitudinal h.ctrl hj h.K_box.le (h.good.pick_mem x) _ _
  rw [← h.escort hx, Show.flash, ← flux_eq ((h.cd_escort hx).differentiableAt one_ne_zero),
      h.escort_flux hx, hw, bid, speed]
  have hp := h.tune.P_pos
  have hd := h.positive hj .stable
  have hw := h.wind_pos hx
  field_simp

end Done

/-- A vector witnessing projection failure. -/
structure Snag (a : Show) (x : Socket) (v : Pos) : Prop extends a.Done where
  socket : x ∈ a.s.c.sockets
  nonzero : v ≠ 0
  stuck : (fderiv ℝ (a.escort x) (a.X.pick x) v).1 = 0

/-- Leg variation recovered along that escort. -/
def swing (a : Show) (x : Socket) (t : Tick) : Pos → Ends :=
  a.pick t (a.time x.cord) ∘ a.escort x

structure Plays (a : Show) (x : Socket) (t : Tick) : Prop where
  diff : DifferentiableAt ℝ (a.swing x t) (a.X.pick x)
  visits : ∀ᶠ p in 𝓝 (a.X.pick x),
    a.Stock t (a.swing x t p) ∧ a.Visit (a.time x.cord) (a.escort x p) t (a.swing x t p)

def blip (a : Show) (x : Socket) (v : Pos) (t : Tick) : Ends :=
  fderiv ℝ (a.swing x t) (a.X.pick x) v

structure Sudden (a : Show) (x : Socket) (v : Pos) (s : End) (t : Tick) : Prop where
  cone : a.X.Cone s (a.blip x v t)
  moves : outer s (a.blip x v t) ≠ 0

structure Snapped (a : Show) (x : Socket) (v : Pos) (s : End) (t : Tick) : Prop
    extends a.Sudden x v s t where
  tight : a.X.Tight s (a.blip x v t)

theorem Plays.stock (g : a.Plays x t) : a.Stock t (a.swing x t (a.X.pick x)) :=
  g.visits.self_of_nhds.1

theorem Sudden.nonzero (g : a.Sudden x v s t) : a.blip x v t ≠ 0 := by
  intro e; exact g.moves (by rw [e]; cases s <;> rfl)

namespace Snag
variable [Lasso.API] (h : a.Snag x v)
include h

omit [Lasso.API] in
theorem hw : x.cord ∈ a.s.c.cords := a.s.c.mem_sockets.mp h.socket

theorem diff : DifferentiableAt ℝ (a.escort x) (a.X.pick x) :=
  (h.cd_escort h.socket).differentiableAt one_ne_zero

theorem plays {q : Ends} (k : a.Stock t q) (hq : ‖q‖ < a.s.box)
    (hv : a.Visit (a.time x.cord) (a.cord x.cord) t q) :
    a.Plays x t ∧ a.swing x t (a.X.pick x) = q := by
  rw [← h.escort h.socket] at hv
  exact ⟨⟨((k.cd_pick hv).differentiableAt one_ne_zero).comp _ h.diff,
    h.diff.continuousAt.eventually (k.eventually_pick hv hq)⟩, k.pick_eq hv⟩

theorem plays_path (hi : a.s.Leg (path x.cord i)) : a.Plays x (path x.cord i) :=
  (h.plays (h.safe hi) (h.chord_box _) (h.visit hi)).1

theorem plays_neck : a.Plays x (a.s.neck x 0) :=
  (h.plays (h.stock_edge h.socket (h.pick_mem x)) (h.edge_box h.socket (h.pick_mem x))
    (h.socket_visit h.socket)).1

theorem nil : flux (a.escort x) (a.X.pick x) v = 0 := flux_zero h.diff h.stuck

theorem slip_dock : slip (a.dock x) (a.X.pick x) v = 0 := by
  have e := h.nil
  rw [h.escort_flux h.socket] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_pos h.unit_pos (h.bid_pos h.socket)).ne'

theorem neck : a.Sudden x v x.side (a.s.neck x 0) := by
  have he : a.swing x (a.s.neck x 0) =ᶠ[𝓝 (a.X.pick x)] a.edge x := by
    filter_upwards [h.eventually_escort h.socket, h.good.pick_mem x] with p hp hp'
    exact (h.stock_edge h.socket hp').pick_eq hp
  have hj := h.socket_node h.socket
  have hy := h.spindle hj
  have hp := h.good.pick_mem x
  have hv := hy.norm_ver h.ctrl hj h.K_box.le hp h.tame h.slip_dock
  constructor <;> rw [blip, he.fderiv_eq]
  · exact hy.cone h.ctrl hj h.K_box.le hp h.tame h.tame' h.slip_dock
  · intro hn
    have he : outer x.side (fderiv ℝ (a.edge x) (a.X.pick x) v) = v.2 := hy.outer_eq hp _ _ v
    exact h.nonzero (norm_eq_zero.mp (by rw [hv, ← he, hn, norm_zero]))

theorem slip_before (g : a.Plays x t) :
    slip (launch (a.X.E t) ∘ a.swing x t) (a.X.pick x) v = 0 := by
  have hv : ∀ᶠ p in 𝓝 (a.X.pick x),
      a.Reach (a.time x.cord) (a.escort x p) (a.p.stamp t)
        (((a.p.cut t .future).ofChart ∘ (launch (a.X.E t) ∘ a.swing x t)) p) :=
    g.visits.mono fun _ hp => hp.2
  obtain ⟨_, -, he⟩ := flux_reach h.diff hv
  rw [← flux_slip ((h.player.charts g.stock.leg .future).there _) _, he, h.nil, mul_zero]
  exact g.diff.fst

theorem slip_after (g : a.Plays x t) :
    slip (land (a.X.E t) ∘ a.swing x t) (a.X.pick x) v = 0 := by
  rw [slip_land _ _ g.diff, h.slip_before g, mul_zero]
  · exact g.stock.sim.cd.differentiableAt one_ne_zero
  · exact g.stock.pos.ne'

theorem anchored {i : ℤ} (et : t = path x.cord i) (ht : a.s.Corner t)
    (g : a.Plays x (a.s.incoming t)) :
    (land (a.X.E (a.s.incoming t)) (a.swing x (a.s.incoming t) (a.X.pick x))).1 =
      a.X.note t := by
  have r := g.stock.right.mp g.visits.self_of_nhds.2
  rw [h.escort h.socket, h.lo_stamp ht] at r
  subst t
  have r' := (h.cord_arc ht.post).symm.reach
  rw [level, Done.arrival ht] at r'
  have he := r.space.symm.trans r'.space
  let c := a.lo (path x.cord i)
  have li : Function.LeftInverse c.coord c.space := fun p => ((h.lo_global ht).there p).eq
  rw [← h.solved.arrival ht]
  exact li.injective he

private theorem snapped (g : a.Plays x t) (hp : a.X.Tight s (a.blip x v t))
    (hn : hand s (a.blip x v t) ≠ 0) : a.Snapped x v s t := by
  have he : a.blip x v t ≠ 0 := fun e => hn (by rw [e]; cases s <;> rfl)
  have hc : a.X.Cone s (a.blip x v t) :=
    h.ctrl.cone_of_tight g.stock.leg g.stock.box g.diff (h.slip_before g) hp
  exact ⟨⟨hc, norm_pos_iff.mp ((mul_pos h.ε_pos (norm_pos_iff.mpr he)).trans_le hc)⟩, hp⟩

theorem snap {l r : Tick} (et : t = path x.cord i) (ht : a.s.Corner t)
    (el : a.s.incoming t = l) (er : a.s.outgoing t = r)
    (g : a.Plays x l) (g' : a.Plays x r) :
    (a.Sudden x v .unstable l → a.Snapped x v .unstable r) ∧
    (a.Sudden x v .stable r → a.Snapped x v .stable l) := by
  subst l r
  have hj : ∀ᶠ p in 𝓝 (a.X.pick x), a.X.Stitch t (a.swing x (a.s.incoming t) p)
      (a.swing x (a.s.outgoing t) p) := by
    filter_upwards [g.visits, g'.visits] with _ hp hp'
    exact h.stitch ht hp.1.box hp.2 hp'.2
  have he : (a.blip x v (a.s.incoming t)).2 = (a.blip x v (a.s.outgoing t)).1.2 :=
    DFunLike.congr_fun (g.diff.hasFDerivAt.snd.unique
      (g'.diff.hasFDerivAt.fst.snd.congr_of_eventuallyEq
        (hj.mono fun _ hy => congrArg Prod.snd hy.pos))) v
  have k := h.ctrl.tighten ht (h.solved.sharp ht) hj (h.anchored et ht g)
    g.stock.box g'.stock.box g.diff g'.diff (h.slip_after g)
  exact ⟨fun hl => h.snapped g' (k.1 hl.cone) (fun e => hl.moves (he.trans e)),
    fun hr => h.snapped g (k.2 hr.cone) (fun e => hr.moves (he.symm.trans e))⟩

theorem snapped_path (hi : a.s.Leg (path x.cord i)) :
    a.Snapped x v x.side (path x.cord i) := by
  have hc := h.score.aperture_corner h.socket 0
  have hn := h.neck
  cases hs : x.side
  case unstable =>
    rw [hs] at hn
    have hlo := (a.s.leg_path.mp hi).2.1
    rw [a.s.left_unstable hs] at hlo
    induction i, hlo using Int.leInduction with
    | base =>
      exact (h.snap rfl hc (h.score.incoming_neck hs 0) hi.outgoing
        h.plays_neck (h.plays_path hi)).1 hn
    | succ i hlo ih =>
      have prev : a.s.Leg (path x.cord i) :=
        a.s.leg_path.mpr ⟨h.hw, (a.s.left_unstable hs 0).le.trans hlo,
          lt_trans (by omega) (a.s.leg_path.mp hi).2.2⟩
      exact (h.snap rfl (interior_corner prev hi) prev.incoming hi.outgoing
        (h.plays_path prev) (h.plays_path hi)).1 (ih prev).toSudden
  case stable =>
    rw [hs] at hn
    have hhi : i ≤ a.s.switch x 0 - 1 := by
      rw [← a.s.right_stable hs]
      have := (a.s.leg_path.mp hi).2.2; omega
    induction i, hhi using Int.leInductionDown with
    | base =>
      have he := hi.incoming
      rw [path, Tick.succ_mk, sub_add_cancel] at he
      exact (h.snap rfl hc he (h.score.outgoing_neck hs 0)
        (h.plays_path hi) h.plays_neck).2 hn
    | pred i hhi ih =>
      have next : a.s.Leg (path x.cord i) :=
        a.s.leg_path.mpr ⟨h.hw, (a.s.leg_path.mp hi).2.1.trans (by omega),
          lt_of_lt_of_eq (by omega) (a.s.right_stable hs 0).symm⟩
      have he : (path x.cord (i - 1)).succ = path x.cord i := by simp [path, Tick.succ_mk]
      exact (h.snap he (interior_corner hi (he.symm ▸ next)) hi.incoming
        (by rw [he]; exact next.outgoing) (h.plays_path hi) (h.plays_path next)).2
        (ih next).toSudden

/-- Any position observable at the chair is stationary in this variation. -/
theorem stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : a.Plays x t) (f : Ends → E) (k : V 3 → E)
    (df : DifferentiableAt ℝ f (a.swing x t (a.X.pick x)))
    (dk : DifferentiableAt ℝ k (a.escort x (a.X.pick x)).1)
    (he : ∀ p, a.Stock t (a.swing x t p) →
      a.Visit (a.time x.cord) (a.escort x p) t (a.swing x t p) →
      f (a.swing x t p) = k (a.escort x p).1) :
    fderiv ℝ f (a.swing x t (a.X.pick x)) (a.blip x v t) = 0 := by
  have e := DFunLike.congr_fun ((df.hasFDerivAt.comp _ g.diff.hasFDerivAt).unique
    ((dk.hasFDerivAt.comp (a.X.pick x) h.diff.hasFDerivAt.fst).congr_of_eventuallyEq
      (g.visits.mono fun p hp => he p hp.1 hp.2))) v
  refine e.trans ?_
  change fderiv ℝ k _ ((fderiv ℝ (a.escort x) (a.X.pick x) v).1) = 0
  rw [h.stuck, map_zero]

theorem no_left (g : a.Plays x t) (z : a.Sudden x v .stable t)
    (ht : a.p.stamp t = a.time x.cord) : False := by
  let c := a.p.cut t .future
  have hc : c.Global := h.player.charts g.stock.leg _
  apply z.moves
  have df := (hasFDerivAt_id (𝕜 := ℝ) (a.swing x t (a.X.pick x))).fst.snd
  have e := h.stationary g _ (fun y => (c.coord y).2) df.differentiableAt
    ((hc.here _).coord.snd.differentiableAt (by decide))
  rw [df.fderiv] at e
  refine e ?_
  intro p _ hp
  have he := hp.space
  rw [ht, ray_self] at he
  rw [he]
  exact (congrArg Prod.snd ((hc.there _).eq)).symm

theorem no_right (g : a.Plays x t) (z : a.Sudden x v .unstable t)
    (ht : a.p.stamp t.succ = a.time x.cord) : False := by
  let c := a.p.cut t .past
  have hc : c.Global := h.player.charts g.stock.leg _
  apply z.moves
  have df := (hasFDerivAt_id (𝕜 := ℝ) (a.swing x t (a.X.pick x))).snd
  have e := h.stationary g _ (fun y => (c.coord y).2) df.differentiableAt
    ((hc.here _).coord.snd.differentiableAt (by decide))
  rw [df.fderiv] at e
  refine e ?_
  intro p k hp
  have he := (k.right.mp hp).space
  rw [ht, ray_self] at he
  rw [he]
  exact (congrArg Prod.snd ((hc.there (land (a.X.E t) (a.swing x t p)).1).eq)).symm

theorem impossible (hc : a.Clear) : False := by
  have ht := h.chair_leg h.hw
  have hu := h.chair_time h.hw
  obtain ⟨g, eg⟩ := h.plays (h.safe ht) (h.chord_box _) (h.chair_visit h.hw)
  have hz : a.Snapped x v x.side (a.chair x.cord) := by
    rw [← chair_path]; exact h.snapped_path (by rw [chair_path]; exact ht)
  have ds := (g.stock.cd_state hu).differentiableAt (by decide)
  have e := h.stationary g _ id ds.fst differentiableAt_id (fun p k hp => by
    have ee := k.along hp hu
    rw [← ee, pRay_self]
    rfl)
  rw [ds.hasFDerivAt.fst.fderiv] at e
  change (fderiv ℝ (a.p.state _ _ _) _ _).1 = 0 at e
  rw [eg] at e
  cases x with
  | arm b =>
    cases b
    · exact h.no_right g hz.toSudden rfl
    · exact h.no_left g hz.toSudden rfl
  | link l =>
    exact hz.nonzero (hc l (a.s.c.link_mem_cords.mp h.hw) _ _ hz.tight e)

end Snag

namespace Done

variable [Lasso.API] (h : a.Done)
include h

theorem projection (hc : a.Clear) (hx : x ∈ a.s.c.sockets) :
    Function.Surjective (fun v => (fderiv ℝ (a.escort x) (a.X.pick x) v).1) := by
  let L := (ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ (a.escort x) (a.X.pick x))
  have inj : Function.Injective L := (injective_iff_map_eq_zero _).mpr fun v hv =>
    by_contradiction fun hne => Snag.impossible (v := v) ⟨h,hx,hne,hv⟩ hc
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp [Pos, V])).mp inj

end Done

def medal (a : Show) : Medal := ⟨a.bridge, a.speed, a.cord⟩

def track (a : Show) (x : Socket) (e : ℝ → Phase) : Prop :=
  Lasso.Tracks a.s.P a.g e (a.Y (x.bridge a.s.c)).f x.side (a.time x.cord)
    Prod.fst (a.escort x) (a.X.pick x)

namespace Done

private theorem eq_wave {e d : Phase} (h : normed e = normed d)
    {f} (v : Phase) (he : taut (rescale f e) v = taut d v)
    (hn : taut d v ≠ 0) : rescale f e = d := by
  obtain ⟨k, -, rfl⟩ := scales h.symm
  rw [← rescale_mul, taut, rescale_snd, smul_dotProduct, smul_eq_mul] at he
  have hfk : f * k = 1 := (mul_eq_right₀ hn).mp he
  rw [← rescale_mul, hfk, rescale_one]

private theorem momentum_eq {p : ℝ} {g : Met} {s : End} {c : Cell} {b : Address}
    {d : Phase} (hb : b.direction c p g s = normed d)
    {f} {v : Phase} (he : f * (b.momentum c p g s 0 ⬝ᵥ v.1) = taut d v)
    (hn : taut d v ≠ 0) : rescale f (b.loaded c p g s 0) = d := by
  have he' : taut (rescale f (b.loaded c p g s 0)) v = taut d v := by
    rw [taut, rescale_snd, smul_dotProduct, smul_eq_mul]; exact he
  rw [Address.loaded, ← rescale_mul] at he' ⊢
  exact eq_wave hb v he' hn

theorem reading [Lasso.API] (h : a.Done) (hclear : a.Clear)
    {j} (hj : j ∈ a.s.c.nodes) {e : ℝ → Phase}
    (center : ∀ c : Cell, c.dir 0 = a.bridge j → Lasso.Center a.s.P a.g c e (a.Y j).f)
    (tracks : ∀ x ∈ a.s.c.sockets, x.bridge a.s.c = j → a.track x e) :
    a.medal.Reads a.s a.toScorecard j := by
  intro c hc hd
  have hs := fun s => Lasso.API.read (h.lasso hj) hc (center c hd) (h.label s)
  choose value hv using hs
  refine ⟨fun s => - value s / a.s.P, ?_⟩
  intro x hx ex
  subst j
  obtain ⟨_,b,-,ht,-,hb,he,hm,hb'⟩ := (hv x.side differentiableAt_fst
    ((h.cd_escort hx).differentiableAt one_ne_zero) rfl (tracks _ hx rfl)).exists
  refine ⟨b, ht, hb' (h.projection hclear hx), ?_, ?_⟩
  · rw [he, mul_div_cancel₀ _ h.tune.P_pos.ne', add_neg_cancel]
  · change rescale (a.speed _) _ = a.cord x.cord
    rw [h.escort hx] at hb
    apply momentum_eq (v := a.flash x) hb
    · rw [h.flash hx, Show.flash, hm]
      have hf := (hasFDerivAt_id (𝕜 := ℝ) (a.X.pick x)).fst.fderiv
      change fderiv ℝ Prod.fst _ = _ at hf
      rw [show fderiv ℝ Prod.fst (a.X.pick x) (1,0) = 1 from by rw [hf]; rfl, mul_one]
      rfl
    · rw [h.flash hx]
      exact (mul_pos (h.speed_pos hj) (mul_pos h.tune.P_pos (h.positive hj _))).ne'

end Done

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Show
