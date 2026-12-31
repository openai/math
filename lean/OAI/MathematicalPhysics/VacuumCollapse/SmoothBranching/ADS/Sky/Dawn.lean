module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Anch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Route
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryInitial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Return
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.QCont
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsChargePoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIFlotilla
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.PulseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Horizontal

/-!
# Installing the reversal cut

This is a synthesis step common to construction of the reference and the
charge-matched returns. Cf. ADb; also ADS twojet and synthesis.

* `Arcs.install` installs an anchor (cap disk) in the greatest development
  via the piece technology.
* `makeCut` takes a common reversal cut. For any successful end shot
  it installs the effective charges using the alley and conservation.
* `makeNoon`: apply reversal first for the reference. The sharp bounds
  and anchor give the sizes/clocks, trapping and visibility properties.
  In addition, the cut allows matching the reference by using reversal
  again, now with the charge adjustment in the degree argument. At the
  end we have exact charges and robust agreement certificates.
* The choice of reference is packaged in `ScaleClock`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

noncomputable section

open Set Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-! ## The anchor in the greatest development -/

section

lemma Anchors.copy [SurfaceAPI] [Request] [Design] [Moment]
    {M N : Mfd 4} {W : Wall M} {σ : V 3 → M} {δ : ℝ} {g : Rep}
    (a : Anchors δ g W σ) (s : W.Section ∞ disk σ)
    {X : Wall N} {f : M → N} (c : W.Copy X ∞ (σ '' disk) f) :
    Anchors δ g X (f ∘ σ) := by
  have h := Wall.data_eq_iff.mp (s.copy_data c)
  refine ⟨a.toFace.copy c, fun θ => ?_, fun x hx hr => ?_, fun x hx hr => ?_⟩
  · exact (congrFun (a.toFace.copy_rim c) θ).trans (a.mark θ)
  · exact (h x (mem_interior_disk.mpr hx)).1.trans (a.first x hx hr)
  · exact (h x (mem_interior_disk.mpr hx)).2.trans (a.dataK x hx hr)

public theorem makeAnch [SurfaceAPI] [Piece.PasteAPI] : AnchAPI where
  paste h a := by
    obtain ⟨σ, s, a⟩ := a
    exact ⟨_, h.liftFoot s, a.copy s.toSection (h.left.mono (s.entry ▸ h.ok_left.entry))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sky.makeAnch

lemma twice {N : Mfd 4} (W : Wall N) (C : ℝ) :
    (W.reverse.remark (cylShift C)).reverse.remark (cylShift C) = W := by
  refine Wall.ext (Lor.reverse_reverse _) rfl ?_
  funext x
  change (-(-(W.mark x).1 + C) + C, (W.mark x).2) = W.mark x
  exact Prod.ext (by dsimp; abel) rfl

/-- Given a copy of the launch port in a greatest development, install the
cap consistently. First consume the piece in a greatest development using
the cap as base. Then use terminality with the launch as base. Here we use
the marking of the launch chart, with orientation toward the physical past.
-/
lemma Arcs.install [SurfaceAPI] [Piece.ConsumeAPI] [Wall.FullAPI] [Canvas.API]
    [Request] [Design] [Moment]
    {δ : ℝ} {g z : Rep} (a : Arcs δ g z)
    {M : Mfd 4} {X : Wall M} {U : Set M} (full : X.Full U)
    {p : V 4 → M} (c : (Launch.port z).W.Copy X ∞ (Launch.port z).S p)
    (maps : MapsTo p (Launch.port z).S U) :
    let σ := p ∘ horizontal r0
    X.Whole U σ ∧ X.rim σ = Prod.mk r0 ∧
      ∃ τ, X.Whole U τ ∧ Disjoint (σ '' disk) (τ '' disk) ∧ Anchors δ g X τ := by
  obtain ⟨P, ok, ⟨τ, foot, anchor⟩, i, top⟩ := a
  have cap : P.W.Span τ := ⟨foot.toSection, anchor.toFace⟩
  obtain ⟨_, W, _, _, _, fw, wh, d, r⟩ := cap.exists_full
  obtain ⟨f, copy, m, _⟩ := fw.consume wh ok foot anchor.toFace d.symm r.symm

  -- The launch disk in X and W.
  have s := launch_span top.ok
  have sub := launch_subset (z := z)
  have start := mapsTo_iff_image_subset.mpr sub
  have cx := c.mono sub
  have land := top.maps.comp start
  have cw := (copy.comp top.copy (top.maps.mono_right sdiff_subset)).mono sub
  have wx := full.whole (s.copy cx) (maps.comp start)
  have ww := fw.whole (s.copy cw) (m.comp (land.mono_right sdiff_subset))
  have rim := s.toFace.copy_rim cx
  obtain ⟨e, emb, seam⟩ := full.terminal wx ww
    ((s.copy_data cw).trans (s.copy_data cx).symm)
    ((s.toFace.copy_rim cw).trans rim.symm)

  -- Transport anchor by the composite copy.
  have cpx := (emb.asCopy fw.toLocal full.toLocal subset_rfl).comp copy m
  have mpx := (emb.maps fw.toBasic).comp m
  have foots : MapsTo τ disk P.E := mapsTo_iff_image_subset.mpr foot.entry.subset
  have feet := foots.mono_right ok.entry
  have capcopy := cpx.mono feet.image_subset
  refine ⟨wx, rim.trans launch_rim, _, full.whole (cap.copy capcopy) (mpx.comp feet), ?_,
    anchor.copy cap.toSection capcopy⟩
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
  have he := cpx.injOn (feet hy) (land hx).1 (eq.trans (seam hx).symm)
  exact (land hx).2 (he ▸ foots hy)

end

/-! ## The common cut -/

open Camera Years

lemma level : 16 ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr (show (16 : ℕ∞) ≤ ⊤ from le_top)

lemma charges_congr {τ σ : cyl → Mat 3 3} {t : ℝ} (h : ∀ n, τ (t, n) = σ (t, n)) :
    charges τ t = charges σ t := by
  have : charge τ t = charge σ t := by unfold charge; simp only [h]
  unfold charges
  rw [this]

variable [Request] [Design]

section
open SmoothBranching.Extensions
variable [Moment] [Tempo]
variable {a : Setup} {z : Rep} {y : Alley}

/-- Identify stress along the rim of the launch port by the through copy. -/
lemma stress_entry [Canvas.API] [Wall.FGAPI] (h : y.Ok a z) (n : sph 2) :
    y.W.stress y.D (r0, n) =
      (Canvas.wall 1 z).stressIn (Canvas.edge 1) (r0, n) := by
  obtain ⟨f, bot⟩ := h.bottom
  obtain ⟨A, loc, subset, imm⟩ := bot.copy.restrict h.solution.isOpen
    (mapsTo_iff_image_subset.mpr (bot.entry ▸ h.ok.entry.trans h.subset))
  have ce : Continuous (Canvas.edge 1) := by
    exact (continuous_fst.div_const _).tx
      ((continuous_const (y := Real.pi / 2 / 1)).smul (continuous_subtype_val.comp continuous_snd))
  have rad := Canvas.API.edge_radius zero_lt_one
  have face (q : cyl) : (Launch.port z).W.Ω (Canvas.edge 1 q) = 0 := by
    change Canvas.factor _ _ / 1 = 0
    rw [Canvas.factor, rad, Real.cos_pi_div_two, zero_div]
  have ho : IsOpen (Canvas.edge 1 ⁻¹' A) := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    exact (tendsto_nhdsWithin_iff.mpr ⟨ce.tendsto q,
      Filter.Eventually.of_forall fun q => (face q).ge⟩)
      (loc.isOpen.mem _ hq)
  have edge := loc.isParam_of_continuousOn ho ce.continuousOn
    (fun q hq => ⟨hq, face q⟩) (fun q _ => Canvas.API.mark_edge zero_lt_one q)
  have here : (r0, n) ∈ Canvas.edge 1 ⁻¹' A :=
    subset ⟨by rw [Canvas.edge, tx_zero]; exact div_one _, by
      simpa only [one_mul] using (rad (r0, n)).le⟩
  exact (h.solution.stressIn_eq
    (imm.isParam loc.toBasic h.solution.toBasic edge) here).symm.trans
    (imm.stressIn_comp loc h.solution.toLocal level edge here)

lemma valid_of_displacement
    (h : y.Ok a z) {t : ℝ} {β : cyl → cyl} {u : cyl → ℝ} {b : V 4 → V 4}
    (pos : 0 < a.α) (hb : IsWarp β u) (d : Accord.Displacement (a.α * t) β b) :
    Exposure.Valid ⟨y.W.reverse.remark β, y.D, b⟩ a t where
  solution := (h.solution.reverse.remark hb).toLocal
  defining := h.defining
  extent := h.entire
  crude := h.crude
  past p hp := by
    apply (Lor.reverse_time ..).mpr
    rw [← tx_neg, neg_neg, neg_zero]
    exact h.time p hp
  close := h.close
  small := d.small
  smooth := d.smooth
  sphere := d.sphere
  marked q := by
    let p := cylMap q + b (cylMap q)
    let n : sph 2 := ⟨sp p, d.sphere q⟩
    let s := t - p 0 / a.α
    intro _ _ _ y₁
    change β (cylRev (y.W.mark y₁)) = q
    have mark : y.W.mark y₁ = (a.α * s, n) := h.marked s n
    have id : cylRev (a.α * s, n) = cylShift (-(a.α * t)) (p 0, n) := by
      refine Prod.ext ?_ rfl
      change -(a.α * (t - p 0 / a.α)) = p 0 + -(a.α * t)
      rw [mul_sub, mul_div_cancel₀ _ pos.ne', neg_sub]; rfl
    rw [mark, id]
    exact d.cancel q _ (tx_sp p)

omit [Tempo] in
lemma r0_pos : 0 < r0 := Real.rpow_pos_of_pos Moment.pos _

lemma Prepared.pos (p : Prepared a) : 0 < a.α :=
  lt_of_lt_of_le (by norm_num) p.rate.1

lemma launch_bounds (e : Desk) (p : Prepared e.a)
    (h : e.c.Success (d ^ Wave.Bb) e.a) : e.Ready := by
  have len := p.long
  have t0 := h.time.1
  have ht : 0 ≤ e.c.t := by linarith only [t0, len]
  have lo : fullT / 2 ≤ e.launch := by
    unfold Desk.launch Desk.center
    linarith only [mul_le_mul_of_nonneg_right p.rate.1 ht, t0, len, p.near]
  refine ⟨h, ⟨lo, ?_⟩, (by linarith only [len] : (20 : ℝ) ≤ fullT / 2).trans lo⟩
  unfold Desk.launch Desk.center
  linarith only [r0_pos, mul_le_mul_of_nonneg_right p.rate.2 ht, h.time.2, len]

lemma covers_of_alley [Canvas.API] [Wall.FGAPI] [Charge.API] [InitialAPI]
    {e : Desk} (p : Prepared e.a) (ready : e.Ready) (h : y.Ok e.a z) :
    e.Covers z := by
  intro g w β hβ
  obtain ⟨_, warp⟩ := hβ.warp
  obtain ⟨b, move⟩ := hβ.move
  let x : Exposure := ⟨y.W.reverse.remark β, y.D, b⟩
  have valid : x.Valid e.a e.c.t := valid_of_displacement h p.pos warp move
  obtain ⟨slice, through⟩ := ready.success.slice x valid
  have term : Direct.Terminal x.W y.K (e.data x) :=
    ⟨_, slice.span valid.solution, fun q hq => h.extent (through q hq).1, slice.mark, rfl⟩
  have seam : Seamed x z β := by
    obtain ⟨f, bot⟩ := h.bottom
    exact ⟨f, bot.copy.reverse.remark warp, mapsTo_iff_image_subset.mpr
      (bot.entry.subset.trans h.seam)⟩
  refine ⟨x, valid, ?_, seam, y.piece, h.ok, h.bottom, term⟩
  have lower : r0 ≤ e.center - 2 := by
    have := ready.long
    unfold Desk.launch at this
    linarith only [this]
  have room (q : cyl) (h0 : r0 ≤ q.1) (h1 : q.1 ≤ e.center + 2) : q ∈ y.W.dom y.D :=
    h.cover q ⟨h0, h1.trans (add_le_add
      (mul_le_mul_of_nonneg_left ready.success.time.2 p.pos.le) (by norm_num))⟩
  have cover (q : cyl) (hq : |q.1 - e.center| ≤ 2) : q ∈ y.W.dom y.D := by
    obtain ⟨l, u⟩ := abs_le.mp hq
    exact room q (lower.trans (by linarith only [l])) (by linarith only [u])
  have old : charges (y.W.stress y.D) e.center = tally z := by
    refine Eq.trans ?_ (charges_congr (stress_entry h))
    symm
    apply Charge.API.conserve
      (h.solution.isStress (r := 1) level ((by norm_num : (1 : ℕ∞ω) + 3 ≤ 16).trans level)) le_rfl
    rw [uIcc_of_le (lower.trans (sub_le_self _ (by norm_num)))]
    exact fun q hq => room q hq.1 (hq.2.trans (le_add_of_nonneg_right (by norm_num)))
  rw [← old, ← hβ.exact_charge h.solution cover]
  exact slice.charges (h.solution.reverse.remark warp)

end

lemma Bb_ge : 1 ≤ Wave.Bb := by
  have lower (q : ℚ) (hq : Slot.Coarse q) : 1 ≤ (c q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le
      (Request.pos.trans (Slot.lt_step _)) (Design.spaced.start hq))
  rw [Wave.Bb, Wave.p₀, one_div, div_inv_eq_mul]
  exact one_le_mul_of_one_le_of_one_le (lower _ (by decide)) (lower _ (by decide))

public theorem makeCut [Scene] [Pace] [Dial] [Fleet] [Vessel] [Launch.Decks]
    [Canvas.API] [Wall.FGAPI] [Charge.API] [InitialAPI]
    [Camera.API] [PassageAPI] : CutAPI where
  desk := by
    obtain ⟨a, p, go⟩ := PassageAPI.setup
    have : Ev (∃ c : Cut, c.Success (d ^ Wave.Bb) a) := by
      filter_upwards [Camera.API.choose _ Bb_ge, p] with i hi hp using hi _ hp.input
    obtain ⟨c, hc⟩ := ev_exists.mp this
    let e : Hy Desk := ⟨a, c⟩
    have ready : Ev e.Ready := by
      filter_upwards [p, hc] with i hp hi using launch_bounds e hp hi
    refine ⟨e, ready, ?_⟩
    intro _ _ _ _ _ _ endshot
    filter_upwards [go endshot, p, ready] with i alley hp hr
    obtain ⟨_, h⟩ := alley
    exact covers_of_alley hp hr h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sky.makeCut

/-! ## Reference and charge-matched returns -/

open scoped Topology

omit [Request] [Design] in
lemma local_stress {M : Mfd 4} {W X : Wall M} {f : cyl → M} {q : cyl}
    (h : W.h.mat =ᶠ[𝓝 (f q)] X.h.mat) (he : W.Ω = X.Ω) :
    W.stressIn f q = X.stressIn f q := by
  have eqn := M.inChart_congr h (M.mem (f q))
  have hn : W.normal (f q) = X.normal (f q) := by
    unfold Wall.normal Mfd.gradUp Coord.gradUp
    rw [he, eqn.eq_of_nhds]
  have weyl {g g' : Rep} {x} (eqn : g =ᶠ[𝓝 x] g') :
      Coord.weyl g x = Coord.weyl g' x := by
    unfold Coord.weyl Coord.schouten
    rw [Coord.riemann_congr eqn, Coord.scalar_congr eqn, Coord.ricci_congr eqn, eqn.eq_of_nhds]
  have hr : W.rWeyl (f q) = X.rWeyl (f q) := by
    unfold Wall.rWeyl Mfd.weyl
    have ee := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      (eqn.eventuallyEq_nhds.mono (fun _ => weyl))
    rw [he, hn, weyl eqn, ee]
  unfold Wall.stressIn Wall.scale Lor.first Mfd.pullback
  rw [h.eq_of_nhds]
  unfold Wall.stress0
  rw [hn, hr]

open Align Charge Launch

abbrev Pulsing [Moment] (z : Rep) := ∀ j ≤ Request.k, Pulse j m r0 z

section

lemma desk_universe [Moment] [Tempo] [Wall.FullAPI] {e : Desk} (ready : e.Ready)
    {y : Exposure} (valid : y.Valid e.a e.c.t) :
    ∃ X : Universe, X.MG ∧ X.data = e.data y := by
  have s := (ready.success.slice y valid).1
  obtain ⟨_, _, _, _, _, full, wh, data, rim⟩ := (s.span valid.solution).exists_full
  have slice := wh.span.slice wh.maps (fun p => (congrFun rim p).trans (s.rim p))
  exact ⟨⟨_, _, _, _⟩, full.mg slice, data⟩

/-- Install launch and cap in the greatest development at the cut. -/
lemma capped [SurfaceAPI] [Piece.ConsumeAPI] [Wall.FullAPI] [Canvas.API] [Moment] [Tempo]
    {δ : ℝ} {g z : Rep} (pulse : Pulsing z) (a : Arcs δ g z)
    {e : Desk} (ready : e.Ready)
    {y : Exposure} (valid : y.Valid e.a e.c.t) (seam : Seamed y z (cylShift e.center))
    {X : Universe} (mg : X.MG) (data : X.data = e.data y) :
    Capped δ g (e.c.scale y X e.launch) := by
  let R := e.c.scale y X e.launch
  have center : R.T + r0 = e.center := sub_add_cancel _ _
  rw [← center] at seam
  obtain ⟨d, hd, ⟨D, slab, th, good, G, emb, base⟩, crude, b, band, place⟩ :=
    ready.success.lens y X valid mg data
  obtain ⟨f, copy, toBand⟩ := seam
  have sub : {p ∈ tube | |p 0 - R.T| ≤ d} ⊆ earlySlab (R.T + d) := by
    have len : 20 ≤ R.T := ready.long
    have pos : Scale.tol Request.k ≤ 1 := by
      unfold Scale.tol
      exact inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) Request.k])
    intro p hp
    obtain ⟨hl, hr⟩ := abs_le.mp hp.2
    exact ⟨hp.1, by linarith only [hl, len, hd.2.trans pos], by linarith only [hr]⟩

  -- The port goes through the seam band into the comparison gauge.
  have inside := place.comp toBand
  obtain ⟨U, loc, through, launch⟩ := (band.comp copy toBand).restrict good.isOpen
    (inside.mono_right (sub.trans slab))
  have deck : R.Decked Request.k (G ∘ (b ∘ f) ∘ horizontal r0) :=
    ⟨d, hd, crude, D, slab, th, good, G, emb, base, _, _, pulse, U, _,
      loc, launch_subset.trans through, launch, inside.mono_left launch_subset, rfl⟩

  -- Install in the launch marking; turn both disks back.
  have both := emb.comp launch loc.toBasic
  have warp := isWarp_cylShift (R.T + r0)
  have inX := (both.asCopy loc mg.toLocal through).reverse.remark warp
  rw [twice] at inX
  obtain ⟨wh, rim, τ, wh', disj, anchor⟩ :=
    a.install (mg.full.reverse.remark warp) inX ((both.maps loc.toBasic).mono_left through)
  have back {σ} (w : (X.W.reverse.remark (cylShift (R.T + r0))).Whole X.U σ) :
      X.W.Whole X.U σ := by
    have s := w.span.reverse.remark warp
    rw [twice] at s
    exact mg.full.whole s w.maps
  refine ⟨_, τ, deck, back wh, ?_, back wh', disj, anchor⟩
  change X.W.rim ((G ∘ (b ∘ f)) ∘ horizontal r0) = Prod.mk R.T
  rw [← twice X.W (R.T + r0)]
  funext θ
  change cylShift _ (cylRev ((X.W.reverse.remark _).rim _ θ)) = _
  rw [rim]
  exact Prod.ext (show -r0 + (R.T + r0) = R.T by abel) rfl

end

variable [Scene] [Arenas]

section
variable [Pace]

/-- Outcomes of reference construction at this stage, including support for returns. -/
structure Victory [UIdx] (g : Motion) (e : Desk) (R : Scale) : Prop where
  good : R.Good Request.k
  formed : Formed R.ref
  beacon : R.Beacon Request.k
  time : R.m = m ∧ 20 ≤ R.T
  center : R.T + r0 = e.center
  tally : R.ref.data.charges = g.flip e.center (Sky.tally arena.cap)
  zone : ∀ y : Exposure, y.Valid e.a e.c.t → R.Zone Request.k (e.data y)

variable [Dial] [Fleet] [Vessel] [Decks]

def readsAll (e : Hy Desk) : Prop :=
  ∀ [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Primed],
    Ev (Years.control.1 = 1) → Ev (e.Covers (Launch.launch Years.control))

lemma find_reference [Reversal] [DeckEnd] [Flotilla] [DeckRef] [PulseAPI]
    [Exit.FlotillaAnchor] [Canvas.API]
    {e : Hy Desk} (read : readsAll e) :
    Ev (∃ z, (Pulsing z ∧ Arcs Arenas.δ arena.cap z) ∧
      tally z = tally arena.cap ∧ e.Covers z) := by
  let : Voyage := ⟨flagship⟩
  obtain ⟨_, _, _, _, _, endshot⟩ := reverseFlag (show target = flagship from rfl)
  filter_upwards [endshot, read endshot.left, GoodShot.course, DeckEnd.wall,
    DeckRef.match_pulse rfl, Exit.FlotillaAnchor.arcs, PulseAPI.pulse]
    with i he cover course wall flag arcs pulse
  have off := amp_eq_zero.mpr ⟨he.2.1, congrArg Prod.fst he.2.2⟩
  refine ⟨_, ?_, ?_, cover⟩
  · rw [flag _ course.1 he.1 off]
    have h := course.1.2
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
    exact ⟨pulse _ h.2.1, arcs _ h.2.1⟩
  refine charges_congr (fun n => local_stress ?_ rfl)
  have hr := Canvas.API.edge_radius zero_lt_one (r0, n)
  rw [one_mul] at hr
  refine wall _ course.1 he.1 off _ ⟨?_, hr.le⟩ hr
  rw [Canvas.edge, tx_zero, div_one, sub_self, abs_zero]
  exact mul_nonneg (by norm_num) r2_pos.le

lemma win [Reversal] [DeckEnd] [Flotilla] [DeckRef] [Exit.FlotillaAnchor] [Canvas.API]
    [Accord.API] [Soft.Point] [Piece.ConsumeAPI] [Wall.FullAPI] [SurfaceAPI] [PulseAPI] [ZoneAPI]
    {g : Motion} {r : ℝ} (hg : g.Valid r)
    {e : Hy Desk} (read : readsAll e) (ready : Ev e.Ready) :
    Ev (∃ R, Victory g e R) := by
  have hw : Ev (Accord.Small 0) := Ev.of_forall (by
    intro _
    rw [Accord.Small, norm_zero]
    exact div_nonneg m_pos.le (pow_nonneg M_pos.le _))
  obtain ⟨_, beta, _⟩ := Accord.API.warp hg e.center 0 hw
  filter_upwards [ready, find_reference read, beta, ZoneAPI.formation, Soft.Point.energy]
    with i hr hex hb zone energy
  obtain ⟨z, ⟨pulse, arcs⟩, val, cover⟩ := hex
  obtain ⟨y, valid, cost, seam, _⟩ := cover _ _ _ hb
  rw [hb.shift rfl] at seam
  obtain ⟨X, mg, data⟩ := desk_universe hr valid
  have tally : X.data.charges = g.flip e.center (tally arena.cap) := by
    rw [data, cost, hg.act_zero, val]
  obtain ⟨good, sync⟩ := hr.success.sync y X e.launch valid mg data hr.time (by
    rw [tally, hg.flip_time]
    exact energy)
  obtain ⟨formed, beacon⟩ := zone _ good (capped pulse arcs hr valid seam mg data)
  exact ⟨_, good, formed, beacon, ⟨rfl, hr.long⟩, sub_add_cancel _ _, tally, sync⟩

/-- Put charge equations into the degree argument and read at the resulting shot. -/
lemma tuned [DeckAD] [QCont] [Soft.Point] [Reversal] [Accord.API]
    {g : Motion} {r : ℝ} (hg : g.Valid r) {e : Hy Desk} (read : readsAll e)
    {z : Hy Rep} (hz : Spark arena.seed arena.fill z) :
    ∃ (w : Hy Knob) (y : Hy Rep), EqualClose arena.seed y ∧ Ev (
      Accord.Small w ∧ e.Covers (overcoat y z) ∧
      g.act w (tally (overcoat y z)) = tally arena.cap) := by
  obtain ⟨_, ad, update⟩ := DeckAD.ad hz
  obtain ⟨ε, pos, corr⟩ := Accord.API.tune hg
  have rows : Ev (∃ row : Knobs → Extra,
      (ContinuousOn row knobBox ∧ ∀ k ∈ knobBox, ‖row k - k.2.2‖ < 1) ∧
      ∀ k ∈ knobBox, row k = 0 → ∃ w, Accord.Small w ∧
      g.act w (tally (launch (1, k))) = tally arena.cap) := by
    filter_upwards [Soft.Point.responsive ad ε pos, corr, QCont.cont] with i hr h hc
    obtain ⟨_, small, responsive⟩ := hr
    have pick : Continuous (fun k : Knobs => ((1 : ℝ), k)) :=
      continuous_const.prodMk continuous_id
    obtain ⟨_, cont, close, hits⟩ := h _ small _ _ responsive
      (hc.comp pick.continuousOn (fun _ hk => ⟨right_mem_Icc.mpr zero_le_one, hk⟩))
    exact ⟨_, ⟨cont, close⟩, hits⟩
  obtain ⟨row, prop⟩ := ev_exists.mp rows
  obtain ⟨_, _, _, _, _, endshot⟩ := reverseAD ad row prop.left
  have mem : Ev (Years.control ∈ controlSet) := GoodShot.course.left
  obtain ⟨y, close, eqn⟩ := update Years.control (mem.and endshot.left)
  have : Ev (∃ w, Accord.Small w ∧ e.Covers (overcoat y z) ∧
      g.act w (tally (overcoat y z)) = tally arena.cap) := by
    filter_upwards [prop.right, endshot, mem, read endshot.left, eqn]
      with i hits he hm cover hc
    obtain ⟨_, hw, val⟩ := hits _ hm.2 he.2.2
    rw [← hc]
    refine ⟨_, hw, cover, ?_⟩
    rw [← he.1] at val
    exact val
  obtain ⟨_, hp⟩ := ev_exists.mp this
  exact ⟨_, _, close, hp⟩

public class Noon : Prop where
  midday : ∃ _clock : ScaleClock, SkyAPI ∧ BeaconAPI ∧ CoreScaleAPI ∧ ReturnAPI

public theorem makeNoon [DeckAD] [QCont] [DeckEnd] [Flotilla] [DeckRef]
    [Canvas.API] [Exit.FlotillaAnchor] [Accord.API] [Charge.API]
    [Soft.Point] [Reversal] [Piece.ConsumeAPI] [Wall.FullAPI] [SurfaceAPI]
    [PulseAPI] [ZoneAPI] [CutAPI] : Noon where
  midday := by
    obtain ⟨e, ready, read⟩ := CutAPI.desk
    obtain ⟨g, _, hg⟩ := Charge.API.motion
    obtain ⟨R, victor⟩ := ev_exists.mp (win hg read ready)
    let clock : ScaleClock := ⟨R⟩
    refine ⟨clock, ⟨victor.mono fun hv => ⟨hv.good, hv.formed⟩⟩,
      ⟨victor.mono fun hv => hv.beacon⟩, ⟨victor.mono fun hv => hv.time⟩, ⟨?_⟩⟩
    intro z hz
    obtain ⟨w, y, close, hit⟩ := tuned hg read hz
    obtain ⟨β, warp, tiny⟩ := Accord.API.warp hg e.center w hit.left
    have ha : Layer.Adjusted (R.T + r0) β := by
      refine ⟨warp.mono fun hb => hb.warp, fun q _ j => ?_⟩
      have ok : Layer.MP.ok (M⁻¹ ^ 4) := by
        refine ⟨4, .const _, Ev.of_forall ?_⟩
        intro _
        have hm := (inv_pos.mpr M_pos).le
        rw [abs_of_nonneg (pow_nonneg hm _), Real.rpow_ofNat]
        exact pow_le_pow_left₀ hm (le_max_right ..) _
      refine Budget.of_at _ ok ?_
      filter_upwards [tiny j, victor] with i hj v
      rw [v.center, abs_of_nonneg (jnorm_nonneg ..), abs_of_pos m_pos,
        inv_pow, ← div_eq_inv_mul]
      exact hj q
    refine ⟨y, β, close, ha, ?_⟩
    filter_upwards [hit, warp, victor] with i hi hb v
    obtain ⟨x, valid, cost, _, _, ok, bot, term⟩ := hi.2.1 _ _ _ hb
    rw [hi.2.2] at cost
    exact ⟨_, ok, bot, _, term, cost.trans v.tally.symm, v.zone x valid⟩

end

variable [Noon]

@[instance_reducible, expose]
public def makeClock : ScaleClock := Noon.midday.choose

public theorem makeSky : @SkyAPI _ makeClock :=
  Noon.midday.choose_spec.1

public theorem makeBeacon : @BeaconAPI _ makeClock :=
  Noon.midday.choose_spec.2.1

public theorem makeCore : @CoreScaleAPI _ _ _ makeClock :=
  Noon.midday.choose_spec.2.2.1

public theorem makeReturn : @ReturnAPI _ _ _ _ makeClock :=
  Noon.midday.choose_spec.2.2.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Sky.makeBeacon
  SmoothBranching.ADS.Sky.makeNoon SmoothBranching.ADS.Sky.makeClock
  SmoothBranching.ADS.Sky.makeSky SmoothBranching.ADS.Sky.makeCore SmoothBranching.ADS.Sky.makeReturn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky
