module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Send
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Return
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.ArenaSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Advance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchFloating

/-!
# Receipts for propagation and return

ADd–ADj2, ADl. We compose the compact pieces.

* To the past we propagate the quiet pulse. Reach launch with
  the option to update far away; complete by a charge-matched piece
  after such an update. This sets a desk.
* Each ready desk gives both exterior and timing. For the common
  offsets take those of *any* ready desk, if there are any.
* At a ready desk we can send any trial out through reflection,
  either orientation; the timing doesn't depend on the window.
  A pulse chart persists, and rays or sheet pass through to the wall.

Dosing: in smooth modes all propagation pieces are smooth, even
though we ask finite-order waveform questions. A fold also admits
propagation and testing at a specified finite order given a sufficiently
large finite order of regularity on input (see `bill`; a fixed function).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Flight

set_option autoImplicit false

noncomputable section

section

open Set Filter Ultra ADS.Tangent Exit Align ScaleClock Sky
open scoped ContDiff Real Matrix.Norms.Elementwise

/-! ## Bill -/

def exit (k : ℕ) : ℕ := Trek.cost (Layer.cost k)

lemma le_leg (k : ℕ) : k + 100 ≤ Layer.cost k := by
  unfold Layer.cost
  norm_num
  omega

lemma leg_le_exit (k : ℕ) : Layer.cost k ≤ exit k :=
  Nat.le_add_right _ _

@[expose, instance_reducible]
public def bill : SendBill where
  bill k := toll (Trek.cost (Layer.cost k))

attribute [local instance] bill

lemma le_bill (k : ℕ) : Layer.cost k + 100 ≤ SendBill.bill k := by
  change _ ≤ toll (Trek.cost (Layer.cost k))
  unfold toll Trek.cost
  norm_num
  omega

lemma order_mono (m : Mode) {k l : ℕ} (h : k ≤ l) : m.order k ≤ m.order l := by
  unfold Mode.order
  split
  · exact le_rfl
  · exact_mod_cast h

lemma order_ge (m : Mode) {k : ℕ} (h : 30 ≤ k) : 30 ≤ m.order k := by
  unfold Mode.order
  split
  · decide
  · exact_mod_cast h

lemma only_finite (k : ℕ) : (k : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)

/-! ## Window calibration -/

def win (T : Trial) (b : Band) : Layer.Window :=
  ⟨b.hi, b.gap, b.early, T.b.news⟩

lemma nz {x : V 3} (h : rad x = 1) : x ≠ 0 := by
  rintro rfl
  rw [rad_zero] at h
  exact zero_ne_one h

lemma win_ok_aux {T : Trial} {b : Band} (ha : Aims T b)
    {k : ℕ} {l : ℕ∞ω} (hl : k ≤ l) (hc : T.b.Calibration l)
    (hr : ∀ x, x ≠ 0 → ∀ u ∈ Icc T.b.early (b.hi x + b.gap), T.b.Runs u x) :
    (win T b).Ok k := by
  have run (x) (hx : rad x = 1) (u) (hu : u ≤ b.hi x + b.gap) :
      u < T.b.early ∨ T.b.Runs u x :=
    (lt_or_ge u _).imp_right fun h => hr x (nz hx) u ⟨h, hu⟩
  refine ⟨ha.ok.pos, fun x hx => (ha.ok.cd x (nz hx)).of_le (by decide), ?_, ?_, ?_, ?_⟩
  · intro x hx
    change b.early ≤ b.hi x
    linarith only [ha.ok.before x (nz hx)]
  · exact fun x hx u hu => (hc.regularity (nz hx) (run x hx u hu)).2.of_le hl
  · intro x hx u hu
    obtain ⟨hs, ht, hm⟩ := hc.news_stf (nz hx) (run x hx u hu)
    exact ⟨hs, hm, ht⟩
  · intro x hx u hu
    exact hc.news_zero (nz hx) (hu.trans (show b.early ≤ T.b.early by linarith only [ha.early]))

lemma win_ok_bounded {T : Trial} {b : Band} (ha : Aims T b)
    {k : ℕ} {l : ℕ∞ω} (hl : k ≤ l) (hc : T.b.WindowCalibration l)
    (ht : T.mode ≠ .quiet) : (win T b).Ok k := by
  apply win_ok_aux ha hl hc.toCalibration
  intro x hx u hu
  exact (hc.runs_iff hx).mpr ⟨hu.1, hu.2.trans (by linarith only [ha.final ht x hx, ha.ok.pos])⟩

section

variable [Box.NewsAPI] {T : Trial} {b : Band} {k q : ℕ}

lemma calibrated (hv : T.Valid q) (hq : k + 100 ≤ q) (ht : T.mode = .fold) :
    T.b.FoldCalibration k :=
  Box.NewsAPI.fold_calibration (hv.fold ht) (by exact_mod_cast hq) (only_finite k).le

lemma win_ok (ha : Aims T b) (hv : T.Valid q) (hq : k + 100 ≤ q) :
    (win T b).Ok k := by
  cases ht : T.mode with
  | quiet =>
    have hc := Box.NewsAPI.past_calibration (hv.past ht)
    exact win_ok_aux ha (only_finite k).le hc.toCalibration fun _ hx _ hu => hc.runs hx hu.1
  | future =>
    exact win_ok_bounded ha (only_finite k).le (Box.NewsAPI.window_calibration (hv.future ht))
      (by rw [ht]; decide)
  | fold =>
    exact win_ok_bounded ha le_rfl (calibrated hv hq ht).toWindowCalibration (by rw [ht]; decide)

end

/-! ## Pasting for a receipt -/

lemma copy_final {P : Layer.Passage} {Q : Piece} {k f β z}
    (hc : P.piece.W.Copy Q.W k P.piece.K f) (hw : IsWarp β z) (p : Pol) :
    (P.finalWall p β).Copy (finish Q.W p β) k P.K f := by
  cases p with
  | past => exact hc.reverse.remark hw
  | future => exact hc.remark hw

open Ray
variable [Request] [Design]

section
variable [Moment]

lemma restrict_top {Q : Piece} {k f g U V}
    (h : Q.Top k (Layer.port g U) f)
    (ok : (Layer.port g V).Ok k) (hs : V ⊆ U) :
    Q.Top k (Layer.port g V) f :=
  ⟨ok, h.copy.mono hs, h.maps.mono_left hs, fun _ hx => h.below _ (hs hx)⟩

def Shows (T : Trial) (k j : ℕ) (d : Desk) (P : Layer.Passage) : Prop :=
  let W := P.finalWall T.mode.pol d.β
  ∀ q ∈ T.target, Pulse (W.dom P.K) (W.stress P.U) m T.mode.pol (d.o T.mode.pol)
    (radiation T.b.news) k (tol j) q

/-- Rays from exit to wall, with seam statements. -/
def Lights (T : Trial) (d : Desk) (b : Band) (c : Cabin) (C : ℝ) (S : Trek.Segment)
    (P : Layer.Passage) : Prop :=
  T.mode = .quiet →
    let X := cap T.b.catchBound C
    let Y := cap (T.b.catchBound + 1) (C + 1)
    OnSeam (2 * c.R) 1 X (c.port b (orient T.mode.pol d.y)).S ∧
    Across S.wall S.K (Trek.tag ∘ seam (2 * c.R) 1) X (seam (2 * r0) m) Y ∧
    OnSeam (2 * r0) m Y P.E ∧
    Shine P.W P.K (seam (2 * r0) m) Y
      (strip (d.β ∘ cylRev) (d.o .past) m (T.b.catchBound + 2))

/-- Sheet from exit to wall, with seam statements. -/
def Last (T : Trial) (k j : ℕ) (d : Desk) (b : Band) (c : Cabin) (cut : sph 2 → ℝ)
    (S : Trek.Segment) (P : Layer.Passage) : Prop :=
  T.mode = .fold → ∃ cut' δ : sph 2 → ℝ,
    OnCut (2 * c.R) 1 cut (c.port b (orient T.mode.pol d.y)).S ∧
    Sail S.wall S.K k (Trek.tag ∘ seam (2 * c.R) 1) cut (seam (2 * r0) m) cut' ∧
    OnCut (2 * r0) m cut' P.E ∧
    Land P.W P.K k (seam (2 * r0) m) cut' d.β δ ∧
    Cd (sph 2) line k δ ∧
    ClockClose k (tol j) (moving m (d.o .future) δ) (fun θ => T.b.last θ.val)

lemma receipt [EntryAPI] [Piece.BasicAPI] [Piece.PasteAPI] [Ray.API]
    {T : Trial} {k j : ℕ} {d : Desk} {s b c C cut e f} {S : Trek.Segment} {P : Layer.Passage}
    {w : Layer.Window}
    (hk : 30 ≤ k) (hw : ∃ z, IsWarp d.β z)
    (ha : Arrival (exit k) T s (orient T.mode.pol d.y) b c C cut e f)
    (hs : S.Ok (T.mode.order (Layer.cost k)) (c.port b (orient T.mode.pol d.y))
      (Layer.port S.g (w.seam w.gap)))
    (hp : P.Good (T.mode.order k) T.mode.pol d.β w S.g)
    (hpulse : Shows T k j d P)
    (hl : Lights T d b c C S P)
    (hf : Last T k j d b c cut S P) :
    ∃ e', Receipt T k j s d e' := by
  have lo := order_ge T.mode hk
  have two : 2 ≤ T.mode.order k := (show (2 : ℕ∞ω) ≤ 30 by decide).trans lo
  have kl : k ≤ Layer.cost k := (Nat.le_add_right ..).trans (le_leg k)
  have ke := kl.trans (leg_le_exit k)
  have kl' := order_mono T.mode kl
  have ke' := order_mono T.mode ke
  have lands := EntryAPI.mono ha.lands lo ke'
  obtain ⟨Q, a, g, glue⟩ := lands.ok.ok.paste (hs.piece_ok.of_le kl' lo)
    (ha.top.of_le ke' two) (hs.bottom.of_le kl' two)
  have top := restrict_top (glue.liftTop (hs.top_mark.of_le kl' two))
    hp.bottom.ok hp.within
  obtain ⟨F, a', g', glue'⟩ := glue.ok.paste hp.ok top hp.bottom
  refine ⟨_, EntryAPI.paste (EntryAPI.paste lands glue) glue', ?_, ?_, ?_⟩
  · obtain ⟨_, hw⟩ := hw
    refine ⟨_, _, _, _, hp.finalGood, hp.subset, hp.ok.compact, copy_final glue'.right hw _, ?_,
      hpulse⟩
    change MapsTo g' P.piece.K F.K
    rw [glue'.core]
    exact fun _ hx => Or.inr (mem_image_of_mem _ hx)
  · intro ht
    obtain ⟨hx, hr, hy, hz⟩ := hl ht
    have feed := glue.feed (ha.rays ht) hr hx
    exact glue'.lit feed hz hy
  · intro ht
    obtain ⟨_, _, hx, hr, hy, hz, hc, hδ⟩ := hf ht
    have eq : T.mode.order k = k := by rw [ht]; rfl
    rw [eq] at glue glue'
    have sail := glue.sail ((ha.sheet ht).of_le (by exact_mod_cast ke)) hr hx (only_finite k).ne
    exact ⟨_, glue'.land sail hz hy (only_finite k).ne, hc, hδ⟩

end

/-! ## Reading the report -/

variable [Scene]

section
variable [Layer.Clocks] {T : Trial} {k : ℕ} {d : Hy Desk} {b : Band} {B : Hy Rep}
  {P : Hy Layer.Passage} {S : Hy Trek.Segment}

lemma shows (ha : Aims T b) (hc : IsCompact T.target)
    (hr : Layer.Report T.mode.smooth k T.mode.pol d.β (win T b) B S.g P)
    (ho : Ev (d.o T.mode.pol = Layer.offset T.mode.pol B d.β))
    (j : ℕ) : Ev (Shows T k j d P) := by
  obtain ⟨t, ht⟩ := hc.bddBelow_image continuous_fst.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  have hlo : -((max n j : ℕ) : ℝ) ≤ t := neg_le.mpr
    (hn.le.trans (by exact_mod_cast le_max_left n j))
  filter_upwards [hr.pulse (max n j), ho] with i hp hi
  intro q hq
  rw [hi]
  exact (hp q (hlo.trans (ht (mem_image_of_mem _ hq))) (ha.target q hq)).mono le_rfl
    (tol_strictAnti.antitone (le_max_right n j))

variable {c : Hy Cabin}
  (ha : Aims T b)
  (hm : Trek.Markers (Layer.cost k) b c (orient T.mode.pol d.y) S)
  (hr : Layer.Rays k T.mode.pol d.β (win T b) B P)
  (ho : Ev (d.o T.mode.pol = Layer.offset T.mode.pol B d.β))

include ha hm hr ho

lemma lights (C : ℝ) : Ev (Lights T d b c C S P) := by
  by_cases ht : T.mode = .quiet
  · have hp : T.mode.pol = .past := by rw [ht]; rfl
    have hi (θ : sph 2) : T.b.catchBound + 1 ≤ b.hi θ.1 := by
      linarith only [ha.catchHi ht θ.1 (sph.incl_ne_zero θ)]
    have h₁ := hm.stamps T.b.catchBound C (by linarith only [ha.low ht])
      (fun θ => by linarith only [hi θ])
    have h₂ := hr.past hp (T.b.catchBound + 1) (C + 1) hi
    filter_upwards [h₁, h₂, ho] with i hx hy he
    refine fun _ => ⟨hx.1, hx.2, hy.2, ?_⟩
    rw [← hp, he, show T.b.catchBound + 2 = T.b.catchBound + 1 + 1 by ring]
    exact hy.1
  · exact Eventually.of_forall fun _ ht' => (ht ht').elim

lemma last [Box.NewsAPI] {cut : Hy (sph 2 → ℝ)} {q : ℕ}
    (hv : T.Valid q) (hq : Layer.cost k + 100 ≤ q)
    (hc : T.mode = .fold → CutTends (exit k) cut (fun θ => T.b.last θ.val))
    (j : ℕ) : Ev (Last T k j d b c cut S P) := by
  by_cases ht : T.mode = .fold
  · have hp : T.mode.pol = .future := by rw [ht]; rfl
    have hi (θ : sph 2) :
        b.early + 1 < T.b.last θ.1 ∧ T.b.last θ.1 < b.hi θ.1 := by
      have nz : θ.1 ≠ 0 := sph.incl_ne_zero θ
      constructor
      · linarith only [ha.early, ((calibrated hv hq ht).last_between nz).1]
      · linarith only [ha.last ht θ.1 nz, ha.ok.pos]
    obtain ⟨cut', hcut, h₁⟩ := hm.cut _ _ hi (hc ht)
    have hl := le_leg k
    have h₂ := hr.future hp _ cut' (fun θ => (hi θ).2) (hcut.of_le (by omega)) j
    filter_upwards [h₁, h₂, ho] with i hx hy he
    obtain ⟨_, hc, hf, hl', hy⟩ := hy
    have le : k ≤ Layer.cost k := by omega
    refine fun _ => ⟨_, _, hx.1, hx.2.of_le (by exact_mod_cast le), hy, hl', hc, ?_⟩
    rwa [← hp, he]
  · exact Eventually.of_forall fun _ ht' => (ht ht').elim

end

/-! ## Old exterior -/

variable [Arenas]

lemma oriented (p : Pol) :
    (fun [UIdx] => orient p arena.seed) = (fun [UIdx] => arena.ext (.seed p)) := by
  cases p <;> rfl

lemma initial [ArenaAPI] : Ev (∀ x : V 3, 20000 < rad x → rad x < wr →
    Canvas.Valid 1 ∞ arena.seed (m • tx 0 x)) := by
  filter_upwards [ArenaAPI.valid (.seed .past)] with i h
  intro x hx hw
  apply h
  · constructor
    · rw [Pi.smul_apply, tx_zero, smul_zero, abs_zero]
      exact mul_nonneg (by norm_num) r0_pos.le
    · rw [sp_smul, sp_tx, rad_smul, abs_of_pos m_pos, mul_comm]
      exact ((lt_div_iff₀ m_pos).mp hw).le
  · rw [sp_smul, sp_tx, rad_smul, abs_of_pos m_pos]
    exact mul_le_mul_of_nonneg_left (show 12000 ≤ rad x by linarith only [hx]) m_pos.le

/-! ## Ready desk -/

variable [Trek.Skies] [Layer.Clocks] [ScaleClock]

public def sky (p : Pol) (y : Hy Rep) : Hy Rep := Trek.sky p (orient p y)

public structure Ready (d : Hy Desk) : Prop where
  close : Launch.EqualClose arena.seed d.y
  adj : Layer.Adjusted (R.T + r0) d.β
  off (p : Pol) : Ev (d.o p = Layer.offset p (sky p d.y) d.β)

def desk (y : Hy Rep) (β : Hy (cyl → cyl)) : Hy Desk :=
  ⟨y, β, fun p => Layer.offset p (sky p y) β⟩

local instance : Nonempty (Hy Desk) :=
  ⟨⟨0, id, 0⟩⟩

public def defaultDesk : Hy Desk :=
  @Classical.epsilon (Hy Desk) _ Ready

@[expose, instance_reducible]
public def setDesk : SetDesk where
  old := arena.seed
  ready := Ready

@[expose, instance_reducible]
public def sweep : SweepTime where
  O := defaultDesk.o

lemma default_ready {d : Hy Desk} (h : Ready d) : Ready defaultDesk :=
  Classical.epsilon_spec (show ∃ d : Hy Desk, Ready d from ⟨d, h⟩)

lemma Ready.center [Layer.ClockAPI] {d : Hy Desk} (h : Ready d) (k : ℕ) :
    Ev (∀ θ, |(d.β (0, θ)).1 - R.T| < tol k) := by
  filter_upwards [Layer.ClockAPI.center h.adj k] with i hi
  rwa [add_sub_cancel_right] at hi

section
variable [Canvas.API] {d : Hy Desk}

lemma Ready.updated (h : Ready d) (p : Pol) :
    Launch.EqualClose (arena.ext (.seed p)) (orient p d.y) := by
  cases p with
  | past => exact h.close
  | future => exact h.close.rev

variable [Trek.SkiesAPI]

lemma Ready.overhead (h : Ready d) (p : Pol) :
    Layer.Ahead (sky p d.y) ∧ Ev (Trek.Fits (orient p d.y) (sky p d.y)) :=
  Trek.SkiesAPI.sky_ok p _ (h.updated p)

variable [Layer.ClockAPI]

lemma Ready.smooth (h : Ready d) : Ev (∀ p, Cd (sph 2) line ∞ (d.o p)) := by
  refine eventually_all.mpr fun p => ?_
  filter_upwards [h.off p, Layer.ClockAPI.smooth p (h.overhead p).1 h.adj] with i hi hs
  rwa [hi]

lemma Ready.fits [CoreScaleAPI] (h : Ready d) (k : ℕ) :
    Ev (Fits R defaultDesk.o d.o k) := by
  have h' := default_ready h
  have sync : Ev (∀ p, ClockClose k (shiftTol R.m k) (d.o p) (defaultDesk.o p)) := by
    refine eventually_all.mpr fun p => ?_
    have twins := Trek.SkiesAPI.twins p _ _ (h.updated p) (h'.updated p)
    filter_upwards [h.off p, h'.off p, CoreScaleAPI.timing,
      Layer.ClockAPI.sync p (h.overhead p).1 h.adj (h'.overhead p).1 h'.adj twins k]
      with i hi hi' hm hs
    rwa [hi, hi', hm.1]
  have timing : Ev (∀ p, ClockClose k (tol k) (d.o p) (fun _ => R.T + p.sign * (π / 2))) := by
    refine eventually_all.mpr fun p => ?_
    filter_upwards [h.off p, Layer.ClockAPI.timing p (h.overhead p).1 h.adj k] with i hi ht
    rw [hi]
    rwa [add_sub_cancel_right] at ht
  filter_upwards [h'.smooth, h.smooth, sync, timing] with i ho hs hc ht
  exact ⟨ho, hs, hc, ht⟩

end

/-! ## Returning -/

variable [RunAD] [Trek.API] [EntryAPI] [Piece.PasteAPI]

lemma returning [TerminalAPI] [ReturnAPI]
    {T : Trial} {s : Hy Sample}
    (past : T.mode = .quiet)
    (hv : ∀ q, T.Valid q)
    (hs : ∀ q, T.AC q s arena.seed) :
    ∃ d : Hy Desk, Ready d ∧ Ev (Reaches R T s d) := by
  have pol : T.mode.pol = .past := by rw [past]; rfl
  have grade : T.mode.order 100 = ∞ := by rw [past]; rfl
  obtain ⟨b, c, _, _, h⟩ := RunAD.run 100 T s le_rfl (hv _) (by rw [pol]; exact hs _)
  have ready := h.ready
  rw [pol, grade] at ready
  obtain ⟨z, spark, leg⟩ := Trek.API.quiet b c (h.aim.full.mpr past) ready
  obtain ⟨y, β, update, adjusted, tail⟩ := ReturnAPI.reversal z spark
  refine ⟨desk y β, ⟨update, adjusted, fun _ => Eventually.of_forall fun _ => rfl⟩, ?_⟩
  filter_upwards [h.arrive, leg, tail, update.move, adjusted.warp] with i h₁ h₂ h₃ hm hw
  rw [pol] at h₁
  obtain ⟨_, _, ha⟩ := h₁ y hm
  obtain ⟨_, trek⟩ := h₂ y hm
  obtain ⟨_, ok, ⟨_, bot⟩, _, term, exactCharge, zone⟩ := h₃
  have lands := ha.lands
  have top := ha.top
  rw [grade] at lands top
  obtain ⟨_, _, _, glue⟩ := lands.ok.ok.paste trek.piece_ok top trek.bottom
  obtain ⟨_, _, _, glue'⟩ := glue.ok.paste ok (glue.liftTop trek.top_mark) bot
  obtain ⟨_, hw⟩ := hw
  exact ⟨_, EntryAPI.paste (EntryAPI.paste lands glue) glue', _,
    TerminalAPI.paste glue' hw term, exactCharge, zone⟩

/-! ## Flight -/

variable [InletAPI] [Piece.BasicAPI] [Ray.API] [Box.NewsAPI]
variable [Canvas.API] [Trek.SkiesAPI] [Layer.API]

lemma fly {T : Trial} {s : Hy Sample} {d : Hy Desk} {q k : ℕ}
    (hk : 30 ≤ k)
    (hq : SendBill.bill k ≤ q)
    (hv : T.Valid q)
    (hs : T.AC q s (orient T.mode.pol arena.seed))
    (hd : Ready d)
    (j : ℕ) :
    Ev (∃ e, Receipt T k j s d e) := by
  -- From the center to the exit.
  have hl := le_leg k
  have he := hl.trans (leg_le_exit k)
  have hcal := (le_bill k).trans hq
  rw [oriented] at hs
  obtain ⟨b, c, C, _, h⟩ := RunAD.run (exit k) T s (by omega)
    (InletAPI.valid_mono hv hq) (InletAPI.ac_mono hs hq)
  -- Propagate through the long leg with the new exterior.
  let p := T.mode.pol
  have move := (hd.updated p).move
  obtain ⟨ahead, fits⟩ := hd.overhead p
  obtain ⟨S, ok, leg, markers⟩ := Trek.API.advance T.mode.smooth (Layer.cost k)
    p b c (orient p d.y) (sky p d.y) (win T b)
    (by omega) h.ready (move.and fits)
    (win_ok h.aim hv hcal) ⟨rfl, rfl, rfl⟩ h.emits
  -- Through reflection.
  obtain ⟨_, report, rays⟩ := Layer.API.run T.mode.smooth k p hk ahead hd.adj leg
  have pulse := shows (S := @S) h.aim hv.compact report (hd.off p) j
  have lights := lights h.aim markers rays (hd.off p) C
  have last := last h.aim markers rays (hd.off p) hv hcal h.tends j
  -- Paste.
  filter_upwards [hd.adj.warp, move, h.arrive, ok, report.good, pulse, lights, last]
    with i hw hm arrive trek good hp hl hf
  obtain ⟨_, _, ha⟩ := arrive _ hm
  exact receipt hk hw ha trek good hp hl hf

variable [ArenaAPI] [ArenaSeedAPI] [TerminalAPI] [ReturnAPI]
variable [CoreScaleAPI] [Layer.ClockAPI]

attribute [local instance] setDesk sweep

public theorem send : @Send _ _ _ setDesk bill _ sweep where
  initial := initial
  static x hx := ArenaSeedAPI.initial (show 12000 < rad x by linarith only [hx])
  returnQuiet := returning
  move hd := (show Ready _ from hd).close.move
  warp hd := (show Ready _ from hd).adj.warp
  center := Ready.center
  fits := Ready.fits
  fly := fly

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Direct.Flight.bill
  SmoothBranching.ADS.Direct.Flight.setDesk
  SmoothBranching.ADS.Direct.Flight.sweep
  SmoothBranching.ADS.Direct.Flight.send

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Flight
