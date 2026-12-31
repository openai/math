module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.DiagDiagonalPairing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.SlotsSessions

/-!
# Diagonal replacement: rule and scale choices

See ADS Xray, Diagonal replacement.

We work at readable sites; `Board` collects some hypotheses.
Suppose the local frequency scale is G ~ P; write L = GR for
the scale in shell units, so L ≥ N. Fine separation ensures
that any costs of powers of kR (and even a few wall smoothing costs)
can be absorbed in **tiny** powers of L.

Diagonal replacement applies to `Loose` pairs, which require
comparable bands with both frequencies in shell units at least
L^0.9. In particular, **we allow some pairs softer than the hard ones**.
Indeed one can lose a lot in absolute powers of N to the (kR)
prices. But obtaining a diagonal term even for these pairs, we can
use the better price given by ray estimates: pay the band frequency,
not G. We also allow pairs at fine exchanges that are not low:
those interactions are to be bounded (with gains when applicable),
not kept in the principal action.

* Build a net for conducting replacements: empty unless loose, then
  the leaf net.
* Apply the pairing rule to tall inputs; when loose identify the
  result with the net integral, otherwise use separated-band gain.
* Put the net terms themselves through the one- and two-ray estimates to
  prove the `Capture` conditions, so it remains to estimate the error
  between each raw interaction and its net version.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Action Front

namespace Event

abbrev G (e : Event) : ℝ := e.tile.G
abbrev R (e : Event) : ℝ := e.tile.R
abbrev load (e : Event) : ℝ := e.G * e.R
abbrev shift (e : Event) : ℝ := e.k * e.R

end Event
namespace Diag
open scoped Ultra.Auction

variable [Request] [Design] [Scene]

private theorem huge_inv : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

theorem tiny_m : m ≺[faint] 1 := by aprice [huge_inv.one_strict]

theorem bulk_m : m⁻¹ ≲[coarse] 1 := huge_inv.same_poly.1

theorem big_N : 1 ≺[faint] N := by unfold N; price [tiny_m, alpha_pos]

theorem faint_le_coarse : faint ≤ coarse := Budget.subpow_le_poly ..

theorem positive_N : Ev (0 < N) := .of_forall N_pos

/-- Playing event scales, keeping just the hypotheses used locally. -/
structure Board (e : Hy Event) : Prop where
  site : ∃ C : ℝ, 1 ≤ C ∧ Ev (Site C e)
  band : Ev (e.k ∈ allBands)
  fine : Ev (Fine e)

theorem Readable.board [Pace] [Mosaic] [Span] [SiteAPI] {i : HPane} {e : Hy Event} {p q : Hy ℝ}
    (h : Readable i e p q) : Board e :=
  ⟨h.toPlaying.site, h.band, h.fine⟩

variable {e : Hy Event} {p q : Hy ℝ}

namespace Board
variable (h : Board e)
include h

/-- Handy group of prices for absorption. -/
theorem basic : Ev (1 ≤ e.k ∧ 0 < e.R ∧ e.R ≤ 1 ∧ 1 ≤ e.G ∧ 1 ≤ e.shift) := by
  obtain ⟨_, -, s⟩ := h.site
  exact s.mono fun s => ⟨s.one, s.pos, s.hi, s.gear, s.freq⟩

theorem one : Ev (1 ≤ e.k) := h.basic.mono fun b => b.1

theorem radius : Ev (0 < e.R) := h.basic.mono fun b => b.2.1

theorem radius_le : Ev (e.R ≤ 1) := h.basic.mono fun b => b.2.2.1

theorem freq : Ev (1 ≤ e.shift) := h.basic.mono fun b => b.2.2.2.2

theorem freq_floor : Ev (N ≤ e.load) := by
  obtain ⟨_, -, s⟩ := h.site
  exact s.mono Site.short

theorem big : 1 ≺[faint] e.load := by
  aprice [positive_N, big_N, h.freq_floor]

section Tiny

attribute [local price_def] Fine dFlat Bcore Cedge Dwall thicken

theorem slow : Ev (e.shift ≤ e.load ^ (0.000000001 : ℝ)) := by
  price [h.fine, h.freq_floor, big_N, positive_N]

theorem slow_fuse :
    Ev (1 ≤ e.fuse ∧ e.fuse ≤ e.load ^ (0.000001 : ℝ)) := by
  unfold Event.fuse
  price [h.fine, h.freq_floor, h.freq, big_N, positive_N]

end Tiny

theorem hi : Ev (e.G ≤ m ^ (-1.5 : ℝ)) := by
  obtain ⟨_, -, s⟩ := h.site
  exact s.mono fun s => s.G_hi

theorem gap : Ev (e.k ≤ e.G * N ^ (-0.9 : ℝ)) := by
  aprice [h.slow, h.freq_floor, h.radius, big_N, positive_N]

theorem poly : e.k ≲[coarse] 1 := by
  aprice [h.one, h.gap, h.hi, big_N, positive_N, bulk_m, show Ev (0 < m) from .of_forall m_pos]

variable [CutAPI]

theorem overflow : Ev (e.G < Null.overflow) := by
  have o : Ev (m ^ (-10 : ℝ) < Null.overflow) := .of_forall overflow_size.1
  aprice [h.hi, o, tiny_m, show Ev (0 < m) from .of_forall m_pos]

theorem dyad_of_le {p : Hy ℝ} (hp : Ev (p ∈ allBands)) (hi : Ev (p ≤ e.G)) :
    Ev (p ∈ dyads) := by
  filter_upwards [hp, hi, h.overflow] with _ hp hi ho
  exact (Finset.mem_insert.mp hp).resolve_left (hi.trans_lt ho).ne

theorem dyad : Ev (e.k ∈ dyads) :=
  h.dyad_of_le h.band (by aprice [h.one, h.gap, big_N, positive_N])

end Board

/-- Tall band, softened for use when kR is relatively large. -/
structure Tall (e : Hy Event) (p : Hy ℝ) : Prop where
  dyad : Ev (p ∈ dyads)
  freq : Ev (e.load ^ (0.9 : ℝ) ≤ p * e.R)
  hi : Ev (p ≤ e.G)

abbrev Neighbors₈ (p q : Hy ℝ) : Prop :=
  Ev (p ≤ 8 * q ∧ q ≤ 8 * p)

/-- A comparable tall pair. -/
structure Loose (e : Hy Event) (p q : Hy ℝ) : Prop where
  left : Tall e p
  right : Tall e q
  near : Neighbors₈ p q

omit [Request] [Design] [Scene] in
theorem Neighbors₈.symm (h : Neighbors₈ p q) : Neighbors₈ q p := h.mono And.symm

omit [Request] [Design] [Scene] in
theorem Neighbors₈.refl (hp : Ev (1 ≤ p)) : Neighbors₈ p p := by
  aprice [hp]

omit [Request] [Design] [Scene] in
theorem Neighbors₈.mem (h : Neighbors₈ p q) : Ev (q ∈ Set.Icc (p / 8) (8 * p)) := by
  exact h.mono fun h => ⟨(div_le_iff₀' (by norm_num)).mpr h.1, h.2⟩

omit [Request] [Design] [Scene] in
theorem gap_of_separated (h : ¬Neighbors₈ p q) :
    Ev (8 * p ≤ q ∨ 8 * q ≤ p) := by
  aprice [h]

theorem Loose.symm (h : Loose e p q) : Loose e q p :=
  ⟨h.right, h.left, h.near.symm⟩

theorem poly_of_band [CutAPI] (hp : Ev (p ∈ dyads)) : p ≲[coarse] 1 := by
  have t : Ev (1 ≤ p ∧ p ≤ m ^ (-10 : ℝ)) := hp.mono dyads_size
  aprice [t, bulk_m, show Ev (0 < m) from .of_forall m_pos]

theorem Tall.poly [CutAPI] (t : Tall e p) : p ≲[coarse] 1 := poly_of_band t.dyad
theorem Tall.one [CutAPI] (t : Tall e p) : Ev (1 ≤ p) :=
  t.dyad.mono fun h => (dyads_size h).1

theorem Tall.rake [CutAPI] (t : Tall e p) (b : Board e) : RakeScale p e.R :=
  ⟨t.one.mono (lt_of_lt_of_le zero_lt_one), b.radius, b.radius_le,
    by aprice [t.freq, b.big, b.basic], t.poly⟩

theorem Tall.gap (t : Tall e p) (b : Board e) : Ev (2 ^ 20 * e.k < p) := by
  aprice [t.freq, b.radius, b.freq_floor, positive_N, b.big, b.slow]

theorem Tall.lt (t : Tall e p) (b : Board e) : Ev (e.k < p) := by
  aprice [t.gap b, b.one]

theorem Loose.ties (t : Loose e p q) (b : Board e) (ha : Ev (e.tile.Active e.k)) :
    Ev (e.tile.Ties e.k p q) := by
  have cmp : Ev (max p q ≤ 2 ^ 16 * min p q) := by aprice [t.near]
  filter_upwards [ha, t.left.gap b, t.right.gap b, t.left.hi, t.right.hi, cmp] with
    _ ha gl gr hl hr cmp
  exact ⟨ha, le_min gl.le gr.le, max_le hl hr, cmp⟩

theorem Loose.vote (t : Loose e p q) (b : Board e) : Ev (vote e.k p q = 1) := by
  filter_upwards [t.left.lt b, t.right.lt b] with _ hl hr
  simp [Null.vote, hl.le, hr.le, hl.ne, hr.ne]

namespace Board

theorem small (b : Board e) (hp : Ev (p ∈ allBands)) (hi : Ev (p ≤ e.G))
    (nt : ¬Tall e p) [CutAPI] :
    Ev (p * e.R ≤ e.load ^ (0.9 : ℝ)) := by
  have h : ¬Ev (e.load ^ (0.9 : ℝ) ≤ p * e.R) :=
    fun he => nt ⟨b.dyad_of_le hp hi, he, hi⟩
  aprice [h]

theorem tall (b : Board e) (hd : Ev (p ∈ hardDyads e.G)) : Tall e p := by
  have f := hd.mono fun hp => Finset.mem_filter.mp hp
  have lo : Ev (e.G * N ^ (-0.04 : ℝ) ≤ p) := f.mono fun hp => hp.2.1
  exact ⟨f.mono And.left, by aprice [b.radius, b.freq_floor, positive_N, big_N, lo],
    f.mono fun hp => hp.2.2⟩

theorem loose (b : Board e) (hk : Ev (Keep e p q)) : Loose e p q := by
  have h := hk.mono fun hk => Finset.mem_filter.mp hk.2
  have t := h.mono fun hp => Finset.mem_product.mp hp.1
  exact ⟨b.tall (t.mono And.left), b.tall (t.mono And.right), h.mono And.right⟩

end Board

theorem active_of_low (hl : Ev (Low e)) : Ev (e.tile.Active e.k) := by
  have cmp : Ev (N ^ (2 * thicken) ≤ N ^ Cedge) := by
    unfold thicken Cedge
    price [positive_N, big_N]
  filter_upwards [hl, cmp] with _ h c
  exact Or.inr (le_trans h c)

theorem Loose.small_of_drop (t : Loose e p q) (hl : Ev (Low e)) (hd : ¬Ev (Keep e p q)) :
    Ev (p ≤ 8 * (e.G * N ^ (-0.04 : ℝ))) := by
  filter_upwards [hl, ev_not.mpr hd, t.near, t.left.dyad, t.left.hi, t.right.dyad, t.right.hi]
    with _ hl hd hn dl hl' dr hr'
  by_contra! gt
  have plo : e.G * N ^ (-0.04 : ℝ) ≤ p := by
    linarith only [gt, hn.1, hn.2]
  have qlo : e.G * N ^ (-0.04 : ℝ) ≤ q := by linarith only [gt, hn.1]
  apply hd
  exact ⟨hl, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨dl, plo, hl'⟩,
    Finset.mem_filter.mpr ⟨dr, qlo, hr'⟩⟩, hn⟩⟩

/-! ## From strip tests to entry integrals -/

open MeasureTheory Micro
open scoped Real

section Strip

/-- Test vanishes wherever the weight vanishes. -/
def Supported [Span] (e : Hy Event) (H : Hy (ESU → S2 → ℂ)) :=
  Ev (∀ y, e.weight y = 0 → ∀ n, H y n = 0)

private theorem cut_scan [Span] [Stage] [RakeData] [UIdx]
    {C : ℝ} {e : Event} (s : Site C e) (p q : ℝ) (x y : RunField)
    {H : ESU → S2 → ℂ} (hw : ∀ y, e.weight y = 0 → ∀ n, H y n = 0) :
    let f := scan ((patch e).frame p) p q (wavePart x) (wavePart y) H
    (fun t => (patch e).cutoff t ^ 2 • f t) = (dTime e.R e.center.1).indicator f := by
  intro f
  funext t
  by_cases h : t ∈ dTime e.R e.center.1
  · rw [Set.indicator_of_mem h]
    by_cases near : |t - e.center.1| ≤ 0.0005 * e.tile.R
    · rw [(patch e).cutoff_one s.pos near, one_pow, one_smul]
    change |t - e.center.1| ≤ 0.001 * e.tile.R at h
    have hf : |t - e.center.1| < Period.len / 2 := by
      rw [Period.len]
      linarith only [s.hi, h, Period.valid,
        mul_le_mul_of_nonneg_right Real.two_le_pi Period.rad_pos.le]
    have hw' (q n) : H (t, q) n = 0 := by
      apply hw
      by_contra hz
      have hb := le_trans (le_max_left ..) (s.support hz)
      rw [arc, fold_self hf] at hb
      exact near (hb.trans (by linarith only [s.pos]))
    have : f t = 0 := by simp [f, scan, densityPair, hw']
    rw [this, smul_zero]
  · have hc : (patch e).cutoff t = 0 := not_ne_iff.mp (mt ((patch e).cutoff_supp s.pos t) h)
    simp [h, hc]

end Strip

/-! ## Net used during diagonal replacement -/

section Demod

variable [Stage] [RakeData]

open Classical in
/-- Keep the leaf net only on loose pairs. -/
def sent (e : Hy Event) (p q : Hy ℝ) (x y : Hy RunField) : Hy Net :=
  if Loose e p q then leaf e p q x y else []

/-- Use in either order of the two high inputs. When loose this
reports that for some good frame the scans are the correct integrals.
For non-loose pairs the net is simply empty.
-/
structure Reports [Span] (e : Hy Event) (p q : Hy ℝ) (x y : Hy RunField) (n : Hy Net) :
    Prop where
  scan (h : Loose e p q) :
    ∃ P : Hy ℝ, Tall e P ∧ Neighbors₈ P p ∧ Neighbors₈ P q ∧
      (∀ {A : Hy ℝ} {H : Hy (ESU → S2 → ℂ)}, ScanTest A H → Supported e H →
        Ev (n.integral H = look P e.R e.center.1 p q x y H))
  off (h : ¬Loose e p q) : Ev (n = [])

variable {x y : Hy RunField}

theorem sent_eq (t : Loose e p q) : Ev (sent e p q x y = leaf e p q x y) :=
  .of_forall (ite_eq_left t)

theorem sent_off (t : ¬Loose e p q) : Ev (sent e p q x y = []) :=
  .of_forall (ite_eq_right t)

section

variable [Span] [CutAPI] [LabelAPI]

theorem Reports.symm {n : Hy Net} (h : Reports e p q x y n) (b : Board e) :
    Reports e q p y x n where
  scan t := by
    obtain ⟨P, tP, l, r, w⟩ := h.scan t.symm
    refine ⟨P, tP, r, l, fun ht hu => ?_⟩
    filter_upwards [w ht hu, LabelAPI.labels (tP.rake b) e.center.1] with _ w g
    exact w.trans (look_swap g ..)
  off h' := h.off (fun t => h' t.symm)

variable [Kit] [Pace] [WGeo.Yard] [EntryAPI] [AlphaAPI]

theorem Board.reports (b : Board e) (p q : Hy ℝ) (hx : Modest x) (hy : Modest y) :
    Reports e p q x y (sent e p q x y) where
  scan t := by
    refine ⟨p, t.left, .refl t.left.one, t.near, ?_⟩
    intro A H h hs
    obtain ⟨_, -, s⟩ := b.site
    filter_upwards [sent_eq (x := x) (y := y) t, s, hs, EntryAPI.integral,
      h.cont_scan hx hy (t.left.rake b) e.center.1 p q] with _ he s hs hi hc
    rw [he, leaf, hi]
    have heq := cut_scan s p q x y hs
    unfold scan at heq
    rw [heq, hintegral_eq, integral_indicator (isCompact_dTime .. |>.measurableSet)]
    · rfl
    · exact (integrable_indicator_iff (isCompact_dTime .. |>.measurableSet)).mpr
        (hc.integrableOn_compact (isCompact_dTime ..))
  off := sent_off

end

/-! ## Pairs communicating through the frame -/

variable {I J : Type} [Fintype I] [Fintype J]

structure Broadcast (e : Hy Event) (p A : Hy ℝ) (x : Hy RunField)
    (u : Hy (CField I)) (f : Hy (Instruction I)) : Prop where
  demod (P : Hy ℝ) (h : RakeScale P e.R) (hp : Neighbors₈ P p) :
    Demod P e.R e.center.1 (A * √P) u (f.send P e.R e.center.1 x)
  band : Ev ((f.send p e.R e.center.1 x).OnBand p)

theorem start_broadcast [KitSym] [Kit] [ExposeAPI]
    (e : Hy Event) (hx : Modest x)
    {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)} (sel : Selector p O a) :
    Broadcast e p 1 x (O (injectPair x)) (Instruction.start a) where
  demod P h hp := by
    simp only [one_mul]
    exact hx.demod h e.center.1 hp.mem sel .plain
  band := sel.send_onBand .plain p e.R e.center.1 x

variable [DemodAPI]
variable {u v : Hy (CField I)} {f g : Hy (Instruction I)} {A B C : Hy ℝ}

namespace Broadcast

theorem congr (h : Broadcast e p A x u f) (he : Ev (u = v)) (he' : Ev (f = g))
    (hc : A ≲[faint] B) : Broadcast e p B x v g where
  demod P hr hp := by
    refine ((h.demod P hr hp).congr he ?_).mono (by aprice [hc])
    filter_upwards [he'] with _ h _ _
    rw [h]
  band := by filter_upwards [he', h.band] with _ he hd; rwa [← he]

theorem mul (h : Broadcast e p A x u f) {d : Hy (ESU → Matrix J I ℂ)}
    (hl : PatchLip e.R B d) :
    Broadcast e p (B * A) x (matrixOp d u) (f.thenMul (fun y _ => d y)) where
  demod P hr hp := by simp only [mul_assoc]; exact (h.demod P hr hp).multiplier hl
  band := h.band.mono fun hb => hb.carry (fun y _ => d y)

theorem snap (h : Broadcast e p A x u f)
    {O : Hy (COp I J)} {a : Hy (FSym I J)}
    (s : Snap .cyl faint B p e.R⁻¹ 128 1 O (expand p a))
    (hn : Ev (0 ≤ B)) (hp : Ev (1 ≤ p)) :
    Broadcast e p (B * A) x (O u) (f.thenMul a) where
  demod P hr hP :=
    ((h.demod P hr hP).snap_expanded s hn hp (by aprice [hr.R_le, hr.R_pos])
      (by aprice [hr.high, hr.p_pos, hP]) (by aprice [hP, hr.p_pos])).mono
      (by aprice [hr.R_pos])
  band := h.band.mono fun hb => hb.carry a

end Broadcast

variable [CutAPI]

omit [DemodAPI] [Fintype I] in
theorem Broadcast.lit (h : Broadcast e p A x u f) (b : Board e) (t : Tall e p) :
    Ev (Lit u) := (h.demod _ (t.rake b) (.refl t.one)).lit

variable [Span] [Kit] [KitSym] [AlphaAPI] [LabelAPI] [ExposeAPI]

/-- The replacement estimate on the strip. -/
theorem Reports.strip {n : Hy Net} (h : Reports e p q x y n)
    (b : Board e) (t : Tall e p) (t' : Tall e q) (hx : Modest x) (hy : Modest y)
    (hu : Broadcast e p A x u f) (hv : Broadcast e q B y v g)
    {H : Hy (ESU → S2 → ℂ)} (ht : ScanTest C H) (hs : Supported e H)
    (hab : A * B ≲[faint] C) (hr : Ev (Reads p q f g H)) :
    ‖dPair e.R e.center.1 (barOp u) v - n.integral H‖ ≲[faint] √e.load * C := by
  by_cases near : Neighbors₈ p q
  · obtain ⟨P, tp, pl, pr, w⟩ := h.scan ⟨t, t', near⟩
    have hm := ht.matchPair hx hy hr (by aprice [hab, tp.one])
      (hu.demod _ (tp.rake b) pl) (hv.demod _ (tp.rake b) pr)
    refine rebase_norm (hm.trans (by aprice [tp.one, tp.hi, b.radius])) ?_
    exact (w ht hs).mono fun he => by rw [he]
  · have herr := ((hu.demod _ (t.rake b) (.refl t.one)).pair_gap
       (hv.demod _ (t'.rake b) (.refl t'.one)) hu.band hv.band
       (gap_of_separated near)).2
    refine rebase_norm (herr.trans (by aprice [hab, t.hi, t'.hi, t.one, t'.one, b.radius])) ?_
    filter_upwards [h.off (fun l => near l.near)] with _ hn
    rw [hn, Net.integral]; exact sub_zero _

end Demod

section Strip

variable [Span] [BaseAPI] [TimeAPI] {I : Type} [Fintype I]

/-- For using `Reports.strip` on physical integrals. -/
theorem Board.on_strip (b : Board e) {u v : Hy (CField I)}
    (hu : Ev (Lit u)) (hv : Ev (Lit v))
    (hs : Ev (∀ z, e.weight z = 0 → toFn u z = 0)) :
    Ev ((∫ z, toFn u z ⬝ᵥ toFn v z ∂cylVol) = dPair e.R e.center.1 (barOp u) v) := by
  obtain ⟨_, -, site⟩ := b.site
  filter_upwards [site, hu, hv, hs] with _ s hu hv hs
  have hd : DSupp e.R e.center.1 u := fun z hz =>
    calc
      _ ≤ cdist z e.center := le_max_left ..
      _ ≤ 0.000001 * e.R := s.support (mt (hs z) hz)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) s.pos.le
  rw [hu.bar.dPair_eq hv s.hi (.inl (hd.bar hu)), hu.rep.bar.pair_eq hv.rep]
  simp only [star_star]

end Strip

/-! ## Prices for the nets

Net for a quadratic correction: suppress also at inactive events,
since then there's no tie.
-/

open WGeo

open Classical in
def spent (e : Hy Event) (p q : Hy ℝ) : Hy ℝ :=
  if Loose e p q then p else 0

variable {f : Hy Event}

theorem Loose.spent_eq (h : Loose e p q) : Ev (spent e p q = p) :=
  .of_forall (ite_eq_left h)

theorem spent_off (h : ¬Loose e p q) : Ev (spent e p q = 0) :=
  .of_forall (ite_eq_right h)

section

variable [Stage] [RakeData]

open Classical in
def live (e : Hy Event) (p q : Hy ℝ) (x y : Hy RunField) : Hy Net :=
  if Ev (e.tile.Active e.k) then sent e p q x y else []

theorem live_on {x y : Hy RunField} (h : Ev (e.tile.Active e.k)) :
    Ev (live e p q x y = sent e p q x y) :=
  .of_forall (ite_eq_left h)

theorem live_off {x y : Hy RunField} (h : ¬Ev (e.tile.Active e.k)) :
    Ev (live e p q x y = []) :=
  .of_forall (ite_eq_right h)

end

section Gain

theorem Capture.of_payoff
    {raw main : Hy ℂ} {fee cost : Hy ℝ} {improved keep gain : Prop}
    (h : Payoff ‖raw‖ fee improved) (hf : fee ≲[faint] cost)
    (ha : keep → Ev (raw = main))
    (hg : ¬ keep → gain → (fee ≲[faint] cost * N ^ (-10 * nullGain)) ∨ improved) :
    Capture raw main cost keep gain where
  kept hk := by
    exact rebase .zero ((ha hk).mono fun he => by rw [he, sub_self, norm_zero])
  bound _ := h.cost.trans hf
  cheap hd hl := by
    rcases hg hd hl with soft | impr
    · exact h.cost.trans soft
    · exact (h.gain impr).trans (by aprice [hf, big_N, positive_N, nullGain_pos])

theorem Capture.via {raw ideal main : Hy ℂ} {cost : Hy ℝ} {keep gain : Prop}
    (h : Capture ideal main cost keep gain)
    (he : ‖raw - ideal‖ ≲[faint] cost * N ^ (-10 * nullGain)) :
    Capture raw main cost keep gain where
  kept hk := join_gap he (h.kept hk)
  bound hd := by
    aprice [h.bound hd, he, big_N, positive_N, nullGain_pos,
      show Ev (‖raw‖ ≤ ‖raw - ideal‖ + ‖ideal‖) from .of_forall (norm_le_norm_sub_add ..)]
  cheap hd hl := by
    aprice [h.cheap hd hl, he,
      show Ev (‖raw‖ ≤ ‖raw - ideal‖ + ‖ideal‖) from .of_forall (norm_le_norm_sub_add ..)]

theorem LargeTile.spacious_of (h : LargeTile e) : Spacious e := by
  unfold LargeTile thicken at h
  unfold Spacious zed
  price [h, big_N, positive_N]

theorem large_equiv (a : Board e) (b : Board f) (hm : Ev (MaskB e f) ∨ Ev (MaskC e f)) :
    LargeTile e ↔ LargeTile f := by
  unfold MaskB MaskC Neighbors NearRadius Matched at hm
  unfold LargeTile
  constructor <;> intro h <;> rcases hm with hm | hm <;>
    aprice [h, hm, a.basic, b.basic, positive_N, big_N, thicken_pos]

end Gain

variable [Pace] [Span] [Mosaic] {i : HPane}

namespace Readable
variable [GoodSpan] [SiteAPI] [CutAPI]
variable (r : Readable i e p q)
include r

omit [CutAPI] in
theorem ready : Ready i e :=
  ⟨r.toPlaying, by aprice [r.board.one, r.board.gap, r.gear, big_N, positive_N]⟩

theorem spent_bound : spent e p q ≲[faint] P (mark i) := by
  by_cases t : Loose e p q
  · aprice [t.spent_eq, t.left.one, t.left.hi, r.gear]
  · aprice [spent_off t]

/-- Why the softening in `Tall` is affordable. -/
theorem drop (hd : ¬Ev (Keep e p q)) :
    (spent e p q ≲[faint] P (mark i) * N ^ (-10 * nullGain)) ∨ LargeTile e := by
  by_cases hl : Ev (Low e)
  · left
    by_cases t : Loose e p q
    · unfold nullGain
      price [t.spent_eq, t.left.one, t.small_of_drop hl hd, r.gear, big_N, positive_N]
    · aprice [spent_off t]
  · right
    unfold Low at hl
    unfold LargeTile
    aprice [hl, thicken_pos, positive_N, big_N]

end Readable

variable [Kit]

structure PairRun (i : HPane) (e : Hy Event) (p q : Hy ℝ) (x y : Hy RunField) : Prop
    extends Readable i e p q where
  left : Tested i x
  right : Tested i y

variable [Stage] [RakeData]
variable {x y z t : Hy RunField} {n : Hy Net}

structure Deployed (i : HPane) (e : Hy Event) (p q : Hy ℝ) (x y : Hy RunField) (n : Hy Net) :
    Prop extends PairRun i e p q x y where
  either : Ev (n = []) ∨ (Loose e p q ∧ Ev (n = leaf e p q x y))
  kept (hk : Ev (Keep e p q)) : Ev (n = leaf e p q x y)

variable [SiteAPI]

theorem PairRun.send (r : PairRun i e p q x y) : Deployed i e p q x y (sent e p q x y) :=
  ⟨r, by
    by_cases h : Loose e p q
    · exact .inr ⟨h, sent_eq h⟩
    · exact .inl (sent_off h),
   fun hk => sent_eq (r.board.loose hk)⟩

theorem PairRun.deploy (r : PairRun i e p q x y) : Deployed i e p q x y (live e p q x y) := by
  by_cases h : Ev (e.tile.Active e.k)
  · simpa only [live, ite_eq_left h] using r.send
  · exact ⟨r, .inl (live_off h), fun hk => (h (active_of_low (hk.mono And.left))).elim⟩

variable [CutAPI] [Yard] [EntryAPI]

namespace Deployed

variable (r : Deployed i e p q x y n)
include r

theorem paid : Paid e n (spent e p q) := by
  rcases r.either with h | ⟨t, h⟩
  · refine ⟨?_, rebase .zero ?_⟩
    · filter_upwards [h] with _ h
      rw [h]
      simp [Net.Good]
    · filter_upwards [h] with _ h
      rw [h]; rfl
  · obtain ⟨hg, hc⟩ := EntryAPI.credit ⟨t.left.rake r.board, (t.right.rake r.board).p_pos⟩
      r.left.toPlayer r.right.toPlayer
    constructor
    · filter_upwards [h, hg] with _ h hg; rw [h]; exact hg
    · exact rebase (hc.trans (by aprice [t.spent_eq]))
        (h.mono fun h => congrArg (Net.credit · e) h)

variable [GoodSpan] [RawKit] [TieSym] [RayAPI]

theorem spread (large : LargeTile e) (hl : Lively i x ∨ Lively i y) :
    Spread e n (spent e p q) := by
  rcases r.either with h | ⟨t, h⟩
  · intro _ _
    apply rebase .zero
    filter_upwards [h] with _ h; rw [h]; rfl
  · have hs : Session i (patch e) p := by
      refine ⟨r.visit, RayAPI.base_radius r.toPlaying large, ?_, ?_⟩
      · change Ev (N ^ (zed / 2000) ≤ p * e.R)
        unfold zed
        price [t.left.freq, r.board.freq_floor, big_N, positive_N]
      · aprice [t.left.hi, t.left.one, r.gear]
    have hh : N ^ (4 * zed) ≲[faint] p := by
      unfold zed
      price [t.left.freq, r.board.freq_floor, r.board.basic, big_N, positive_N]
    have ho := EntryAPI.lively ⟨t.left.rake r.board, (t.right.rake r.board).p_pos⟩ hs hh
      r.left.toPlayer r.right.toPlayer hl
    intro _ hw
    refine rebase ((ho _ hw).trans (by aprice [t.spent_eq])) ?_
    filter_upwards [h] with _ h; rw [h]; rfl

/-! ## Estimates and gains for the ideal terms -/

theorem captureA (hz : Tested i z) :
    Capture (crossA e n (injectPair z)) (traceA e p q z x y)
      (P (mark i)) (Ev (Keep e p q)) (Lively i z ∨ Lively i x ∨ Lively i y) := by
  refine .of_payoff (RayAPI.probe r.ready r.paid hz.toPlayer) r.spent_bound ?_ ?_
  · exact fun hk => (r.kept hk).mono fun he => congrArg (crossA e · _) he
  · intro hd hg
    refine (r.drop hd).imp_right fun large => ?_
    rcases hg with hx | hh
    · exact .inr ⟨large, hx⟩
    · exact .inl ⟨RayAPI.base_radius r.toPlaying large, large.spacious_of, r.spread large hh⟩

theorem captureF {F : Hy RawField} (hf : GoodForce F) :
    Capture (cbra (emit e n) F) (traceF e p q F x y)
      (P (mark i) * m) (Ev (Keep e p q)) True := by
  refine .of_payoff (RayAPI.force r.ready r.paid hf) (by aprice [r.spent_bound]) ?_ ?_
  · exact fun hk => (r.kept hk).mono fun he => congrArg (fun n => cbra (emit e n) F) he
  · exact fun hd _ => (r.drop hd).imp (fun h => by aprice [h]) LargeTile.spacious_of

variable {u v : Hy ℝ} {n' : Hy Net} (s : Deployed i f u v z t n')
include s

private theorem improve (hm : Ev (MaskB e f) ∨ Ev (MaskC e f))
    (hd : ¬Ev (Keep e p q ∧ Keep f u v))
    (hg : Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t) :
    (spent e p q * spent f u v ≲[faint] P (mark i) ^ 2 * N ^ (-10 * nullGain)) ∨
      ((LargeTile e ∨ LargeTile f) ∧
        (Spread e n (spent e p q) ∨ Spread f n' (spent f u v))) := by
  have he := large_equiv r.board s.board hm
  by_cases h : LargeTile e
  · right
    exact ⟨.inl h, (or_assoc.mpr hg).imp (r.spread h) (s.spread (he.mp h))⟩
  left
  by_cases hk : Ev (Keep e p q)
  · aprice [r.spent_bound, (s.drop (fun hk' => hd (hk.and hk'))).resolve_right (mt he.mpr h)]
  · aprice [s.spent_bound, (r.drop hk).resolve_right h]

theorem captureB (hm : Ev (MaskB e f)) :
    Capture (crossB e n f n') (traceB e p q f u v x y z t)
      (P (mark i) ^ 2) (Ev (Keep e p q ∧ Keep f u v))
      (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t) := by
  refine .of_payoff (RayAPI.pairB r.ready s.ready hm r.paid s.paid)
    (by aprice [r.spent_bound, s.spent_bound]) ?_ (r.improve s (.inl hm))
  intro hk
  filter_upwards [r.kept (hk.mono And.left), s.kept (hk.mono And.right)] with _ h h'
  rw [h, h']
  rfl

theorem captureC (hm : Ev (MaskC e f)) :
    Capture (crossC e n f n') (traceC e p q f u v x y z t)
      (P (mark i) ^ 2) (Ev (Keep e p q ∧ Keep f u v))
      (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t) := by
  refine .of_payoff (RayAPI.pairC r.ready s.ready hm r.paid s.paid)
    (by aprice [r.spent_bound, s.spent_bound]) ?_ (r.improve s (.inr hm))
  intro hk
  filter_upwards [r.kept (hk.mono And.left), s.kept (hk.mono And.right)] with _ h h'
  rw [h, h']
  rfl

end Deployed

end Diag

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
