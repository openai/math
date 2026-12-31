module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy.Contest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.ReflectDecay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.ProofDock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIXbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI

/-!
# Recovery of the high wave bounds

Here we apply the energy argument:

* to the wave step in leakage;
* and in iteration, to attenuation of the medium and hard bands in yearly.

In each case we need only restricted equation tests. We can filter for
the cone and TT and, working throughout with rejecting tests, restrict
to exact high frequency support in the yearly estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy

set_option autoImplicit false

-- We carry common standing hypotheses for the internal analysis.

set_option linter.unusedSectionVars false

public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction
open Ultra RM Micro Years Action Front
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design] [Scene]
variable [Sparse] [Pace] [Timing] [Span] [GoodSpan] [RatioAPI]
variable [Kit] [KitBasic] [KitCost] [KitCross] [GraphAPI] [Press]
variable [GalaxyAPI] [BrightSky] [BandAPI] [JointAPI] [BaseAPI] [SymbolAPI] [RoughAPI]
variable {i : HPane} {s : SeasonSlot} {q p : Slide}
variable {x y : Hy Wave} {u v w : Snow} {T T' : Op} {A : Hy Mat}

variable [Stage] [Harness.Path] [TimeAPI] [ConeAPI]
variable [CombAPI] [CommAPI]
variable [WGeo.Yard] [PressAPI] [PressComm]
variable [EnergyAPI] [RecoveryAPI] [MirrorOK] [SpectralAPI]

open scoped Years.TimePrice ScaleRules

variable [ConeDeep] [FlashGate] [ConAPI]
variable {d e : Slide} {z : Spice} {a r : Hy ℝ} {f : Season}

/-! ## Inputs and cone filters -/

structure Stock (x : Hy Wave) : Prop where
  motif : Motif 8 x
  cone : Ev (InCone 0.1 x)
  tt : Ev (IsTT x)

theorem Stock.ball (h : Stock x) : OBall coarse 1 x 1 := h.motif.ball

theorem Stock.all (h : Stock x) : Full x :=
  fun k => (h.cone.and (Lane.dom.fits (i := .T) h.motif.conorm k)).mono
    fun a => a.1.fits_full (by norm_num) a.2

theorem Stock.full_ball (h : Stock x) (k : ℕ) (hk : k ≤ 8) :
    OBall coarse (full k) x 1 :=
  full_cone_bound (by norm_num) h.cone (h.motif.lower hk).temp

theorem Stock.h1 (h : Stock x) : OBall coarse (full 1) x 1 := by
  simpa using h.full_ball 1 (by decide)

theorem Stock.h2 (h : Stock x) : OBall coarse (full 2) x 1 := by
  simpa using h.full_ball 2 (by decide)

@[expose] def pin : Pin := ⟨0.11, 0.15, by norm_num, by norm_num, by norm_num⟩

theorem pin_good : FilterOK pin.op := by
  have m := (principal_ttCone pin.pos pin.gap pin.lt).smooth.mono_budget faint.base_le
  have s : Ev (senseOp ⊚ pin.op = pin.op ⊚ senseOp) := by
    apply Ev.of_forall
    intro
    rw [Pin.op, senseOp, csp_eq, coneBump, csp_eq, projectTT_eq, cjoint_mul]
    exact cjoint_comm ..
  exact ⟨.of_smooth m s, m, s, pin.deep, .of_forall pin.dag, .of_forall
    fun x => (pin.cone x).mono (by norm_num [pin])⟩

theorem Stock.send_tt (h : Stock x) (p : Ready Full Full A)
    (c : Ev (projectTT ⊚ A = A ⊚ projectTT)) :
    Ev (IsTT (A x)) := by
  filter_upwards [c, h.tt, p.mul_ap Soft.shift_projectTT.ready h.all] with _ e t g
  rw [IsTT, ← rowFin_projectTT.mul_ap, e, g, t.fixed]

theorem Stock.phase_cone (h : Stock x) (z : Spice) : Ev (InCone 0.11 (z.f.op x)) := by
  have l : Ev (N ^ (-0.7 : ℝ) ≤ 0.01) := by price []
  filter_upwards [PressAPI.rules, l, h.cone] with _ r f c
  exact (r.cone (by norm_num) (by norm_num) _ c).mono (by linarith only [f])

theorem Stock.fixed (h : Stock x) (z : Spice) :
    Ev (pin.op ((opPi + z.f.op) x) = (opPi + z.f.op) x) := by
  have e := Soft.pi_cone 0.1 0.11 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h.all h.cone
  have t := h.send_tt z.raw_shift.ready (PressAPI.rules.mono fun r => r.tt_op _)
  filter_upwards [e, h.phase_cone z, Soft.pi_tt h.all h.tt, t] with _ c c' p p'
  rw [MatOp.add_ap]
  exact pin.fixed (c.add c') (p.add p')

theorem force_all (h : Full x) (z : Spice) : Full ((opPi + z.f.op) x) := by
  simp only [MatOp.add_ap]
  exact Full.add (pi_rough.shift.ready.ap h) (z.raw_shift.ready.ap h)

theorem force_pair (h : Stock x) (f : Full y) (z : Spice) :
    Ev (pair (pin.op y) ((opPi + z.f.op) x) = pair y ((opPi + z.f.op) x)) := by
  filter_upwards [pin_good.smooth.ready.law f (force_all h.all z), h.fixed z]
    with _ e t
  rwa [pin.dag, t] at e

/-! ## Extracting narrow approximations -/

theorem pen_season (f : Season) (d : Slide) [UIdx] (x : Wave) : pen (some f) d x = x :=
  MatOp.one_ap x

theorem Stock.pen_all (h : Stock x) (s : SeasonSlot) (d : Slide) :
    Full (pen s d x) := by
  cases s with
  | none => exact (CombAPI.steady d).shift.ready.ap h.all
  | some _ => simp only [pen_season]; exact h.all

theorem Stock.pen_ball (h : Stock x) (s : SeasonSlot) (d : Slide) :
    OBall coarse 1 (pen s d x) 1 := by
  cases s with
  | none =>
    simpa only [pen, one_mul] using ((lbd_shift (CombAPI.steady d).shift).mono finer).ap h.ball
  | some _ => simp only [pen_season]; exact h.ball

theorem Stock.pen_cone (h : Stock x) (s : SeasonSlot) (d : Slide) :
    Ev (InCone (0.1 + 0.0001) (pen s d x)) := by
  cases s with
  | none =>
    filter_upwards [CombAPI.cone d, h.ball.fits, h.cone] with _ g f c using g _ _ f c
  | some _ =>
    simp only [pen_season]
    exact h.cone.mono fun c => c.mono (by norm_num)

theorem Stock.pen_tt (h : Stock x) (s : SeasonSlot) (d : Slide) :
    Ev (IsTT (pen s d x)) := by
  cases s with
  | none => exact h.send_tt (CombAPI.steady d).shift.ready (CombAPI.tt d)
  | some _ => simpa only [pen_season] using h.tt

theorem Stock.pin_wide (h : Stock x) (s : SeasonSlot) (d : Slide) (i : HPane) :
    Ev (pin.op (Wide i (pen s d x)) = Wide i (pen s d x)) :=
  ((h.pen_cone s d).and (h.pen_tt s d)).mono fun p =>
    pin.fixed ((p.1.map_Wide i).mono (by norm_num [pin])) (p.2.map_Wide i)

theorem X_sum (f : First x) (g : First y)
    (h : r * X opPath x ≲[faint] a) (k : r * X opPath y ≲[faint] a) :
    r * X opPath (x+y) ≲[faint] a := by
  have t : X opPath (x+y) ≲[faint] X opPath x + X opPath y :=
    .of_le (.of_forall (Xr_nonneg ..)) ((Ev.and f g).mono fun p => Xr_add_le _ _ p.1 p.2)
  exact (.trans (.mul .rfl t) (by simpa only [mul_add] using h.add k))

/-- Output of one bill estimate. -/
@[expose] def Patch (s : SeasonSlot) (q : Slide) (i : HPane) (y : Hy Wave) (a : Hy ℝ) :=
  ∃ b : Hy Wave, Around b i ∧ Fine s q i b ∧ Ev (InCone 0.15 b) ∧ Ev (IsTT b) ∧
    X opPath b ≲[faint] X opPath y ∧ W (mark i) * X opPath (y - b) ≲[faint] a

theorem Gate.patch (Q : Gate s q) (hy : Full y) (b : OBall coarse 1 y 1)
    (g : Around y i) (t : Ev (pin.op y = y))
    (k : W (mark i) * X opPath (pin.op (Q.mat y)) ≲[faint] a) :
    Patch s q i y a := by
  have f := Q.good.smooths hy b g
  refine ⟨pin.op (y - Q.mat y), ?_, f.rough₁ pin_good.smooth.rough,
    .of_forall (pin.cone _), .of_forall (pin.tt _), ?_, ?_⟩
  · exact (g.sub (g.op Q.good.deep (Q.mass.mono finer) b)).op pin.deep
      (.of_mbd (.of_forall pin.mbd)) f.oball
  · have p : First y := hy 1
    have z : X opPath (y - Q.mat y) ≲[faint] X opPath y + X opPath (Q.mat y) :=
      .of_le (.of_forall (Xr_nonneg ..))
        ((Ev.and p (p.ap Q.cheap)).mono fun s => Xr_sub_le _ _ s.1 s.2)
    have c := pin_good.steady.bound 1 (of_band f).first
    simp only [one_mul] at c
    exact (c.trans z).trans (.add .rfl (Q.good.Xbound hy))
  · exact .trans (.of_ev_eq (t.mono fun e => by
      change W (mark i) * X opPath (y - pin.op (y - Q.mat y)) = _
      rw [map_sub, e, sub_sub_cancel])) k

theorem Win.patch (k : Win s e x a) (h : Stock x) (p : Slide) (i : HPane) :
    Patch s p i (Wide i (pen s e x)) (N ^ (-kap/10) * a) := by
  have b := h.pen_ball s e
  have t := smooth_Wide (I := WaveIx) coarse i
  exact (Gate.get s p).patch (t.ready.ap (h.pen_all s e))
    (by simpa only [one_mul] using (lbd_shift t.shift).ap b)
    (around_Wide i b) (h.pin_wide s e i) (k.path pin_good _ i)

theorem Win.book (k : Win s e x a) (h : Stock x) :
    Book s e x (N ^ (-kap/10) * a) where
  bill q i := let ⟨_, c, g, _, _, _, f⟩ := k.patch h q i; ⟨_, c, g, f⟩
  tail := k.tail

/-! ## Restricted tests -/

theorem Silk.motif (h : Silk x) : Motif 8 x := .of_full h.all.conorm (h _)

theorem near_bar (h : Near x i) : Near (cbar x) i := by
  intro j e
  obtain ⟨b, g, p⟩ := h j e
  refine ⟨b, g.mono (fun z => ?_), p⟩
  have a := z.cbar .one
  rwa [← cbarMat_ap_cbar (.of_rowFin (pane_narrow j).rowFin),
    Soft.shutter_cbarMat (pane_narrow j).toShutter] at a

theorem bw_bar {l p : Hy ℝ} (h : FullBw l p x) : FullBw l p (cbar x) := by
  have c : Coeff faint 1 (fun _ => Swap.matrix (I := WaveIx)) := .const (.const _)
  simp only [cbar_eq, swapOp_eq]
  exact h.bar.rough₁ c.rough_matrixOp

theorem Test.tiny (h : Test s e i p v) (f : Load x v) (g : Around y i) (b : Fine s p i y) :
    ‖pair x y‖ ≺[coarse] 1 := by
  let k := load_snow (of_band b)
  have m : Narrow s p i _ := ⟨k.region.mpr g, _, k, b⟩
  have t := (f.pairing k).eq_zero.mp (h.rejects m)
  have u := (f.pairing_im k).eq_zero.mp (by rw [ip_rot, h.rejects (gentleJ.narrow m), neg_zero])
  exact Tiny.of_bound (Tiny.add (Tiny.of_bound t (.abs .rfl)) (Tiny.of_bound u (.abs .rfl)))
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (Complex.norm_le_abs_re_add_abs_im _)))

def report [Period] (x : Wave) : Wave := cbar (pin.op x)

theorem report_bra [Period] (x y : Wave) : cbra (report x) y = pair (pin.op x) y := by
  rw [cbra, report, cbar_cbar]

/-- A representative suited to raw equation tests. -/
structure Samples (s : SeasonSlot) (e : Slide) (i : HPane) (p : Slide)
    (v : Snow) (x : Hy Wave) : Prop where
  test : Test s e i p v
  cost : Z v ≾ 1
  load : Load x v

namespace Samples

variable (s' : Samples s e i p v x)
include s'

theorem pinned : Samples s e i p (hoist pin.op v) (pin.op x) :=
  ⟨s'.test.ap pin_good.gentle pin_good.sym,
    (pin_good.free.path _).trans s'.cost, pin_good.rep.ap s'.load⟩

theorem motif : Motif 8 (report x) := s'.pinned.load.silk.motif.cbar

theorem near : Near (report x) i :=
  near_bar (s'.pinned.load.here.mp s'.pinned.test.here)

theorem size : X opPath (report x) ≲[faint] 1 :=
  .trans (.of_ev_eq ((Xr_cbar.and s'.pinned.load.silk.first).mono fun p => p.1 1 _ p.2))
    (s'.pinned.cost.rescue s'.pinned.load.path .one one_ne_zero)

omit s' in
theorem cone (x : Hy Wave) : Ev (InCone 0.29 (report x)) :=
  .of_forall (by intro; rw [report, pin.real_ap]; exact (pin.cone _).mono (by norm_num [pin]))

omit s' in
theorem tt (x : Hy Wave) : Ev (IsTT (report x)) :=
  .of_forall (by intro; rw [report, pin.real_ap]; exact pin.tt _)

theorem tiny (g : Around y i) (b : Fine s p i y) :
    ‖cbra (report x) y‖ ≺[coarse] 1 := by
  simp only [report_bra]; exact s'.pinned.test.tiny s'.pinned.load g b

theorem return_bound (hy : Stock y) (z : Spice)
    (h : W (mark i) * ‖cbra (report x) ((opPi + z.f.op) y)‖ ≲[faint] a) :
    W (mark i) * (pair x ((opPi + z.f.op) y)).re ≲[faint] a := by
  refine .trans (.mul .rfl (.of_abs_le ?_)) h
  filter_upwards [force_pair hy s'.load.silk.all z] with _ e
  rw [report_bra, e]
  exact (Complex.abs_re_le_norm _).trans (le_abs_self _)

end Samples

theorem Samples.muster (h : Samples none e i p v x)
    (b : FullBw (seam e (mark i)) (seam e (mark i)) x) :
    MusterTest e i p (report x) :=
  ⟨h.motif, h.near, cone _, tt _, h.size,
    bw_bar (b.rough₁ pin_good.smooth.rough), fun _ => h.tiny⟩

/-! ## The leakage step -/

theorem residual_leak (lt : e < d) (h : Stock x) (w : MusterWork x a d z.f) :
    Residual none e z x a := by
  intro i p v t c
  obtain ⟨y, g, b⟩ := t.through.thin rfl
  have k : Samples none e i p v y := ⟨t, c, g⟩
  exact ⟨_, g, k.return_bound h z (w.residual e lt i p _ (k.muster b))⟩

theorem stock_leak (h : Muster x a) : Stock x := ⟨h.motif, h.cone, h.tt⟩

theorem input_leak (lt : e < d) (ha : Central a)
    (h : Muster x a) (w : MusterWork x a d z.f) :
    Input none d e z x a where
  central := ha
  lt := lt
  cone := h.cone
  warm := h.warm
  book := ⟨fun q i => h.bill d i q, h.tail d⟩
  residual := residual_leak lt (stock_leak h) w
  upper _ _ Q := w.upper _ _ Q.good

theorem win_leak (ha : Central a) (h : Muster x a)
    (w : ∀ d, ∃ v : Hy Veil, MusterWork x a d v) (e : Slide) : Win none e x a := by
  obtain ⟨d, lt⟩ := exists_gt e
  obtain ⟨v, f⟩ := w d
  exact (input_leak (z := ⟨v, f.veil⟩) lt ha h f).win (stock_leak h).h2

omit [Span] [GoodSpan] in
theorem musterAPI : MusterAPI where
  improve _ _ p c h w u i d := (win_leak ⟨p,c⟩ h w u).patch (stock_leak h) d i
  improve_tail _ _ p c h w u i := (win_leak ⟨p,c⟩ h w u).tail i

/-! ## Year's two attenuations -/

open Radius

theorem narrow_low (h : Region i v) (f : Season) (p : Slide) :
    Narrow (some f) p i (v - (lo f).high v) :=
  let b := (RatioAPI.low_lt_axle f p (mark i)).bound
  ⟨h.sub ((lo f).loc.region h), ((lo f).smooths v).widen (RatioAPI.axes ..).toAxes b b⟩

theorem Test.year (t : Test (some f) e i p v) : (lo f).high v = v := by
  refine (sub_eq_zero.mp (of_null ?_)).symm
  have b := narrow_low (narrow_low t.here.region f p).region f p
  rw [sub_ip, (lo f).sym, ← ip_sub, t.rejects b]

theorem report_hicut [Period] (r : ℝ) (x : Wave) :
    report (hicut r x) = hicut r (report x) := by
  have h : pin.op ⊚ hicut r = hicut r ⊚ pin.op := by
    rw [Pin.op, projectTT_eq, coneBump, csp_eq, cjoint_mul, cjoint_mul_hicut]
  rw [report, report, ← pin.rowFin.mul_ap, h, (rowFin_hicut _).mul_ap,
    ← cbarMat_ap_cbar (.of_rowFin (rowFin_hicut r)), Corners.cbarMat_hicut]

theorem Test.sample_year (t : Test (some f) e i p v) (c : Z v ≾ 1) :
    ∃ x : Hy Wave, Samples (some f) e i p v x ∧ YearTest f i (report x) := by
  have h := (lo f).rep.ap v.p
  rw [t.year] at h
  have g : Samples (some f) e i p v _ := ⟨t, c, h⟩
  refine ⟨_, g, g.motif, g.near, Samples.cone _, Samples.tt _, g.size, ?_⟩
  filter_upwards [(lo f).pos] with _ p k lt
  rw [report_hicut]
  exact hicut_zero p _ lt.le

structure Year (f : Season) (z : Spice) (x : Hy Wave) (r : Hy ℝ) : Prop where
  stock : Stock x
  warm : Warm x
  equation (i : HPane) (t : Hy Wave) (ht : YearTest f i t) :
    W (mark i) * ‖cbra t ((opPi + z.f.op) x)‖ ≲[faint] r

theorem Year.win (h : Year f z x r) (ha : Central a)
    (p : r ≲[faint] N ^ (-kap/2) * a)
    (b : Book (some f) d x a) (lt : e < d) :
    Win (some f) e x a :=
  Input.win (d := d) (z := z) {
    central := ha
    lt := lt
    cone := h.stock.cone
    warm := h.warm
    book := b
    upper := by simp
    residual := by
      intro i q v t c
      obtain ⟨y, g, k⟩ := t.sample_year c
      exact ⟨_, g.load, g.return_bound h.stock z ((h.equation _ _ k).trans p)⟩
  } h.stock.h2

theorem Book.mono (h : Book s e x a) (p : a ≲[faint] r) :
    Book s e x r where
  bill q i := let ⟨_, g, b, t⟩ := h.bill q i; ⟨_, g, b, t.trans p⟩
  tail i := (h.tail i).trans p

def initial (x : Hy Wave) : Hy ℝ := m ^ (-3 : ℝ) * X opPath x

theorem Stock.initial_poly (h : Stock x) : initial x ≲[coarse] 1 :=
  .mul_right (by price []) (X_le_full h.h1)

theorem Stock.seed (h : Stock x) (f : Season) (e : Slide) :
    Book (some f) e x (initial x) where
  bill q i := by
    refine ⟨0, .zero, .zero (RatioAPI.axes ..).toAxes, ?_⟩
    have p := (steady_faint (steady_Wide i)).bound 1 (h.all 1)
    simp only [one_mul] at p
    simp only [pen_season, sub_zero]
    exact (W_bound i).mul p
  tail i := by
    simp only [pen_season, sub_self, map_zero]
    suffices ∀ [UIdx], wnorm 1 (0 : Wave) = 0 by simp only [this, mul_zero]; exact .zero
    intro
    simp

theorem Year.iterate (h : Year f z x r) (ha : Central a)
    (p : r ≲[faint] N ^ (-kap/2) * a)
    (n : ℕ) (g : (N ^ (-kap/10)) ^ n * initial x ≲[faint] a) (e : Slide) :
    Book (some f) e x a := by
  induction n generalizing a e with
  | zero =>
    exact (h.stock.seed _ _).mono (by simpa only [pow_zero, one_mul] using g)
  | succ n ih =>
    let b : Hy ℝ := N ^ (kap/10) * a
    have k : Central b := by
      unfold b
      exact ⟨by price [ha.pos], by price [ha.same]⟩
    have l : r ≲[faint] N ^ (-kap/2) * b := p.trans (by unfold b; price [])
    have t : (N ^ (-kap/10)) ^ n * initial x ≲[faint] b := by
      simp only [pow_succ'] at g
      unfold b
      price [g]
    obtain ⟨d, lt⟩ := exists_gt e
    exact ((h.win k l (ih k l t d) lt).book h.stock).mono (by unfold b; price [])

theorem Year.book (h : Year f z x r) (ha : Central a)
    (p : r ≲[faint] N ^ (-kap/2) * a) (e : Slide) :
    Book (some f) e x a := by
  have t : N ^ (-kap/10) ≺[faint] 1 := by price []
  have b : initial x / a ≲[coarse] 1 := by aprice [h.stock.initial_poly, ha.same]
  obtain ⟨n, g⟩ := Budget.exists_decay t b
  exact h.iterate ha p n (by aprice [g, ha.pos]) e

theorem Book.result (h : Book (some f) e x a) (hx : Stock x)
    (ha : Central a) (i : HPane) :
    W (mark i) * X opPath (hicut f.high (Wide i x)) ≲[faint] a := by
  obtain ⟨b, _, g, p⟩ := h.bill e i
  simp only [pen_season] at p
  have t := of_band g
  have l : First (Wide i x - b) :=
    First.sub (First.ap (hx.all 1) (wide_cheap i)) t.first
  have pos : Ev (0 < f.high) := (hi f).pos
  have m := moot_hicut pos (RatioAPI.axle_lt_high f _ _) g
  have s : Silk (hicut f.high b) := ((hi f).rep.ap (load_snow t)).silk
  have n := X_small (s 1) (tiny_wnorm m)
  have k := steady_faint (steady_hicut pos)
  have q := k.bound 1 l
  simp only [one_mul] at q
  have u : W (mark i) * X opPath (hicut f.high b) ≲[faint] a := by
    price [n, ha.same, W_bound i]
  have z := X_sum (l.ap (one_cheap k.shift)) s.first ((Budget.Bound.mul .rfl q).trans p) u
  simpa only [map_sub, sub_add_cancel] using z

theorem Year.high (h : Year f z x r) (hr : Central r) (i : HPane) :
    W (mark i) * X opPath (hicut f.high (Wide i x)) ≲[faint] N ^ (eps / 100) * r := by
  have g : Central (N ^ (eps / 100) * r) := ⟨by price [hr.pos], by price [hr.same]⟩
  exact (h.book g (by price []) ⟨1/2, by constructor <;> norm_num⟩).result h.stock g i

theorem Stock.warm (h : Stock x)
    (hs : ∀ i : HPane, Significant i → ¬ Active i → Moot (Wide i x)) : Warm x := by
  intro i c f
  have g := (agree_Wide i h.ball).symm.trans
    (agree_of_moot (hs i c (fun e => f ⟨i, e, .rfl⟩)))
  exact agree_zero_iff.mp g i .rfl

omit [Span] [GoodSpan] in
theorem yearAPI : YearAPI where
  attenuate _ v hv _ p hr hr' x hm hc ht hs he i :=
    let h : Stock x := ⟨hm, hc, ht⟩
    Year.high (z := ⟨v,hv⟩) ⟨h, h.warm hs, he⟩ ⟨p,hr,hr'⟩ i

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Leak.Energy.musterAPI
  SmoothBranching.ADS.Leak.Energy.yearAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy
