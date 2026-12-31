module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.MatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.FSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Render
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Shore
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Persist
import OAI.MathematicalPhysics.NewtonianGravity.Two.Orbit
import OAI.MathematicalPhysics.NewtonianGravity.GeographicAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.Bound

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Set
open scoped Topology

/-- At sufficiently good spins, a plant with access is rich in
matches. Also, each column can hit prescribed transverse tests. -/
@[expose] public def Start : Prop :=
  ∀ {T : Setup} {K : Set ℝ}, T.Good → T.h = -1 / 2 → T.m.total = 1 →
    Frame.CanSteer T → T.Exit K → K ⊆ Ioi 0 →
  ∀ᶠ u in 𝓝 1,
    ∀ {d} (s : D.Size d) {t : D.Token} {P : Plant d} {k N C},
      t.Valid → P.Valid k N C → P.p = T.param u → t.Wet T u P.cut →
      (∀ b, t.Access s b (plaque P b) (Metric.ball 0 P.R)) →
      Hits P T.main T.r ∧ ∃ ε, Rich P K ε

open Metric Triple
open scoped ContDiff FastNormed Pair PortCache FrameCache

/-! ## Linearization on the steering scale -/

section Analysis

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma zoom_margin (x t : E) :
    Tendsto (fun z : ℕ × E => (z.1 : ℝ) * ‖x + zoom z.1 • z.2 - x‖)
      (atTop ×ˢ 𝓝 t) (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h := h.const_mul 2
  rw [mul_zero] at h
  have a : Tendsto (fun i : ℕ => (i : ℝ) * zoom i) atTop (𝓝 0) := by
    refine h.congr (fun i => ?_)
    rw [Function.comp_apply, pow_one, ← mul_assoc, mul_div_cancel₀ _ two_ne_zero,
      ← neg_div]
    rfl
  have r := (a.comp (tendsto_fst (g := 𝓝 t))).mul tendsto_snd.norm
  rw [zero_mul] at r
  refine r.congr (fun z => ?_)
  rw [Function.comp_apply, add_sub_cancel_left, norm_smul,
    zoom, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]

lemma zoom_ball (x t : E) :
    ∀ᶠ z : ℕ × E in atTop ×ˢ 𝓝 t, x + zoom z.1 • z.2 ∈ closedBall x (z.1 : ℝ)⁻¹ := by
  filter_upwards [(zoom_margin x t).eventually (gt_mem_nhds zero_lt_one),
    (tendsto_natCast_atTop_atTop.comp tendsto_fst).eventually (eventually_gt_atTop (0 : ℝ))]
    with z hz hi
  rw [mem_closedBall, dist_eq_norm, inv_eq_one_div]
  exact (le_div_iff₀' hi).mpr hz.le

/-- Linearization across steering maps. -/
lemma focus_linear [FiniteDimensional ℝ E] {x : E} {y : F}
    {M : E →L[ℝ] F} {f : ℕ → E → F}
    (hb : ∀ᶠ i : ℕ in atTop, ∀ z ∈ closedBall x (i : ℝ)⁻¹, CBound 2 (f i) z i)
    (hy : ∀ᶠ i in atTop, dist (f i x) y ≤ Real.exp (-i))
    (hm : Tendsto (fun i => fderiv ℝ (f i) x) atTop (𝓝 M)) :
    Focus (fun i u => f i (x + zoom i • u)) y M := by
  have hb₀ := ((tendsto_fst.eventually hb).and (zoom_ball x 0)).mono fun z hz =>
    hz.1 _ hz.2
  apply Focus.secant
  · refine squeeze_zero_norm' ?_ zoom_tendsto
    filter_upwards [hy] with i hi
    rw [norm_smul, norm_inv, zoom, Real.norm_of_nonneg (Real.exp_pos _).le,
      inv_mul_le_iff₀ (Real.exp_pos _), ← dist_eq_norm, ← Real.exp_add, add_halves]
    exact hi
  · exact hb₀.mono fun _ h => h.1.differentiableAt (by norm_num)
  apply CConv.of_pt (.of_forall fun _ => contDiffAt_const)
  · filter_upwards [hb₀] with z h
    have c : ContDiff ℝ 0 (fun u => x + zoom z.1 • u) :=
      contDiff_const.add (contDiff_const.smul contDiff_id)
    exact (h.fderiv.1.of_le (by simp)).comp z.2 c.contDiffAt
  refine .of_forall fun t j hj => ?_
  have : j = 0 := by simpa using hj
  subst j
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  refine (LinearIsometryEquiv.continuous _ |>.tendsto M).comp ?_
  apply (hm.comp tendsto_fst).congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (zoom_margin x t)
  filter_upwards [zoom_ball x t, tendsto_fst.eventually hb] with z hz h
  rw [dist_comm, dist_eq_norm]
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (h y hy).fderiv.1.differentiableAt (by simp))
    (fun y hy => (h y hy).fderiv.norm_fderiv_le le_rfl)
    (mem_closedBall_self (by positivity)) hz

open ContinuousLinearMap in
lemma slice_bound {f : E × F → G} {x y C} (h : CBound 2 f (x, y) C) :
    CBound 2 (fun y => f (x, y)) y C := by
  have a : CBound 2 f ((x, 0) + inr ℝ E F y) C := by
    rw [inr_apply, Prod.mk_add_mk, zero_add, add_zero]
    exact h
  simpa only [inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
    a.translate.comp_clm (norm_inr_le_one ..)

end Analysis

/-! ## Routes -/

variable {T : Setup} {u : ℝ} {H K : Harbor} {m : M} {h j w : ℝ}
  {x y : Pair} {A : FrmLin}

/-- A family of genuine passages with prescribed effect on zooming in. -/
def Route (H K : Harbor) (m : M) (h j w : ℝ) (x y : Pair) (A : FrmLin) : Prop :=
  ∃ F : ℕ → Cross 3, ∃ l : ℕ → Filter (Port 3),
    (∀ᶠ i in atTop, (F i).Passes H K m h j 1 (l i)) ∧
    (∀ᶠ z in atTop ×ˢ 𝓝 0, 𝓝 (aim 3 x + zoom z.1 • z.2, 0, w) ≤ l z.1) ∧
    Focus (fun i t => (F i (aim 3 x + zoom i • t, 0, w)).1)
      (aim 3 y) (FrmLin.full A)

namespace Route

lemma lift_ball {r} {z : Center 3} (hz : z ∈ closedBall (aim 3 x) r) (u : ℝ) :
    (u, z, (0 : Pair)) ∈ closedBall (u, aim 3 x, (0 : Pair)) r :=
  have hr := dist_nonneg.trans (mem_closedBall.mp hz)
  max_le ((dist_self _).trans_le hr) (max_le hz ((dist_self _).trans_le hr))

/-- Read desired point and full center derivative from the frame. -/
lemma read {F : Cross 3}
    (hf : F.Passes H K m h j 1 (𝓝 (aim 3 x, (0 : Pair))))
    {r} (e : dist (F.push (x, 1) 0) (y, A) ≤ r) :
    dist (F (aim 3 x, (0 : Pair))).1 (aim 3 y) ≤ r ∧
    fderiv ℝ (fun z => (F (z, 0)).1) (aim 3 x) =
      FrmLin.full (F.push (x, 1) 0).2 := by
  refine ⟨max_le ((le_max_left ..).trans e) ?_,
    (Cross.hasFDerivAt_block hf.diff).fderiv.trans ?_⟩
  · rw [hf.planar_iff.mp rfl]
    exact (dist_self _).trans_le (dist_nonneg.trans e)
  · change _ = FrmLin.full (FrmLin.restrict _ * 1)
    rw [mul_one]
    exact (hf.diag rfl).1.symm

lemma steering {F : ℕ → ℝ → Cross 3}
    (h : ∀ᶠ i : ℕ in atTop, Frame.Steered T 2 1 i u (x, 1) (y, A) (F i)) :
    Route T.main T.main T.m T.h (T.spin u) 0 x y A := by
  let U (i : ℕ) := closedBall (u, aim 3 x, (0 : Pair)) (i : ℝ)⁻¹
  have pass : ∀ᶠ i in atTop, T.Realizes (F i) (𝓝ˢ (U i)) := by
    filter_upwards [h] with i hi
    have p := hi.realizes
    rw [Real.rpow_neg_one] at p
    exact p
  refine ⟨fun i => F i u, fun i => comap (Prod.mk u) (𝓝ˢ (U i)),
    pass.mono (fun _ p => p.restrict tendsto_comap), ?_, ?_⟩
  · filter_upwards [zoom_ball (aim 3 x) 0] with z hz
    exact map_le_iff_le_comap.mp ((tendsto_const_nhds.prodMk_nhds tendsto_id).mono_right
      (nhds_le_nhdsSet (lift_ball hz u)))
  have r := (pass.and h).mono fun i hp =>
    read ((hp.1.mono (nhds_le_nhdsSet (mem_closedBall_self (by positivity)))).passes)
      hp.2.error
  refine focus_linear (f := fun i z => (F i u (z, 0)).1) ?_ (r.mono fun _ h => h.1) ?_
  · filter_upwards [h] with i hi z hz
    have b := hi.bound
    rw [Real.rpow_one, Real.rpow_neg_one] at b
    have h := slice_bound (b _ (lift_ball hz u))
    exact (CBound.comp_clm (A := ContinuousLinearMap.inl ℝ (Center 3) Pair) (z := z) h
      (ContinuousLinearMap.norm_inl_le_one ..)).fst
  · have t : Tendsto (fun i => (F i u).push (x, 1) 0) atTop (𝓝 (y, A)) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun _ h => h.error)
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
    exact ((FrmLin.full.continuous.tendsto _).comp t.snd_nhds).congr'
      (r.mono fun _ h => h.2.symm)

def Supply (T : Setup) (u : ℝ) : Prop :=
  ∀ {x y : Pair}, ‖x‖ < T.r → ‖y‖ < T.r →
    ∀ {A : FrmLin}, A.Good → Route T.main T.main T.m T.h (T.spin u) 0 x y A

-- So we can route with arbitrary frames.
lemma supply (h : Frame.CanSteer T) : ∀ᶠ u in 𝓝 1, Supply T u := by
  obtain ⟨_, hs, h⟩ := h
  filter_upwards [hs] with u hu x y hx hy A ha
  have r := tendsto_natCast_atTop_atTop.eventually
    (h 2 (max ‖(1 : FrmLin)‖ ‖A‖) 1 zero_lt_one)
  obtain ⟨_, hf⟩ := select (r.mono fun _ h =>
    h _ hu (x, 1) ⟨FrmLin.good_one, hx.le, le_max_left ..⟩
      (y, A) ⟨ha, hy.le, le_max_right ..⟩)
  exact steering hf

lemma fixed {F : Cross 3}
    (p : F.Passes H K m h j 1 (𝓝 (aim 3 x, 0, w)))
    (e : (F (aim 3 x, 0, w)).1 = aim 3 y) :
    ∃ A : FrmLin, A.Good ∧ Route H K m h j w x y A := by
  obtain ⟨s, hs, hp⟩ := p.exists_principal
  obtain ⟨d, g⟩ := p.diag rfl
  refine ⟨_, g, fun _ => F, fun _ => 𝓟 s, .of_forall (fun _ => hp), ?_, ?_⟩
  · have t := (Focus.model (aim 3 x)).plain.tendsto.prodMk_nhds
      (tendsto_const_nhds (x := ((0 : ℝ), w)))
    exact (t.eventually (eventually_eventually_nhds.mpr hs)).mono fun _ =>
      le_principal_iff.mpr
  · rw [d, ← (Cross.hasFDerivAt_block p.diff).fderiv, ← e]
    have c : ContDiffAt ℝ ∞ (fun z => (F (z, 0, w)).1) (aim 3 x) :=
      (p.contDiffAt.comp (aim 3 x) (contDiffAt_id.prodMk contDiffAt_const)).fst
    exact Focus.of_smooth (c.of_le (by simp))

-- The last passage need not be adjustable, but we
-- retain a block-diagonal Jacobian.
lemma sends (h : T.Sends u H w (aim 3 y)) :
    ∃ x : Pair, ‖x‖ < T.r ∧ ∃ A : FrmLin, A.Good ∧ Route T.main H T.m T.h (T.spin u) w x y A := by
  obtain ⟨⟨x, n⟩, hx, F, p, e⟩ := h
  have : n = 0 := p.planar_iff.mpr (congrArg Prod.snd e)
  subst n
  exact ⟨x, lt_of_le_of_lt (le_max_left ..) hx, fixed p e⟩

end Route

/-! ## Pushing along routes -/

variable {d : ℕ} {P : Plant d} {b : Bool} {e n : Pair}

def Profile (P : Plant d) (b : Bool) (H : Harbor) (w : ℝ) (x e n : Pair) : Prop :=
  ∃ f, Rendered P b H w f ∧ Focus f (aim d x) (line d e n)

lemma along {f : ℕ → Tang d → Center 3} {L} (h : Focus f (aim 3 x) L)
    {F : ℕ → Cross 3} {l : ℕ → Filter (Port 3)}
    (hr : ∀ᶠ z in atTop ×ˢ 𝓝 0, 𝓝 (aim 3 x + zoom z.1 • z.2, 0, w) ≤ l z.1)
    (hc : Focus (fun i t => (F i (aim 3 x + zoom i • t, 0, w)).1)
      (aim 3 y) (FrmLin.full A)) :
    (∀ᶠ z in atTop ×ˢ 𝓝 0, 𝓝 (f z.1 z.2, 0, w) ≤ l z.1) ∧
    Focus (fun i t => (F i (f i t, 0, w)).1)
      (aim 3 y) (fun t => FrmLin.full A (L t)) := by
  refine ⟨?_, h.thenMap (g := fun i z => (F i (z, 0, w)).1) hc⟩
  have t := h.conv.tendsto_nhds
  rw [h.center] at t
  exact (t.eventually hr).mono fun z hz => by
    rw [← Focus.zoom_lens (f := f) (y := aim 3 x)]
    exact hz

-- After the route, line vectors are just transformed
-- by its matrix blocks.
lemma Profile.transport (s : D.Size d) (hs : H.IsSeam)
    (h : Profile P b H 0 x e n)
    (route : Route H K P.p.mass (-1 / 2) P.p.1 w x y A) :
    Profile P b K w y (A.1 e) (A.2 n) := by
  obtain ⟨f, paint, focus⟩ := h
  obtain ⟨F, l, pass, r, c⟩ := route
  cases s with
  | space =>
    obtain ⟨room, foc⟩ := along focus r c
    refine ⟨_, paint.push hs pass room, ?_⟩
    have he : (fun t => FrmLin.full A (line 3 e n t)) = ⇑(line 3 (A.1 e) (A.2 n)) :=
      funext fun t => Prod.ext (map_smul A.1 t.1 e) (map_smul A.2 t.2 n)
    exact he ▸ foc
  | plane =>
    have i := focus.post Center.incl.contDiff.contDiffAt
    rw [ContinuousLinearMap.fderiv] at i
    obtain ⟨room, foc⟩ := along i r c
    refine ⟨_, paint.push hs (pass.mono fun _ p => p.plane tendsto_comap) ?_, ?_⟩
    · exact room.mono fun _ h => map_le_iff_le_comap.mp
        ((Port.incl.continuous.tendsto _).mono_right h)
    · let L := ContinuousLinearMap.fst ℝ Pair Pair
      have he : (fun t => L (FrmLin.full A (Center.incl (line 2 e n t)))) =
          ⇑(line 2 (A.1 e) (A.2 n)) :=
        funext fun t => map_smul A.1 (show ℝ from t) e
      have f := foc.post L.contDiff.contDiffAt
      rw [ContinuousLinearMap.fderiv, he] at f
      exact f

/-- Full palette at a planar point. -/
def Palette (P : Plant d) (b : Bool) (H : Harbor) (w : ℝ) (x : Pair) : Prop :=
  ∀ e n, e ≠ 0 → n ≠ 0 → Profile P b H w x e n

lemma Palette.transport (s : D.Size d) (hs : H.IsSeam)
    (h : Palette P b H 0 x)
    (route : Route H K P.p.mass (-1 / 2) P.p.1 w x y A) (ha : A.Good) :
    Palette P b K w y := by
  have pre (B : Pair.End) (hb : B.det = 1) {v} (hv : v ≠ 0) :
      ∃ v₀, v₀ ≠ 0 ∧ B v₀ = v := by
    obtain ⟨z, rfl⟩ := ((Pair.isInvertible_iff B).mpr (hb.symm ▸ one_ne_zero)).surjective v
    exact ⟨z, by rintro rfl; exact hv (map_zero B), rfl⟩
  intro e n he hn
  obtain ⟨_, pe, rfl⟩ := pre A.1 ha.1 he
  obtain ⟨_, pn, rfl⟩ := pre A.2 ha.2 hn
  exact (h _ _ pe pn).transport s hs route

open Pair in
lemma sends_line (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ B : Pair.End, B.det = 1 ∧ B x = y := by
  have col {z : Pair} (hz : z ≠ 0) : ∃ C : Pair.End, C.det = 1 ∧ C e₁ = z := by
    obtain ⟨v, hv⟩ := exists_area_ne_zero hz
    refine ⟨cols (z, (area z v)⁻¹ • v), ?_, cols_e₁ _⟩
    rw [det_cols, map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  obtain ⟨B, hb, rfl⟩ := col hx
  obtain ⟨C, hc, rfl⟩ := col hy
  refine ⟨C * adj B, ?_, ?_⟩
  · rw [det_mul, det_adj, hb, hc, mul_one]
  · rw [← mul_apply_pair, mul_assoc, adj_mul_cancel hb, mul_one]

-- Given routing with arbitrary frames, we can aim
-- these vectors.
lemma Spark.palette (s : D.Size d) (hs : H.IsSeam) {r} (h : Spark P b H r)
    (rt : ∀ {x}, ‖x‖ < r → ∀ {A : FrmLin}, A.Good →
      Route H H P.p.mass (-1 / 2) P.p.1 0 x y A) :
    Palette P b H 0 y := by
  obtain ⟨f, S, z, e₀, n₀, ren, hz, bz, sm, e', n', g⟩ := h
  have foc := Focus.of_smooth sm
  rw [g.fderiv, hz] at foc
  have pr : Profile P b H 0 z e₀ n₀ := ⟨_, ren.begin, foc⟩
  intro e n he hn
  obtain ⟨B, hb, rfl⟩ := sends_line e' he
  obtain ⟨C, hc, rfl⟩ := sends_line n' hn
  have step := pr.transport s hs (rt bz (A := (B, C)) ⟨hb, hc⟩)
  exact step

/-! ## Taking orientation into account -/

lemma orient_aim (s : D.Size d) (b : Bool) (x) :
    orient d b (aim d x) = aim d (orient 2 b x) := by
  cases s with
  | plane => rfl
  | space =>
    cases b
    · rfl
    change Center.back 3 (x, 0) = (Center.back 2 x, 0)
    rw [Center.back_three, Center.back_two]
    exact Prod.ext rfl (Prod.ext rfl (neg_zero))

lemma orient_line (s : D.Size d) (b) (he : e ≠ 0) (hn : n ≠ 0) :
    ∃ e₁ n₁, e₁ ≠ 0 ∧ n₁ ≠ 0 ∧ (fun t => orient d b (line d e n t)) = ⇑(line d e₁ n₁) := by
  cases b
  · exact ⟨e, n, he, hn, rfl⟩
  have ne (x : Pair) (hx : x ≠ 0) : Center.back 2 x ≠ 0 :=
    fun h => hx (by rw [← Center.back_back (d := 2) x, h, map_zero])
  refine ⟨_, _, ne _ he, neg_ne_zero.mpr (ne _ hn), funext fun t => ?_⟩
  cases s with
  | plane => exact map_smul (Center.back 2) (show ℝ from t) e
  | space =>
    change Center.back 3 (t.1 • e, t.2 • n) = (t.1 • Center.back 2 e, t.2 • -Center.back 2 n)
    rw [smul_neg, ← map_smul, ← map_smul, Center.back_three, Center.back_two, Center.back_two]
    exact Prod.ext rfl (Prod.ext (neg_neg _).symm rfl)

-- Diagonalize to realize these profiles on the nose as
-- limits for genuine shots; undo reversal if receiving.
lemma aim_target (s : D.Size d) {ε}
    (pal : ∀ b {x}, ‖x‖ < ε → Palette P b H w x) (hy : ‖y‖ < ε) :
    Target P H w (aim d y) := by
  intro e n he hn b
  obtain ⟨_, _, e', n', eq⟩ := orient_line s b he hn
  obtain ⟨_, paint, foc⟩ := pal b ((norm_orient (d := 2) b y).trans_lt hy) _ _ e' n'
  apply paint.to_shots
  rw [eq, orient_aim s]
  exact foc

/-- The targeting conclusions used for both kinds of matches. -/
theorem targeting (hs : T.main.IsSeam) (h : Frame.CanSteer T) :
    ∀ᶠ u in 𝓝 1,
    ∀ {d} (_ : D.Size d) {P : Plant d},
      P.p.mass = T.m → T.h = -1 / 2 → P.p.1 = T.spin u →
      (∀ b, Spark P b T.main T.r) →
      (∀ {x}, ‖x‖ < T.r → Target P T.main 0 (aim d x)) ∧
        (∀ {H w ε}, T.Access u H w ε → ∀ {x}, ‖x‖ < ε → Target P H w (aim d x)) := by
  filter_upwards [Route.supply h] with u rt d s P hm hh hj spark
  have pal b {x} (hx : ‖x‖ < T.r) : Palette P b T.main 0 x :=
    (spark b).palette s hs fun {_} hz {_} ha => by
      rw [hm, ← hh, hj]
      exact rt hz hx ha
  refine ⟨fun {_} => aim_target s pal, fun {_ _ _} acc {_} => aim_target s ?_⟩
  intro b x hx
  have xs : ‖aim 3 x‖ = ‖x‖ :=
    max_eq_left ((norm_zero (E := Pair)).trans_le (norm_nonneg x))
  obtain ⟨_, hz, _, ha, r⟩ := Route.sends (acc _ (xs.trans_lt hx)).2
  rw [← hm, hh, ← hj] at r
  exact Palette.transport s hs (pal b hz) r ha

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

/-! ## Assembly -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

public theorem rootSpec : EpochAPI → RootSpec := by
  intro ep d hd P k N C valid
  exact roots valid hd (ep.atDim hd)

open Filter Metric Set Triple
open scoped Topology FastNormed Pair

variable {d : ℕ} {P : Plant d} {s : Split} {ε : ℝ}

open Geographic in
lemma choose_para (hd : d = 2 ∨ d = 3) (s : Split)
    {p} (hp : Param.Valid p) (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ z : Pair, ‖z‖ < ε ∧ z.2 ≠ 0 ∧ ∀ᶠ c in 𝓝 (aim d z), Suitable s η p c := by
  have t : Tendsto (fun x : ℝ => ((0 : ℝ), x)) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have a : Tendsto (fun x => aim d (0, x)) (𝓝[≠] 0) (𝓝 0) := by
    rw [← map_zero (Center.pack d)]
    exact ((Center.pack d).continuous.tendsto 0).comp (t.prodMk_nhds tendsto_const_nhds)
  have b := ((analyticAt_stereo _).continuousAt.tendsto.comp a).snd_nhds.norm
  rw [(stereo_snd_eq_zero_iff hd _).mpr (map_zero _), norm_zero] at b
  obtain ⟨x, hx, hz, h⟩ := (eventually_mem_nhdsWithin.and
    ((t.eventually (ball_mem_nhds _ hε)).and (b.eventually (gt_mem_nhds (s.k_pos hp.2))))).exists
  have g : Suitable s η p (aim d (0, x)) := by
    refine ⟨norm_pos_iff.mpr (mt (stereo_snd_eq_zero_iff hd _).mp (pp_aim hd hx)), h, ?_⟩
    rw [area_aim hd, zero_div, Real.arcsin_zero, abs_zero]
    exact hη
  exact ⟨_, mem_ball_zero_iff.mp hz, hx,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (g.persist hp)⟩

lemma wave_in_ball {m : M} (hm : m.Pos) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : Pair, ‖z‖ < δ → ∀ s w, ‖Center.scaleP 2 (endAction s m w) z‖ < ε := by
  have h : ∀ᶠ z : Pair in 𝓝 0, ∀ s w, ‖Center.scaleP 2 (endAction s m w) z‖ < ε := by
    refine eventually_all.mpr fun s => ?_
    let L := Center.scaleP 2 (s.k m)
    have t := (L.continuous.tendsto 0).norm
    rw [map_zero, norm_zero] at t
    filter_upwards [t.eventually (gt_mem_nhds hε)] with z hz w
    have h : endAction s m w ≤ s.k m :=
      div_le_self (s.k_pos hm).le (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))
    refine lt_of_le_of_lt ?_ hz
    refine max_le_max le_rfl ?_
    change ‖endAction s m w * z.2‖ ≤ ‖s.k m * z.2‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (s.k_pos hm).le,
      Real.norm_of_nonneg (endAction_pos s hm w).le]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨δ, hδ, fun _ hz => h (mem_ball_zero_iff.mpr hz)⟩

lemma scale_aim (hd : d = 2 ∨ d = 3) (a z) :
    Center.scaleP d a (aim d z) = aim d (Center.scaleP 2 a z) := by
  rcases hd with rfl | rfl
  · rfl
  · exact Prod.ext rfl (Prod.ext rfl (mul_zero _))

lemma of_plane (hd : d = 2 ∨ d = 3) {c} (h : Center.pair2 d c = 0) :
    ∃ z, aim d z = c ∧ ‖z‖ ≤ ‖c‖ := by
  rcases hd with rfl | rfl
  · exact ⟨c, rfl, le_rfl⟩
  · exact ⟨c.1, Prod.ext rfl h.symm, le_max_left ..⟩

/-- The match conclusions for a plant with access. -/
public theorem start : EpochAPI → HyperAPI → PassageSpec → Start := by
  rintro ep hy pa T K good hh hm steer ⟨ε, hε, exit⟩ speed
  filter_upwards [exit, targeting good.seam steer] with
    u out shoot d s t P k N C tok valid hp wet access
  have hd : d = 2 ∨ d = 3 := by cases s; exact .inl rfl; exact .inr rfl
  have r := rootSpec ep hd valid
  have mass : P.p.mass = T.m := by rw [hp]; exact Param.mass_ofMass _ hm
  obtain ⟨main, goal⟩ := shoot s mass hh (by rw [hp]; rfl)
    (fun b => Initial.spark ep r hh hm hp tok wet (access b))
  have ed := ep.atDim hd
  refine ⟨hits hd ed r ?_, ?_⟩
  · intro c hc pl
    obtain ⟨_, rfl, le⟩ := of_plane hd pl
    exact @main _ (le.trans_lt hc)
  -- Normalized targets across all speeds fit in a common terminal window.
  obtain ⟨δ, hδ, small⟩ := wave_in_ball r.base.params.2 hε
  have src : Source P K δ := by
    refine ⟨r.base, speed, ?_⟩
    intro j hj w hw z hz _
    obtain ⟨H, split, wave, get⟩ := out.wave j hj w hw
    rw [hh, ← mass, ← endAction_eq] at get
    refine ⟨H, wave, split, ?_⟩
    dsimp only
    rw [scale_aim hd]
    exact @goal _ _ _ get _ (small z hz j w)
  refine ⟨δ, hδ, ?_, src, fun other => Source.pair hd ed hy (pa hd) src other⟩
  -- Both walls also give parabolic windows.
  intro j hj η hη
  obtain ⟨H, rfl, para, get⟩ := out.para j hj
  obtain ⟨z, hz, nz, ok⟩ := choose_para hd H.split r.base.params hε hη
  exact ⟨H, para_at hd ed r para nz (@goal _ _ _ get _ hz) ok⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
