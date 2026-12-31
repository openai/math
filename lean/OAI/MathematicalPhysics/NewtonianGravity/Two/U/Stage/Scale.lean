module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Tune
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

open Filter Symp Transmit
open scoped ContDiff Topology

variable {a b : Mode} {n N : ℕ} [NeZero n] [NeZero N]

/-! ## Quadratic gauges -/

def jet (f : Q → Q) (x y : Q) :=
  f x + fderiv ℝ f x (y-x) +
    (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x (y-x) (y-x)

private theorem jet_chart {f : Q → Q} {x : Q}
    (hf : ContDiffAt ℝ ω f x)
    (hs : ∀ᶠ y in 𝓝 x, adjL (fderiv ℝ f y) = fderiv ℝ f y) :
    Canonical (kick (jet f x)) := by
  refine kick_isChart (by unfold jet; cd) ?_
  intro y u v
  have d : fderiv ℝ (jet f x) y = fderiv ℝ f x + fderiv ℝ (fderiv ℝ f) x (y-x) := by
    refine ContinuousLinearMap.ext fun z => ?_
    unfold jet
    fd lhs
    vector [hf.isSymmSndFDerivAt_of_omega]
  have h2 := AutoDiff.diffEq ℝ hs (y-x)
  fd [hf] at h2
  rw [← adj_inner_left, ← adjL_apply, d, map_add, hs.self_of_nhds, h2]

variable {ι : Type} {l : Filter ι}

theorem side_zero (rev) : side rev (0:Q) = 0 := by cases rev <;> simp

theorem cConv_side {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : ι → E → Q} {g}
    (h : CConv ω l x f g) (rev : Bool) :
    CConv ω l x (fun i z => side rev (f i z)) (fun z => side rev (g z)) := by
  cases rev
  · exact h
  · exact h.neg

theorem fixed_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : E} {f : ι → E → Q} {g}
    (h : CConv ω l x f g) (c : ℝ) :
    CConv ω l x (fun i z => c • f i z) (fun z => c • g z) :=
  (cConv_const tendsto_const_nhds).smul h

private theorem jet_error {f : ι → Q → Q} {g} {x : ι → Q} {x'} {r : ι → ℝ}
    (h : CConv ω l x' f g)
    (hx : Tendsto x l (𝓝 x')) (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ i in l, r i ≠ 0) (z : Q) :
    CConv ω l z
      (fun i y => (r i ^ 2)⁻¹ • (f i (x i + r i • y) - jet (f i) (x i) (x i + r i • y)))
      (fun _ => 0) := by
  have a := h.slope_sq (m := ω) (x := z) (A := fun _ => x') le_top (cConv_const hx)
    cConv_id (cConv_const hr) (tendsto_fst.eventually hn)
  have b := (cConv_const (x := z) (k := ω) hx).post
    ((h.fderiv (k' := ω) le_top).fderiv le_top)
  refine (a.sub (fixed_smul ((b.clm_apply cConv_id).clm_apply cConv_id) 2⁻¹)).congr
    ?_ (.of_forall fun _ => (sub_self _).symm)
  refine (tendsto_fst.eventually hn).mono ?_
  rintro ⟨i, y⟩ hw
  simp only [jet, add_sub_cancel_left]
  dsimp only at hw
  vector [hw]

/-- Translate and rescale (identity as fallback when singular). -/
def inch (x : Q) (r t : ℝ) : P4 ≃ P4 :=
  if h : r ≠ 0 ∧ t ≠ 0 then
    { toFun := fun z => (x + r • z.1, t • z.2)
      invFun := fun z => (r⁻¹ • (z.1-x), t⁻¹ • z.2)
      left_inv := fun z => by vector [h.1, h.2]
      right_inv := fun z => by vector [h.1, h.2] }
  else Equiv.refl _

private theorem inch_apply (x : Q) {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    ⇑(inch x r t) = fun z => (x + r • z.1, t • z.2) := by
  rw [inch, dite_eq_left ⟨hr, ht⟩]; rfl

private theorem inch_chart (x : Q) {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    IsChart (canon Q) (canon Q) (inch x r t) (r*t) := by
  refine ⟨mul_ne_zero hr ht, ?_, fun z u v => ?_⟩
  · rw [inch_apply x hr ht]; cd
  · rw [inch_apply x hr ht]
    fd
    rw [canon_apply, smul_apply, smul_apply, canon_apply]
    vector

namespace Setup

variable (X : Setup a n b N)

/-- Physical midpoint of pinned momenta. -/
def chord (i) (m) (y) :=
  (1/2 : ℝ) • (X.pin false i m (X.setting m) y + -X.pin true i m (X.setting m) y)

def chordLim (i) (y) :=
  (1/2 : ℝ) • (X.headLim false i X.S.p0 y + -X.headLim true i X.S.p0 y)

/-- Quadratic jet used to make a global gauge. -/
def gauge (i) (m) := jet (X.chord i m) (X.basePt i m)

/-- Momentum unit. -/
def unit (m : ℕ) := X.g * X.r m ^ 2

/-- Position in old coordinates. -/
def pos (i) (m) (x) := X.basePt i m + X.r m • x

def old (m) := a.dyn (X.params m)

/-- Chart from target units into the old system, at phase zero. -/
irreducible_def chart (i : ZMod N) (m : ℕ) : P4 ≃ P4 :=
  ((inch (X.basePt i m) (X.r m) (X.unit m)).trans (kick (X.gauge i m))).trans
    (X.enter i (X.params m))

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

theorem chord (i) : CConv ω atTop X.q (X.chord i) (X.chordLim i) :=
  ((cConv_const h.setting).prodMk cConv_id).post (fixed_smul
    ((h.rapid_pin false i).add (h.rapid_pin true i).neg).conv (1/2))

private theorem gauge (i) :
    ∀ᶠ m in atTop, Canonical (kick (X.gauge i m)) := by
  have e := h.local_germ i ((h.pin_good false i).and (h.pin_good true i))
  have c := (tendsto_id.prodMk (h.basePt i)).eventually (h.chord i).eventually_contDiffAt
  exact (c.and e).mono fun _ ⟨hc, he⟩ => jet_chart hc
    (he.mono fun _ hp => ((hp.1.add hp.2.neg).smul (1/2)).sym)

theorem unit_pos (m) : 0 < X.unit m :=
  mul_pos h.contact.g_pos (pow_pos (h.r_pos m) _)

theorem chart_apply (i m x p) :
    X.chart i m (x, p) =
      X.enter i (X.params m) (X.pos i m x, X.unit m • p + X.gauge i m (X.pos i m x)) := by
  rw [chart_def, Equiv.trans_apply, Equiv.trans_apply, kick_apply,
    inch_apply _ (h.r_pos _).ne' (h.unit_pos _).ne']
  rfl

theorem chart (i) :
    ∀ᶠ m in atTop, IsChart (canon Q) (canon Q) (X.chart i m) (X.r m * X.unit m) := by
  refine (h.gauge i).mono fun m hg => ?_
  rw [chart_def]
  exact ((inch_chart _ (h.r_pos _).ne' (h.unit_pos _).ne').trans_one hg).trans_one
    ((X.old m).enter_isChart _)

end Sound

/-! ## Scaled momenta and trajectories -/

def across (rev : Bool) (i : ZMod N) := i + sign rev 1

omit [NeZero N] in
@[simp] theorem across_across (rev) (i : ZMod N) : across (!rev) (across rev i) = i := by
  simp only [across, sign_not, add_neg_cancel_right]

def toll (rev) (i) := X.D.t (edge rev i)

@[simp] theorem toll_across (rev i) : X.toll (!rev) (across rev i) = X.toll rev i := by
  rw [toll, across, edge_next, toll]

/-- Tuned raw head. -/
def raw (rev i m) := X.head rev i m (X.params m)

/-- Momentum required by the link, in target units (signed negative
for backwards); `x y` are endpoint positions, also in target units. -/
def ask (rev i m x y) :=
  (X.unit m)⁻¹ • (X.raw rev i m (X.pos i m x) (X.pos (across rev i) m y) -
    side rev (X.gauge i m (X.pos i m x)))

def Spans (rev : Bool) (i : ZMod N) (m : ℕ) (x y : Q) : Prop :=
  ((X.old m).lap rev)^[X.len rev i m]
      (X.chart i m (x, side rev (X.ask rev i m x y))) =
    X.chart (across rev i) m (y, side (!rev) (X.ask (!rev) (across rev i) m y x))

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

theorem chart_ask (rev i m x y) :
    X.chart i m (x, side rev (X.ask rev i m x y)) =
      X.enter i (X.params m) (X.pos i m x, side rev
        (X.raw rev i m (X.pos i m x) (X.pos (across rev i) m y))) := by
  rw [h.chart_apply, ask, side_smul, smul_inv_smul₀ (h.unit_pos _).ne', side_sub,
    side_side, sub_add_cancel]

theorem spans {rev i m x y}
    (ht : X.Traj rev i m (X.params m) (X.pos i m x) (X.pos (across rev i) m y)) :
    X.Spans rev i m x y := by
  rw [Spans, h.chart_ask, h.chart_ask, across_across]
  exact ht

theorem raw (rev i) :
    CConv ω atTop (X.q, X.q) (fun m z => X.raw rev i m z.1 z.2)
      (fun z => X.headLim rev i X.S.p0 z.1) :=
  (((cConv_const h.params).prodMk cConv_id).post (h.rapid_head rev i).conv : _)

end Sound

/-! ## Mixed increments -/

@[no_expose] def response (rev : Bool) (i : ZMod N) (m : ℕ) (z : P4) : Op Q :=
  (X.g * X.r m)⁻¹ • secantL (X.raw rev i m z.1) (X.basePt (across rev i) m) z.2

@[no_expose] def responseLim (rev : Bool) (i : ZMod N) (z : P4) : Op Q :=
  ∫ t in (0:ℝ)..1, X.mixed rev i (z.1, AffineMap.lineMap X.q z.2 t)

/-- Good data on a neighborhood in raw units, around
`(q, y)`, to be used both for interior scales and terminal offset y. -/
structure Patch (rev : Bool) (i : ZMod N) (y : Q) : Prop where
  resp : CConv ω atTop (X.q, y) (X.response rev i) (X.responseLim rev i)
  back : CConv ω atTop (y, X.q)
    (fun m z => X.raw (!rev) (across rev i) m z.1 z.2)
    (fun z => X.headLim (!rev) (across rev i) X.S.p0 z.1)
  traj : ∀ᶠ w in atTop ×ˢ 𝓝 (X.q, y), X.Traj rev i w.1 (X.params w.1) w.2.1 w.2.2
  inc : ∀ᶠ w in atTop ×ˢ 𝓝 (X.q, y), X.raw rev i w.1 w.2.1 w.2.2 =
    X.pin rev i w.1 (X.setting w.1) w.2.1 +
      (X.g * X.r w.1) • X.response rev i w.1 w.2 (w.2.2 - X.basePt (across rev i) w.1)

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

theorem response_center (rev i) :
    X.responseLim rev i (X.q, X.q) = X.toll rev i • 1 := by
  simp only [responseLim, AffineMap.lineMap_same_apply, intervalIntegral.integral_const,
    sub_zero, one_smul, h.mixed_center, toll]

private theorem response_conv (rev i) :
    CConv ω atTop (X.q, X.q) (X.response rev i) (X.responseLim rev i) := by
  let B (x : Q) (z : P4 × ℝ) := (z.1.1, AffineMap.lineMap x z.1.2 z.2)
  unfold response secantL responseLim
  simp only [← intervalIntegral.integral_smul]
  refine cConv_intervalIntegral (f := fun m z =>
    (X.g * X.r m)⁻¹ • fderiv ℝ (X.raw rev i m z.1.1)
      (B (X.basePt (across rev i) m) z).2)
    (p := fun z => X.mixed rev i (B X.q z)) fun t _ => ?_
  have c : CConv ω atTop ((X.q, X.q), t)
      (fun m => B (X.basePt (across rev i) m)) (B X.q) := by
    simp only [B, AffineMap.lineMap_apply_module']
    have c := cConv_const (k := ω) (x := ((X.q, X.q), t)) (h.basePt (across rev i))
    exact cConv_id.fst.fst.prodMk ((cConv_id.snd.smul (cConv_id.fst.snd.sub c)).add c)
  have e : B X.q ((X.q, X.q), t) = (X.q, X.q) := Prod.ext rfl (AffineMap.lineMap_same_apply ..)
  have d := h.mixed_conv h.params h.slow rev i
  rw [← e] at d
  exact c.post d

theorem patch (rev i) : X.Patch rev i X.q := by
  refine ⟨h.response_conv .., h.raw .., ?_, ?_⟩
  · exact (tendsto_fst.prodMk ((h.params.comp tendsto_fst).prodMk_nhds
      tendsto_snd)).eventually (h.traj rev i)
  · obtain ⟨a, ha, b, hb, hd⟩ :=
      eventually_prod_iff.mp (h.raw rev i).eventually_contDiffAt
    rw [nhds_prod_eq] at hb
    obtain ⟨s, hs, r, hr, he⟩ := eventually_prod_iff.mp hb
    have seg : ∀ᶠ z in 𝓝 (X.q, X.q), ∀ y ∈ segment ℝ z.1 z.2, r y :=
      eventually_segment (by simpa using hr)
    refine ((tendsto_fst.eventually ha).and ((tendsto_snd.fst_nhds.eventually hs).and
      ((((h.basePt (across rev i)).comp tendsto_fst).prodMk_nhds tendsto_snd.snd_nhds).eventually
        seg))).mono ?_
    rintro ⟨m, x, y⟩ ⟨hm, hx, hy⟩
    rw [response, smul_apply, smul_inv_smul₀ (mul_pos h.contact.g_pos (h.r_pos _)).ne',
      secantL_apply (n := ω) _ (by simp)]
    · exact (add_sub_cancel (X.raw rev i m x (X.basePt _ m)) _).symm
    · exact fun z hz => (hd hm (he hx (hy z hz))).comp (f := fun z => (x, z)) z
        (contDiffAt_const.prodMk contDiffAt_id)

omit h in
private theorem nearby {P : ℕ × P4 → Prop} {x y : Q}
    (h : ∀ᶠ z in atTop ×ˢ 𝓝 (x, y), P z) :
    ∀ᶠ v in 𝓝 y, ∀ᶠ z in atTop ×ˢ 𝓝 (x, v), P z := by
  obtain ⟨a, ha, b, hb, he⟩ := eventually_prod_iff.mp h
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hb.eventually_nhds).mono
    fun _ h => eventually_prod_iff.mpr ⟨a, ha, b, h, he⟩

theorem patches (rev i) : ∀ᶠ y in 𝓝 X.q, X.Patch rev i y := by
  have p := h.patch rev i
  filter_upwards
    [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually p.resp.eventually,
     (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually p.back.eventually,
     nearby p.traj, nearby p.inc] with _ h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Sound

/-! ## Scaling limits -/

/-- Position scales W at first end, V at second; W positive.
Limits in this regime cover compact approximation, growth
through the bands, and the terminal step. -/
structure Scales (l : Filter ι) (m : ι → ℕ) (W V : ι → ℝ) (u v d : ℝ) : Prop where
  pos (k) : 0 < W k
  tends : Tendsto m l atTop
  rw : Tendsto (fun k => X.r (m k) * W k) l (𝓝 0)
  rv : Tendsto (fun k => X.r (m k) * V k) l (𝓝 d)
  inv : Tendsto (fun k => (W k)⁻¹) l (𝓝 u)
  ratio : Tendsto (fun k => V k / W k ^ 2) l (𝓝 v)

def half (i : ZMod N) (u : ℝ) (x : Q) :=
  (1/2 : ℝ) • (sqs x - (u ^ 2) • diag (X.D.A i) + (u * X.D.c) • (x - swap x))

def positions (rev i m) (W V : ℝ) (z : P4) :=
  (X.pos i m (W • z.1), X.pos (across rev i) m (V • z.2))

def normalized (rev i m) (W V : ℝ) (z : P4) :=
  (W ^ 2)⁻¹ • X.ask rev i m (W • z.1) (V • z.2)

private theorem split_pin (rev i m x) :
    X.pin rev i m (X.setting m) x =
      (1/2 : ℝ) • X.fitted i m x + side rev (X.chord i m x) := by
  unfold fitted site chord
  cases rev
  · rw [side_false]; vector
  · rw [side_true]; vector

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

theorem half_one (i x) : X.half i 1 x = X.D.half i x := by
  simp only [Setup.half, Dyn.half, Dyn.grad, h.admissible.zero, zero_smul, add_zero, one_mul,
    one_pow, one_smul]

theorem half_dilate (i) {W : ℝ} (hw : W ≠ 0) (x) :
    (W ^ 2)⁻¹ • X.D.half i (W • x) = X.half i W⁻¹ x := by
  have e : sqs (W • x) = (W ^ 2) • sqs x := ext₂ (mul_pow W _ _) (mul_pow W _ _)
  rw [← h.half_one, Setup.half, Setup.half, swap_smul, e]
  vector [hw]

private theorem decomposition (rev i m) (W V : ℝ) (z p : P4)
    (he : p = X.positions rev i m W V z)
    (hr : X.raw rev i m p.1 p.2 = X.pin rev i m (X.setting m) p.1 +
      (X.g * X.r m) • X.response rev i m p (p.2 - X.basePt (across rev i) m)) :
    X.normalized rev i m W V z =
      ((1/2 : ℝ) • (X.g⁻¹ • ((X.r m * W)^2)⁻¹ • X.fitted i m p.1) +
        X.g⁻¹ • side rev (((X.r m * W)^2)⁻¹ • (X.chord i m p.1 - X.gauge i m p.1))) +
      (V / W ^ 2) • X.response rev i m p z.2 := by
  have dy : p.2 - X.basePt (across rev i) m = (X.r m * V) • z.2 := by
    simp only [he, positions, pos, add_sub_cancel_left, smul_smul]
  rw [dy, map_smul, X.split_pin] at hr
  have hp : X.normalized rev i m W V z = (W ^ 2)⁻¹ • (X.unit m)⁻¹ •
      (X.raw rev i m p.1 p.2 - side rev (X.gauge i m p.1)) := by rw [he]; rfl
  rw [hp, hr, side_smul, side_sub, unit]
  vector [h.contact.g_pos, h.r_pos m]

theorem pos_conv {m : ι → ℕ} (hm : Tendsto m l atTop) {W : ι → ℝ} {r : ℝ}
    (hw : Tendsto (fun k => X.r (m k) * W k) l (𝓝 r)) (i x) :
    CConv ω l x (fun k y => X.pos i (m k) (W k • y)) (fun y => X.q + r • y) := by
  simp only [pos, smul_smul]
  exact (cConv_const ((h.basePt i).comp hm)).add ((cConv_const hw).smul cConv_id)

variable {m : ι → ℕ} {W V : ι → ℝ} {u v : ℝ}

section
variable {d : ℝ} (s : X.Scales l m W V u v d)
include s

theorem pos_left (i x) :
    CConv ω l x (fun k y => X.pos i (m k) (W k • y)) (fun _ => X.q) := by
  simpa only [zero_smul, add_zero] using h.pos_conv s.tends s.rw i x

theorem positions (rev i z) :
    CConv ω l z (fun k => X.positions rev i (m k) (W k) (V k))
      (fun z => (X.q, X.q + d • z.2)) :=
  (cConv_id.fst.post (h.pos_left s i z.1)).prodMk
    (cConv_id.snd.post (h.pos_conv s.tends s.rv _ z.2))

theorem scaled_site (i x) :
    CConv ω l x
      (fun k y => (1/2 : ℝ) • X.g⁻¹ • ((X.r (m k) * W k)^2)⁻¹ •
        X.fitted i (m k) (X.pos i (m k) (W k • y))) (X.half i u) := by
  have hd := ((h.fitted i).reindex s.tends).slope_sq (x := x) (A := fun _ => X.q)
    (m := ω) le_top (cConv_const ((h.basePt i).comp s.tends)) cConv_id
    (cConv_const s.rw) (.of_forall fun _ => (mul_pos (h.r_pos _) (s.pos _)).ne')
  have c := ((fixed_smul hd X.g⁻¹).sub
    (cConv_const ((s.inv.pow 2).smul (tendsto_const_nhds (x := diag (X.D.A i)))))).add
    ((cConv_const (s.inv.mul ((h.fit i).comp s.tends))).smul
      (cConv_id.sub (cConv_id.clm swapL)))
  refine (fixed_smul c (1/2)).congr ?_ ?_
  · refine (tendsto_fst.eventually (s.tends.eventually (h.fit_shape i))).mono ?_
    rintro ⟨k, y⟩ ⟨ha, hb⟩
    rw [pos, smul_smul (X.r _)]
    simp only [Function.comp_apply, swapL_apply, ha, hb]
    vector [h.contact.g_pos, h.r_pos (m k), s.pos k]
  · refine .of_forall fun y => ?_
    simp only [h.contact.quadratic, half, swapL_apply]
    vector [h.contact.g_pos]

private theorem chord_error (i x) :
    CConv ω l x (fun k y => ((X.r (m k) * W k)^2)⁻¹ •
      (X.chord i (m k) (X.pos i (m k) (W k • y)) -
        X.gauge i (m k) (X.pos i (m k) (W k • y)))) (fun _ => 0) := by
  simp only [pos, smul_smul]
  exact jet_error ((h.chord i).reindex s.tends) ((h.basePt i).comp s.tends) s.rw
    (.of_forall fun _ => (mul_pos (h.r_pos _) (s.pos _)).ne') x

private theorem sees (rev i z) :
    Tendsto (fun w => (m w.1, X.positions rev i (m w.1) (W w.1) (V w.1) w.2))
      (l ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 (X.q, X.q + d • z.2)) :=
  (s.tends.comp tendsto_fst).prodMk (h.positions s rev i z).tendsto

/-- Scaling formula, allowing a small nonzero offset of the other endpoint. -/
theorem scaled_patch (rev i z) (p : X.Patch rev i (X.q + d • z.2)) :
    CConv ω l z (fun k => X.normalized rev i (m k) (W k) (V k))
      (fun z => X.half i u z.1 + v • X.responseLim rev i (X.q, X.q + d • z.2) z.2) := by
  have a := (h.scaled_site s i z.1).add
    (fixed_smul (cConv_side (h.chord_error s i z.1) rev) X.g⁻¹)
  have b := (h.positions s rev i z).post (p.resp.reindex s.tends)
  have c := (cConv_id.fst.post a).add ((cConv_const s.ratio).smul (b.clm_apply cConv_id.snd))
  refine c.congr (((h.sees s rev i z).eventually p.inc).mono ?_) ?_
  · exact fun w hw =>
      (h.decomposition rev i (m w.1) (W w.1) (V w.1) w.2 _ rfl hw : _)
  · simp only [side_zero, smul_zero, add_zero]; exact .rfl

end

variable (s : X.Scales l m W V u v 0)
include s

/-- Scaling formula at interior scales. -/
theorem scaled (rev i z) :
    CConv ω l z (fun k => X.normalized rev i (m k) (W k) (V k))
      (fun z => X.half i u z.1 + (v * X.toll rev i) • z.2) := by
  simpa only [zero_smul, add_zero, h.response_center, smul_apply, one_apply_eq_self,
    smul_smul] using (h.scaled_patch s rev i z (by rw [zero_smul, add_zero]; exact h.patch ..))

theorem scaled_spans (rev i) (z : P4) :
    ∀ᶠ w in l ×ˢ 𝓝 z, X.Spans rev i (m w.1) (W w.1 • w.2.1) (V w.1 • w.2.2) := by
  have t := h.sees s rev i z
  rw [zero_smul, add_zero] at t
  exact (t.eventually (h.patch rev i).traj).mono fun _ hw => h.spans hw

end Setup.Sound

/-! ## Transfer on compacts -/

namespace Setup

variable (X : Setup a n b N)

/-- Map between scaled charts, taking j old laps. -/
irreducible_def trip (rev : Bool) (m : ℕ) (i i' : ZMod N) (j : ℕ) : P4 → P4 :=
  (X.chart i' m).symm ∘ ((X.old m).lap rev)^[j] ∘ X.chart i m

private theorem trip_zero (rev m i) : X.trip rev m i i 0 = id := by
  rw [trip_def]; exact funext fun _ => Equiv.symm_apply_apply _ _

private theorem trip_add (rev m i₁ i₂ i₃ j k) :
    X.trip rev m i₁ i₃ (k+j) = X.trip rev m i₂ i₃ k ∘ X.trip rev m i₁ i₂ j := by
  funext x
  simp only [trip_def, Function.iterate_add, Function.comp_apply, Equiv.apply_symm_apply]

private theorem trip_spans {rev i m} {z : P4} {y}
    (hs : X.Spans rev i m z.1 y)
    (he : X.ask rev i m z.1 y = side rev z.2) :
    X.trip rev m i (across rev i) (X.len rev i m) z =
      (y, side (!rev) (X.ask (!rev) (across rev i) m y z.1)) := by
  rw [Spans, he, side_side, Prod.mk.eta] at hs
  rw [trip_def, Function.comp_apply, Function.comp_apply, hs, Equiv.symm_apply_apply]

private def want (rev i x y) := X.D.half i x + X.toll rev i • y

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

theorem toll_ne (rev i) : X.toll rev i ≠ 0 := h.admissible.good _

private theorem want_hop (rev i) (z : P4) (y)
    (he : X.want rev i z.1 y = side rev z.2) :
    X.D.hop rev i z = (y, side (!rev) (X.want (!rev) (across rev i) y z.1)) := by
  rw [X.D.hop_eq_iff' _ _ h.admissible.zero, X.D.wt_eq h.admissible.good]
  exact ⟨he.symm, by rw [side_side, want, toll_across]; rfl⟩

private theorem scales_one : X.Scales atTop id (fun _ => 1) (fun _ => 1) 1 1 0 := by
  have t : Tendsto (fun m => X.r m * 1) atTop (𝓝 0) := by simpa using h.r_tends
  exact ⟨fun _ => zero_lt_one, tendsto_id, t, t,
    by simp only [inv_one]; exact tendsto_const_nhds,
    by simp only [one_pow, div_one]; exact tendsto_const_nhds⟩

private theorem asking (rev i) (z : P4) :
    CConv ω atTop z (fun m z => X.ask rev i m z.1 z.2) (fun z => X.want rev i z.1 z.2) := by
  have c := h.scaled h.scales_one rev i z
  unfold normalized at c
  simpa only [one_pow, inv_one, one_smul, h.half_one, one_mul, id_eq, want] using c

private theorem aim (rev i) (z : P4) :
    ∃ y : ℕ → P4 → Q, ∃ v : P4 → Q,
      CConv ω atTop z y v ∧
      (∀ᶠ w in 𝓝 z, X.want rev i w.1 (v w) = side rev w.2) ∧
      (∀ᶠ w in atTop ×ˢ 𝓝 z, X.ask rev i w.1 w.2.1 (y w.1 w.2) = side rev w.2.2) := by
  let t := X.toll rev i
  let y := t⁻¹ • (side rev z.2 - X.D.half i z.1)
  have ht : t ≠ 0 := h.toll_ne rev i
  have c := fixed_smul
    ((((cConv_id (x := (z, y))).fst.fst.prodMk cConv_id.snd).post
      (h.asking rev i _)).sub (cConv_side cConv_id.fst.snd rev)) t⁻¹
  have e (x : Q) : t⁻¹ • (X.want rev i z.1 x - side rev z.2) = x - y := by
    unfold y
    change t⁻¹ • (_ + t • _ - _) = _
    vector [ht]
  have p := c.implicit le_top ((e y).trans (sub_self y)) (by
    rw [show (fun x => t⁻¹ • (X.want rev i (z, x).1.1 (z, x).2 - side rev (z, x).1.2)) =
      (· - y) from funext e, fderiv_sub_const, fderiv_fun_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ Q, rfl⟩)
  have zero {a b : Q} : t⁻¹ • (a-b) = 0 → a = b :=
    fun h => sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (inv_ne_zero ht))
  exact ⟨_, _, p.conv, p.limit.mono fun _ => zero, p.solves.mono fun _ => zero⟩

/-- One link map converges smoothly to the target step. -/
theorem link (rev i z) :
    CConv ω atTop z (fun m => X.trip rev m i (across rev i) (X.len rev i m))
      (X.D.hop rev i) := by
  obtain ⟨y, v, c, he, ha⟩ := h.aim rev i z
  have d := (c.prodMk cConv_id.fst).post (h.asking (!rev) (across rev i) _)
  refine (c.prodMk (cConv_side d (!rev))).congr ?_ (he.mono fun w => h.want_hop rev i w (v w))
  have hs := h.scaled_spans h.scales_one rev i (z.1, v z)
  simp only [one_smul, id_eq] at hs
  exact (((cConv_id.fst.prodMk c).tendsto_nhds.eventually hs).and ha).mono fun _ hw =>
    X.trip_spans hw.1 hw.2

/-- Walks by any fixed number of steps in the target. -/
theorem trips (rev k) :
    ∃ j : ℕ → ℕ, (∀ᶠ m in atTop, k ≤ j m) ∧
    ∀ z, CConv ω atTop z (fun m => X.trip rev m 0 (sign rev k) (j m)) (X.D.walk rev 0 k) := by
  induction k with
  | zero =>
    simp only [sign_zero, Dyn.walk_zero]
    refine ⟨fun _ => 0, .of_forall fun _ => le_rfl, fun _ => ?_⟩
    simp only [X.trip_zero]; exact cConv_id
  | succ k ih =>
    let i : ZMod N := sign rev k
    rw [sign_add, Dyn.walk_succ, zero_add]
    obtain ⟨j, hj, hc⟩ := ih
    refine ⟨fun m => X.len rev i m + j m, ?_, fun z => ?_⟩
    · filter_upwards [hj, X.len_pos rev i] with _ _ _
      omega
    · simp only [X.trip_add _ _ _ i]
      exact ((hc z).post (h.link rev i _) : _)

end Setup.Sound

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage
