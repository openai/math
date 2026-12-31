module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Seam.Tailor
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffDisc
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

open OAI.Analysis

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Seam

open AsymptoticField Raw.Proof
open Set Metric Filter Function Matrix
open scoped Topology Matrix.Norms.Elementwise

variable [AsymptoticField.Scale]

section bridge

/-! ## Edge estimates in the play frame -/

/-- One step of growth: difference changes little relative to itself. -/
def Edge (f g : Raw) (r : ℝ) :=
  ∀ M : ℝ, (∀ x, ‖f x‖ ≤ M) → ∀ x, ‖g x - f x‖ ≤ r * M

variable {f g : Raw} {r : ℝ}

lemma Edge.trans {k : Raw} {a t b : 𝓡} (h : Edge f g (‖t - a‖ * r))
    (h' : Edge g k (‖b - t‖ * r))
    (ht : t ∈ uIcc a b) (hr : 0 ≤ r) (hs : ‖b - a‖ * r ≤ 1) :
    Edge f k (‖b - a‖ * r) := by
  intro M m x
  have hM := (norm_nonneg _).trans (m x)
  have bill {l} (e : l ≤ ‖b - a‖) : l * r * M ≤ ‖b - a‖ * r * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e hr) hM
  have first y := (h M m y).trans (bill (col_step ht))
  have bound y := um_transfer (m y) (first y) (mul_le_of_le_one_left hM hs)
  have step := col_span (uIcc_subset_uIcc_right ht)
  exact um_trans ((h' M bound x).trans (bill step)) (first x)

lemma Edge.zero (h : Edge f g r) (hf : f = 0) : g = 0 := by
  subst f
  funext x
  simpa using h 0 (by simp) x

lemma Edge.transfer (h : Edge f g r) (k : O2) {f' g' : Raw}
    (hf : ∀ x, f (k.act x) = act k (f' x)) (hg : ∀ x, g (k.act x) = act k (g' x)) :
    Edge f' g' r := by
  intro M b x
  rw [← act_norm k, act_sub, ← hf, ← hg]
  refine h M (fun y => ?_) _
  obtain ⟨y, rfl⟩ := k.surjective_act y
  rw [hf, act_norm]
  exact b y

variable {C : ℝ} {a b : 𝓡}

variable [Params]

section
variable [FarApart] [PhysicalAPI] [DriveAPI] [HarmCol] [NearlyInternal.ColKernelTheory]

/-- Tiny-clock estimate, comparing physical solution from a take with
another solution of the same equations. Measures change in the control frame. -/
lemma Take.edge (p : Take) (ha : a ∈ dates) (hb : b ∈ dates)
    (hC : dn 500 ≤ C)
    {S : Set 𝓡} (hs : IsOpen S) (h : uIcc a b ⊆ S)
    {v : 𝓡 → AsymptoticField.AsymptoticVector3 → AsymptoticField.AsymptoticVector3}
      (hv : EqOn v p.play.prog (uIcc a b)) {f : 𝓡 → Raw}
    (hf : Raw.Picture S v (fun _ => p.μ) (p.M.stress p.d) C f)
    (sf : Raw.Confined S f)
    (short : ‖b - a‖ * (‖p.μ‖ * C ^ 16) < 1) :
    Edge (p.screen a - pull (p.play.f a) (f a))
      (p.screen b - pull (p.play.f b) (f b)) (‖b - a‖ * (‖p.μ‖ * C ^ 16)) := by
  rw [← p.pull_eq ha, ← p.pull_eq hb]
  intro M B x
  have d := short_dates.conn.uIcc_subset ha hb
  by_cases hx : x ∈ zone
  · refine Raw.Proof.short (p.chart (dates_open.inter hs) hC)
      (subset_inter d h) (fun t _ => p.play.prog_regular t) hv
      (picture_sub p.picture inter_subset_left hC)
      (picture_sub hf inter_subset_right le_rfl)
      (fun t ht => (union_subset (p.confined t ht.1) (sf t ht.2)).trans (p.covers t))
      ?_ ?_ short (fun x _ => B x) x hx
    · intro t _ y _
      rw [sub_self]
      have z (x) : jacobianWithin univ (0 : AsymptoticVector3 → AsymptoticVector3) x =
        0 := jacobianWithin_const_univ _
      simp [z]
    · intro t ht
      have s := (p.frame (d ht)).stage.stress_le
      exact ⟨le_rfl, (norm_mul ..).trans_le (mul_le_of_le_one_right (norm_nonneg _)
        (s.trans (by tfast)))⟩
  · have m := (norm_nonneg _).trans (B x)
    have off (t) (ht : t ∈ uIcc a b) :
        (pull (p.play.f t) (p.r t) - pull (p.play.f t) (f t)) x = 0 :=
      sub_eq_zero.mpr ((p.pull_off (p.confined t (d ht)) t hx).trans
        (p.pull_off (sf t (h ht)) t hx).symm)
    rw [off a left_mem_uIcc, off b right_mem_uIcc, sub_self, norm_zero]
    positivity

end

/-! ## Tiny comparison throughout a booking -/

structure Tiny where
  T : Tube
  s : Straight
  B : Booking
  K : Kit
  good : B.Good K T
  d : Dial
  ok : d.OK
  straight : s.Good T
  C : ℝ
  cost : dn 500 ≤ C
  small : ‖d.clock‖ * C ^ 16 < 1
  δ : 𝓡
  δ' : 𝓡
  hδ : δ ∈ phases
  hδ' : δ' ∈ phases
  pairs (w : Wire) : w.Good T →
    ∃ S f S' f',
      K.Shows w δ (loopScale * d.clock) d.base C S f ∧
      K.Shows w δ' (loopScale * d.clock) d.base C S' f' ∧
      f K.dur = f' K.dur

namespace Tiny

variable (c : Tiny)

abbrev X := c.B.M.run c.d c.T c.s
abbrev fee := ‖c.d.clock‖ * c.C ^ 16

lemma fee_nonneg : 0 ≤ c.fee := by unfold fee; positivity

lemma lt (ha : a ∈ dates) (hb : b ∈ dates) :
    ‖b - a‖ * c.fee < 1 :=
  (mul_le_of_le_one_left c.fee_nonneg (short_dates.small hb ha)).trans_lt c.small

def dif (X : State) : Raw := view c.T X c.δ' - view c.T X c.δ

def Leg (a b : 𝓡) := Edge (c.dif (c.X a)) (c.dif (c.X b)) (‖b - a‖ * c.fee)

abbrev A := c.B.A

lemma dates_mem {i} (h : i ≤ c.A.n) : c.A.t i ∈ dates :=
  c.good.span ⟨c.A.mono i.zero_le_nat h, c.A.mono h le_rfl⟩

def atMark (i : Hyper ℕ) := c.dif (c.X (c.A.t i))

variable [DriveAPI] [DynamicAPI]

lemma end_mark (x) : c.atMark c.A.n x = 0 := by
  change c.dif (c.X c.A.stop) x = 0
  rw [c.good.stop, dif, X, Pi.sub_apply,
    straight_view c.good c.ok c.straight c.hδ,
    straight_view c.good c.ok c.straight c.hδ', sub_self]

abbrev p := canon c.good.good c.ok c.straight c.hδ
abbrev q := canon c.good.good c.ok c.straight c.hδ'

variable [FarApart] [PhysicalAPI] [HarmCol] [NearlyInternal.ColKernelTheory]

lemma fixed (ha : a ∈ dates) (hb : b ∈ dates) (order : a ≤ b)
    (h : c.B.M.Fixed (Icc a b)) : c.Leg a b := by
  rw [← uIcc_of_le order] at h
  have same (t) (ht : t ∈ uIcc a b) : c.p.play.Same c.q.play t :=
    (h _ c.hδ t ht).trans (h _ c.hδ' t ht).symm
  have hv : EqOn c.p.play.prog c.q.play.prog (uIcc a b) :=
    fun t ht => congrArg VJet.ceval (same t ht).cmd
  have est := c.q.edge ha hb c.cost dates_open (short_dates.conn.uIcc_subset ha hb)
    hv (f := c.p.r) (picture_sub c.p.picture Subset.rfl c.cost) c.p.confined (c.lt ha hb)
  rw [← (same a left_mem_uIcc).f, ← (same b right_mem_uIcc).f,
    c.p.pull_eq ha, c.p.pull_eq hb] at est
  exact est

section Solo
omit [DynamicAPI]
variable {X : 𝓡 → State}

/-- Compare with any of the tail solutions used for aliasing. -/
lemma compare (s : Solo c.K c.d c.T c.s X) {δ} (hδ : δ ∈ phases)
    {w S f} (h : c.K.Shows w δ (loopScale * c.d.clock) c.d.base c.C S f) :
    Edge (view c.T (X 0) δ - pull c.K.root (f 0))
      (view c.T (X c.K.dur) δ - pull c.K.root (f c.K.dur)) (‖loopScale‖ * c.fee) := by
  have cost : ‖c.K.dur - 0‖ * (‖(s.take hδ).μ‖ * c.C ^ 16) = ‖loopScale‖ * c.fee := by
    rw [sub_zero, s.nice.norm, one_mul]
    change ‖loopScale * c.d.clock‖ * _ = _
    rw [norm_mul, mul_assoc]
  have sm := cost.trans_lt
    ((mul_le_of_le_one_left c.fee_nonneg norm_loopScale_lt.le).trans_lt c.small)
  have pic := h.picture
  rw [← s.stress hδ] at pic
  have est := (s.take hδ).edge zero_date s.fin c.cost h.isOpen (shows_span s.nice h)
    (show EqOn (c.K.loop δ).prog _ _ from fun _ _ => rfl) pic h.confined sm
  rw [s.start hδ, s.finish hδ, cost] at est
  exact est

lemma solo (s : Solo c.K c.d c.T c.s X) :
    Edge (c.dif (X 0)) (c.dif (X c.K.dur)) (‖loopScale‖ * c.fee) := by
  let q : Snapshot := ⟨_, _, _, _, s.tracks.state zero_date, c.hδ⟩
  obtain ⟨S, f, S', f', h, h', eq⟩ := c.pairs _ q.wire_good
  let p := s.take c.hδ
  -- Both aliases start at the same view.
  have z : pull c.K.root (p.r 0) = view c.T (X 0) c.δ :=
    s.start c.hδ ▸ p.pull_eq zero_date
  have start {S f δ μ τ} (h : c.K.Shows q.wire δ μ τ c.C S f) :
      pull c.K.root (f 0) = view c.T (X 0) c.δ := by
    rw [p.of_boundary zero_date (s.start c.hδ) rfl h.start]
    exact z
  -- Thus at the end both aliases match the view with phase δ.
  have f₁ := sub_eq_zero.mp ((c.compare s c.hδ h).zero (sub_eq_zero.mpr (start h).symm))
  -- Compare through second phase.
  have est := c.compare s c.hδ' h'
  rw [start h', ← eq, ← f₁] at est
  exact est

end Solo

lemma visit (ha : a ∈ dates) (hb : b ∈ dates)
    {g} (v : Visit c.K c.B.M a b g) : c.Leg a b := by
  obtain ⟨Y, s, e₀, e₁⟩ := solo_visit c.good c.ok c.straight v ha hb
  have rot {u t} (hu : u ∈ dates) (ht : t ∈ dates)
      (e : EqOn (Y u) ((c.X t).orient g⁻¹) c.T.dom) (x) :
      c.dif (Y u) (g⁻¹.act x) = act g⁻¹ (c.dif (c.X t) x) := by
    have f := s.tracks.state hu
    have d : State.Good c.T c.s (c.X t) := c.p.tracks.state ht
    rw [dif, dif, view_congr f c.hδ e, view_congr f c.hδ' e, Pi.sub_apply, Pi.sub_apply,
      view_orient d c.hδ, view_orient d c.hδ', act_sub]
  have len : ‖b - a‖ = ‖loopScale‖ := by
    rw [v.stop, add_sub_cancel_left, norm_mul, s.nice.norm, mul_one]
  rw [Leg, len]
  exact (c.solo s).transfer g⁻¹ (rot zero_date ha e₀) (rot s.fin hb e₁)

lemma row {i} (hi : i < c.A.n) : c.Leg (c.A.t i) (c.A.t (i + 1)) := by
  have span := (c.A.seg_subset hi).trans c.good.span
  have a := span (c.A.left_mem hi)
  have b := span (c.A.right_mem hi)
  rcases c.good.rows i hi with r | ⟨t, _, _, r⟩
  · exact c.fixed a b (c.A.step i hi).le r.fixed
  · have m : t ∈ c.A.seg i := ⟨r.visit.order.le, r.lt.le⟩
    exact Edge.trans (c.visit a (span m) r.visit) (c.fixed (span m) b m.2 r.fixed)
      (Icc_subset_uIcc m) c.fee_nonneg (c.lt a b).le

/-! ## Telescoping

The timeline has a hyperfinite number of legs, so we need an NI observable;
and even in the sharp norm we need to exploit the length factor in each
leg's gain. We use `Timeline.step_bound` and conclude by contraction.
-/

lemma equal :
    view c.T (c.X c.K.start) c.δ' = view c.T (c.X c.K.start) c.δ := by
  funext x
  rw [← c.good.start]
  apply sub_eq_zero.mp
  change c.atMark 0 x = 0
  have bound : ∀ i ∈ Iic c.A.n, ∀ y ∈ univ, ‖c.atMark i y‖ ≤ dn 500 :=
    fun i hi y _ =>
      um_sub (c.q.norm_screen (c.dates_mem hi) y) (c.p.norm_screen (c.dates_mem hi) y)
  refine norm_le_zero_iff.mp (by_improvement bound ?_ 0 c.A.pos.le x trivial)
  intro M m b
  refine ⟨c.fee * M, mul_lt_of_lt_one_left m c.small, fun i hi y _ => ?_⟩
  have len := short_dates.small (c.dates_mem le_rfl) (c.dates_mem hi)
  have s j (hj : j < c.A.n) :
      ‖c.atMark (j + 1) y - c.atMark j y‖ ≤ ‖c.A.dur j‖ * (c.fee * M) := by
    rw [← mul_assoc]
    exact c.row hj _ (fun y => b j hj.le y trivial) y
  have ni : NearlyInternalOn (fun i => c.atMark i y) (Iic c.A.n) :=
    ((c.q.ni y).sub (c.p.ni y)).comp c.A.ni (fun _ h => c.dates_mem h)
  have l := c.A.step_bound ni s hi le_rfl
  rw [norm_sub_rev, c.end_mark, sub_zero] at l
  exact l.trans (mul_le_of_le_one_left (mul_nonneg c.fee_nonneg m.le) len)

end Tiny

/-! ## Analytic continuation to actual clock -/

variable {B : Booking} {K : Kit} {δ δ' : 𝓡}

omit [Params] in
lemma relax {C C' : ℝ} {μ τ S f w} (h : K.Shows w δ μ τ C S f) (m : C ≤ C') :
    K.Shows w δ μ τ C' S f :=
  ⟨h.isOpen, h.span, picture_sub h.picture Subset.rfl m, h.confined, h.start⟩

variable [DriveAPI] [DynamicAPI]

/-- At the symmetric endpoint, the view itself depends analytically on
parameters, because horizontal recentering is zero. -/
theorem plot_view {d : 𝓡 → Dial} {T : 𝓡 → Tube} {s : 𝓡 → Straight}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = (T 0).R)
    (g : ∀ z, ‖z‖ < 1 → B.Good K (T z))
    (hd : ∀ z, ‖z‖ < 1 → (d z).OK)
    (hs : ∀ z, ‖z‖ < 1 → (s z).Good (T z))
    (dp : Dial.Plot d) (sp : Straight.Plot s)
    (hδ : δ ∈ phases) (x) :
    Disc (fun z => view (T z) (B.M.run (d z) (T z) (s z) K.start) δ x) := by
  have a := plot_run e (fun z hz => (g z hz).good) hd hs dp sp _
    (start_date (g 0 (by simp)))
  have space z (hz : ‖z‖ < 1) : (T z).space = (T 0).space := by simp [Tube.space, e z hz]
  have c z hz := start_center (g z hz) (hd z hz) (hs z hz) hδ
  by_cases hx : x ∈ (T 0).space
  · exact (a (δ, x) ⟨hδ, hx⟩).snd.congr fun z hz =>
      ((c z hz).inside (by rwa [space z hz])).symm
  · exact (Disc.const 0).congr fun z hz =>
      ((c z hz).off (by rwa [space z hz])).symm

variable [FarApart] [PhysicalAPI] [HarmCol] [NearlyInternal.ColKernelTheory]

theorem independent {T : Tube} (h : B.Good K T)
    {d : Dial} (hd : d.OK) {s : Straight} (hs : s.Good T)
    (ha : K.Alias T d.base) (hc : ‖d.clock‖ ≤ 1)
    (hδ : δ ∈ phases) (hδ' : δ' ∈ phases) :
    view T (B.M.run d T s K.start) δ' = view T (B.M.run d T s K.start) δ := by
  let p (μ : 𝓡) := { d with clock := μ }
  have ok {μ} (hμ : ‖μ‖ ≤ dn 0.001) : (p μ).OK := ⟨hμ, hd.base, hd.cut⟩
  obtain ⟨D, ε, hε, aliases⟩ := ha
  let C := max (dn 500) D
  funext x
  let W (δ z) := view T (B.M.run (p z) T s K.start) δ x
  have localEq : W δ' =ᶠ[𝓝 0] W δ := by
    have clock : ∀ᶠ z in 𝓝 0, ‖loopScale * z‖ < ε :=
      (continuousAt_const.mul continuousAt_id).norm.eventually (gt_mem_nhds (by simpa))
    have small : ∀ᶠ z : 𝓡 in 𝓝 0, ‖z‖ * C ^ 16 < 1 :=
      (continuousAt_id.norm.mul continuousAt_const).eventually (gt_mem_nhds (by simp))
    have unit : ∀ᶠ z : 𝓡 in 𝓝 0, ‖z‖ ≤ dn 0.001 := um_box_mem_nhds (Real.exp_pos _)
    filter_upwards [unit, clock, small] with z hz he hm
    refine congrFun (Tiny.equal
      ⟨T, s, B, K, h, p z, ok hz, hs, C, le_max_left .., hm, δ, δ', hδ, hδ', ?_⟩) x
    intro w hw
    obtain ⟨S, f, S', f', u, v, e⟩ := aliases _ he _ hw _ hδ _ hδ'
    exact ⟨S, f, S', f', relax u (le_max_right ..), relax v (le_max_right ..), e⟩
  have sp : Straight.Plot (fun _ => s) :=
    ⟨fun _ => .const _, fun _ => .const _, fun _ => .const _⟩
  have rig {θ} (ht : θ ∈ phases) : RigOn (W θ) (ball 0 (dn 0.001)) := by
    intro v dv m
    exact plot_view (T := fun _ => T) (fun _ _ => rfl) (fun _ _ => h)
      (fun z hz => ok (mem_ball_zero_iff.mp (m z hz)).le)
      (fun _ _ => hs) ⟨dv, .const _, .const _⟩ sp ht x
  exact (rig hδ').extend (rig hδ) (mem_ball_self (Real.exp_pos _)) localEq
    (mem_ball_zero_iff.mpr (hc.trans_lt (by tfast)))

end bridge

variable [Params] {T : Tube} {x : AsymptoticVector3}

/-! ## Conormal analyticity by integrating transverse derivatives -/

def TwistDisc (T : Tube) {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : AsymptoticVector3 → E) :=
  ∀ x ∈ T.space, Disc (fun z => f (T.around z x))

omit [Params] in
/-- For a vertical vector potential, the curl recovers any
horizontal directional derivative. -/
lemma cross_horz {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : Regular f) (ha : ∀ x, hor (f x) = 0)
    {v : AsymptoticVector3} (hv : v 2 = 0) (x) :
    ccurl univ f x ⨯₃ v = dirDerivWithin univ v f x := by
  rw [cross_ccurl, Matrix.sub_mulVec, jacobianWithin_mulVec]
  apply sub_eq_self.mpr
  funext i
  change dirDerivWithin univ (asymptoticUnitVec i) f x ⬝ᵥ v = 0
  rw [dotProduct_hor, hv, mul_zero, add_zero,
    ← hf.atPoint.cdr.dirDerivWithin_clm, funext ha, dirDerivWithin_const, zero_dotProduct]

/-- Integrate on a line in the changing coordinates, which stays
horizontal by triangularity. -/
lemma twist_line (h : T.Ready) {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f)
    (ha : ∀ x, hor (f x) = 0) (hc : TwistDisc T (ccurl univ f))
    {a : 𝓡} (hl : ∀ t ∈ uIcc a (x 0), update x 0 t ∈ T.space) :
    Disc (fun z => f (T.around z x) - f (T.around z (update x 0 a))) := by
  let p (z t) := T.around z (update x 0 t)
  let g z t := f (p z t)
  let S := update x 0 ⁻¹' T.space
  have hs : IsOpen S := T.isOpen_space.preimage
    (continuousOn_univ.mp (Rectangle.line 0 x).continuousOn)
  have sub : uIcc a (x 0) ⊆ S := fun _ => hl _
  have reg z (hz : ‖z‖ < 1) : RegularOn (p z) S :=
    (h.around_reg hz).comp (Rectangle.line 0 x).onSet (fun _ => id)
  have rg z (hz : ‖z‖ < 1) : RegularOn (g z) S := hf.after (reg z hz)
  suffices d : Disc (fun z => intervalIntegral a (x 0) (dirDerivWithin univ 1 (g z))) by
    apply d.congr
    intro z hz
    rw [intervalIntegral_eq_sub ((rg z hz).ni.mono sub)]
    · simp [g, p]
    · exact fun _ ht =>
        (hasDerivAt_dirDerivWithin ((rg z hz).regAt (hs.mem_nhds (sub ht))).diff).hasDerivWithinAt
  refine Disc.ci ?_ fun z hz => ((rg z hz).cds_univ hs [1]).ni.mono sub
  intro t ht
  have nt := hs.mem_nhds (sub ht)
  have d : Disc (fun z => dirDerivWithin univ 1 (p z) t) := by
    refine Disc.cd ?_ (fun z hz => (reg z hz).regAt nt) 1
    filter_upwards [nt] with u hu
    exact h.around_disc hu
  apply ((hc _ (hl t ht)).cross d).congr
  intro z hz
  have c := ((reg z hz).regAt nt).cdr
  have eq : (fun u => p z u 2) =ᶠ[𝓝 t] fun _ => p z t 2 := by
    filter_upwards [nt] with u hu
    exact h.around_tri hz hu (sub ht) (by simp)
  have dv : dirDerivWithin univ 1 (p z) t 2 = 0 := by
    rw [← c.dirDerivWithin_apply, dirDerivWithin_congr_near eq, dirDerivWithin_const]
  dsimp only [g]
  rw [hf.atPoint.cdr.dirDerivWithin_comp c (mapsTo_univ ..)]
  exact cross_horz hf ha dv _

/-- Vertical impulse is twist-disc once its curl is. We can take the
horizontal integration constant to be zero, thanks to support. -/
lemma of_curl (h : T.Ready) {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f)
    (hb : support f ⊆ Rectangle.box (edge T))
    (hv : ∀ x, hor (f x) = 0) (curl : TwistDisc T (ccurl univ f)) :
    TwistDisc T f := by
  let a := edge T + 0.1
  have box {x z} (hx : x ∈ T.space) (hz : ‖z‖ < 1) (hn : f (T.around z x) ≠ 0) :
      |x 0| < a ∧ |x 1| < a := by
    obtain ⟨b0, b1, _⟩ := hb hn
    have hu : ‖x - T.around z x‖ < 1 := by rw [norm_sub_rev]; exact h.around_lt hz hx
    exact ⟨(near_coord hu 0).trans_le (add_le_add_left b0 _),
      (near_coord hu 1).trans_le (add_le_add_left b1 _)⟩
  intro x hx
  by_cases he : |x 0| < a ∧ |x 1| < a
  case neg =>
    exact (Disc.const 0).congr (fun z hz => (of_not_not fun hn => he (box hx hz hn)).symm)
  have hl (t) (ht : t ∈ uIcc a (x 0)) : update x 0 t ∈ T.space := by
    obtain ⟨lx, ux⟩ := abs_le.mp he.1.le
    rw [uIcc_of_ge ux] at ht
    apply T.mem_space (by simpa using hx.1) (fits h ?_ ?_)
    · rw [update_self]; exact abs_le.mpr ⟨lx.trans ht.1, ht.2⟩
    · simpa using he.2.le
  apply (twist_line h hf hv curl hl).congr
  intro z hz
  apply sub_eq_self.mpr
  by_contra hn
  have hh := (box (hl a left_mem_uIcc) hz hn).1
  rw [update_self] at hh
  exact hh.not_ge (le_abs_self _)

variable [FarApart]
variable [PhysicalAPI]

/-- Symmetry gives the horizontal and divergence conditions; phase
independence gives conormal analyticity, also for impulse by `of_curl`. -/
lemma Snapshot.planar (q : Snapshot) (σ : Symmetric q.tube q.X)
    (e : ∀ δ ∈ phases, view q.tube q.X δ = q.raw) :
    q.wire.Planar q.tube := by
  have dr : TwistDisc q.tube q.raw := by
    intro x hx
    apply (q.fg.adm.tame .twist _ (q.dom hx)).snd.congr
    intro z hz
    have m := Dynamics.act_mem q.ready .twist hz (q.dom hx)
    rw [← e _ m.1]
    exact ((σ.center q.good m.1).inside m.2).symm
  have ha (x) : hor (q.impulse x) = 0 := by rw [q.impulse_eq σ]; exact ext2 rfl rfl
  have dp : TwistDisc q.tube q.impulse := by
    apply of_curl q.ready q.input.regMom q.support_mom ha
    rw [q.input.curl]
    exact fun x hx => (dr x hx).fst
  have hw (x) : q.raw.W x 2 = 0 := (σ.horizontal q.good q.phase x).2
  refine ⟨ha, ?_, hw, ?_, ?_⟩
  · intro x
    change (q.k x)⁻¹ • q.raw.W x 2 = 0
    rw [hw, smul_zero]
  · rw [funext q.wire_good.compatible]
    exact σ.div q.good q.phase
  · intro x hx
    rw [q.dress_eq σ]
    refine dress_disc (dr x hx) (dp x hx) (length_disc (q.ready.around_disc hx) ?_)
      (q.hs.g.tame .twist _ (q.dom hx))
    intro z hz
    rw [q.ready.around_zero hx, len_norm]
    exact le_max_of_le_left (Dynamics.hor_move q.ready .twist trivial hz hx).le

/-! ## Booking the seam -/

variable {B : Booking} {K : Kit}

variable [DynamicAPI] [DriveAPI]

section

variable {d : Dial} {s : Straight} (h : B.Good K T)
  (hd : d.OK) (hs : s.Good T)

include h hd hs

def launch : Snapshot := ⟨T, s, _, 0, start_good h hd hs, zero_phase⟩

lemma launch_eq : B.launchWire K d T s = (launch h hd hs).wire :=
  ((launch h hd hs).centered (start_sym h hd hs)).symm

/-- Compact packet for the launch. -/
public theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Booking.Good.good_wire
    :
    (B.launchWire K d T s).Good T := by
  rw [launch_eq h hd hs]
  exact (launch h hd hs).wire_good

/-- Planar and conormal launch data. -/
public theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Booking.Good.planar_wire
    [HarmCol] [NearlyInternal.ColKernelTheory]
    (ha : K.Alias T d.base) (hc : ‖d.clock‖ ≤ 1) :
    (B.launchWire K d T s).Planar T := by
  rw [launch_eq h hd hs]
  exact (launch h hd hs).planar (start_sym h hd hs) fun _ hδ =>
    independent h hd hs ha hc zero_phase hδ

end

/-- For Disc dependence of launch data. -/
public theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.plot_wire
    {d : 𝓡 → Dial} {T : 𝓡 → Tube} {s : 𝓡 → Straight}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = (T 0).R)
    (g : ∀ z, ‖z‖ < 1 → B.Good K (T z))
    (hd : ∀ z, ‖z‖ < 1 → (d z).OK)
    (hs : ∀ z, ‖z‖ < 1 → (s z).Good (T z))
    (dp : Dial.Plot d) (sp : Straight.Plot s) :
    Wire.Plot (fun z => B.launchWire K (d z) (T z) (s z)) := by
  let r := fun z => (B.launchWire K (d z) (T z) (s z)).raw
  have reg z (hz : ‖z‖ < 1) : Regular (r z) :=
    ((g z hz).good_wire (hd z hz) (hs z hz)).reg.fst
  have dr (x) : Disc (fun z => r z x) := plot_view e g hd hs dp sp zero_phase x
  intro x
  let p z y := ![0, 0, Wire.axialPotential (T z) (r z) y]
  refine dress_disc (x := fun _ => x) (r := r) (p := p)
    (k := fun _ => Wire.length) (g := fun z => (s z).g)
    (dr x) ?_ ⟨.const _, .const _⟩ (sp.g x)
  have line := Rectangle.line 0 x
  have du : Disc (fun z => Wire.axialPotential (T 0) (r z) x) :=
    Disc.ci (fun t _ => ((dr _).fst.apply _).neg)
      (fun z hz => (((reg z hz).after line).fst.apply _).neg.ni.onSet)
  refine Disc.pi (cases_fin_three (.const 0) (.const 0) ?_)
  exact du.congr (fun z hz => by simp [Wire.axialPotential, edge, e z hz])

end HarmonicTransfer.BufferedCylinder.Seam

end

end OAI.MathematicalPhysics.NavierStokes
