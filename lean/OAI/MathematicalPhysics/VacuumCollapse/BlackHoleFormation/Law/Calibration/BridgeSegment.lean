module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.ExactFeatures
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration.BridgeCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration.BridgeMid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Clockwork
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.SkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Pricing in the cylinder past contact

We estimate the signal thresholds at the macro seam in two cases.

* Past contact we test sending *any* signal to infinity. For eligibility
  we simply have to exceed the clearance by which the edge is buried behind
  the auxiliary horizon. This clearance is comparable to the sum of
  angular error squared and amount past contact.
* At contact we test sending to *one point* at infinity. Now the threshold
  also includes the cost of making the specified reception time. This cost
  in gap is given by the delay estimates.

We also find a regular patch of the event horizon meeting the same
signal estimates as at the seam.

Finally, we combine pricing, gap transport and chamber transmission
into the comparisons at contact and along the hidden segment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration

set_option autoImplicit false
noncomputable section
open SmoothBranching

section
open Physical Kerr Set Filter Clockwork
open scoped Topology

variable {S : Scene}

public structure Late (D : Deck S) (p : Place S.N) (d : Backdrop) : Prop where
  ok : D.Ok
  cyl : D.cyl = d.cyl
  signal : (D.sky p).Signal p.g univ
  complete : (D.sky p).Complete
  seen : ∀ x ∈ S.L ∩ S.W, (x ∈ (D.sky p).seen ↔ 0 < d.h.gap (D.c x))

/-- Clearance estimate on the edge with angular address `A`, target `z`.
`s` is amount past contact. -/
@[expose] public def Quadratic (d : Backdrop) (f : V 3 → ℝ) (A : V 3 → V 3)
    (z : V 3) (K s : ℝ) :=
  ∀ n, rad n = 1 →
    let clearance := f n - d.h (0, n)
    let r := s + dist (A n) z ^ 2
    clearance ≤ K * r ∧ r ≤ K * clearance

namespace Late

variable {D : Deck S} {p : Place S.N} {d : Backdrop}
variable (h : Late D p d)
variable {K : ℝ} {A : V 3 → V 3} {z : V 3}
variable {y : V 4}

include h

public lemma seam (hy : y 0 = 0) (hx : x y ∈ Ioo 0 wallX)
    (hq : 0 < D.f (ang y) - x y) :
    y ∈ D.half ∧ D.c.symm y ∈ S.R := by
  have a := Deck.mem_half (D := D) |>.mpr ⟨hy.ge, hx.1.le, hx.2⟩
  refine ⟨a, S.E0D ?_, (h.ok.W_symm a).mpr hx.1⟩
  rw [h.ok.E0_iff ((h.ok.G_symm a).mpr hy), h.ok.right a]
  exact sub_pos.mp hq

private lemma hidden (k : 0 < K) {t : ℝ} (q : Quadratic d D.f A z K (Real.exp (-t))) :
    Priced S D.f A D.c.symm z K t (S.D \ S.R) where
  target := Subset.rfl
  compare y hy hx := by
    dsimp only
    intro pos _
    obtain ⟨a, r⟩ := h.seam hy hx pos
    have iff : Accepted S (S.D \ S.R) (D.c.symm y) ↔ D.c.symm y ∈ (D.sky p).seen :=
      ⟨fun u => ⟨r, u⟩, And.right⟩
    rw [iff, h.seen _ ⟨h.ok.late a, r.2⟩, h.ok.right a, Height.gap, hy, sub_pos]
    obtain ⟨u, v⟩ := q _ (rad_ang (hx.2.trans wallX_lt_two))
    constructor
    · exact fun view => v.trans <| mul_le_mul_of_nonneg_left (sub_le_sub_left view.le _) k.le
    · exact fun no => (sub_le_sub_left (not_lt.mp no) _).trans u

/-! ## The clock depth coordinate -/

variable {L : ℝ}

omit h in
public lemma depth (D : Deck S) (δ : d.Delay L) (n) :
    StrictMono (d.K ∘ (D.tau n)) ∧ Function.Surjective (d.K ∘ (D.tau n)) := by
  have mono : StrictMono d.K := fun _ _ lt => sub_pos.mp
    ((div_pos (sub_pos.mpr lt) (by norm_num)).trans_le (δ.increment lt.le).1)
  have c : Continuous d.K := by
    refine (LipschitzWith.of_le_add_mul 1 ?_).continuous
    intro x y
    rw [NNReal.coe_one, one_mul]
    rcases le_total x y with e|e
    · exact (mono.monotone e).trans (le_add_of_nonneg_right dist_nonneg)
    · exact sub_le_iff_le_add'.mp ((δ.increment e).2.trans (le_abs_self _))
  have surj : Function.Surjective d.K := by
    intro x
    have b := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (abs_nonneg x)
    apply intermediate_value_univ (-(8 * |x|)) (8 * |x|) c
    constructor
    · linarith only [(δ.increment (neg_nonpos.mpr b)).1, δ.K_zero, neg_abs_le x]
    · linarith only [(δ.increment b).1, δ.K_zero, le_abs_self x]
  exact ⟨mono.comp (D.tau n).strictMono, surj.comp (D.tau n).surjective⟩

/-! ## Single reception delay -/

section
open Real (exp log)

omit h in
private lemma delayCompare {Q : V 4} {B : ℝ} (δ : d.Delay L)
    (b : 3 * L ≤ B) (b' : exp (L + 1) ≤ B)
    (a : y ∈ d.cyl.dom) (hy : y 0 ≤ 1) (hx : 1/100 ≤ x y)
    (q : Q ∈ d.cyl.dom) (hi : 1/3 ≤ d.h.gap Q)
    (c : d.cyl.Chron y Q → d.cyl.Causal y Q) :
    Compare B (d.h.gap y) (exp (-d.K (Q 0))) (d.cyl.Chron y Q) := by
  obtain ⟨lo, up⟩ := δ.increment a.1
  rw [δ.K_zero, sub_zero, sub_zero] at lo up
  constructor
  · intro yes
    have pos : 0 < d.h.gap y := by
      refine lt_of_not_ge fun n => ?_
      exact (δ.strict yes n).not_ge ((by norm_num : (0 : ℝ) ≤ 1/3).trans hi)
    have speed := Real.exp_le_exp.mpr <| sub_le_self (d.K (Q 0))
      ((div_nonneg a.1 (by norm_num)).trans lo)
    have out := (hi.trans (δ.outside (c yes) pos.le)).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left speed (zero_le_one.trans δ.one_le)) pos.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b pos.le)
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [out]
  · intro no
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b' (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply le_of_not_gt
    intro lt
    have pos := (Real.exp_pos _).trans lt
    have lg := (Real.lt_log_iff_exp_lt pos).mpr lt
    exact no (δ.sharp a q hx pos (by linarith only [lg, up.trans hy]))

public lemma dom (u : ℝ) (θ : sph 2) : (u, θ) ∈ (D.sky p).dom := by
  show ↑u < (D.sky p).last θ
  rw [h.complete]
  exact WithTop.coe_lt_top _

public lemma target (u : ℝ) (θ : sph 2) :
    D.e (u, θ) ∈ S.D \ S.R :=
  h.signal.frame.mem (h.dom u θ)

variable {E : sph 2 → ℝ → ℝ} {B C : ℝ}

/-- Threshold for timelike signaling to a point at infinity. -/
@[expose] public def Tariff (D : Deck S) (d : Backdrop) (E : sph 2 → ℝ → ℝ) (B : ℝ) : Prop :=
  0 < B ∧ ∀ y ∈ D.half, y 0 ≤ 1 → 1/100 ≤ x y →
    ∀ θ u, 0 ≤ E θ u →
      Compare B (d.h.gap y) (exp (-E θ u))
        (S.h.Chron S.D (D.c.symm y) (D.e (u, θ)))

@[expose] public def fee (L : ℝ) := max (3 * L) (exp (L + 1))

public lemma tariff [Lor.PathTheory] [Deck.API]
    (H : d.h.Good d.g d.m C) (δ : d.Delay L) :
    Tariff D d (fun n u => d.K (D.tau n u)) (fee L) := by
  refine ⟨(Real.exp_pos _).trans_le (le_max_right _ _), ?_⟩
  intro y a hy hx θ u hu
  have t : 0 ≤ u := (depth D δ θ).1.le_iff_le.mp (by rwa [Function.comp_apply, h.ok.zero, δ.K_zero])
  let Q := D.c (D.e (u, θ))
  have l := h.ok.late a
  have r := h.ok.e_late (p := (u, θ)) t
  have q := h.ok.halfL r
  have time : Q 0 = D.tau θ u := h.ok.time_chart t
  have bot : x Q = 0 := (h.ok.scri_iff r).mp (h.ok.e_scri _)
  have hi : 1/3 ≤ d.h.gap Q := by
    rw [Height.gap, bot, sub_zero]
    exact le_trans (by norm_num) (H.range (u := (Q 0, ang Q))
      ((by norm_num : -(0.01 : ℝ) < 0).trans_le q.1.1)).1.le
  have tD := (h.target u θ).1
  dsimp only
  rw [h.ok.chronD_iff l r tD, h.ok.right a, h.cyl, ← time]
  apply delayCompare δ (le_max_left ..) (le_max_right ..) a.1 hy hx q.1 hi
  rw [← h.cyl, ← h.ok.right a, ← h.ok.chronD_iff l r tD, ← h.ok.causalD_iff l r tD]
  exact fun c => c.causal (h.ok.goodOn.mono h.ok.DA)

omit h in
private lemma add_cost {g r v s : ℝ} {yes : Prop}
    (b : 0 < B) (k : 0 < K) (pv : 0 ≤ v) (ps : 0 < s)
    (lo : v ≤ K * r) (hi : r ≤ K * v)
    (rate : Compare B g s yes) :
    Compare (B + K) (g + r) (s + v) yes := by
  have pr : 0 ≤ r := nonneg_of_mul_nonneg_right (pv.trans lo) k
  constructor
  · intro y
    have sent := rate.1 y
    have pg : 0 ≤ g := nonneg_of_mul_nonneg_right (ps.le.trans sent) b
    rw [add_mul]
    exact add_le_add
      (sent.trans <| mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pr) b.le)
      (lo.trans <| mul_le_mul_of_nonneg_left (le_add_of_nonneg_left pg) k.le)
  · intro n
    rw [add_mul]
    exact add_le_add
      ((rate.2 n).trans <| mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pv) b.le)
      (hi.trans <| mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ps.le) k.le)

omit h in
private lemma accepted_singleton (x y : S.N) :
    Accepted S {y} x ↔ S.h.Chron S.D x y := by simp [Accepted]

private lemma clock_price (H : d.h.Good d.g d.m C)
    (k : 0 < K) (q : Quadratic d D.f A z K 0)
    (r : Tariff D d E B) (θ : sph 2) (u : ℝ) (hu : 0 ≤ E θ u) :
    Priced S D.f A D.c.symm z (B + K) (E θ u) {D.e (u, θ)} where
  target := singleton_subset_iff.mpr (h.target u θ)
  compare y hy hx := by
    dsimp only
    intro pos small
    obtain ⟨hi, lo⟩ := q _ (rad_ang (hx.2.trans wallX_lt_two))
    rw [zero_add] at hi lo
    have room := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans lo) k
    have big : 1/100 ≤ x y := by
      linarith only [small, room, (H.range (u := (0, ang y)) (by norm_num)).1]
    have tc := r.2 y (h.seam hy hx pos).1 (hy.trans_le zero_le_one) big θ u hu
    rw [accepted_singleton, show D.f (ang y) - x y =
      d.h.gap y + (D.f (ang y) - d.h (0, ang y)) by rw [Height.gap, hy]; abel]
    exact add_cost r.1 k (sq_nonneg _) (Real.exp_pos _) lo hi tc

omit h in
private lemma log_cost {g t : ℝ} {yes : Prop} (b : 0 < B) (pos : 0 < g)
    (rate : Compare B g (exp (-t)) yes) :
    (-log g + (log B + 1) ≤ t → yes) ∧
      (t ≤ -log g - (log B + 1) → ¬ yes) := by
  constructor
  · intro hi
    by_contra n
    have l := Real.log_le_log pos (rate.2 n)
    rw [Real.log_mul b.ne' (Real.exp_pos _).ne', Real.log_exp] at l
    linarith only [hi, l]
  · intro lo y
    have l := Real.log_le_log (Real.exp_pos _) (rate.1 y)
    rw [Real.log_mul b.ne' pos.ne', Real.log_exp] at l
    linarith only [lo, l]

private lemma gap_price (r : Tariff D d E B) (a : y ∈ D.half) (hy : y 0 ≤ 1)
    (hx : 1/100 ≤ x y) (hr : D.c.symm y ∈ S.R) (pos : 0 < d.h.gap y)
    (σ : V 3 → p.M) :
    Price (D.sol p σ) E (log B + 1) (p.e (D.c.symm y)) (-log (d.h.gap y)) := by
  intro θ u hu
  have sends : (D.sol p σ).sky.sendsChron (p.e (D.c.symm y)) (u, θ) ↔ _ :=
    h.signal.map_sendsChron hr (h.dom u θ)
  rw [sends]
  exact log_cost r.1 pos (r.2 y a hy hx θ u hu)

end

/-! ## A regular patch -/

private def Regular (M : Mfd 4) (f : M → ℝ) (x : M) :=
  CdAt M line 1 f x ∧ jac M line f x ≠ 0

omit h in
private lemma Regular.pull {M N : Mfd 4} {f : N → ℝ} {e : M → N} {x : M}
    (cd : CdAt M N 1 e x) (det : (jac M N e x).det ≠ 0) (hg : Regular N f (e x)) :
    Regular M (f ∘ e) x := by
  refine ⟨hg.1.comp x cd, ?_⟩
  rw [jac_comp x hg.1 cd]
  intro bad
  apply hg.2
  rw [← Matrix.mul_one (jac N line f (e x)),
      ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),
      ← Matrix.mul_assoc, bad, Matrix.zero_mul]

variable {C : ℝ} (H : d.h.Good d.g d.m C)

include H
omit h in
private lemma regular_gap (t : -0.01 < y 0) (x' : x y < 2) :
    Regular (flat 4) d.h.gap y := by
  have cd := (H.cd (u := (y 0, ang y)) t).of_le (show 1 ≤ _ from by decide)
  have r := Height.cov_outward x' (cd.differentiableAt (by simp))
  rw [Regular, cdAt_iff_contDiffAt, jac_eq_fderiv]
  refine ⟨Height.gap_cd x' cd, (map_ne_zero_iff _ (linCL (flat 4) line).symm.injective).mpr ?_⟩
  intro e
  rw [Height.cov_dot, e, zero_apply, neg_zero] at r
  exact (by norm_num : (0 : ℝ) ≠ -1) r

variable {B : ℝ} {E : sph 2 → ℝ → ℝ}

private def Safe (D : Deck S) (y : V 4) : Prop :=
  y 0 ∈ Ioo 0 1 ∧ x y ∈ Ioo (1/100) wallX ∧ D.c.symm y ∈ S.R

omit H h in
private lemma Safe.half (a : Safe D y) : y ∈ D.half :=
  Deck.mem_half.mpr ⟨a.1.1.le, le_trans (by norm_num) a.2.1.1.le, a.2.1.2⟩

omit H in
private lemma safe_eventually (a : Safe D y) : ∀ᶠ z in 𝓝 y, Safe D z := by
  have target := h.ok.target_half a.half
  have iso : S.g.IsoEmb p.g 2 S.R univ p.e := h.signal.iso
  exact ((continuous_apply 0).continuousAt.eventually
    (isOpen_Ioo.eventually_mem a.1)).and
    (((contDiffAt_x (k := 1) (a.2.1.2.trans wallX_lt_two)).continuousAt.eventually
      (isOpen_Ioo.eventually_mem a.2.1)).and
      ((D.c.symm.continuousAt target).eventually (iso.isOpen.eventually_mem a.2.2)))

private lemma wall (r : Tariff D d E B) (σ : V 3 → p.M) [Nonempty S.N] :
    ∃ f : p.M → ℝ, ∀ y, Safe D y →
      let m := p.e (D.c.symm y)
      f m = d.h.gap y ∧ Wall (D.sol p σ) E f (Real.log B + 1) m := by
  let g := d.h.gap ∘ D.c
  let f := g ∘ Function.invFunOn p.e S.R
  have iso : S.g.IsoEmb p.g 2 S.R univ p.e := h.signal.iso
  refine ⟨f, ?_⟩
  intro y a m
  have room := a.2.2
  have left : Function.invFunOn p.e S.R m = D.c.symm y :=
    iso.injOn.leftInvOn_invFunOn room
  have right := h.ok.right a.half
  have eq : f m = d.h.gap y := by rw [show f m = d.h.gap _ from rfl, left, right]
  have reg : Regular p.M f m := by
    have im : m ∈ p.e '' S.R := mem_image_of_mem _ room
    apply Regular.pull ((iso.invFunOn.cdAt im).of_le (by decide)) (iso.invFunOn.det _ im)
    rw [left]
    have chart := h.ok.chart.of_le (show 1 ≤ _ from by decide)
    have src := h.ok.source (h.ok.late a.half)
    apply Regular.pull (chart.cdAt src) (chart.det_jac_ne src)
    rw [right]
    exact regular_gap H (lt_trans (by norm_num) a.1.1) (a.2.1.2.trans wallX_lt_two)
  refine ⟨eq, reg.1, reg.2, ?_, ?_⟩
  · rw [eq]
    refine (h.signal.map_visible room).trans ((h.seen _ ⟨h.ok.late a.half, room.2⟩).trans ?_)
    rw [right]
  · rw [eq]
    exact fun pos => h.gap_price r a.half a.1.2.le a.2.1.1.le room pos σ

/-- Choose a point of the auxiliary horizon interior to the retained
cylinder. We can start in a direction with strict clearance. -/
private lemma center {n} (hn : rad n = 1) (clear : d.h (0, n) < D.f n) :
    ∃ y, Safe D y ∧ d.h.gap y = 0 ∧
      ∀ᶠ y' in 𝓝 y, p.e (D.c.symm y') ∈ Line.zone D p d := by
  let z (t : ℝ) := d.h.pt t n
  have high {t : ℝ} (t0 : 0 ≤ t) :
      x (z t) ∈ Ioo (1/100) wallX ∧ ang (z t) = n ∧ d.h.gap (z t) = 0 := by
    obtain ⟨l, u⟩ := H.range (u := (t, n))
      ((by norm_num : -(0.01 : ℝ) < 0).trans_le t0)
    have up := u.trans (by norm_num [wallX] : (0.5000001 : ℝ) < wallX)
    have lt := up.trans wallX_lt_two
    rw [show z t = d.h.pt t n from rfl, Height.x_pt lt hn]
    exact ⟨⟨lt_trans (by norm_num) l, up⟩, Height.ang_pt lt hn, Height.gap_pt lt hn⟩
  obtain ⟨⟨lo, hi⟩, ang, gap⟩ := high (t := 0) le_rfl
  rw [Height.gap, sub_eq_zero, ang] at gap
  have pos : 0 < D.f (Kerr.ang (z 0)) - x (z 0) := by
    rw [ang, ← gap]
    exact sub_pos.mpr clear
  obtain ⟨a, r⟩ := h.seam rfl ⟨lt_trans (by norm_num) lo, hi⟩ pos
  obtain ⟨ε, e, stay⟩ := Metric.eventually_nhds_iff.mp
    (((D.c.symm.continuousAt (h.ok.target_half a)).comp
      (f := fun p : ℝ × _ => d.h.pt p.1 p.2) (x := (0, n))
      (Height.pt_cd (H.cd (u := (0, n)) (by norm_num))).continuousAt).eventually
      (h.signal.iso.isOpen.eventually_mem r))
  obtain ⟨t, t0, lt⟩ := exists_between (lt_min zero_lt_one e)
  obtain ⟨t1, te⟩ := lt_min_iff.mp lt
  obtain ⟨deep, angle, g⟩ := high t0.le
  have sf : Safe D (z t) :=
    ⟨⟨t0, t1⟩, deep, stay (y := (t, n)) (by simp [Prod.dist_eq, abs_of_pos t0, te, e])⟩
  refine ⟨z t, sf, g, ?_⟩
  filter_upwards [h.safe_eventually sf,
      (continuous_apply 0).continuousAt.eventually
        (gt_mem_nhds (show (z t) 0 < ε from te)),
      (contDiffAt_ang (k := 1) (deep.2.trans wallX_lt_two)).continuousAt
        (show Metric.ball n ε ∈ _ by rw [angle]; exact Metric.ball_mem_nhds n e)]
    with y sy ty ay
  refine ⟨y, sy.half, rfl, sy.2.2, sy.1, fun s hs => stay (y := (s, Kerr.ang y)) ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (by simpa [abs_of_nonneg hs.1] using hs.2.trans_lt ty) ay

private lemma patch {n} (hn : rad n = 1) (clear : d.h (0, n) < D.f n)
    (r : Tariff D d E B) (σ : V 3 → p.M) :
    Patch (D.sol p σ) E (Line.zone D p d) := by
  obtain ⟨y, a, zero, zone⟩ := h.center H hn clear
  let : Nonempty S.N := ⟨D.c.symm y⟩
  obtain ⟨f, w⟩ := h.wall H r σ
  refine ⟨_, trivial, f, (w _ a).1.trans zero, Real.log B + 1, ?_⟩
  have iso : S.g.IsoEmb p.g 2 S.R univ p.e := h.signal.iso
  change ∀ᶠ x : p.M in 𝓝 (p.e (D.c.symm y)), x ∈ Line.zone D p d ∧
    Wall (D.sol p σ) E f (Real.log B + 1) x
  rw [← iso.map_nhds a.2.2,
    ← D.c.symm.map_nhds_eq (h.ok.target_half a.half),
    eventually_map, eventually_map]
  exact zone.and ((h.safe_eventually a).mono fun _ hz => (w _ hz).2)

end Late
end

/-! ## Calibrating the segment -/

open Filter Set Physical
open scoped Topology

section One
variable {a : Hearth} {b : Beacon} {c : Case a b} {B C x K : ℝ}

public lemma late (ok : c.OK x B C) (long : C ≤ x) :
    Late c.deck c.p c.d :=
  ⟨ok.ready.deck, rfl, ok.sight.signal, (ok.sight.full long).1, ok.sight.seen_gap long⟩

private lemma clear (ok : c.OK C B C) :
    ∃ n, rad n = 1 ∧ c.d.h (0, n) < c.b.f n := by
  obtain ⟨m, hm, shape⟩ := ok.phase.contact rfl
  have hn := (rad_neg m).trans hm
  refine ⟨_, hn, (ok.phase.long le_rfl _ hn).lt_of_ne ?_⟩
  rw [Ne, shape _ hn]
  exact neg_ne_self.mpr (rad_pos_iff.mp (hm.symm ▸ zero_lt_one))

end One

/-! ## Along a segment -/

variable {t : Team} (h : t.OK) {y : V 3} (hy : y ∈ t.disk)
include h hy

public abbrev label (t : Team) (y : V 3) := t.plan.address t.run y

public lemma lateGap {s} (hs : s ∈ Ico 0 (t.width y)) :
    Late (t.sample y s).deck (t.sample y s).p (t.sample y s).d :=
  late (h.sample hy hs) (le_add_of_nonneg_right hs.1)

public lemma quadratic :
    ∃ K > 0, ∀ s ∈ Ico 0 (t.width y),
      let c := t.sample y s
      Quadratic c.d c.b.f c.b.addr (label t y) K s := by
  obtain ⟨K, k, q⟩ := (h.scenario.segment y hy).bounds
  refine ⟨K, k, ?_⟩
  intro s hs
  have hx := h.dom hy hs
  dsimp only [Team.sample]
  have d : (t.get (t.atGap y s)).d = t.plan.d (t.atGap y s) := congrFun h.backs _
  rw [d, h.route.edge _ hx]
  intro n hn
  rw [h.route.addr _ hx n hn]
  have p := q (t.plan.C y + s) ⟨le_add_of_nonneg_right hs.1, hx.1.2⟩ n hn
  dsimp only at p
  rw [add_sub_cancel_left] at p
  exact p

variable [MidAPI]

private lemma transfer {I} (cmp : IsCompact I) (sub : I ⊆ Ioo t.l 1) (K : ℝ) :
    ∃ δ > 0, ∃ M > 0, ∀ x ∈ I, Transfer (t.get (x, y)).s (label t y) K δ M :=
  MidAPI.uniform cmp sub (h.route.series y hy)
    (u := fun x => (t.get (x, y)).s)
    (fun _ hx => ⟨_, _, (h.each _ ⟨sub hx, hy⟩).ready⟩)
    (h.unit hy) K

private lemma single {x} (hx : (x, y) ∈ t.dom) (K : ℝ) :
    ∃ δ > 0, ∃ M > 0, Transfer (t.get (x, y)).s (label t y) K δ M := by
  obtain ⟨_, d, _, m, tr⟩ := transfer h hy isCompact_singleton
    (singleton_subset_iff.mpr hx.1) K
  exact ⟨_, d, _, m, tr x rfl⟩

variable [Lor.PathTheory] [Lor.PushAPI] [Lor.GeoAPI] [Deck.API]

public lemma segment {L C}
    (H : (t.sample y 0).d.h.Good (t.sample y 0).d.g (t.sample y 0).d.m C)
    (delay : (t.sample y 0).d.Delay L) :
    Segment t y ∧ ∃ p : (t.line y).Patch, p.Valid ∧
      ∀ x ∈ p.set, let c := t.sample y 0
        c.sol.g.pos c.sol.R x.val (p.τ x) ∈ Line.zone c.deck c.p c.d := by
  have w := h.width_pos hy
  have z := left_mem_Ico.mpr w
  have l := lateGap h hy z
  have r := l.tariff H delay
  have zero := h.dom hy z
  obtain ⟨K, k, q⟩ := quadratic h hy
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    have a := Ioo_subset_Ico_self hs
    obtain ⟨_, d, _, m, tr⟩ := single h hy (h.dom hy a) K
    refine ⟨_, d, _, m, -Real.log s, tr ((lateGap h hy a).hidden k ?_)⟩
    rw [neg_neg, Real.exp_log hs.1]
    exact q s a
  · obtain ⟨I, cmp, mem, sub⟩ := exists_compact_subset isOpen_Ioo zero.1
    obtain ⟨_, d, _, m, tr⟩ := transfer h hy cmp sub K
    refine ⟨_, d, _, m, ?_⟩
    have lim := Real.tendsto_exp_neg_atTop_nhds_zero
    filter_upwards [(lim.const_add (t.plan.C y)) (mem_interior_iff_mem_nhds.mp mem),
      lim.eventually (gt_mem_nhds w)] with d i lt
    have hs : Real.exp (-d) ∈ Ico 0 (t.width y) := ⟨(Real.exp_pos _).le, lt⟩
    exact tr _ i ((lateGap h hy hs).hidden k (q _ hs))
  · obtain ⟨_, d, _, m, tr⟩ := single h hy zero (Late.fee L + K)
    exact ⟨_, d, _, m, fun n u hu => tr (l.clock_price H k (q 0 z) r n u hu)⟩
  · have ok := h.sample hy z
    rw [add_zero] at ok
    obtain ⟨n, hn, room⟩ := clear ok
    exact Clockwork.patch (t.line y) l.signal l.complete (Late.depth _ delay)
      (l.patch H hn room r _)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration
