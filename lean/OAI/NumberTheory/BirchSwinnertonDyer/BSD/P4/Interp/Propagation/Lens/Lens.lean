module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Fire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Caps
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Propagation via caps and cusp barriers.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic PowerSeries
open BasisRatio Metric
open Real (exp sqrt)
namespace Propagation
open Scene
namespace Lens
open Form
variable {T : Tower} {S : DivTable T} {C : Scene T} {M : C.Mark S}
  {D : Stadium M} {d m : ℕ} {φ : Form C S d} {R B E : ℝ}


def gauge (S : DivTable T) (x : C.D) :=
  spanFS (ratio S.low T.refLow (C.foot x))

def level (φ : Form C S d) (m : ℕ) (x : C.D) :=
  ‖φ.f x‖ * gauge S x ^ m

lemma le_level (φ : Form C S d) (m : ℕ) (x : C.D) : ‖φ.f x‖ ≤ level φ m x :=
  le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_spanFS _))

def Hand (φ : Form C S d) (x : C.D) (u : ℝ) : Prop :=
  On T.refLow (C.foot x) →
    ‖φ.t x‖ ≤ exp u * spanFS (ratio T.refLow S.low (C.foot x)) ^ d

lemma pair {u x y : ℝ} (hx : x ≤ exp u) (hy : y ≤ exp u) : x+y ≤ exp (u+1) := by
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos u]

lemma boundDisk {r C : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hc : ∀ z, ‖z‖ = r → ‖f z‖ ≤ C) (z) (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ C := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x:=0) (r:=r)) ?_ ?_ (subset_closure (by simpa))
  · apply DifferentiableOn.diffContOnCl
    rw [isClosed_closedBall.closure_eq]
    exact hf.differentiableOn
  · simpa [frontier_closedBall _ hr.ne']

lemma factor {f : ℂ → ℂ} {s} (ha : AnalyticOnNhd ℂ f s) (h0 : 0 ∈ s)
    {i : ℕ} (hi : i ≤ (taylor 0 f).order) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g s ∧ ∀ z, f z = z^i * g z := by
  classical
  rw [order_taylor (ha 0 h0),natCast_le_analyticOrderAt (ha 0 h0)] at hi
  obtain ⟨g,hg,e⟩ := hi
  simp only [sub_zero,smul_eq_mul] at e
  refine ⟨fun z => if z=0 then g z else f z / z^i, fun z hz => ?_, fun z => ?_⟩
  · by_cases h : z = 0
    · subst z
      apply hg.congr
      filter_upwards [e] with w hw
      split
      · rfl
      · rw [hw,mul_div_cancel_left₀ _ (pow_ne_zero i ‹_›)]
    · apply ((ha z hz).div (analyticAt_id.pow i) (pow_ne_zero i h)).congr
      filter_upwards [eventually_ne_nhds h] with w hw using (_root_.ite_eq_right hw).symm
  · beta_reduce
    split
    · subst z; exact e.self_of_nhds
    · rw [mul_div_cancel₀ _ (pow_ne_zero i ‹_›)]

variable {p : PlateDisk C.D} {u a : ℝ}

lemma boost {t g : ℂ → ℂ} {ε : ℝ} (cap : Cap p ε t)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 p.r))
    (hb : ∀ z, ‖z‖ = p.r → ‖g z‖ * spanFS (t z) ^ m ≤ exp u)
    {z} (hz : z ∈ p.heart) :
    ‖g z‖ * spanFS (t z) ^ m ≤ exp (u - 2*ε*m) := by
  obtain ⟨c,hc,h₁,h₂⟩ := cap
  have bh : ‖g z * c z ^ m‖ ≤ exp (u + m * -ε) := by
    refine boundDisk p.pos (hg.mul (hc.pow m)) (fun w hw => ?_) z
      (mem_closedBall_zero_iff.mp (p.sub hz))
    rw [Pi.pow_apply, norm_mul, norm_pow, Real.exp_add, Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (h₂ w hw) m) (norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb w hw) (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (spanFS_pos _).le (h₁ z hz) m) (norm_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc, ← norm_pow, ← norm_mul, ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right bh (by positivity)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma shake {w e g : ℂ} {x : C.D}
    (hr : On T.refLow (C.foot x)) (hs : On S.low (C.foot x))
    (hw : ratio T.refLow S.low (C.foot x) = w)
    (heq : φ.t x - e = w^(d+m) * g)
    (he : ‖e‖ ≤ exp E) (ha : gauge S x ≤ exp a) :
    |level φ m x - ‖g‖ * spanFS w ^ m| ≤ exp (E + a * (d+m)) := by
  let v := ratio S.low T.refLow (C.foot x)
  have hc : v*w = 1 := hw ▸ ratio_cross hs hr
  have eqn : φ.f x - w^m * g = v^d * e := by
    rw [← sub_sub_self (φ.t x) e, heq, φ.glue x hr hs, hw, pow_add, mul_assoc, ← mul_sub,
      ← mul_assoc, ← mul_pow, hc, one_pow, one_mul]
  unfold level gauge
  rw [← spanFS_cross hc,mul_comm (spanFS v),mul_pow,← mul_assoc,mul_comm ‖g‖,
    ← norm_pow, ← norm_mul, ← sub_mul, abs_mul,
    abs_of_pos (pow_pos (spanFS_pos v) _)]
  refine (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (pow_pos (spanFS_pos v) _).le).trans ?_
  rw [eqn, norm_mul, norm_pow]
  calc
    _ ≤ (exp a)^d * exp E * exp a ^ m := mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_spanFS v).trans ha) _)
        he (norm_nonneg _) (by positivity))
      (pow_le_pow_left₀ (spanFS_pos v).le ha _) (pow_nonneg (spanFS_pos v).le _) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

lemma focus (h : φ.Ready D m R B E) (hr : D.X ≤ R)
    (ha : ∀ x, C.foot x ∈ D.safe → gauge S x ≤ exp a)
    (hm : 2 ≤ D.ε*m)
    (hu : E + a * (d+m) ≤ u - 2*D.ε*m)
    (l : C.Word) (hl : l.length + 1 ≤ R) (hp : p ∈ D.rack)
    (hb : ∀ z, ‖z‖ = p.r → level φ m (C.act l (p.val z)) ≤ exp u)
    {z} (hz : z ∈ p.heart) :
    Hand φ (C.act l (p.val z)) u ∧
      (C.foot (C.act l (p.val z)) ∈ D.safe →
        level φ m (C.act l (p.val z)) ≤ exp (u - D.ε*m)) := by
  let x := C.act l ∘ p.val
  have hz' := mem_closedBall_zero_iff.mp (p.sub hz)
  have bf v hv := (le_level φ m (x v)).trans (hb v hv)
  have rim v (hv : ‖v‖ = p.r) : C.foot (x v) ∈ D.safe := by
    simpa [x] using D.boundary p hp v hv
  have inRange v (hv : v ∈ closedBall 0 p.r) : x v ∈ C.explore R := by
    obtain ⟨g,t,eq,b⟩ := D.cover p hp v (mem_closedBall_zero_iff.mp hv)
    refine ⟨l++[g], by simpa, t, by simp [x,eq], b.imp id ?_⟩
    rintro ⟨κ,hκ,w,hw,e⟩
    exact ⟨κ,hκ,w,hw.1,(mem_halfDisk.mp hw).2.trans hr,e⟩
  rcases (D.disks p hp).symm with reg | launch
  · obtain ⟨⟨_,hs,hp⟩,clear,cap⟩ := reg
    have on v (hv : ‖v‖ ≤ p.r) : On S.low (C.foot (x v)) := by simpa [x] using clear v hv
    have an : AnalyticOnNhd ℂ (φ.f ∘ x) (closedBall 0 p.r) := fun v hv =>
      h.regular.anf (C.plot_act l hp) _ (hs hv) (inRange v hv) (on v (mem_closedBall_zero_iff.mp hv))
    have c : Cap p D.ε (ratio S.low T.refLow ∘ C.foot ∘ x) := by
      simpa [x,Function.comp_def] using cap
    refine ⟨fun hr => ?_, fun _ => (boost c an hb hz).trans (Real.exp_le_exp.mpr (by linarith))⟩
    rw [φ.glue _ hr (on z hz'),norm_mul,norm_pow,mul_comm]
    exact mul_le_mul (boundDisk p.pos an bf z hz') (pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_spanFS _) _) (by positivity) (by positivity)
  · obtain ⟨hr,i,k,hk,eqn,cap⟩ := launch
    have xe : x = C.act (l++k) ∘ M.d i := by ext; simp [x,eqn]
    let t (z : ℂ) := z^S.mult i
    have sub : closedBall (0:ℂ) p.r ⊆ M.disk := closedBall_subset_closedBall hr
    have hs := sub.trans (closedBall_subset_ball (half_lt_self M.pos))
    have both v (hv : v ∈ closedBall 0 p.r) :
        On T.refLow (C.foot (x v)) ∧ ratio T.refLow S.low (C.foot (x v)) = t v := by
      rw [xe,Function.comp_apply,foot_act]
      exact D.radial i v (hs hv)
    have plot : IsPlot C.π x (ball 0 M.r) := xe ▸ C.plot_act _ (M.plot i)
    have an : AnalyticOnNhd ℂ (φ.t ∘ x) (closedBall 0 p.r) :=
      fun v hv => h.regular.ant plot _ (hs hv) (inRange v hv) (both v hv).1
    refine ⟨fun _ => ?_, fun safe => ?_⟩
    · refine (boundDisk p.pos an (fun v hv => ?_) z hz').trans
        (le_mul_of_one_le_right (Real.exp_pos u).le (one_le_pow₀ (one_le_spanFS _)))
      obtain ⟨on,he⟩ := both v (mem_closedBall_zero_iff.mpr hv.le)
      rw [Function.comp_apply, φ.glue _ on (D.good _ (rim v hv)),he,norm_mul,norm_pow]
      have ht : ‖t v‖ ≤ 1 := by
        rw [show t v = _ from rfl, norm_pow,hv]
        exact pow_le_one₀ p.pos.le (by linarith [D.short])
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans (bf v hv)
    have ht := h.tests (l++k) (by
      rw [List.length_append, Nat.cast_add]
      exact le_trans (add_le_add_right (by exact_mod_cast hk) _) hl) i
    rw [← xe] at ht
    obtain ⟨e,ae,be,order⟩ := ht
    obtain ⟨g,ag,eqg⟩ := factor (an.sub (ae.mono sub)) (mem_closedBall_self p.pos.le) order
    have close v (hv : v ∈ closedBall 0 p.r) (hv' : C.foot (x v) ∈ D.safe) :
        |level φ m (x v) - ‖g v‖ * spanFS (t v)^m| ≤ exp (u - 2*D.ε*m) :=
      (shake (both v hv).1 (D.good _ hv') (both v hv).2 (by
        rw [show t v = _ from rfl, ← pow_mul]
        exact eqg v) (be v (sub hv)) (ha _ hv')).trans (Real.exp_le_exp.mpr hu)
    have bg v (hv : ‖v‖ = p.r) : ‖g v‖ * spanFS (t v)^m ≤ exp (u+1) := by
      have c := close v (mem_closedBall_zero_iff.mpr hv.le) (rim v hv)
      rw [abs_sub_comm] at c
      exact (sub_le_iff_le_add.mp (abs_le.mp c).2).trans
        (pair (Real.exp_le_exp.mpr (by linarith)) (hb v hv))
    refine (sub_le_iff_le_add.mp (abs_le.mp (close z (p.sub hz) safe)).2).trans ?_
    exact (pair (Real.exp_le_exp.mpr (by linarith)) (boost cap ag bg hz)).trans
      (Real.exp_le_exp.mpr (by linarith))

/-- Square-root barrier. -/
def plume (z : ℂ) : ℂ := 2*(2-z)^(2⁻¹:ℂ)

lemma plume_bounds {z : ℂ} (hz : z.re ≤ 0) :
    sqrt (‖z‖+2) ≤ (plume z).re ∧ (plume z).re ≤ 2*sqrt (‖z‖+2) := by
  simp only [plume, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.cpow_inv_two_re, Complex.sub_re]
  have lo : 2-z.re ≤ ‖2-z‖ := by simpa using Complex.re_le_norm (2-z)
  constructor
  · have shift x : 2 * sqrt x = sqrt (2^2 * x) := by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq two_pos.le]
    rw [shift]
    apply Real.sqrt_le_sqrt
    have := norm_sub_le (2:ℂ) (2-z)
    rw [sub_sub_cancel] at this
    norm_num at this
    linarith
  · have := norm_sub_le (2:ℂ) z
    norm_num at this
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) two_pos.le

lemma plume_diff {z : ℂ} (hz : z.re ≤ 0) : DifferentiableAt ℂ plume z := by
  have : 2-z ∈ Complex.slitPlane := Or.inl (by simp; linarith)
  unfold plume
  fun_prop (disch:=assumption)

lemma barrier {r L v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) {f t : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (halfDisk r)) (ht : AnalyticOnNhd ℂ t (halfDisk r))
    (hb : ∀ z ∈ halfDisk r, z.re = 0 ∨ ‖z‖ = r →
      ‖f z‖ * spanFS (t z)^m ≤ exp (L + sqrt (‖z‖+2) * v))
    {x} (hx : x ∈ halfDisk r) :
    ‖f x‖ * spanFS (t x)^m ≤ exp (L + 2*sqrt (‖x‖+2) * v) := by
  let c := capAt (t x)
  let g (z : ℂ) := f z * c (t z)^m * Complex.exp (-(plume z * v))
  have gn z : ‖g z‖ ≤ exp L ↔ ‖f z‖ * ‖c (t z)‖^m ≤ exp (L + (plume z).re * v) := by
    simp [g,Complex.norm_exp, Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _),Real.exp_add]
  have hc : IsClosed (halfDisk r) :=
    (isClosed_le Complex.continuous_re continuous_const).inter isClosed_closedBall
  have hd : DiffContOnCl ℂ g (halfDisk r) := by
    apply DifferentiableOn.diffContOnCl
    rw [hc.closure_eq]
    intro z hz
    exact (((hf z hz).mul (((capAt_analytic (t x) _).comp (ht z hz)).pow m)).differentiableAt.mul
      ((plume_diff hz.1).mul_const _).neg.cexp).differentiableWithinAt
  have hi : ‖g x‖ ≤ exp L := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_closedBall.subset inter_subset_right)
      hd (fun z hz => ?_) (subset_closure hx)
    have hm := hc.frontier_subset hz
    apply (gn z).mpr
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_capAt_le _ _) _) (norm_nonneg _)).trans
      ((hb z hm ?_).trans (Real.exp_le_exp.mpr (add_le_add_right
        (mul_le_mul_of_nonneg_right (plume_bounds hm.1).1 hv) _)))
    rcases frontier_inter_subset _ _ hz with h | h
    · exact Or.inl (frontier_le_subset_eq Complex.continuous_re continuous_const h.1)
    · right
      simpa [frontier_closedBall _ hr.ne'] using h.2
  rw [gn, norm_capAt_self] at hi
  exact hi.trans (Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_right (plume_bounds hx.1).2 hv) _))

lemma split_root {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ x+y) :
    sqrt z ≤ sqrt x + sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

structure Mission (φ : Form C S d) (D : Stadium M) (m : ℕ)
    (R B E a r L v : ℝ) : Prop where
  ready : φ.Ready D m R B E
  low : D.X ≤ r
  high : 4*r ≤ R
  span : ∀ x, C.foot x ∈ D.safe → gauge S x ≤ exp a
  noise : E + a * (d+m) ≤ L - 2*D.ε*m
  far : B + a*m ≤ L - 1 + sqrt r * v
  step : 2 ≤ D.ε*m
  nonneg : 0 ≤ v
  tilt : 2 * sqrt (D.X+2) * v ≤ D.ε*m/2

def Fit (φ : Form C S d) (D : Stadium M) (m : ℕ) (R v L : ℝ) : Prop :=
  ∀ l : C.Word, l.length ≤ R → ∀ x ∈ C.core, C.foot (C.act l x) ∈ D.safe →
    level φ m (C.act l x) ≤ exp (L + sqrt l.length * v)

namespace Mission
variable {r L v H : ℝ} (s : Mission φ D m R B E a r L v)
include s

lemma ge : 1 ≤ r := D.ge.trans s.low

lemma coarse {x} (hx : x ∈ C.explore R) (hy : C.foot x ∈ D.safe) :
    level φ m x ≤ exp (L - 1 + sqrt r * v) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr s.far)
  rw [Real.exp_add,mul_comm a,Real.exp_nat_mul]
  exact mul_le_mul (s.ready.bound x hx hy) (pow_le_pow_left₀ (spanFS_pos _).le (s.span x hy) _)
    (pow_nonneg (spanFS_pos _).le _) (by positivity)

lemma collar (h : Fit φ D m R v H) (hh : L ≤ H)
    {l : C.Word} {q : ℝ} (hq : 0 ≤ q) (hl : l.length ≤ q+1) (hr : q ≤ r)
    {κ} (hc : κ ∈ C.cusps) {z} (hz : z ∈ halfDisk D.X) :
    level φ m (C.act l (κ z)) ≤ exp (H + sqrt q * v + D.ε*m/2) := by
  let y := C.act l ∘ κ
  have plot := C.plot_act l (C.cusps_plot κ hc)
  have sub : halfDisk r ⊆ half := fun _ hw => (mem_halfDisk.mp hw).1.trans_lt one_pos
  have safe w (hw : w ∈ halfDisk r) : C.foot (y w) ∈ D.safe := by
    simpa [y] using D.cusp_safe κ hc w hw.1
  have on w hw := D.good _ (safe w hw)
  have seen w (hw : w ∈ halfDisk r) : y w ∈ C.explore R :=
    ⟨l, by linarith [s.ge,s.high], _,rfl, Or.inr
      ⟨κ,hc,w,hw.1,(mem_halfDisk.mp hw).2.trans (by linarith [s.ge,s.high]),rfl⟩⟩
  refine (barrier (L:=H + sqrt q * v) (one_pos.trans_le s.ge) s.nonneg
    (fun w hw => s.ready.regular.anf plot w (sub hw) (seen w hw) (on w hw))
    (fun w hw => ratio_analytic T.refLow ((plot.an w (sub hw)).app T.j) (on w hw))
    ?_ (halfDisk_mono s.low hz)).trans ?_
  · rintro w hw (hb|ha)
    · obtain ⟨b,hb',x,hx,e⟩ := D.bottom κ hc w hb
      have len : ((l++b).length : ℝ) ≤ q + (‖w‖+2) := by
        rw [List.length_append,Nat.cast_add]
        linarith
      have fit : level φ m (C.act l (κ w)) ≤ exp (H + sqrt (l++b).length * v) := by
        rw [←e, ← C.act_append]
        apply h _ (by linarith [s.ge,s.high,(mem_halfDisk.mp hw).2]) _ hx
        rw [C.act_append,e]
        exact safe w hw
      exact fit.trans (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_right (split_root hq (by positivity) len) s.nonneg]))
    · refine (s.coarse ?_ (safe w hw)).trans (Real.exp_le_exp.mpr ?_)
      · exact seen w hw
      · exact add_le_add (by linarith [mul_nonneg (Real.sqrt_nonneg q) s.nonneg])
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) s.nonneg)
  · refine Real.exp_le_exp.mpr (add_le_add_right (le_trans ?_ s.tilt) _)
    have := s.nonneg
    gcongr
    exact (mem_halfDisk.mp hz).2

lemma rim (h : Fit φ D m R v H) (hh : L ≤ H)
    {l : C.Word} (hl : l.length ≤ r) (hp : p ∈ D.rack)
    (z) (hz : ‖z‖ = p.r) :
    level φ m (C.act l (p.val z)) ≤ exp (H + sqrt l.length * v + D.ε*m/2) := by
  obtain ⟨g,x,e,hx⟩ := D.cover _ hp z hz.le
  let k := l ++ [g]
  have len : (k.length : ℝ) ≤ l.length + 1 := by simp [k]
  have eqn : C.act k x = C.act l (p.val z) := by simp [k,e]
  rw [← eqn]
  rcases hx with hcore | ⟨κ,hc,w,hw,rfl⟩
  · refine (h k (by linarith [s.ge,s.high]) x hcore (by
      rw [eqn,foot_act]
      exact D.boundary _ hp z hz)).trans (Real.exp_le_exp.mpr ?_)
    have hb : sqrt k.length ≤ sqrt l.length + sqrt (D.X+2) :=
      split_root (by positivity) (by linarith [D.ge]) (by linarith [D.ge])
    linarith [s.tilt,s.step,mul_le_mul_of_nonneg_right hb s.nonneg]
  · exact s.collar h hh (by positivity) len hl hc hw

lemma near (h : Fit φ D m R v H) (hh : L ≤ H)
    {l : C.Word} (hl : l.length ≤ r) {x} (hx : x ∈ C.core) :
    Hand φ (C.act l x) (H + sqrt l.length * v + D.ε*m/2) ∧
      (C.foot (C.act l x) ∈ D.safe →
        level φ m (C.act l x) ≤ exp (H-1 + sqrt l.length * v)) := by
  obtain ⟨p,hp,z,hz,rfl⟩ := D.opens x hx
  obtain ⟨hand,heart⟩ := focus s.ready (by linarith [s.ge,s.low,s.high]) s.span s.step
    (by linarith [s.noise,s.step,mul_nonneg (Real.sqrt_nonneg l.length) s.nonneg])
    l (by linarith [s.ge,s.high]) hp (s.rim h hh hl hp) hz
  exact ⟨hand,fun hs => (heart hs).trans (Real.exp_le_exp.mpr (by linarith [s.step]))⟩

lemma improve (h : Fit φ D m R v H) (hh : L ≤ H) :
    Fit φ D m R v (H-1) := by
  intro l hl x hx safe
  rcases le_total (l.length : ℝ) r with small|big
  · exact (s.near h hh small hx).2 safe
  exact (s.coarse ⟨l,hl,x,rfl,Or.inl hx⟩ safe).trans (Real.exp_le_exp.mpr (add_le_add
    (by linarith) (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt big) s.nonneg)))

lemma fit : Fit φ D m R v L := by
  have down (n : ℕ) (h : Fit φ D m R v (L+n)) : Fit φ D m R v L := by
    induction n with
    | zero => simpa using h
    | succ n ih => exact ih (by simpa [← add_assoc] using s.improve h (by simp; positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt (sqrt r * v)
  apply down n
  intro l hl x hx safe
  exact (s.coarse ⟨l,hl,x,rfl,Or.inl hx⟩ safe).trans (Real.exp_le_exp.mpr (by
    linarith [mul_nonneg (Real.sqrt_nonneg l.length) s.nonneg]))

lemma hand {x} (hx : x ∈ C.core) : Hand φ x (L + D.ε*m/2) := by
  simpa using (s.near s.fit le_rfl (l:=[]) (by simp; linarith [s.ge]) hx).1

end Mission

lemma bounded (D : Stadium M) :
    ∃ a, 0 ≤ a ∧ ∀ x, C.foot x ∈ D.safe → gauge S x ≤ exp a := by
  obtain ⟨a,ha⟩ := D.compact.exists_bound_of_continuousOn
    (continuous_spanFS.comp_continuousOn (fun x hx =>
      (ratio_continuous T.refLow (D.good x hx)).continuousWithinAt))
  exact ⟨max a 0, le_max_right .., fun x hx =>
    (le_trans (Real.le_norm_self _) (ha _ hx)).trans (by
      linarith [le_max_left a 0, Real.add_one_le_exp (max a 0)])⟩

public theorem eventually_lens (D : Stadium M) : ∀ᶠ K in atTop, Lens D K := by
  obtain ⟨a,ha,hb⟩ := bounded D
  have he := D.pos
  have hX := D.ge
  obtain ⟨δ,hδ, tilt⟩ : ∃ δ > 0, 2 * sqrt (D.X+2) * δ ≤ D.ε/2 := by
    have hp : 0 < 2 * sqrt (D.X+2) := mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
    exact ⟨_ / _, div_pos (half_pos he) hp, (mul_div_cancel₀ _ hp.ne').le⟩
  obtain ⟨c,hc,hc'⟩ := ((eventually_ge_atTop D.X).and (eventually_ge_atTop (10/δ))).exists
  filter_upwards [eventually_ge_atTop (4*c^2), eventually_ge_atTop (2/D.ε),
    eventually_ge_atTop (2*a + 3*D.ε + 1)] with K kr ks ka
  intro d m B E J hj km hm φ h x hx hr
  have md : (m:ℝ) ≤ d := by exact_mod_cast hm
  have nn : 0 ≤ (m:ℝ) := by positivity
  have dn : 1 ≤ (d:ℝ) := by linarith
  let L := max (B-10*J*m) E + (2*a + 2*D.ε + 1)*d
  have s : Mission φ D m (K*J^2) B E a ((c*J)^2) L (δ*m) := by
    refine ⟨h,?_,?_,hb,?_,?_,(div_le_iff₀' he).mp (ks.trans km),by positivity,?_⟩
    · have : D.X ≤ c*J := by nlinarith only [hc,hX,hj]
      nlinarith only [this,hX]
    · rw [mul_pow,← mul_assoc]
      gcongr
    · unfold L
      nlinarith only [md,dn,he,ha, le_max_right (B-10*J*m) E]
    · rw [Real.sqrt_sq (mul_nonneg (by linarith) (by linarith))]
      have cost := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hc')
        (mul_nonneg (zero_le_one.trans hj) nn)
      unfold L
      nlinarith only [cost,nn,md,dn,ha,he, le_max_left (B-10*J*m) E]
    · linarith only [mul_le_mul_of_nonneg_right tilt nn]
  refine (s.hand hx hr).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (pow_nonneg (spanFS_pos _).le _))
  unfold L
  nlinarith only [he,md,ka,dn]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Lens
