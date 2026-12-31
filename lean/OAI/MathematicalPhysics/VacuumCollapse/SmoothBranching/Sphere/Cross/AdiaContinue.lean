module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cross.AdiaCross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Unique
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereAdiaSolverSystem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Constraint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Signed extension at Scri

We use the common radial solver with a small signed scale `x` through 0.

Inject at a small positive time d. The input bounds imply *uniform*
C¹ estimates on that gas datum (by transport from a fixed slice).
Then transport of this datum over very short times in the trial geometry
supplies the entire gas engine, with the gas remaining in a slightly
wider band. As in the adiabatic argument the iteration can run over the
whole time line (here, by clipping the scale and time used by the engine).
We solve right through zero scale, **including** a piece of positive
overlap. Uniqueness on compact rectangles identifies the original solution
there. We give the mass through zero as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cross

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

open Adia Adia.Solver

structure Setup where
  p : Pulse
  n : ℕ
  L : ℝ
  h : ℝ
  lo : ℝ
  hi : ℝ
  m : ℝ
  B : ℝ
  low : ℝ
  high : ℝ
  order : 2 ≤ n
  positive : 0 < h
  left : -L < low
  below : low < lo
  le : lo ≤ hi
  above : hi < high
  neg : high < 0
  sol : Input p n L h lo hi m B

namespace Setup
open scoped FilterAll RealArith
variable (r : Setup)

def band := Icc r.low r.high
def stripe := Icc r.lo r.hi
def interval := Ioo 0 r.h

lemma neg_low : r.low < 0 := ((r.below.trans_le r.le).trans r.above).trans r.neg

lemma pos : 0 < r.L := neg_lt_zero.mp (r.left.trans r.neg_low)

lemma in_band : r.stripe ⊆ r.band :=
  Icc_subset_Icc r.below.le r.above.le

lemma narrow {y} (hy : y ∈ r.band) : |y| < r.L :=
  abs_lt.mpr ⟨r.left.trans_le hy.1, (hy.2.trans_lt r.neg).trans r.pos⟩

lemma nonneg : 0 ≤ r.B :=
  (abs_nonneg _).trans (r.sol.bound (y := 0) (nonempty_Ioo.mpr r.positive).some_mem (by simpa using r.pos))

lemma one : 1 ≤ r.n := le_trans (by decide) r.order

lemma nz : (r.n : ℕ∞ω) ≠ 0 := by
  have : (1 : ℕ∞ω) ≤ r.n := by exact_mod_cast r.one
  exact ne_of_gt (zero_lt_one.trans_le this)

def boxOf (a : ℝ) : Box where
  left _ := -a
  right _ := a
  a _ := 0

abbrev box := boxOf r.L

lemma regular_of {a} (ha : 0 < a) : (boxOf a).Regular :=
  ⟨continuous_const,continuous_const, continuous_const,fun _ => ⟨neg_lt_zero.mpr ha,ha⟩⟩

lemma regular : r.box.Regular := regular_of r.pos

/-! ## Positive-time gas -/

def seed : Gas := fun x => if |x.1.2| < r.L then r.p.gas x else 0

def active (x : Phase) : Prop := x.1.2 ∈ r.stripe ∧ x.2 ∈ Icc 0 r.B

variable {x : Phase}

lemma seed_eq (hy : |x.1.2| < r.L) : r.seed x = r.p.gas x := ite_eq_left hy

lemma seed_agrees (hy : |x.1.2| < r.L) : r.seed =ᶠ[𝓝 x] r.p.gas :=
  (continuousAt_fst.snd.abs.eventually (gt_mem_nhds hy)).mono fun _ => r.seed_eq

lemma support (hs : x.1.1 ∈ r.interval) (h : r.seed x ≠ 0) : r.active x ∧ 0 < x.2 := by
  unfold seed at h
  split at h
  · rename_i hy
    have hu := r.sol.support hs hy _ h
    exact ⟨⟨r.sol.band hs hy h,Ioo_subset_Icc_self hu⟩,hu.1⟩
  · contradiction

lemma vacuum (hs : x.1.1 ∈ r.interval) (h : ¬r.active x) :
    r.seed =ᶠ[𝓝 x] 0 := by
  have c : IsClosed {x | r.active x} :=
    (isClosed_Icc.preimage continuous_fst.snd).inter (isClosed_Icc.preimage continuous_snd)
  filter_upwards [c.isOpen_compl.mem_nhds h,
    continuousAt_fst.fst (isOpen_Ioo.mem_nhds hs)] with y h hs
  exact not_ne_iff.mp fun e => h (r.support hs e).1

lemma cd (hs : x.1.1 ∈ r.interval) : ContDiffAt ℝ r.n r.seed x := by
  by_cases h : r.active x
  · have hy := r.narrow (r.in_band h.1)
    exact ((r.sol.regular hs hy).cd_gas _).congr_of_eventuallyEq (r.seed_agrees hy)
  · exact contDiffAt_const.congr_of_eventuallyEq (r.vacuum hs h)

/-! ## Uniform transport bounds -/

structure Wind (v : Pot) (A : ℝ) extends v.Good A where
  zero (s : ℝ) : v.q (s,0) = 0

variable {v : Pot} {A t : ℝ}

lemma Wind.bound (h : Wind v A) (s y : ℝ) : |v.q (s,y)| ≤ A*|y| := by
  simpa [h.zero] using h.q_lip s y 0

def emit (t : ℝ) (v : Pot) : Gas :=
  fun x => v.factor 0 x t * r.seed (v.fly x t)

lemma visit (ht : t ∈ r.interval) :
    v.Visit 0 (r.emit t v) r.n x t (Pot.timeEq t) r.seed :=
  Pot.Visit.time r.one (r.cd ht) (.of_forall fun _ => rfl)

lemma emit_self (v : Pot) (x : Phase) : r.emit x.1.1 v x = r.seed x := by
  simp [emit,Pot.factor_self,Pot.fly_self]

lemma emit_vac (h : Wind v A) (ht : t ∈ r.interval) (hx : ¬r.active (v.fly x t)) :
    r.emit t v =ᶠ[𝓝 x] 0 := by
  have c : ContinuousAt (fun y => v.fly y t) x :=
    (h.cd_fly.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  filter_upwards [c.eventually (r.vacuum ht hx)] with y hy
  change r.seed (v.fly y t) = 0 at hy
  simp [emit,hy]

def Small (g : Gas) (x : Phase) (C : ℝ) : Prop :=
  |g x| ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C

lemma Small.congr {g g' : Gas} {C : ℝ} (h : Small g x C) (e : g' =ᶠ[𝓝 x] g) : Small g' x C := by
  rwa [Small,e.eq_of_nhds,e.fderiv_eq]

def Slice (t C : ℝ) : Prop :=
  ∀ x : Phase, x.1.1 = t → r.active x → Small r.seed x C

def cap (A : ℝ) := r.B * Real.exp (2*(A*1))

lemma cap_nonneg (A : ℝ) : 0 ≤ r.cap A :=
  mul_nonneg r.nonneg (Real.exp_pos _).le

lemma bound_cap (h : Wind v A) (hd : |t-x.1.1| ≤ 1) (hx : r.active (v.fly x t)) :
    |x.2| ≤ r.cap A := by
  have hb := h.toGood.U_le (p := v.fly x t) (t := x.1.1) ((abs_sub_comm ..).trans_le hd)
  rw [h.U_fly,Pot.U_self,abs_of_nonneg hx.2.1] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hx.2.2 (Real.exp_pos _).le)

lemma slice (ht : t ∈ r.interval) : ∃ C, r.Slice t C := by
  have k := ((isCompact_singleton (x := t)).prod
    (isCompact_Icc (a := r.lo) (b := r.hi))).prod (isCompact_Icc (a := 0) (b := r.B))
  obtain ⟨C,hc⟩ := k.exists_bound_of_continuousOn (f := fun x => (r.seed x,fderiv ℝ r.seed x))
    (fun x hx => by
      have h := r.cd (x := x) (by rwa [show x.1.1 = t from hx.1.1])
      exact (h.continuousAt.prodMk (h.continuousAt_fderiv r.nz)).continuousWithinAt)
  exact ⟨C, fun x e hx => max_le_iff.mp (hc _ ⟨⟨e,hx.1⟩,hx.2⟩)⟩

lemma uniform (A K : ℝ) :
    ∃ C, ∀ t ∈ r.interval, r.Slice t K → ∀ v, Wind v A →
      ∀ x : Phase, |x.1.2| ≤ r.L → |t-x.1.1| ≤ 1 → Small (r.emit t v) x C := by
  obtain ⟨N,h1,h2,h3,h4⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (r.cap A)).and
      ((eventually_ge_atTop (A*r.L)).and (eventually_ge_atTop K)))).exists
  obtain ⟨C,hC,b⟩ := Pot.Visit.bound 0 A N
  refine ⟨C,fun t ht hk v h x hy hd => ?_⟩
  by_cases hx : r.active (v.fly x t)
  · have q {x : Phase} (hy : |x.1.2| ≤ r.L) :=
      (h.bound x.1.1 _).trans ((mul_le_mul_of_nonneg_left hy h.nonneg).trans h3)
    obtain ⟨s,g⟩ := hk _ rfl hx
    exact b (r.visit ht) h.toGood ⟨hd.trans h1,(r.bound_cap h hd hx).trans h2,q hy,
      q (r.narrow (r.in_band hx.1)).le, by simpa [Pot.speed_timeEq],
      s.trans h4,(Pot.grad_timeEq ..).le.trans h1,g.trans h4⟩
  · exact Small.congr (by simp [Small,hC]) (r.emit_vac h ht hx)

/-! ## Transport on the original positive side -/

lemma original {a b} (hab : a ≤ b) (sub : Icc a b ⊆ r.interval) :
    ∃ v, Wind v (3 * max (r.B*r.L) r.B) ∧
      ∀ x : Phase, x.1.1 ∈ Icc a b → v.Carries 0 r.seed x := by
  obtain ⟨l,ll,lu⟩ := exists_between (neg_lt.mp r.left)
  have box := regular_of ((neg_pos.mpr r.neg_low).trans ll)
  have small {s y} (hy : y ∈ (boxOf l).seg s) := (abs_le.mpr hy).trans_lt lu
  let c s := max a (min b s)
  have hc s := sub (show c s ∈ Icc a b from ⟨le_max_left ..,max_le hab (min_le_left ..)⟩)
  let f (z : ℝ × ℝ) := (c z.1,z.2)
  have cf : Continuous f :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  let X : Jet ℝ := ⟨r.p.k ∘ f,Pulse.dy r.p.k ∘ f⟩
  have cd {s y} (hy : y ∈ (boxOf l).seg s) :=
    (r.sol.regular (hc s) (small hy)).cd_k
  have d {s y} (hy : y ∈ (boxOf l).seg s) :
      HasDerivAt (fun z => X.val (s,z)) (X.slope (s,y)) y :=
    dy_deriv ((cd hy).differentiableAt r.nz)
  have valid : X.Valid (boxOf l) :=
    ⟨fun _ hy => ((cd hy).continuousAt.comp (f := f) cf.continuousAt).continuousWithinAt,
      fun _ hy => ((((cd hy).continuousAt_fderiv r.nz).comp (f := f)
        cf.continuousAt).clm_apply continuousAt_const).continuousWithinAt,
      fun hy => (d hy).hasDerivWithinAt⟩
  have bs {s y} (hy : y ∈ (boxOf l).seg s) : |X.slope (s,y)| ≤ r.B :=
    r.sol.bound (hc s) (small hy)
  let v := X.pot (boxOf l) (fun _ => 0)
  have wind : Wind v (3 * max (r.B*r.L) r.B) := by
    refine ⟨valid.pot box continuous_const ?_
      (fun _ hy => (bs hy).trans (le_max_right ..)), fun _ => Jet.pot_q ..⟩
    rintro ⟨s,y⟩ hy
    have e := mvt_abs _ (a := 0) (fun _ hz => d (box.subset hy hz))
      (fun _ hz => bs (box.subset hy hz))
    rw [show X.val (s,0) = 0 from r.sol.k (hc s),sub_zero,sub_zero] at e
    exact e.trans ((mul_le_mul_of_nonneg_left (small hy).le r.nonneg).trans (le_max_left ..))
  refine ⟨v,wind,?_⟩
  rintro ⟨⟨s,y⟩,u⟩ hs
  refine ⟨(r.cd (sub hs)).differentiableAt r.nz,?_⟩
  by_cases hx : r.active ((s,y),u)
  swap
  · have e := r.vacuum (sub hs) hx
    rw [e.eq_of_nhds,e.fderiv_eq]
    simp
  have band := r.in_band hx.1
  have hy : y ∈ (boxOf l).seg s :=
    ⟨(neg_lt.mp ll).le.trans band.1, band.2.trans
      (r.neg.trans ((neg_pos.mpr r.neg_low).trans ll)).le⟩
  have k {z} (hz : z ∈ (boxOf l).seg s) : v.k (s,z) = r.p.k (s,z) := by
    refine (Jet.pot_k box X _ hz).trans ?_
    simp [X,f,c,min_eq_right hs.2,max_eq_right hs.1]
  obtain ⟨z,-,q⟩ := mvt (fun z => v.q (s,z)-r.p.q (s,z)) (fun _ => 0) 0 y (fun z hz => by
    have hz := box.subset hy hz
    have dq := dy_deriv ((r.sol.regular (sub hs) (small hz)).cd_q.differentiableAt r.nz)
    apply ((wind.dq s z).sub dq).congr_deriv
    rw [k hz,(r.sol.along (sub hs) (small hz)).dy_q, sub_self])
  rw [wind.zero,r.sol.q (sub hs),sub_zero,sub_zero,zero_mul,sub_eq_zero] at q
  have e := r.seed_agrees (x := ((s,y),u)) (small hy)
  simp only [Pot.field,k hy,q,e.eq_of_nhds,e.fderiv_eq]
  exact (r.sol.along (sub hs) (small hy)).transport _

lemma injection : ∃ K, ∀ᶠ d in 𝓝[>] (0:ℝ), r.Slice d K := by
  obtain ⟨t,h0,ht⟩ := exists_between (lt_min r.positive zero_lt_one)
  obtain ⟨th,t1⟩ := lt_min_iff.mp ht
  have ti : t ∈ r.interval := ⟨h0,th⟩
  obtain ⟨K,hk⟩ := r.slice ti
  obtain ⟨C,hc⟩ := r.uniform (3 * max (r.B*r.L) r.B) K
  refine ⟨C,(eventually_mem_set.mpr (Ioo_mem_nhdsGT h0)).mono fun d hd x ex hx => ?_⟩
  obtain ⟨a,ha,hax⟩ := exists_between hd.1
  obtain ⟨v,w,carries⟩ := r.original (hax.trans hd.2).le
    (fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt th⟩)
  have short : |t-x.1.1| ≤ 1 := by
    rw [ex,abs_of_pos (sub_pos.mpr hd.2)]
    rarith [hd.1,t1]
  refine (hc t ti hk v w x (r.narrow (r.in_band hx.1)).le short).congr ?_
  filter_upwards [continuousAt_fst.fst (Ioo_mem_nhds (ex.symm ▸ hax)
    (ex.symm ▸ hd.2))] with y hy
  apply w.toGood.propagate
  intro s hs
  rw [uIcc_of_le hy.2.le] at hs
  exact carries _ ⟨hy.1.le.trans hs.1,hs.2⟩

/-! ## Short transport -/

def span (d : ℝ) := Icc (-(2*d)) (2*d)

lemma span_self {d : ℝ} (hd : 0 ≤ d) : d ∈ span d := by constructor <;> rarith [hd]

lemma span_diff {s d : ℝ} (hs : s ∈ span d) : |d-s| ≤ 3*d :=
  abs_le.mpr (by constructor <;> rarith [hs.1,hs.2])

def cost (A : ℝ) := A*r.L + r.cap A/2

lemma motion {d s : ℝ} (h : Wind v A) (hd : 3*d ≤ 1) (ha : 3*d*A ≤ 1/2)
    (hx : x.1.1 ∈ span d) (he : r.active (v.fly x d)) (hs : s ∈ uIcc x.1.1 d) :
    |v.Y x s - v.Y x d| ≤ 6*d*r.cost A := by
  have c : Continuous (fun s => |v.Y x s - v.Y x d|) :=
    ((continuous_iff_continuousAt.mpr fun s => (h.deriv_Y x s).continuousAt).sub
      continuous_const).abs
  obtain ⟨z,hz,m⟩ := isCompact_uIcc.exists_isMaxOn ⟨s,hs⟩ c.continuousOn
  let D := |v.Y x z - v.Y x d|
  apply (m hs).trans
  have len {t} (ht : t ∈ uIcc x.1.1 d) : |d-t| ≤ 3*d :=
    (abs_sub_right_of_mem_uIcc ht).trans (span_diff hx)
  have bd : D ≤ (r.cost A + A*D)*|d-z| := by
    refine (abs_sub_comm ..).trans_le (mvt_abs _ (fun _ _ => h.deriv_Y ..) (fun t ht => ?_))
    have ht := uIcc_subset_uIcc_right hz ht
    have hu : |v.U x t| ≤ r.cap A := r.bound_cap (x := v.fly x t)
      h ((len ht).trans hd) (by rwa [h.fly_fly])
    have hy := (h.bound t (v.Y x t)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_sub_add (v.Y x t) (v.Y x d)).trans (add_le_add (m ht)
        (r.narrow (r.in_band he.1)).le)) h.nonneg)
    change _ ≤ A*(D+r.L) at hy
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    unfold cost
    rarith [hu,hy]
  have dn : 0 ≤ D := abs_nonneg _
  have nn := add_nonneg (show 0 ≤ r.cost A from add_nonneg (mul_nonneg h.nonneg r.pos.le)
    (div_nonneg (r.cap_nonneg A) (by norm_num))) (mul_nonneg h.nonneg dn)
  change D ≤ _
  rarith [bd,mul_le_mul_of_nonneg_left (len hz) nn,mul_le_mul_of_nonneg_right ha dn]

structure Short (A L C d : ℝ) : Prop where
  time : d ∈ r.interval
  length : 3*d ≤ 1
  wide : 2*r.L ≤ C
  one : 1 ≤ C
  control {v : Pot} : Wind v A → Controlled r.box (span d) v 0 (r.emit d v) C
  path {v : Pot} {x : Phase} : Wind v A → x.1.1 ∈ span d → r.active (v.fly x d) →
    ∀ s ∈ uIcc x.1.1 d, v.Y x s ∈ r.band ∧
      r.box.weight L s (v.Y x s) ≤ 2*r.box.weight L x.1.1 x.1.2

lemma foot (ht : t ∈ r.interval) (hx : r.emit t v x ≠ 0) :
    r.active (v.fly x t) ∧ 0 < v.U x t :=
  r.support ht (right_ne_zero_of_mul hx)

lemma short (A : ℝ) :
    ∃ C ≥ 1, ∀ L > 0, ∀ᶠ d in 𝓝[>] (0:ℝ), r.Short A L C d := by
  obtain ⟨K,hk⟩ := r.injection
  obtain ⟨M,hm⟩ := r.uniform A K
  obtain ⟨C,h1,w,u,b⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (2*r.L)).and
      ((eventually_gt_atTop (r.cap A)).and (eventually_ge_atTop M)))).exists
  refine ⟨C,h1,fun L hl => ?_⟩
  have z : Tendsto (fun d : ℝ => d) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have f := z.const_mul 3
  have g := (z.const_mul 6).mul_const (r.cost A)
  filter_upwards [Ioo_mem_nhdsGT r.positive, hk, f.eventually (ge_mem_nhds
      (show (3:ℝ)*0 < 1 by norm_num)),
    (f.mul_const A).eventually (ge_mem_nhds (show 3*0*A < 1/2 by norm_num)),
    g.eventually (ge_mem_nhds (show _ < r.lo-r.low by simpa using r.below)),
    g.eventually (ge_mem_nhds (show _ < r.high-r.hi by simpa using r.above)),
    ((g.add g).const_mul L).rexp.eventually (ge_mem_nhds
      (show _ < (2:ℝ) by simp))]
    with d ht k len a below above wt
  refine ⟨ht,len,w,h1,fun {v} h => ?_, fun {v x} h hx he s hs => ?_⟩
  · refine ⟨fun _ _ _ => (r.visit ht).carries h.toGood, ?_, ?_⟩
    · intro s y hs _ u' he
      obtain ⟨foot,pos⟩ := r.foot ht he
      exact ⟨(h.U_pos _ _).mp pos,(le_abs_self _).trans_lt
        ((r.bound_cap h ((span_diff hs).trans len) foot).trans_lt u)⟩
    · intro s y hs hy u
      obtain ⟨p,q⟩ := hm d ht k _ h ((s,y),u) (abs_le.mpr hy) ((span_diff hs).trans len)
      exact ⟨p.trans b,q.trans b⟩
  · have e := abs_le.mp (r.motion h len a hx he hs)
    refine ⟨?_,?_⟩
    · have y : v.Y x d ∈ Icc r.lo r.hi := he.1
      constructor <;> rarith [e,below,above,y.1,y.2]
    · have e' := r.motion h len a hx he left_mem_uIcc
      rw [v.Y_self] at e'
      have diff := (abs_sub_le (v.Y x s) (v.Y x d) x.1.2).trans
        (add_le_add (abs_le.mpr e) ((abs_sub_comm ..).trans_le e'))
      simp only [Box.weight,box,boxOf,sub_zero]
      apply (div_le_iff₀ (Real.exp_pos _)).mp
      rw [← Real.exp_sub,← mul_sub]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((abs_sub_abs_le_abs_sub ..).trans diff) hl.le)).trans wt

lemma inside {y s : ℝ} (hy : y ∈ r.band) : y ∈ r.box.inside s :=
  abs_lt.mp (r.narrow hy)

lemma width (s : ℝ) : r.box.width s = 2*r.L := by
  change r.L - -r.L = _
  rarith

variable {L C d : ℝ}

lemma Short.meets {r : Setup} (k : r.Short A L C d) (h : Wind v A) (w : Pot) :
    Meets r.box (span d) L C v (r.emit d v) (r.emit d w) := by
  refine fun x hx _ he =>
    ⟨d,((span_diff hx).trans k.length).trans k.one,
      (r.emit_self _ _).trans (r.emit_self _ _).symm, fun s hs => ?_⟩
  obtain ⟨hy,b⟩ := k.path h hx (r.foot k.time he).1 s hs
  exact ⟨(ordConnected_Icc).uIcc_subset hx (span_self k.time.1.le) hs,
    Ioo_subset_Icc_self (r.inside hy),b⟩

/-! ## Clipping -/

structure Clip (d : ℝ) (χ : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ r.n χ
  range (s : ℝ) : χ s ∈ span d
  eq {s : ℝ} : |s| ≤ d → χ =ᶠ[𝓝 s] id
  compact : HasCompactSupport χ

lemma clip (hd : 0 < d) : ∃ χ, r.Clip d χ := by
  obtain ⟨u,hu,h⟩ := exists_between (show d < 2*d by rarith [hd])
  let b : ContDiffBump (0:ℝ) := ⟨u,2*d,hd.trans hu,h⟩
  refine ⟨(b : ℝ → ℝ) * id, ⟨?_, fun s => ?_, fun {s} hs => ?_, ?_⟩⟩
  · exact (b.contDiff (n := r.n)).mul contDiff_id
  · apply abs_le.mp
    change |b s * s| ≤ _
    by_cases e : b s = 0
    · rw [e, zero_mul,abs_zero]
      positivity
    rw [abs_mul,abs_of_nonneg b.nonneg]
    refine (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans ?_
    have : s ∈ Metric.ball 0 b.rOut := b.support_eq ▸ e
    exact (show |s| < b.rOut by simpa using this).le
  · filter_upwards [b.eventuallyEq_one_of_mem_ball (by simpa using (show |s| < b.rIn from hs.trans_lt hu))] with x hx
    simp [hx]
  · exact b.hasCompactSupport.mul_right

/-! ## Engine -/

structure Engine (A L C η d : ℝ) (χ : ℝ → ℝ) : Prop extends r.Short A L C d, r.Clip d χ where
  weight : Controlled.Sufficient A 0 C η L

def shift (χ : ℝ → ℝ) (x : Phase) : Phase := ((χ x.1.1,x.1.2),x.2)

def run (d : ℝ) (χ : ℝ → ℝ) (v : Pot) : Gas := r.emit d v ∘ shift χ

namespace Engine
variable {r} {η : ℝ} {χ : ℝ → ℝ} (k : r.Engine A L C η d χ) (h : Wind v A)
include k

lemma shift_cd : ContDiff ℝ r.n (shift χ) :=
  ((k.cd.comp contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd

include h

lemma density {s y : ℝ} (hy : y ∈ r.box.seg s) :
    Density (fun u => r.run d χ v ((s,y),u)) C C :=
  (k.control h).density (k.range s) hy

lemma material : Material r.box (r.run d χ v) C :=
  ⟨zero_le_one.trans k.one,fun _ _ _ => ((r.visit k.time).cd h.toGood).comp _
    ((k.shift_cd.of_le (by exact_mod_cast r.one)).contDiffAt),
    fun _ hy => (k.density h hy).support⟩

lemma moment {x : ℝ × ℝ} (hx : x ∈ r.box.dom) (i : ℕ) :
    |Solver.moment (r.run d χ v) i x| ≤ C^i*C*C*C :=
  (k.density h hx).abs_le (zero_le_one.trans k.one) i

omit h in
lemma grade : ∃ B, ∀ v, Wind v A → ∀ T, Grade r.box (r.run d χ v) T B := by
  obtain ⟨M,hm⟩ := (k.compact.fderiv ℝ).exists_bound_of_continuous
    (k.cd.continuous_fderiv r.nz)
  refine ⟨max C (C * max (max (M*1) 1) 1), fun v h T t ht _ u => ?_⟩
  let x := (t,u)
  obtain ⟨a,b⟩ := (k.control h).bound (k.range t.1) ht u
  have ge : Grad (r.emit d v) (shift χ x) C :=
    ⟨((r.visit k.time).cd h.toGood).differentiableAt one_ne_zero,b⟩
  have i := Grad.id x
  have gc : Grad χ t.1 M := ⟨k.cd.differentiable r.nz _,hm _⟩
  exact ⟨a.trans (le_max_left ..), (ge.comp
    (((i.fst.fst.andThen gc rfl).prodMax i.fst.snd).prodMax i.snd)).le.trans (le_max_right ..)⟩

lemma comparison {w : Pot} {δ : ℝ} (hw : Wind w A) (hp : Paired r.box L δ v w) :
    Comparison r.box L η δ (r.run d χ v) (r.run d χ w) :=
  fun s => k.weight r.regular (fun _ => (r.width _).trans_le k.wide) h.toGood hw.toGood
    (k.control h) (k.control hw) (k.meets h _) (k.meets hw _) hp _ (k.range s)

lemma gain {j : ℕ} (hj : j < r.n)
    (hs : ∀ s, ∀ y ∈ r.box.inside s, v.Smooth j (s,y)) (x : Phase) :
    ContDiffAt ℝ (j+1 : ℕ) (r.run d χ v) x := by
  have le : j+1 ≤ r.n := hj
  apply ContDiffAt.comp x _ (k.shift_cd.of_le (by exact_mod_cast le)).contDiffAt
  by_cases ha : r.active (v.fly (shift χ x) d)
  · exact (r.visit k.time).gain h.toGood hj fun s ht =>
      hs _ _ (r.inside (k.path h (k.range x.1.1) ha s ht).1)
  · exact contDiffAt_const.congr_of_eventuallyEq (r.emit_vac h k.time ha)

lemma band (hx : r.run d χ v x ≠ 0) : x.1.2 ∈ r.band := by
  have := (k.path (x := shift χ x) h (k.range x.1.1) (r.foot k.time hx).1
    _ left_mem_uIcc).1
  rwa [Pot.Y_self] at this

lemma carries (hx : χ =ᶠ[𝓝 x.1.1] id) : v.Carries 0 (r.run d χ v) x := by
  have e : r.run d χ v =ᶠ[𝓝 x] r.emit d v := by
    filter_upwards [continuousAt_fst.fst.eventually hx] with y hy
    simp [run,shift,hy]
  exact (Pot.Visit.time (t := d) r.one (r.cd k.time) e).carries h.toGood

end Engine

/-! ## Solver at infinitesimal scale -/

def problem (χ : ℝ → ℝ) : Problem where
  box := r.box
  x := χ
  q _ := 0
  a _ := 0
  d s := -(1/2) + χ s * r.m

def dir : Triple := triple (-(1/2)) (1/2) (-(1/2))

def model : Jet Triple := ⟨fun x => x.2 • dir, fun _ => dir⟩

def M : ℝ := 4 + 2*r.L

lemma size : 4 ≤ r.M := by unfold M; rarith [r.pos]

variable {r} {χ : ℝ → ℝ}

lemma Clip.positive (k : r.Clip d χ) (hd : 2*d*r.M ≤ 1/2) (s : ℝ)
    {x : Triple} (hx : ‖x‖ ≤ r.M) (i : Slot) : 1/2 ≤ 1 + χ s * x i := by
  have h := abs_le.mpr (k.range s)
  have g := mul_le_mul h ((norm_le_pi_norm x i).trans hx) (norm_nonneg _)
    ((abs_nonneg _).trans h)
  rw [Real.norm_eq_abs, ← abs_mul] at g
  rarith [(abs_le.mp (g.trans hd)).1]

lemma Clip.base (k : r.Clip d χ) (hd : 2*d*r.M ≤ 1/2) (hd' : 2*d ≤ 1) :
    (r.problem χ).Bounded model r.n (r.M/2) := by
  have big : 2 ≤ r.M/2 := by rarith [r.size]
  have norm : ‖dir‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    cases i <;> norm_num [dir,triple]
  have valid : model.Valid r.box :=
    ⟨(continuous_snd.smul continuous_const).continuousOn,continuousOn_const,
      fun _ => (((hasDerivAt_id' _).smul_const dir).congr_deriv
        (one_smul ..)).hasDerivWithinAt⟩
  refine ⟨⟨r.regular,r.one,contDiff_const,k.cd,contDiff_const,contDiff_const,
    contDiff_const.add (k.cd.mul contDiff_const)⟩,valid,by rarith [big], ?_,
      fun _ _ => norm.trans (by rarith [big])⟩
  rintro ⟨s,y⟩ hy
  have yn : ‖y • dir‖ ≤ r.M/2 := by
    rw [norm_smul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) norm).trans (abs_le.mpr hy)).trans
      (by unfold M; rarith)
  exact ⟨max_le (((abs_le.mpr (k.range s)).trans hd').trans (by rarith [big])) yn,
    (one_div_le_one_div_of_le (by norm_num) big).trans
      (k.positive hd s (yn.trans (by rarith [big])) .r)⟩

/-- Data with engine-driven fixed point. -/
structure Result (r : Setup) where
  d : ℝ
  χ : ℝ → ℝ
  X : Jet Triple
  A : ℝ
  L : ℝ
  C : ℝ
  η : ℝ
  engine : r.Engine A L C η d χ
  small : 2*d*r.M ≤ 1/2
  fixed : (r.problem χ).Fixed X (r.run d χ ((r.problem χ).pot X)) r.n r.M A C

namespace Make
open Ultra.Extensions
open Ultra

variable (r : Setup) {δ : Hy ℝ} {ξ : Hy (ℝ → ℝ)}
variable (hd : Near (𝓝 0) δ) (k : Ev (r.Clip δ ξ))

include hd in
lemma small : Ev (2*δ*r.M ≤ 1/2) :=
  filter_all _ => (¡(((Near.const 2).mul hd).mul (.const r.M) |>.ev_lt
    (.const (1/2)) (by norm_num))).le

include hd k in
lemma zero (s : Hy ℝ) : Near (𝓝 0) (ξ s) := by
  have h : Near (𝓝 0) (2*δ) := by simpa using (Near.const 2).mul hd
  exact squeeze_zero_norm' (filter_all _ => abs_le.mpr ((¡k).range s)) h.tendsto

include hd k in
lemma base : Problem.Model (r.problem ξ) r.n r.M model where
  width := .of_forall (fun s => (r.width s).trans_le (by unfold M; rarith))
  bounded := filter_all _ => (¡k).base ¡(small r hd)
    (¡(((Near.const 2).mul hd).ev_lt (.const 1) (by simp))).le
  anchor s := (Near.const 0).congr (.of_forall (by intro; change 0 = 0 - (0:ℝ) • dir; simp))

variable {r} {η : ℝ} {X : Hy (Jet Triple)}
variable (e : Ev (r.Engine A L C η δ ξ))
variable (b : Ev ((r.problem ξ).Bounded X r.n r.M))
variable (w : Ev (Wind ((r.problem ξ).pot X) A))

include hd e b w

lemma source (i : Slot) {x : Hy (ℝ × ℝ)} (hx : Ev (x ∈ r.box.dom)) :
    Near (𝓝 (if i = .r then 0 else dir i))
      ((r.problem ξ).src X (r.run δ ξ ((r.problem ξ).pot X)) i x) := by
  obtain ⟨z,hz,n⟩ := (State.compact_region r.M).exists_near
    (filter_all _ => (¡b).region x ¡hx)
  have q : z.1 = 0 := n.fst.unique (zero r hd (filter_all _ => (¡e).toClip) (x.1))
  have dz : z.D = 1 := by simp [State.D,q]
  obtain ⟨m,-,hm⟩ := isCompact_Icc.exists_near
    (filter_all _ => abs_le.mp ((¡e).moment ¡w ¡hx i.order))
  have h := (n.map_nhds (i.cd_b (n := 1) (by rw [dz]; norm_num)).continuousAt).add
    ((n.map_nhds (i.cd_c (n := 1)).continuous.continuousAt).mul
      ((n.fst.map_nhds (i.cd_σ (n := 1)).continuous.continuousAt).mul hm))
  have eq : i.b z + i.c z*(i.σ z.1*m) = if i = .r then 0 else dir i := by
    cases i <;> simp [Slot.b,Slot.σ,q,dz,dir,triple]
  rw [eq] at h
  exact h

lemma works : Problem.Works (r.problem ξ) model ∅ X (r.run δ ξ ((r.problem ξ).pot X)) C := by
  let g : Hy Gas := r.run δ ξ ((r.problem ξ).pot X)
  let upd : Hy (Jet Triple) := (r.problem ξ).update X g
  have mat : Ev (Material r.box g C) := filter_all _ => (¡e).material ¡w
  refine ⟨mat, ?_, .of_forall (fun _ _ h => h.elim)⟩
  intro x hx
  suffices h : Near (𝓝 dir) (upd.slope x) by
    change Near (𝓝 0) (upd.slope x - dir)
    simpa using h.sub (.const dir)
  refine near_pi.mpr fun i => ?_
  cases i with
  | t => exact source hd e b w .t hx
  | h => exact source hd e b w .h hx
  | r =>
    let s : Hy ℝ := x.1
    have z := zero r hd (filter_all _ => (¡e).toClip) s
    have ha : Near (𝓝 (dir .r)) (upd.slope (s,0) .r) := by
      have h := (Near.const (-(1/2))).add (z.mul (.const r.m))
      rw [zero_mul,add_zero] at h
      exact h.congr (.of_forall ((r.problem ξ).slope_a X g s).symm)
    refine ha.trans_sub0 (near_mvt (a := 0) (b := x.2) (M := r.L)
      (filter_all _ => by rw [sub_zero]; exact abs_le.mpr ¡hx)
      (fun y => upd.slope (s,y) .r) (fun y => (r.problem ξ).src X g .r (s,y))
      (fun y hy => ?_))
    have hr : Ev ((s,y) ∈ r.box.dom) := filter_all _ => r.regular.subset ¡hx ¡hy
    exact ⟨(filter_all _ => ((¡b).deriv_slope ¡mat ¡hr).mono
      (r.regular.subset ¡hx)),source hd e b w .r hr⟩

end Make

open Ultra in
lemma result (r : Setup) : Nonempty r.Result := by
  obtain ⟨P,hp⟩ := estimates (M := r.M) (by rarith [r.size])
  obtain ⟨C,hC,hs⟩ := r.short (3*P)
  obtain ⟨η,hη,L₀,h₀,rate⟩ := Row.rates hp.pos
  obtain ⟨L,w,l⟩ := ((Controlled.sufficient (3*P) 0 hC hη).and (eventually_ge_atTop L₀)).exists
  obtain ⟨δ,n⟩ := exists_near (𝓝[>] (0:ℝ))
  have z : Near (𝓝 0) δ := n.tendsto.mono_right nhdsWithin_le_nhds
  have sh := n.ev (hs L (h₀.trans_le l))
  obtain ⟨ξ,k⟩ := ev_exists.mp (filter_all _ => r.clip (¡sh).time.1)
  have e : Ev (r.Engine (3*P) L C η δ ξ) := filter_all _ => ⟨¡sh,¡k,w⟩
  obtain ⟨B,hb⟩ := ev_exists.mp (filter_all _ => (¡e).grade)
  have base := Make.base r z k
  have wind (X : Hy (Jet Triple)) (hx : Problem.Trial (r.problem ξ) r.M model ∅ X) :
      Ev (Wind ((r.problem ξ).pot X) (3*P)) :=
    filter_all _ => ⟨(¡(base.bound_trial hx)).good hp, (r.problem ξ).pot_q X⟩
  obtain ⟨X,-,fix⟩ := Problem.solve base hp (rate L l) (r.run δ ξ)
    (fun X hx => Make.works z e (base.bound_trial hx) (wind X hx))
    (fun T => ⟨B,fun X hx => filter_all _ => (¡hb) _ ¡(wind X hx) T⟩)
    (fun X Y hx hy _ he => filter_all _ =>
      (¡e).comparison ¡(wind X hx) ¡(wind Y hy) ¡he)
  have : Ev (Nonempty r.Result) := filter_all _ =>
    ⟨⟨δ,ξ,X,3*P,L,C,η,¡e,¡(Make.small r z),¡fix⟩⟩
  exact this.exists.choose_spec

/-! ## Reading the solution -/

namespace Result

variable (a : r.Result) {s y : ℝ}

abbrev P := r.problem a.χ
abbrev V := a.P.pot a.X
abbrev g := r.run a.d a.χ a.V
abbrev pulse := a.P.pulse a.X a.g
abbrev state := a.P.state a.X

lemma wind : Wind a.V a.A := ⟨a.fixed.pot_good,a.P.pot_q a.X⟩

lemma strong : a.P.Strong a.X a.g r.n r.M a.A a.C :=
  a.fixed.strong (fun _ hj hs _ _ _ _ => a.engine.gain a.wind hj hs _)

lemma T (hy : y ∈ r.box.inside s) : 0 < (a.state (s,y)).T :=
  lt_of_lt_of_le (by norm_num)
    (a.engine.positive a.small s ((le_max_right ..).trans
      (a.fixed.region (s,y) (Ioo_subset_Icc_self hy)).1) .t)

def live (s : ℝ) := a.χ =ᶠ[𝓝 s] id

lemma eq (hs : a.live s) : a.χ s = s := hs.eq_of_nhds

lemma ne (hs : a.live s) (hn : s ≠ 0) : a.P.x s ≠ 0 := (a.eq hs).trans_ne hn

lemma law (hs : a.live s) (hy : y ∈ r.box.inside s) : a.pulse.Law 0 (s,y) :=
  ⟨a.strong.dy_q hy, fun u => (a.engine.carries (x := ((s,y),u)) a.wind hs).eqn⟩

lemma along (hs : a.live s) (hn : s ≠ 0) (hy : y ∈ r.box.inside s) :
    a.pulse.Along 0 (s,y) := a.strong.along hy (a.ne hs hn) (a.law hs hy)

lemma band {u : ℝ} (h : a.pulse.gas ((s,y),u) ≠ 0) : y ∈ r.band :=
  a.engine.band a.wind h

lemma divider_state (hs : a.live s) : a.state (s,0) = (s,0) :=
  Prod.ext (a.eq hs) (a.fixed.anchor_val s)

lemma q (s : ℝ) : a.pulse.q (s,0) = 0 := a.wind.zero _

lemma k (hs : a.live s) : a.pulse.k (s,0) = 0 := by
  refine (a.P.pot_k a.X a.fixed.toRegular (a.fixed.anchor s)).trans ?_
  change (a.state (s,0)).k = 0
  simp [a.divider_state hs,State.k]

lemma R (hs : a.live s) : a.pulse.R (s,0) = s := by
  change a.χ s * (a.state (s,0)).D = _
  simp [a.eq hs,a.divider_state hs,State.D]

lemma P0 (hs : a.live s) : a.pulse.P (s,0) = 1/s := by
  change (a.state (s,0)).D ^ 2 * (a.state (s,0)).T / a.χ s = _
  simp [a.eq hs,a.divider_state hs,State.D,State.T]

lemma l (hs : a.live s) : a.pulse.l (s,0) = s*(1-2*r.m*s)/2 := by
  change -a.χ s * a.X.slope (s,0) .r / (a.state (s,0)).D = _
  have e : a.X.slope (s,0) .r = -(1/2) + a.χ s * r.m := a.fixed.anchor_slope s
  simp [e,a.eq hs,a.divider_state hs,State.D]
  rarith

lemma vac (s u : ℝ) : a.pulse.gas ((s,0),u) = 0 :=
  not_ne_iff.mp fun h => r.neg.not_ge (a.band h).2

lemma mu (s : ℝ) (n : ℕ) : a.pulse.μ n (s,0) = 0 := by simp [Pulse.μ,a.vac,Pulse.moment]

lemma lives (hs : a.live s) : ∀ᶠ z in 𝓝 s, a.live z := hs.eventuallyEq_nhds

lemma divider (hs : a.live s) (hn : s ≠ 0) : a.pulse.Balances 0 (s,0) := by
  have rr := a.strong.regular (a.fixed.inside s) (a.ne hs hn)
  have d {f : Data} (hf : ContDiffAt ℝ r.n f (s,0)) :
      HasDerivAt (fun z => f (z,0)) (a.pulse.K f (s,0)) s := by
    rw [Pulse.K,a.q]
    exact (hf.differentiableAt r.nz).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..))
  have hr := a.lives hs
  have i := hasDerivAt_id' s
  constructor
  · rw [a.R hs,a.P0 hs,sub_zero, one_div_mul_cancel hn]
    exact (d rr.cd_R).unique (i.congr_of_eventuallyEq (hr.mono fun _ => a.R))
  · apply (d rr.cd_l).unique
    refine (((i.mul ((i.const_mul (2*r.m)).const_sub 1)).div_const 2).congr_deriv ?_
      ).congr_of_eventuallyEq (hr.mono fun _ => a.l)
    simp only [a.k hs,Pulse.A,a.l hs,a.P0 hs,Pulse.C,a.mu]
    field_simp
    rarith
  · apply (d rr.cd_P).unique
    refine (((hasDerivAt_const s (1:ℝ)).div i hn).congr_deriv ?_
      ).congr_of_eventuallyEq (hr.mono fun _ => a.P0)
    simp only [a.k hs,a.P0 hs,Pulse.U,a.mu]
    field_simp
    rarith

lemma solves (hs : a.live s) (hn : s ≠ 0) (hy : y ∈ r.box.inside s) :
    a.pulse.Solves 0 (s,y) := by
  refine Constraint.propagate isPreconnected_Ioo ?_ (r.regular.inside s) (a.divider hs hn) hy
  intro z hz
  filter_upwards [r.regular.eventually hz,continuousAt_fst.eventually (a.lives hs),
    continuousAt_fst.eventually (eventually_ne_nhds hn)] with t ht hs hn
  exact ⟨(a.strong.regular ht (a.ne hs hn)).mono r.order,a.along hs hn ht⟩

lemma pos (hs : a.live s) (hy : y ∈ r.box.inside s) :
    0 < a.pulse.K a.pulse.R (s,y) := by
  have d := a.strong.posD hy
  by_cases hn : s = 0
  · have h := DFunLike.congr_fun
      (((a.fixed.cd_x.differentiable r.nz s).hasFDerivAt.comp (s,y)
        (hasFDerivAt_fst (p := (s,y)))).mul
          ((a.strong.cd_D hy).differentiableAt r.nz).hasFDerivAt).fderiv
            (1,a.pulse.q (s,y))
    have e : fderiv ℝ a.P.x s 1 = 1 := by
      have hx : a.P.x =ᶠ[𝓝 s] id := hs
      simp [hx.fderiv_eq]
    have z : a.P.x s = 0 := (a.eq hs).trans hn
    refine lt_of_lt_of_eq ?_ h.symm
    simpa [e,z]
  rw [(a.solves hs hn hy).K_R,sub_zero]
  change 0 < ((a.state (s,y)).D^2 * (a.state (s,y)).T / a.P.x s) *
    (a.P.x s * (a.state (s,y)).D)
  rw [← mul_assoc,div_mul_cancel₀ _ (a.ne hs hn)]
  exact mul_pos (mul_pos (pow_pos d _) (a.T hy)) d

/-! ### Mass -/

def integrand (t : ℝ × ℝ) := (a.state t).D^3 * a.pulse.μ 0 t

def submass (t : ℝ × ℝ) := r.m + r.box.prim a.integrand t

def mass (t : ℝ × ℝ) :=
  (a.submass t + a.X.slope t .r * (a.X.val t .r * (a.state t).T + a.X.val t .t))
  / (a.state t).D

lemma cd_mass (hy : y ∈ r.box.inside s) :
    ContDiffAt ℝ r.n a.mass (s,y) := by
  have ci {z} (hz : z ∈ r.box.inside s) : ContDiffAt ℝ r.n a.integrand (s,z) :=
    ((a.strong.cd_D hz).pow _).mul ((a.strong.base hz).cd_μ _)
  have cs : ContDiffAt ℝ r.n a.submass (s,y) :=
    contDiffAt_const.add (Box.cd_prim contDiffAt_const
      (fun _ hz => ci (r.regular.subset_inside hy hz)))
  obtain ⟨v,u⟩ := a.fixed.cd_jet a.strong.hp le_rfl a.strong.cd hy
  have w := contDiffAt_pi.mp v
  exact (cs.add ((contDiffAt_pi.mp u .r).mul (((w .r).mul
    (State.cd_T.contDiffAt.comp _ (a.strong.cd_state hy))).add (w .t)))).div
      (a.strong.cd_D hy) (a.strong.posD hy).ne'

lemma slope (hy : y ∈ r.box.inside s) :
    a.X.slope (s,y) .r = -(1/2) + a.P.x s * a.submass (s,y) := by
  have e : (fun z => a.P.src a.X a.g .r (s,z)) =
      (fun z => a.P.x s * a.integrand (s,z)) := by
    funext z
    change 0 + (a.state (s,z)).D^3 * (a.P.x s * a.pulse.μ 0 (s,z)) = _
    unfold integrand
    rarith
  refine (congrFun (a.fixed.same.slope
    (show (s,y) ∈ r.box.dom from Ioo_subset_Icc_self hy)) _).trans ?_
  change -(1/2) + a.P.x s * r.m + (∫ z in (0:ℝ)..y, a.P.src a.X a.g .r (s,z)) =
    -(1/2) + a.P.x s * (r.m + ∫ z in (0:ℝ)..y, a.integrand (s,z))
  rw [e,intervalIntegral.integral_const_mul,mul_add,add_assoc]

lemma mass_eq (hy : y ∈ r.box.inside s) (hx : a.P.x s ≠ 0) :
    a.pulse.A (s,y) = 1 - 2*a.mass (s,y)*a.pulse.R (s,y) := by
  have hd : (a.state (s,y)).D ≠ 0 := (a.strong.posD hy).ne'
  change 2*(-a.P.x s * a.X.slope (s,y) .r / (a.state (s,y)).D) *
    ((a.state (s,y)).D^2 * (a.state (s,y)).T / a.P.x s) =
    1 - 2*a.mass (s,y)*(a.P.x s * (a.state (s,y)).D)
  unfold mass
  rw [a.slope hy]
  field_simp
  simp only [State.D,State.T,state,Problem.state]
  rarith

/-! ### Agreement -/

lemma same_divider (hs : a.live s) (hi : s ∈ r.interval) : a.pulse.Same r.p (s,0) (s,0) := by
  refine ⟨(a.q s).trans (r.sol.q hi).symm, (a.k hs).trans (r.sol.k hi).symm,
    (a.R hs).trans (r.sol.R hi).symm, (a.l hs).trans (r.sol.l hi).symm,
    (a.P0 hs).trans (r.sol.P hi).symm, fun u => (a.vac s u).trans (Eq.symm ?_)⟩
  exact not_ne_iff.mp fun h => r.neg.not_ge
    (r.in_band (r.sol.band hi (by simpa using r.pos) h)).2

lemma same (hs : s ∈ Ioo 0 a.d) (hy : |y| < r.L) :
    a.pulse.Same r.p (s,y) (s,y) := by
  obtain ⟨l,hl,lu⟩ := exists_between (max_lt hy (neg_lt.mp r.left))
  obtain ⟨yl,ll⟩ := max_lt_iff.mp hl
  refine Unique.rectangle (ν := 0) (Z := max r.B a.C)
    (r.nonneg.trans (le_max_left ..)) ?_
    (show s ∈ Icc s a.d from ⟨le_rfl,hs.2.le⟩) yl.le
  rintro ⟨x,z⟩ hx hz
  change x ∈ _ at hx
  change |z| ≤ l at hz
  have hi : x ∈ r.interval := ⟨hs.1.trans_le hx.1,hx.2.trans_lt a.engine.time.2⟩
  have live := a.engine.toClip.eq ((abs_of_pos hi.1).trans_le hx.2)
  have yL := hz.trans_lt lu
  have yin : z ∈ r.box.inside x := abs_lt.mp yL
  have Y : (x,z) ∈ r.box.dom := Ioo_subset_Icc_self yin
  have supp : a.pulse.Support a.C (x,z) := a.fixed.material.support _ Y
  refine ⟨⟨(a.strong.regular yin (a.ne live hi.1.ne')).mono r.one,
      a.along live hi.1.ne' yin, supp.mono (le_max_right ..)⟩,
    ⟨(r.sol.regular hi yL).mono r.one,r.sol.along hi yL,
      (r.sol.support hi yL).mono (le_max_left ..)⟩, ?_, ?_⟩
  · intro h
    change z = 0 at h
    subst z
    exact a.same_divider live hi
  · rintro (h|h) u
    · change x = a.d at h
      subst x
      change r.emit a.d _ ((a.χ a.d,z),u) = _
      rw [a.eq live]
      exact (r.emit_self _ _).trans (r.seed_eq yL)
    · have hb : z ∉ r.band := fun b => by
        change |z| = l at h
        rw [abs_of_neg (b.2.trans_lt r.neg)] at h
        rarith [b.1,ll,h]
      exact (not_ne_iff.mp fun e => hb (a.band e)).trans
        (not_ne_iff.mp fun e => hb (r.in_band (r.sol.band hi yL e))).symm

lemma through (hs : |s| < a.d) (hy : |y| < r.L) :
    Through r.p a.pulse a.mass r.n r.low r.high s y := by
  have live := a.engine.toClip.eq hs.le
  have inside : y ∈ r.box.inside s := abs_lt.mp hy
  have z (h : s = 0) : a.pulse.R (s,y) = 0 := by
    change a.χ s * _ = 0
    rw [a.eq live,h,zero_mul]
  refine ⟨a.strong.base inside, a.law live inside, a.cd_mass inside, fun e => ?_,
    a.pos live inside, z, fun h => h.symm ▸ a.q s, fun h => h.symm ▸ a.R live, a.band,
    fun h => a.same ⟨h,(le_abs_self _).trans_lt hs⟩ hy⟩
  have n := mt z e
  exact ⟨a.strong.regular inside (a.ne live n),a.solves live n inside,
    a.mass_eq inside (a.ne live n)⟩

end Result
end Setup

public theorem makeAPI : Cross.API where
  extend hn hh hl hlow hle hhi hneg sol := by
    obtain ⟨a⟩ := Setup.result ⟨_,_,_,_,_,_,_,_,_,_,hn,hh,hl,hlow,hle,hhi,hneg,sol⟩
    exact ⟨a.d,a.engine.time,a.pulse,a.mass,fun _ _ => a.through⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Cross.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cross
