module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj.Mass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Symbol cutoffs, periodization and positivity estimates
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Render Branching.Rig.Adj.Mode SmoothBranching.Render.Mode SmoothBranching.Rig.Adj.Mode SmoothBranching.Micro SmoothBranching.Cyl SmoothBranching.Rig.Zoom

/-! ## Frequency profiles -/

def shelf (C k : ℝ) : Set X4 := {ξ | brk ξ ∈ Icc (k/C) (C*k)}

def collar (C : ℝ) : Weight := lpLowSym (2*C) - lpLowSym (1/(4*C))

structure Collar (m : Weight) : Prop extends Nice m where
  low : m =ᶠ[𝓝 0] fun _ => 0

lemma low_nice {k : ℝ} (h : 0 < k) : Nice (lpLowSym k) := by
  refine ⟨contDiff_lpLowSym _, ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*k))
    (fun ξ g => Metric.mem_closedBall.mpr ?_)
  simpa using (norm_le_eucl ξ).trans (lpLowSym_support h g).le

lemma eucl_c : Continuous (eucl (n := 4)) := by unfold eucl; fun_prop

lemma low_germ {k : ℝ} (h : 0 < k) :
    lpLowSym (n := 4) k =ᶠ[𝓝 0] fun _ => 1 :=
  ((eucl_c.tendsto 0).eventually (gt_mem_nhds (by simpa [eucl] using h))).mono
    fun _ g => lpLowSym_eq_one h g.le

lemma collar_good {C : ℝ} (p : 1 ≤ C) : Collar (collar C) := by
  have c := one_pos.trans_le p
  have d : 0 < 2*C := by positivity
  have e : 0 < 1/(4*C) := by positivity
  exact ⟨⟨(low_nice d).cd.sub (low_nice e).cd, (low_nice d).compact.sub (low_nice e).compact⟩,
    by filter_upwards [low_germ d, low_germ e]; simp +contextual [collar]⟩

lemma low_shape (p k : ℝ) (ξ : X4) :
    shape (lpLowSym p) k ξ = lpLowSym (p*k) ξ := by
  rw [shape, lpLowSym_dilate p, lpLowSym_dilate (p*k), smul_smul, mul_inv]

lemma low_mul (p k : ℝ) (ξ : X4) :
    lpLowSym p (k⁻¹ • ξ) = lpLowSym (p*k) ξ :=
  low_shape p k ξ

lemma collar_on {C k : ℝ} (p : 1 ≤ C) (h : 4*C ≤ k) {ξ : X4} (hx : ξ ∈ shelf C k) :
    shape (collar C) k =ᶠ[𝓝 ξ] fun _ => 1 := by
  have c := one_pos.trans_le p
  have t : 0 < k := by linarith
  have g : eucl ξ ∈ Ioo (2 * (1/(4*C) * k)) (2*C*k) := by
    constructor
    · have e : k / C ≤ 1 + eucl ξ := hx.1.trans (brk_le_one_add_eucl ξ)
      field_simp at e ⊢; linarith
    · linarith [mul_pos c t, eucl_le_brk ξ, hx.2]
  filter_upwards [(eucl_c.tendsto ξ).eventually (isOpen_Ioo.mem_nhds g)] with y hy
  rw [shape, collar, Pi.sub_apply, low_mul, low_mul, lpLowSym_eq_one (by positivity) hy.2.le,
    lpLowSym_eq_zero (by positivity) hy.1.le, sub_zero]

lemma collar_supp {C k : ℝ} (p : 1 ≤ C) (h : 1 ≤ k) {ξ : X4}
    (ne : shape (collar C) k ξ ≠ 0) : ξ ∈ shelf (8*C) k := by
  have c := one_pos.trans_le p
  have t := one_pos.trans_le h
  rw [shape, collar, Pi.sub_apply, low_mul, low_mul] at ne
  have d : 1/(4*C)*k ≤ 2*C*k :=
    mul_le_mul_of_nonneg_right (by field_simp; nlinarith) t.le
  constructor
  · apply le_trans _ (eucl_le_brk ξ)
    by_contra! hn
    have e : eucl ξ ≤ 1/(4*C)*k := by field_simp at hn ⊢; linarith
    exact ne (by rw [lpLowSym_eq_one (by positivity) (e.trans d), lpLowSym_eq_one (by positivity) e, sub_self])
  · apply (brk_le_one_add_eucl ξ).trans
    by_contra! hn
    have e : 2 * (2*C*k) ≤ eucl ξ := by linarith [one_le_mul_of_one_le_of_one_le p h]
    exact ne (by rw [lpLowSym_eq_zero (by positivity) e, lpLowSym_eq_zero (by positivity) (by linarith), sub_self])

lemma Collar.square {m : Weight} (h : Collar m) : Collar (fun ξ => m ξ ^ 2) :=
  ⟨h.toNice.square, h.low.mono fun ξ e => by simp [e]⟩

lemma mother_good : Collar lpMother := by
  refine ⟨⟨contDiff_lpMother, ?_⟩, ?_⟩
  · have g := (low_nice zero_lt_one).compact.sub (low_nice (by norm_num : (0:ℝ)<1/2)).compact
    apply HasCompactSupport.of_support_subset_isCompact g
    intro ξ h
    apply subset_closure
    have t : lpMother ξ ^ 2 ≠ 0 := pow_ne_zero _ h
    rw [lpMother_sq, show (2:ℝ) = (1/2)⁻¹ by norm_num, low_mul, one_mul] at t
    exact t
  · filter_upwards [low_germ zero_lt_one, low_germ (by norm_num : (0:ℝ)<1/2)] with ξ a b
    apply sq_eq_zero_iff.mp
    rw [lpMother_sq, show (2:ℝ) = (1/2)⁻¹ by norm_num, low_mul, one_mul, a, b, sub_self]

variable {k : Hy ℝ}

lemma Collar.zero {m : Weight} (h : Collar m) (t : ℝ) : shape m t 0 = 0 := by
  simpa [shape] using h.low.eq_of_nhds

lemma Collar.away {m : Weight} (h : Collar m) (p : Ev (0 < k)) {ξ : Hy X4}
    (far : ¬ ‖ξ‖ ≐ k) :
    Ev (shape m k =ᶠ[𝓝 ξ] fun _ => 0) := by
  have e : Ev (k⁻¹ • ξ ∉ tsupport m) := by
    apply ev_not.mpr
    intro g
    have h0 : 0 ∉ tsupport m := notMem_tsupport_iff_eventuallyEq.mpr h.low
    obtain ⟨ε, t, he⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport m).isOpen_compl.mem_nhds h0)
    obtain ⟨R, hr⟩ := h.compact.isBounded.subset_closedBall 0
    have z : Ev (‖k⁻¹ • ξ‖ ∈ Icc ε R) := g.mono fun gx =>
      ⟨le_of_not_gt fun q => he (by simpa [Metric.mem_ball] using q) gx,
       by simpa [Metric.mem_closedBall] using hr gx⟩
    simp only [norm_smul, Real.norm_eq_abs] at z
    exact far (by ugrow [p, z.mono (·.1), z.mono (·.2), t])
  filter_upwards [e] with i e
  exact (notMem_tsupport_iff_eventuallyEq.mp e).comp_tendsto
    (((continuous_const (y:=k⁻¹)).smul continuous_id).tendsto ξ)

/-! ## Roll and cut off -/

def Recur (A : Code) : Prop := ∀ ξ, TPer (fun x => A (x, ξ))

namespace Recur

variable {A B : Code}

lemma wrap_eq (h : Recur A) (x ξ) : A (wrap x, ξ) = A (x, ξ) := tPer_wrap (h ξ) x

lemma dx (h : Recur A) (i) : Recur (Adj.dx i A) :=
  fun ξ => (h ξ).pd i

lemma dv (h : Recur A) (i) : Recur (Adj.dv i A) := by
  intro ξ x n
  simp only [Adj.dv, h _ x n]

lemma sharp (h : Recur A) (g : Recur B) : Recur (Adj.sharp A B) := by
  intro ξ x n
  simp only [Adj.sharp, cap, oneTerm, twoTerm, h _ x n, g _ x n, h.dv _ _ x n,
    (h.dv _).dv _ _ x n, g.dx _ _ x n, (g.dx _).dx _ _ x n]

lemma of_P (d : Profile) : Recur d.P.sym := by
  intro ξ x n
  simp only [Op.sym, Profile.P, Ptor_period _ _ _ x n]

lemma sj {A : Hy Code} {B : Budget} {δ a : Hy ℝ} {n : ℕ}
    (hp : Ev (Recur A)) {x ξ : Hy X4}
    (h : SJ B n (sc2 δ k) (wrap x, ξ) a A) : SJ B n (sc2 δ k) (x, ξ) a A := by
  obtain ⟨i, e⟩ := ev_exists.mp (.of_forall (exists_wrap_grid x))
  have t : Ev ((wrap x, ξ) = (x, ξ) + (grid i, 0)) := e.mono fun e => by simp [e]
  exact (h.congr_point t).shift.congr (hp.mono fun p =>
    .of_forall fun (x, ξ) => by simp [p ξ x])

end Recur

def roll (A : Code) (m : Weight) (k : ℝ) : Code :=
  fun z => shape m k z.2 • A (wrap z.1, z.2)

lemma recur_roll (A : Code) (m : Weight) (k : ℝ) : Recur (roll A m k) := by
  intro ξ x n; simp [roll, wrap_grid]

lemma stow_roll (A : Hy Code) {m} (hm : Nice m) (hk : Ev (0 < k)) : Stow k (roll A m k) := by
  obtain ⟨R, p, g⟩ := hm.shape_supp
  exact ⟨hk, .of_forall (recur_roll _ _ _), R, p, hk.mono fun h x ξ t => by simp [roll, g h ξ t]⟩

def Trim (A : Code) : Prop := ∀ ξ, Cyl.Short (fun x => A (x, ξ))

namespace Trim

variable {A : Code}

lemma roll_dx (h : Trim A) (i : Ix4) (m : Weight) (k : ℝ) :
    dx i (roll A m k) = roll (dx i A) m k := by
  funext z
  change pd i (fun x => shape m k z.2 • wrapFun (fun y => A (y, z.2)) x) z.1 = _
  rw [pd_fun_const_smul, (h _).pd_wrap]; rfl

lemma roll_germ (h : Trim A) {z : Phase} (p : ‖z.1‖ ≤ 1/2) (m : Weight) (k : ℝ) :
    roll A m k =ᶠ[𝓝 z] fun y => shape m k y.2 • A y := by
  filter_upwards [(continuous_fst.norm.tendsto z).eventually
    (gt_mem_nhds (p.trans_lt (by norm_num : (1:ℝ)/2 < 3/4)))] with y g
  exact congrArg _ ((h y.2).wrap_eq g)

lemma roll_same (h : Trim A) {m : Weight} {k : ℝ} {ξ : X4}
    (e : shape m k =ᶠ[𝓝 ξ] fun _ => 1) (x : X4) :
    roll A m k =ᶠ[𝓝 (wrap x, ξ)] A := by
  filter_upwards [h.roll_germ (z:=(wrap x, ξ)) (norm_wrap x) m k,
    (continuous_snd.tendsto (wrap x, ξ)).eventually e] with z t g
  simpa [g] using t

end Trim

lemma roll_ledger {B : Budget} {δ a : Hy ℝ} {n : ℕ} {W : Hy Weight} {A : Hy Code} {m}
    (hk : Ev (0 < k)) (dp : Ev (0 < δ)) (hw : Ev (FieldOK W)) (hm : Collar m)
    (ht : Ev (Trim A))
    (hj : ∀ z : Hy Phase, ‖z.2‖ ≐ k → SJ B n (sc2 δ k) z (a * W z.1) A) :
    Ledger B δ k n W a (roll A m k) := by
  refine ⟨stow_roll A hm.toNice hk, dp, hw, fun z => ?_⟩
  by_cases q : ‖z.2‖ ≐ k
  · apply Recur.sj (.of_forall (recur_roll _ _ _))
    refine SJ.congr ?_ (ht.mono fun h => h.roll_germ (z:=(wrap z.1, z.2)) (norm_wrap z.1) m k)
    have e : Ev (W (wrap z.1) = W z.1) := hw.mono fun h => tPer_wrap h.per _
    exact ((hm.sj hk _).of_snd.smul (hj (wrap z.1, z.2) q)).mono (by ugrow [e])
  · refine SJ.zero.congr ((hm.away hk q).mono fun e =>
      ((continuous_snd.tendsto z).eventually e).mono fun y g => by simp [roll, g])

def Centered (A : Code) : Prop := ∀ z, z.1 ∉ heart → A z = 0

namespace Centered
open SmoothBranching.Extensions

variable {A : Code}

lemma trim (h : Centered A) : Trim A :=
  fun _ _ hx => (ann_norm (heart_ann (by_contra fun e => hx (h _ e)))).le

lemma off (h : Centered A) {z : Phase} (hz : z.1 ∉ heart) :
    A =ᶠ[𝓝 z] fun _ => 0 :=
  ((continuous_fst.tendsto z).eventually
    ((ring_compact ..).isClosed.isOpen_compl.mem_nhds hz)).mono fun _ g => h _ g

lemma dx (h : Centered A) (i) : Centered (Adj.dx i A) := by
  intro z hz
  have e : (fun x => A (x, z.2)) =ᶠ[𝓝 z.1] fun _ => 0 :=
    (h.off hz).comp_tendsto ((continuous_id.prodMk continuous_const).tendsto z.1)
  rw [Adj.dx, e.pd_eq, pd_const]

end Centered

lemma Ledger.congr {B : Budget} {δ a : Hy ℝ} {n : ℕ} {W : Hy Weight} {A A' : Hy Code}
    (h : Ledger B δ k n W a A) (e : Ev (A = A')) : Ledger B δ k n W a A' := by
  obtain ⟨R, p, g⟩ := h.supp
  refine ⟨⟨h.kp, ?_, R, p, ?_⟩, h.dp, h.weight, fun z =>
    (h.sj z).congr (e.mono fun t => by rw [t])⟩
  · filter_upwards [e, h.per] with _ t using by rw [t]; exact id
  · filter_upwards [e, g] with _ t using by rw [t]; exact id

abbrev wideC : ℝ := 2^80
def wide : Weight := collar wideC
def root : Weight := lpMother
def bell : Weight := fun ξ => root ξ ^ 2

lemma wide_good : Collar wide := collar_good (by norm_num [wideC])
lemma root_good : Collar root := mother_good
lemma bell_good : Collar bell := root_good.square

namespace SymData
open SmoothBranching.Rig.Adj.SymData

def left (s : SymData) (k : ℝ) : Code := roll s.T wide k
def right (s : SymData) (k : ℝ) : Code := roll s.U wide k
def page (s : SymData) (k : ℝ) : Code := roll s.J bell k

/- For flux pairings `tp Q (paint ... dyad)`, not with bell multiplier. -/

def mark (s : SymData) (i : Side) (k : ℝ) : Code := roll (s.piece i) wide k

lemma center_left {s : SymData} (h : s.χ = part) : Centered s.T :=
  fun _ hx => (s.blank_x h hx).t
lemma center_right {s : SymData} (h : s.χ = part) : Centered s.U :=
  fun _ hx => (s.blank_x h hx).u
lemma center_page {s : SymData} (h : s.χ = part) : Centered s.J :=
  fun _ hx => (s.blank_x h hx).j
lemma center_mark {s : SymData} (h : s.χ = part) (i) : Centered (s.piece i) :=
  fun _ hx => (s.blank_x h hx).piece i

def body (s : SymData) (k : ℝ) : Code := roll s.J wide k

lemma identify {s : SymData} (h : s.χ = part) (hp : Recur s.P.sym)
    {k t : ℝ} {ξ : X4} (ek : shape wide k =ᶠ[𝓝 ξ] fun _ => 1)
    (et : shape wide t =ᶠ[𝓝 ξ] fun _ => 1) (x : X4) :
    sharp s.P.sym (s.left k) (x, ξ) + sharp (s.right t) s.P.sym (x, ξ) =
      s.body k (x, ξ) + (s.mark .inner k (x, ξ) - s.mark .outer k (x, ξ)) := by
  unfold left right
  rw [← (hp.sharp (recur_roll _ _ _)).wrap_eq, ← ((recur_roll _ _ _).sharp hp).wrap_eq,
    sharp_congr_x (((center_left h).trim.roll_same ek x).comp_tendsto
      ((continuous_id.prodMk continuous_const).tendsto _)),
    sharp_congr_v (((center_right h).trim.roll_same et x).comp_tendsto
      ((continuous_const.prodMk continuous_id).tendsto _))]
  simp [body, mark, roll, ek.eq_of_nhds, J, s.flux_eq h]

lemma mark_off (s : SymData) (i : Side) (k : ℝ) {x : X4} (hx : wrap x ∉ i.strip)
    (ξ : X4) : s.mark i k (x, ξ) = 0 := by simp [mark, roll, s.piece_off i (z:=(wrap x, ξ)) hx]

end SymData

lemma mark_step {p : ℕ} {d : Profile} (h : d.Repeats p) (L : ℝ → ℝ) (w : Window) (k : ℝ)
    (r : ℤ) (i : Side) :
    (localSym L (d.move (r+p)) w).mark i k = (localSym L (d.move r) w).mark i k := by
  funext z
  by_cases g : z.2 = 0
  · simp [SymData.mark, roll, g, wide_good.zero]
  · simp [SymData.mark, roll, h.piece_step w L r i _ g]

open Side in
lemma mark_scale (L : ℝ → ℝ) (w : Window) (d : Profile) (k : ℝ)
    {x : X4} (hx : x ∈ inner.strip) (ξ : X4) :
    (localSym L (d.move 2) w).mark .inner (4*k) (x, (4:ℝ) • ξ) =
      (localSym L d w).mark .outer k ((4:ℝ) • x, ξ) := by
  have ty := (strip_scale x).mpr hx
  simp only [SymData.mark, roll, ann_wrap (heart_ann (inner.heart hx)),
    ann_wrap (heart_ann (Side.outer.heart ty))]
  by_cases g : ξ = 0
  · simp [g, wide_good.zero]
  · rw [d.piece_scale w L x g]
    simp [shape, mul_inv_rev, ← smul_smul, inv_smul_smul₀]

section

variable [Zoom] [Depth] {c : Adj.Mode} {d : Hy Profile} {w : Hy Window}

local notation "Σₛ" => (localSym c.L d w)

lemma off_stage (h : LiveRange c w) (kp : Ev (0 < k)) (g : ¬ Active w k) :
    Ev (Σₛ.left k = 0 ∧ Σₛ.right k = 0 ∧ Σₛ.body k = 0 ∧ ∀ i, Σₛ.mark i k = 0) := by
  have e : Ev (∀ z : Phase, shape wide k z.2 = 0 ∨ Σₛ.Blank (wrap z.1, z.2)) := by
    apply ev_forall.mpr
    intro z
    by_cases p : ‖z.2‖ ≐ k
    · exact (blank_inactive (z:=(wrap z.1, z.2)) h d kp g p).mono Or.inr
    · exact (wide_good.away kp p).mono fun t => .inl t.eq_of_nhds
  filter_upwards [e] with _ e
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  all_goals
    funext z
    rcases e z with t|⟨_, _, _, _⟩
    all_goals simp [SymData.left, SymData.right, SymData.body, SymData.mark, roll, *]

/-- Data on one annulus at one active scale. -/
structure Stage (c : Adj.Mode) (d : Hy Profile) (w : Hy Window) (k : Hy ℝ) : Prop where
  data : Sound c d
  window : LiveRange c w
  active : Active w k

namespace Stage

variable (h : Stage c d w k)
include h

lemma kp : Ev (0 < k) := h.active.pos

lemma high : c.High k := h.window.high_of h.active

lemma sp : Ev (0 < w.σ k) := h.window.pos_of h.active

lemma shift {t : Hy ℝ} (p : Ev (0 < t)) (e : t ≐ k) : Stage c d w t :=
  ⟨h.data, h.window, h.active.shift p e⟩

variable [Early]

lemma scales : Scales (c.cost k) c.δ k (c.q k) c.E (c.L k) (w.σ k) :=
  h.high.scales h.sp

end Stage

lemma Sound.positive [Early] (h : Sound c d) : PositiveWeight d.W :=
  ⟨h.W_cont.mono fun g => ⟨tPer_wrapFun _, g⟩, ev_forall.mpr h.Wpos⟩

lemma Sound.temp [Early] [Slow] (h : Sound c d) : Temper subp c.δ⁻¹ d.W := by
  refine ⟨h.positive, c.δpos.mono fun p => inv_pos.mpr p, fun x s => ?_⟩
  have g := h.W_temper x (x-s)
  simpa [rc, div_eq_mul_inv, mul_comm] using g

namespace Stage

variable [Early] [Slow] (h : Stage c d w k)
include h

local notation "B" => c.cost k
local notation "a" => (k * w.σ k ^ 2)
local notation "Λ" => c.L k
local notation "𝒬" => c.q k

lemma temp_sub : Temper subp k d.W :=
  h.data.temp.mono h.kp (by ugrow [h.high.tune, h.scales.gain, h.scales.tau, h.scales.pos])

lemma temp : Temper B k d.W :=
  h.temp_sub.mono_budget (c.subp_cost k)

omit [Slow] in
lemma ledger {n : ℕ} {W : Hy Weight} {f : Hy ℝ} {A : Hy Code}
    (hw : Ev (FieldOK W)) (hc : Ev (Centered A)) {m} (hm : Collar m)
    (j : ∀ z : Hy Phase, Node k z → Ev (z.1 ∈ heart) →
         SJ B n (sc2 c.δ k) z (f * W z.1) A) :
    Ledger B c.δ k n W f (roll A m k) := by
  apply roll_ledger h.kp c.δpos hw hm (hc.mono Centered.trim)
  intro z freq
  by_cases hx : Ev (z.1 ∈ heart)
  · exact j z ⟨hx.mono fun p => heart_ann p, freq, h.kp⟩ hx
  · exact SJ.zero.congr ((hc.and (ev_not.mpr hx)).mono fun t => t.1.off t.2)

lemma dx_ledger {n : ℕ} {f : Hy ℝ} {A : Hy Code}
    (hc : Ev (Centered A)) {m} (hm : Collar m) (i : Ix4)
    (j : ∀ z : Hy Phase, Node k z → Ev (z.1 ∈ heart) →
         SJ B n (sc2 c.δ k) z (f * d.W z.1) (dx i A)) :
    Ledger B c.δ k n d.W f (dx i (roll A m k)) := by
  have r := h.ledger h.temp.ok (hc.mono fun g => g.dx i) hm j
  exact r.congr (hc.mono fun g => (g.trim.roll_dx i m k).symm)

variable [Gravity.API]

lemma sym {z : Hy Phase} (q : Node k z) (hx : Ev (z.1 ∈ heart)) :
    SymAt B c.δ k 𝒬 c.E Λ (w.σ k) (d.W z.1) (c.eps (d.W z.1)) z Σₛ :=
  h.data.symAt q h.window hx h.active

lemma left : Ledger B c.δ k 120 1 (w.σ k ^ 2) (Σₛ.left k) := by
  refine h.ledger (W:=1) (.of_forall (.const _)) (.of_forall (SymData.center_left rfl)) wide_good
    (fun z q hx => ?_)
  simpa using ((h.sym q hx).T.lower (m:=120))

lemma right : Ledger B c.δ k 120 1 (w.σ k ^ 2) (Σₛ.right k) := by
  refine h.ledger (W:=1) (.of_forall (.const _)) (.of_forall (SymData.center_right rfl)) wide_good
    (fun z q hx => ?_)
  simpa using ((h.sym q hx).U.lower (m:=120))

lemma left_dx (i : Ix4) :
    Ledger B c.δ k 120 d.W (w.σ k ^ 2) (dx i (Σₛ.left k)) :=
  h.dx_ledger (.of_forall (SymData.center_left rfl)) wide_good i fun _ q hx =>
    ((h.sym q hx).dxT i).lower.mono (by ugrow [])

lemma right_dx (i : Ix4) :
    Ledger B c.δ k 120 d.W (w.σ k ^ 2 * (1+c.E/(c.δ*k))) (dx i (Σₛ.right k)) :=
  h.dx_ledger (.of_forall (SymData.center_right rfl)) wide_good i fun _ q hx =>
    ((h.sym q hx).dxU i).lower.mono (by ugrow [])

lemma body : Ledger B c.δ k 120 d.W (a * (c.E+Λ)) (Σₛ.body k) :=
  h.ledger h.temp.ok (.of_forall (SymData.center_page rfl)) wide_good fun _ q hx =>
    (h.sym q hx).J.lower.mono (by ugrow [])

lemma mark (s : Side) : Ledger B c.δ k 120 1 a (Σₛ.mark s k) :=
  h.ledger (W:=1) (.of_forall (.const _)) (.of_forall (SymData.center_mark rfl s)) wide_good
    fun _ q hx => ((h.sym q hx).piece hx s).lower.mono (by
      simp only [Pi.one_apply]; ugrow [])

lemma page (g : Bulk w k) :
    Ledger B c.δ k 120 d.W (a * Λ) (Σₛ.page k) := by
  refine h.ledger h.temp.ok (.of_forall (SymData.center_page rfl)) bell_good
    (fun z q hx => ?_)
  have core := h.data.coreAt q h.window hx g
  exact (core.J_of (.refl _) (core.main.mono (by ugrow [h.scales.l]))).lower.mono (by ugrow [])

end Stage

end

def pad (d : Profile) (m : Weight) : Weight := wrapFun m * d.W

lemma pad_val (d : Profile) (m : Weight) (x : X4) :
    pad d m x = m (wrap x) * d.W x := rfl

lemma Profile.per (d : Profile) : TPer d.W := tPer_wrapFun _

lemma Cut.wrapped {s t} {m} (hm : Cut s t m) :
    ContDiff ℝ ∞ (wrapFun m) :=
  hm.testMask.short.contDiff_wrap hm.smooth

lemma Cut.ok {s t} {m} (hm : Cut s t m) : FieldOK (wrapFun m) :=
  ⟨tPer_wrapFun _, hm.wrapped.continuous⟩

lemma pad_per (d : Profile) (m : Weight) : TPer (pad d m) :=
  (tPer_wrapFun m).map₂ d.per (· * ·)

lemma pad_ok {d : Profile} {s t m} (hm : Cut s t m) (g : FieldOK d.W) :
    FieldOK (pad d m) := hm.ok.smul g

lemma pad_bound {d : Profile} {s t m} (hm : Cut s t m) {x} (hp : 0 < d.W x) :
    pad d m x ∈ Icc 0 (d.W x) :=
  ⟨mul_nonneg (hm.bounds _).1 hp.le, mul_le_of_le_one_left hp.le (hm.bounds _).2⟩

variable [Zoom] [Depth] [Early] [Slow] {c : Adj.Mode} {d : Hy Profile} {w : Hy Window}

lemma Sound.pad_sj (h : Sound c d) {s t m} (hm : Cut s t m) (l : t ⊆ shell) (n : ℕ)
    (x : Hy X4) : SJ subp n (sc c.δ) x (d.W x) (pad d m) := by
  apply SJ.of_period (.of_forall (pad_per d m))
  by_cases g : Ev (wrap x ∈ t)
  · have hx := g.mono fun p => l p
    have jet : SJ subp n (sc c.δ) (wrap x) 1 (wrapFun m) :=
      SJ.sc_macro (JetAt.of_compact (ring_compact ..)
        (fun _ _ => (hm.wrapped.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hx)
        c.δne (by ugrow [c.δpos, c.δsmall])
    have e := hx.mono fun p => W_eq (d:=d) p
    have eqv : Ev (d.w (wrap x) = d.W x) :=
      e.mono fun p => p.eq_of_nhds.symm.trans (tPer_wrap d.per x)
    exact (jet.mul ((h.w_sj (hx.mono fun p => shell_ann p) n).congr e)).mono (by ugrow [eqv])
  · refine SJ.zero.congr ?_
    filter_upwards [ev_not.mpr g] with _ hx
    have p : ‖wrap x‖ < 3/4 := (norm_wrap x).trans_lt (by norm_num)
    filter_upwards [hm.off hx, (continuous_norm.tendsto (wrap x)).eventually (gt_mem_nhds p)]
      with y e py
    simp [pad, hm.testMask.short.wrap_eq py, e]

private def buffer (d : Profile) (a q t : ℝ) : Weight :=
  (a/q^9) • pad d innerMask - (a*t) • pad d part

private def restore (s : SymData) (k : ℝ) (m : Weight) : Code :=
  fun z => s.page k z + shape bell k z.2 • diag m z.1

omit [Zoom] [Depth] [Early] [Slow] in
private lemma restore_tp {s : SymData} {k : ℝ} {m : Weight} {u : Vec} {Ω} (hb : Built Ω u)
    (hr : Plays (paint (restore s k m)) (restore s k m))
    (hp : Plays (paint (s.page k)) (s.page k))
    (g : Nice (shape root k)) :
    tp u (paint (restore s k m) u) =
      tp u (paint (s.page k) u)
      + tp u (post (diag m) (filterOp (shape root k) (filterOp (shape root k) u))) := by
  rw [← map_add]
  exact congrArg (tp u) (hr.eq (hp.add ((g.plays.mul g.plays).post (diag m))) hb (by
    intros; simp [restore, diag, shape, bell, smul_smul, pow_two, mul_comm]))

omit [Zoom] [Depth] [Early] [Slow] in
private lemma buffer_tp {d : Profile} (hw : FieldOK d.W) (hp : ∀ x, 0 < d.W x)
    (a q t : ℝ) {u} (hu : FieldOK u) :
    tp u (post (diag (buffer d a q t)) u) =
      (a/q^9) * mass (pad d innerMask) u ^ 2 - (a*t) * mass (pad d part) u ^ 2 := by
  rw [mass_sq_tp (pad_ok inner_cut hw) (fun _ => (pad_bound inner_cut (hp _)).1) hu,
    mass_sq_tp (pad_ok part_cut hw) (fun _ => (pad_bound part_cut (hp _)).1) hu, diag_post]
  rw [← smul_eq_mul (a/q^9), ← smul_eq_mul (a*t), ← map_smul, ← map_smul, ← map_sub]
  exact congrArg (tp u) (by ext; simp [veil, buffer, sub_smul, mul_smul])

omit [Zoom] [Depth] [Early] [Slow] in
private lemma sign_unit (A : Code) (h : ∀ z v, ‖v‖ = 1 → 0 ≤ ⟪v, A z v⟫) : GoodSign A := by
  intro z v
  by_cases e : v = 0
  · simp [e]
  have p := norm_pos_iff.mpr e
  have w := h z (‖v‖⁻¹ • v) (by simp [norm_smul, p.ne'])
  simpa [real_inner_smul_left, real_inner_smul_right, p] using w

omit [Zoom] [Depth] [Early] [Slow] in
private lemma uniform_pos {α : Type} [Nonempty α] {B : Budget}
    (P : Hy (α → Prop)) (f g : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (P x) → Positive B (f x) (g x)) :
    ∃ t : Hy ℝ, Ev (0 < t) ∧ t ≐[B] 1 ∧ Ev (∀ x, P x → t * f x ≤ g x) := by
  have p : Ev (∀ x, P x → 0 < g x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).1
  obtain ⟨C, v, u, r⟩ := B.uniform P f g (fun x hx => (h x hx).2)
  refine ⟨(C+1)⁻¹, by ugrow [u], by ugrow [u, v], ?_⟩
  filter_upwards [p, r, u] with _ p r u x hx
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (le_abs_self _).trans ((r x hx).trans (by rw [abs_of_pos (p x hx)]; nlinarith [p x hx]))

namespace Stage

local notation "Σₛ" => (localSym c.L d w)
local notation "B" => c.cost k
local notation "a" => (k * w.σ k ^ 2)
local notation "Λ" => c.L k
local notation "𝒬" => c.q k

variable (h : Stage c d w k)
include h

private lemma buf_ok (t : Hy ℝ) : Ev (FieldOK (buffer d a 𝒬 t)) :=
  h.temp.ok.mono fun g =>
    ((pad_ok inner_cut g).const_smul _).sub ((pad_ok part_cut g).const_smul _)

private lemma buf_jet {t : Hy ℝ} (ht : t ≲[subp] 1) (x : Hy X4) :
    SJ B 120 (sc c.δ) x (a * d.W x) (buffer d a 𝒬 t) := by
  have p := c.subp_cost k
  exact .sub (((h.data.pad_sj inner_cut middle_inside _ _).mono_budget p).const_smul
    (by ugrow [h.high.q])) (((h.data.pad_sj part_cut (heart_inside.trans middle_inside) _ _).mono_budget p).const_smul
    (by ugrow [p, ht]))

private lemma buf_gentle {t : Hy ℝ} (ht : t ≲[subp] 1) :
    Gentle B d.W (c.δ⁻¹ * a) (buffer d a 𝒬 t) := by
  refine ⟨(h.buf_ok t).mono FieldOK.per, ev_forall.mpr (fun x =>
    (h.buf_jet ht x).cd.mono fun g => g.differentiableAt (by decide)), fun i x => ?_⟩
  exact ((h.buf_jet ht x).pd c.δne i).val.trans (by ugrow [])

variable [Gravity.API] (g : Bulk w k)
include g

private lemma restore_ok {t : Hy ℝ} (ht : t ≲[subp] 1) :
    Ledger B c.δ k 120 d.W (a * Λ) (restore Σₛ k (buffer d a 𝒬 t)) := by
  have p := h.page g
  obtain ⟨R, r, s⟩ := bell_good.shape_supp
  refine ⟨⟨h.kp, ?_, R, r, ?_⟩, c.δpos, p.weight, fun z => ?_⟩
  · filter_upwards [p.per, h.buf_ok t] with _ hp ht ξ
    exact (hp ξ).add (ht.per.map (fun r => shape bell k ξ • (r • (1:CM))))
  · filter_upwards [h.kp] with _ pk x ξ hn
    simp [restore, SymData.page, roll, s pk _ hn]
  · exact (p.sj z).add
      (((bell_good.sj h.kp _).of_snd.smul
        ((h.buf_jet ht _).of_fst.smul (.const (.const _)))).mono (by ugrow [h.high.l]))

private lemma guard :
    ∃ t : Hy ℝ, Ev (0 < t) ∧ t ≐[subp] 1 ∧ Ev (GoodSign (restore Σₛ k (buffer d a 𝒬 t))) := by
  obtain ⟨t, pt, ht, e⟩ := uniform_pos («B»:=subp)
    (fun xv : Phase × CV => xv.1.1 ∈ heart ∧ shape bell k xv.1.2 ≠ 0 ∧ ‖xv.2‖ = 1)
    (fun xv => part xv.1.1 * (a * d.W xv.1.1))
    (fun xv => ⟪xv.2, Σₛ.J xv.1 xv.2⟫ + a * d.W xv.1.1 / 𝒬^9)
    (by
      intro xv hx
      have freq : ‖xv.1.2‖ ≐ k := by
        by_contra f
        obtain ⟨_, zf, zx⟩ := ((bell_good.away h.kp f).and hx).exists
        exact zx.2.1 zf.eq_of_nhds
      exact h.data.positive_J ⟨hx.mono (fun p => heart_ann p.1), freq, h.kp⟩ h.window
        hx.left g hx.right.right)
  refine ⟨t, pt, ht, ?_⟩
  filter_upwards [e, h.temp.positive, h.kp, c.qpos h.kp] with _ e p pk pq
  refine sign_unit _ (fun z v hv => ?_)
  rw [restore, SymData.page, roll, ← smul_add, CM.smul_apply, real_inner_smul_right]
  by_cases b' : shape bell k z.2 = 0
  · simp [b']
  apply mul_nonneg (sq_nonneg _)
  simp only [diag, CM.add_apply, CM.smul_apply, CM.one_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one, buffer, Pi.sub_apply, Pi.smul_apply,
    pad_val, smul_eq_mul]
  by_cases hx : wrap z.1 ∈ heart
  · rw [(inner_cut.on_ hx).eq_of_nhds]
    have r := e ((wrap z.1, z.2), v) ⟨hx, b', hv⟩
    simp only [tPer_wrap d.per] at r
    linear_combination r
  · rw [(part_cut.off hx).eq_of_nhds, (SymData.center_page rfl) _ hx]
    simp only [CM.zero_apply, inner_zero_right, zero_mul, mul_zero, sub_zero, zero_add]
    exact mul_nonneg (by positivity) (mul_nonneg (inner_cut.bounds _).1 (p _).le)

variable {u : Hy Vec} {Ω : Hy (Set X4)}

omit g [Gravity.API] in
lemma inner_bound (hu : Ev (FieldOK u)) :
    mass (pad d innerMask) u ≲[B] mass d.W u := by
  simpa only [one_mul] using Mass.scale (V:=pad d innerMask) (v:=u) («b»:=B) (r:=1)
    h.temp.ok hu (fun x => by
      have e := (h.temp.pos x).mono fun p => pad_bound inner_cut p
      ugrow [e.mono (·.1), e.mono (·.2)])

lemma page_lower (hu : Ev (FieldOK u)) (hb : Ev (Built Ω u)) :
    ∃ t : Hy ℝ, Ev (0 < t) ∧ t ≐[subp] 1 ∧
      Above B (a / 𝒬^9 * mass d.W u ^ 2)
        (tp u (paint (Σₛ.page k) u)
          - a*t * mass (pad d part) (filterOp (shape root k) u) ^ 2) := by
  obtain ⟨t, p, ht, sign⟩ := h.guard g
  refine ⟨t, p, ht, ?_⟩
  have page := h.page g
  have r := h.restore_ok g ht.1
  have s := h.scales
  have tm : Temper B (k/𝒬^11) d.W :=
    (h.data.temp.mono_budget (c.subp_cost k)).mono (by ugrow [s.pos]) (by ugrow [s.tau, s.gain])
  have G := r.garding sign tm (by ugrow [s.gain]) hu hb (low_nice zero_lt_one)
    (by rw [(low_germ zero_lt_one).eq_of_nhds]; exact one_ne_zero) (c:=a/𝒬^9)
    (by ugrow [s.tau, s.l, s.pos]) (by ugrow [s.l])
  let f : Hy Weight := shape root k
  let v : Hy Vec := filterOp f u
  let buf : Hy Weight := buffer d a 𝒬 t
  let M : Hy MatFn := diag buf
  have tune : Tune B k f := root_good.tune B h.kp
  have cost : tp v (post M v) - tp u (post M (filterOp f v))
      ≲[B] a/𝒬^9 * mass d.W u ^ 2 :=
    (tune.twice h.temp (h.buf_gentle ht.1).diag hu).trans (by ugrow [s.tau, s.gain, s.pos])
  have cost' : -(a/𝒬^9 * mass (pad d innerMask) v ^ 2)
      ≲[B] a/𝒬^9 * mass d.W u ^ 2 := by
    ugrow [h.inner_bound (tune.ok hu), tune.keep h.temp hu]
  refine ((G.add (.of_bound cost)).add (.of_bound cost')).congr ?_
  filter_upwards [hb, r.plays, page.plays, tune.nice, h.temp.ok, h.temp.positive, tune.ok hu]
    with _ hb hr hp hf hw hw' hv
  rw [restore_tp hb hr hp hf]
  change _ + (tp v (post (diag buf) v) - _) + _ = _
  dsimp [M, buf]
  rw [buffer_tp hw hw' _ _ _ hv]
  ring

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
