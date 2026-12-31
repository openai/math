module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.IntegralAPI
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsControl
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Sphere
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WeightCalc
import Mathlib.Tactic.ScopedNS

/-!
# Cylinder transport: formulas from the news

CLK §NP. Proof of `IntegralAPI`. This supplies cylinder data as well
as estimates and stability for those data. The characteristic
transport system on the round cylinder has already been solved in
terms of a handful of coefficients and ordinary integrals (`GAPI`).
Here we justify the integrations for the news class, including decay
and differentiated estimates at both ends and dependence on input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

section
namespace Flux
open SmoothBranching.Extensions
open scoped Proof SmoothBranching.SmoothAt TensorLinear

open _root_.Filter News Cartan Ultra _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public section

section Symbols

/-!
## Symbol estimates for characteristic data

Internal proof layer for IntegralAPI. All jet bounds here concern every
standard order. Work in the ambient Cartesian extension, on a fixed
angular annulus, so composition and integration may use ordinary calculus.
Measure in a box centered at a given generator point; only scale time,
by its distance to the origin (plus one). Weights may specify different
orders at the early and late ends.
-/

def annulus : Set (V 4) := {p | rad (sp p) ∈ Ioo (1/2) 2}

lemma open_annulus : IsOpen annulus := isOpen_Ioo.preimage (continuous_rad.comp continuous_sp)

def ring3 : Set (V 3) := {n | rad n ∈ Ioo (1/2) 2}

lemma sky_ring : sky ⊆ ring3 := by
  intro n (hn : rad n = 1)
  change rad n ∈ Ioo _ _
  rw [hn]
  constructor <;> norm_num

lemma ring_tx (t : ℝ) {n} (hn : n ∈ ring3) : tx t n ∈ annulus := by
  change rad _ ∈ Ioo _ _
  rw [sp_tx]
  exact hn

lemma sub_annulus : cyl ⊆ annulus :=
  fun p hp => sky_ring (a := sp p) hp

def wt (a b t : ℝ) : ℝ := (1 + |t|) ^ (-(if 0 ≤ t then a else b))

lemma wt_pos {a b t : ℝ} : 0 < wt a b t := Real.rpow_pos_of_pos (by positivity) _

lemma wt_mul (a b c d t : ℝ) : wt a b t * wt c d t = wt (a+c) (b+d) t := by
  unfold wt
  rw [← Real.rpow_add (by positivity)]
  split <;> rw [neg_add]

lemma wt_mono {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) (t : ℝ) : wt c d t ≤ wt a b t := by
  apply Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
  split
  · exact neg_le_neg ha
  · exact neg_le_neg hb

def charge (i : Fin 4) : ℝ := if i = 0 then 1 else 0

def step (t : ℝ) (i : Fin 4) : ℝ := if i = 0 then 1 + |t| else 1

lemma one_le_step (t : ℝ) (i : Fin 4) : 1 ≤ step t i := by
  unfold step
  split
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_rfl

lemma step_pos {t : ℝ} {i : Fin 4} : 0 < step t i := zero_lt_one.trans_le (one_le_step ..)

lemma step_inv_mul (a b t : ℝ) (i : Fin 4) :
    (step t i)⁻¹ * wt a b t = wt (a+charge i) (b+charge i) t := by
  rw [← wt_mul, mul_comm]
  congr 1
  unfold step charge wt
  rw [ite_self, Real.rpow_neg (by positivity)]
  split <;> simp

def window (p y : V 4) : V 4 := fun i => p i + step (p 0) i * y i

@[simp] lemma window_zero (p : V 4) : window p 0 = p := by ext; simp [window]

lemma window_diff (p y : V 4) : DifferentiableAt ℝ (window p) y := by
  unfold window
  fun_prop

lemma window_lim (p : V 4) : Tendsto (window p) (𝓝 0) (𝓝 p) := by
  simpa only [window_zero] using (window_diff p 0).continuousAt.tendsto

lemma pd_window (p y : V 4) (i : Fin 4) :
    pd i (window p) y = step (p 0) i • Pi.single i 1 := by
  ext j
  rw [← pd_apply (window_diff ..)]
  unfold window
  rw [pd_const_add, pd_const_mul, pd_proj, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split
  · subst j; rfl
  · simp

lemma through {p : V 4} {f : V 4 → F}
    (hd : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y) (i : Fin 4) :
    pd i (f ∘ window p) =ᶠ[𝓝 0] fun y => step (p 0) i • pd i f (window p y) := by
  filter_upwards [(window_lim p).eventually hd] with y hy
  rw [pd_comp hy (window_diff ..), pd_window, map_smul]
  rfl

def Box (k : ℕ) (a b : ℝ) (s : Hy ℝ) (f : Hy (V 4 → F)) (p : Hy (V 4)) : Prop :=
  JetAt .base k (s * wt a b (p 0)) (f ∘ window p) 0

def Symbol (a b : ℝ) (s : Hy ℝ) (f : Hy (V 4 → F)) : Prop :=
  ∀ p : Hy (V 4), Ev (p ∈ annulus) → AllJetAt .base (s * wt a b (p 0)) (f ∘ window p) 0

variable {p : Hy (V 4)} {f g : Hy (V 4 → F)} {k : ℕ} {a b : ℝ} {s : Hy ℝ}

lemma Symbol.box (hf : Symbol a b s f) (hp : Ev (p ∈ annulus)) (k : ℕ) :
    Box k a b s f p := hf p hp k

lemma jet_induct {n : ℕ}
    (hd : Ev (∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y)) (hv : ‖f p‖ ≲[.base] s)
    (hh : ∀ k : ℕ, k < n → ∀ i : Fin 4, JetAt .base k s (pd i f) p) :
    JetAt .base n s f p := by
  cases n with
  | zero =>
    refine JetAt.of_order_zero ?_ hv
    filter_upwards [hd] with _ h
    exact contDiffAt_zero.mpr ⟨_, h, fun y hy => hy.continuousAt.continuousWithinAt⟩
  | succ k =>
    specialize hh k (Nat.lt_succ_self _)
    have cd : Ev (∀ i, ContDiffAt ℝ k (pd i f) p) :=
      eventually_all.mpr fun i => (hh i).cd
    have hb : (∑ i, jnorm k (pd i f) p) ≲[.base] s :=
      Budget.bound_base.mpr (Bound.sum fun i _ => Budget.bound_base.mp (hh i).bound)
    apply JetAt.of_bound (hv.max hb)
    filter_upwards [hd, cd] with _ h d
    rw [Nat.cast_succ]
    exact ⟨contDiffAt_succ_of_pd h d, jnorm_succ_le_of_pd d⟩

lemma box_induct {n : ℕ}
    (hd : Ev (∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y))
    (hv : ‖f p‖ ≲ s * wt a b (p 0))
    (hh : ∀ k : ℕ, k < n → ∀ i : Fin 4,
      Box k (a + charge i) (b + charge i) s (pd i f) p) :
    Box n a b s f p := by
  apply jet_induct
  · filter_upwards [hd] with _ d
    exact ((window_lim _).eventually d).mono fun y hy => hy.comp y (window_diff ..)
  · simpa only [Budget.bound_base, Function.comp_apply, window_zero] using hv
  intro k hk i
  have h := JetAt.const_smul (hh k hk i) (c := step (p 0) i) .rfl
  refine JetAt.mono (h.congr (hd.mono fun d => through d i)) (.of_ev_eq ?_)
  refine .of_forall ?_
  intro
  rw [← step_inv_mul, mul_left_comm, mul_inv_cancel_left₀ step_pos.ne']

lemma Box.congr (h : Box k a b s f p) (he : Ev (g =ᶠ[𝓝 p] f)) :
    Box k a b s g p :=
  JetAt.congr h (he.mono fun h => h.comp_tendsto (window_lim _))

lemma Box.mono {c d : ℝ} (h : Box k a b s f p) (h₁ : c ≤ a) (h₂ : d ≤ b) :
    Box k c d s f p :=
  JetAt.mono h (.mul .rfl (.of_le (.of_forall wt_pos.le) (.of_forall (wt_mono h₁ h₂ _))))

lemma plug {z : Hy (V 4 → V 4)} {u : Hy ℝ}
    (h : AllJetAt .base u (f ∘ window (z p)) 0)
    (hz : ∀ i : Fin 4, AllJetAt .base (step (z p 0) i) (fun y => z y i - z p i) p) :
    AllJetAt .base u (f ∘ z) p := by
  let t : Hy (V 4 → V 4) := fun y i => (step (z p 0) i)⁻¹ * (z y i - z p i)
  have ht : AllJetAt .base 1 t p := by
    apply AllJetAt.pi
    intro i
    exact ((hz i).const_smul .rfl).mono (.of_ev_eq (.of_forall (inv_mul_cancel₀ step_pos.ne')))
  have zero : Ev (0 = t p) := .of_forall (by intro; ext; simp [t])
  refine (ht.comp_left (h.congr_point zero)).congr (.of_forall ?_)
  intro
  refine .of_forall fun y => congrArg f ?_
  ext
  rw [window]
  dsimp only [t]
  rw [mul_inv_cancel_left₀ step_pos.ne', add_sub_cancel]

lemma Symbol.normal (h : Symbol a b s f) (hp : Ev (p ∈ annulus)) :
    AllJetAt .base (s * wt a b (p 0)) f p := by
  refine plug (z := id) (h p hp) fun i => ?_
  have hc : AllJetAt .base 1 (fun y => -p + y) p := by
    apply AllJetAt.comp_add_left _ (f := id)
    apply AllJetAt.id
    simp only [neg_add_cancel, norm_zero]
    exact .zero
  refine AllJetAt.mono ((hc.apply i).congr ?_)
    (.of_le (.of_forall zero_le_one) (.of_forall (one_le_step ..)))
  exact .of_forall (.of_forall fun y => sub_eq_neg_add ..)

lemma Symbol.diff (h : Symbol a b s f) (hp : Ev (p ∈ annulus)) :
    Ev (∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y) := by
  filter_upwards [(h.normal hp 1).cd] with _ hd
  rw [Nat.cast_one] at hd
  exact (hd.eventually (by decide)).mono fun y hy => hy.differentiableAt one_ne_zero

lemma Symbol.deriv (h : Symbol a b s f) (i : Fin 4) :
    Symbol (a + charge i) (b + charge i) s (pd i f) := by
  intro p hp
  have d := ((h p hp).pd i).const_smul (c := (step (p 0) i)⁻¹) .rfl
  refine AllJetAt.mono (d.congr ?_) (.of_ev_eq (.of_forall ?_))
  · filter_upwards [h.diff hp] with _ hd
    filter_upwards [through hd i] with y hy
    rw [hy, inv_smul_smul₀ step_pos.ne']
    rfl
  · intro
    rw [← step_inv_mul, mul_left_comm]

lemma Symbol.local_congr (h : Symbol a b s f)
    (he : ∀ p : Hy (V 4), Ev (p ∈ annulus) → Ev (g =ᶠ[𝓝 p] f)) :
    Symbol a b s g :=
  fun p hp k => (h.box hp k).congr (he p hp)

lemma Symbol.scale {r : Hy ℝ} (h : Symbol a b s f) (hr : s ≲ r) : Symbol a b r f :=
  fun p hp => (h p hp).mono (.mul (Budget.bound_base.mpr hr) .rfl)

lemma Symbol.add (hf : Symbol a b s f) (hg : Symbol a b s g) :
    Symbol a b s (fun p => f p + g p) :=
  fun p hp => (hf p hp).add (hg p hp)

lemma Symbol.mono {c d} (h : Symbol a b s f) (ha : c ≤ a) (hb : d ≤ b) :
    Symbol c d s f :=
  fun _ hp k => (h.box hp k).mono ha hb

lemma Symbol.neg (h : Symbol a b s f) : Symbol a b s (fun p => -f p) :=
  fun x hx => (h x hx).neg

lemma Symbol.congr_ev (hf : Symbol a b s f) (he : Ev (∀ p ∈ annulus, g p = f p)) :
    Symbol a b s g :=
  hf.local_congr fun _ hp => (he.and hp).mono fun h =>
    (open_annulus.eventually_mem h.2).mono h.1

lemma Symbol.sub (hf : Symbol a b s f) (hg : Symbol a b s g) :
    Symbol a b s (fun p => f p - g p) :=
  fun p hp => (hf p hp).sub (hg p hp)

lemma Symbol.sum {u : Hy (V 4 → Fin 3 → F)} (h : ∀ i, Symbol a b s (fun p => u p i)) :
    Symbol a b s (fun p => ∑ i, u p i) :=
  fun x hx => AllJetAt.sum (f := fun i y => u (window x y) i) fun i _ => h i x hx

lemma Symbol.eval {u : Hy (V 4 → Fin 3 → F)} (h : Symbol a b s u) (i : Fin 3) :
    Symbol a b s (fun p => u p i) :=
  fun x hx => (h x hx).apply i

lemma Symbol.entry {u : Hy News} (h : Symbol a b s u) (i j : Fin 3) :
    Symbol a b s (fun p => u p i j) := (Symbol.eval h i).eval j

lemma Symbol.smul {c d} {u : Hy (V 4 → ℝ)}
    (hu : Symbol a b 1 u) (hf : Symbol c d s f) :
    Symbol (a+c) (b+d) s (fun p => u p • f p) := by
  intro x hx
  refine ((hu x hx).smul (hf x hx)).mono (.of_ev_eq (.of_forall ?_))
  intro
  rw [one_mul, mul_left_comm, wt_mul]

lemma Symbol.mul {c d} {u v : Hy (V 4 → ℝ)}
    (hu : Symbol a b 1 u) (hv : Symbol c d s v) :
    Symbol (a+c) (b+d) s (fun p => u p * v p) :=
  hu.smul hv

/-! ## Input from news seminorms -/

lemma cylinder
    (hc : Ev (ContDiffAt ℝ ∞ f p))
    (hh : ∀ l : List (Fin 4),
      ‖pds l f p‖ ≲ s * wt (a + l.count 0) (a + l.count 0) (p 0)) :
    AllJetAt .base (s * wt a a (p 0)) (f ∘ window p) 0 := by
  suffices ∀ k (l : List (Fin 4)), Box k (a+l.count 0) (a+l.count 0) s (pds l f) p from
    fun k => by simpa [Box] using this k []
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l
    refine box_induct ?_ (hh l) ?_
    · filter_upwards [hc] with _ h
      have d := h.pds (m := 1) l (WithTop.coe_le_coe.mpr le_top)
      exact (d.eventually (by decide)).mono fun y hy => hy.differentiableAt one_ne_zero
    · intro m hm i
      have e : a + l.count 0 + charge i = a + ((i::l).count 0 : ℝ) := by
        rw [List.count_cons, charge]
        by_cases hi : i = 0 <;> simp [hi, add_assoc]
      rw [e]
      exact ih m hm (i::l)

def geo (r : ℝ) (p : V 4) : V 4 := tx (p 0) (r • sp p)

lemma geo_window (r : ℝ) (p y : V 4) :
    geo r (window p y) = window (geo r p) (geo r y) := by
  ext i
  cases i using Fin.cases <;> simp [window, geo, step, sp, mul_add]

lemma of_cylinder
    (he : Ev (∀ r : ℝ, 0 < r → ∀ x, f x = f (geo r x)))
    (hh : ∀ p : Hy (V 4), Ev (p ∈ cyl) →
      AllJetAt .base (s * wt a a (p 0)) (f ∘ window p) 0) :
    Symbol a a s f := by
  intro p hp
  let r : Hy ℝ := (rad (sp p))⁻¹
  have hr : Ev (0 < r) := hp.mono fun h => inv_pos.mpr ((by norm_num : (0:ℝ) < 1/2).trans h.1)
  have hb : r ≲[.base] 1 := by
    refine Budget.bound_base.mpr (bound_one_iff.mpr ⟨2, ?_⟩)
    filter_upwards [hp, hr] with _ h h'
    rw [abs_of_pos h']
    exact (inv_strictAnti₀ (by norm_num) h.1).le.trans (by norm_num)
  have hy : Ev (geo r p ∈ cyl) := by
    filter_upwards [hr] with _ h
    change rad (sp (geo r p)) = 1
    rw [geo, sp_tx, rad_smul, abs_of_pos h]
    exact inv_mul_cancel₀ (inv_pos.mp h).ne'
  have hid : AllJetAt .base 1 (fun y : V 4 => y) 0 :=
    .id (by simp only [norm_zero]; exact .zero)
  have hg : AllJetAt .base 1 (geo r) 0 := by
    refine AllJetAt.pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact hid.apply 0
    | succ i =>
      simp only [geo, tx_succ, Pi.smul_apply, sp]
      simpa only [one_mul] using (hid.apply i.succ).const_smul hb
  have ez : Ev (0 = geo r 0) := .of_forall (by intro; ext i; cases i using Fin.cases <;> simp [geo])
  refine (hg.comp_left ((hh _ hy).congr_point ez)).congr ?_
  filter_upwards [he, hr] with _ h h'
  exact .of_forall fun y => (h r h' _).trans (congrArg f (geo_window ..))

lemma of_control {f : Hy News}
    (hd : Ev (∀ p, f p = f (tx (p 0) (dir (sp p)))))
    (hc : Ev (∀ p ∈ cyl, ContDiffAt ℝ ∞ f p))
    (hb : ∀ k : ℕ, ∃ c : Hy ℝ, c ≲ s ∧ Ev (Control k a f c)) :
    Symbol a a s f := by
  apply of_cylinder
  · filter_upwards [hd] with _ h r hr x
    rw [h x, h (geo r x)]
    simp [geo, dir_smul hr]
  intro p hp
  apply cylinder
  · filter_upwards [hc, hp] with _ h px using h p px
  intro l
  obtain ⟨c, hs, h⟩ := hb l.length
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hs.mul .rfl)
  filter_upwards [hp, h] with _ px h
  rw [wt, ite_self, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (h l le_rfl p px)

lemma initial {f : News} (hf : Smooth f) (hc : ∀ k, ∃ c, Control k a f c) :
    Symbol a a 1 f := by
  refine of_control (.of_forall hf.degree)
    (.of_forall fun p h => (hf.angular p h).cd) fun k => ?_
  obtain ⟨c, h⟩ := hc k
  exact ⟨c, .const _, .of_forall h⟩

lemma initial_diff {f : News} {g : Hy News}
    (hf : Smooth f) (hg : Ev (Schwartz g)) (hc : ∀ k : ℕ, Ev (Control k a (g - f) s)) :
    Symbol a a s (g - f) :=
  of_control (hg.mono fun h p => congrArg₂ (· - ·) (h.degree p) (hf.degree p))
    (hg.mono fun h p hp => (h.angular p hp).cd.sub (hf.angular p hp).cd)
    fun k => ⟨_, .rfl, hc k⟩

/-! ## Integral of the weight -/

def RangePair (a b d : ℝ) : Prop :=
  2 ≤ a ∧ (b = a ∧ d = 0 ∨ b = 0 ∧ d = -1)

variable {d : ℝ}

lemma RangePair.params (h : RangePair a b d) :
    0 < a ∧ 0 ≤ b ∧ d + 1 ≤ b := by
  rcases h with ⟨h, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> constructor
  · linarith
  · constructor <;> linarith
  · linarith
  · constructor <;> linarith

open MeasureTheory

lemma wt_tendsto (ha : 0 < a) : Tendsto (wt a b) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop ha).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [wt, ht, abs_of_nonneg]

def rootWt (a t : ℝ) : ℝ := -((1 + t) ^ (-(a-1)) / (a-1))

lemma rootWt_deriv {t : ℝ} (ht : 0 ≤ t) (ha : a - 1 ≠ 0) :
    HasDerivAt (rootWt a) ((1+t) ^ (-a)) t := by
  have hd := (((hasDerivAt_id' t).const_add 1).rpow_const (p := -(a-1)) (.inl (by positivity)))
  have h := (hd.div_const (a-1)).neg
  rw [show -(a-1)-1 = -a by ring, one_mul, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ ha] at h
  exact h

lemma wt_area (h : RangePair a b d) (x : ℝ) :
    IntegrableOn (fun t => wt a b (x+t)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), wt a b (x+t)) ≤ 2 * wt (a-1) d x := by
  let v := rootWt a 0 + rootWt b 0
  let G := fun t => if 0 ≤ t then rootWt a t else v - rootWt b (-t)
  have pos : ∀ t ∈ Ici (0:ℝ), G t = rootWt a t := fun _ ht => ite_eq_left ht
  have neg : ∀ t ∈ Iic (0:ℝ), G t = v - rootWt b (-t) := by
    intro t (ht : t ≤ 0)
    rcases ht.lt_or_eq with ht | rfl
    · exact ite_eq_right (not_le.mpr ht)
    · rw [pos 0 self_mem_Ici, neg_zero]
      exact (add_sub_cancel_right ..).symm
  have ha : 0 < a-1 := by linarith [h.1]
  have hb : b-1 ≠ 0 := by rcases h.2 with e | e <;> linarith [e.1]
  have hp t (ht : 0 ≤ t) : HasDerivWithinAt G (wt a b t) (Ici 0) t := by
    rw [wt, ite_eq_left ht, abs_of_nonneg ht]
    exact (rootWt_deriv ht ha.ne').hasDerivWithinAt.congr pos (pos t ht)
  have hn t (ht : t ≤ 0) : HasDerivWithinAt G (wt a b t) (Iic 0) t := by
    have e : wt a b t = (1 + -t) ^ (-b) := by
      rcases ht.lt_or_eq with ht | rfl
      · rw [wt, ite_eq_right (not_le.mpr ht), abs_of_neg ht]
      · simp [wt]
    rw [e]
    have hd := (HasDerivAt.comp t (rootWt_deriv (neg_nonneg.mpr ht) hb) (hasDerivAt_id' t).neg).const_sub v
    rw [mul_neg_one, neg_neg] at hd
    exact hd.hasDerivWithinAt.congr neg (neg t ht)
  have hg t : HasDerivAt G (wt a b t) t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hn t ht.le).hasDerivAt (Iic_mem_nhds ht)
    · simpa using (hn 0 le_rfl).union (hp 0 le_rfl)
    · exact (hp t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hd t (_ : t ∈ Ici 0) := (hg (x+t)).comp_const_add x t
  have lg : Tendsto G atTop (𝓝 0) := by
    have hr := ((wt_tendsto (b := d) ha).div_const (a-1)).neg
    rw [zero_div, neg_zero] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [pos t ht, wt, ite_eq_left ht, abs_of_nonneg ht, rootWt]
  have l := lg.comp (tendsto_atTop_add_const_left _ x tendsto_id)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => wt_pos.le) l, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ => wt_pos.le) l, add_zero, zero_sub]
  have h1 : 1 ≤ a-1 := by linarith [h.1]
  have h0 : -1 ≤ rootWt a 0 := by
    simp [rootWt]
    exact inv_le_one_of_one_le₀ h1
  by_cases hx : 0 ≤ x
  · rw [pos x hx, wt, abs_of_nonneg hx, ite_eq_left hx, rootWt, neg_neg]
    exact (div_le_self (by positivity) h1).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [neg x (le_of_not_ge hx), wt, abs_of_neg (not_le.mp hx), ite_eq_right hx]
  unfold v
  have hx' : 0 < 1 + -x := add_pos zero_lt_one (neg_pos.mpr (not_le.mp hx))
  rcases h.2 with ⟨he, rfl⟩ | ⟨he, rfl⟩
  · rw [he, neg_zero, Real.rpow_zero]
    have hm : rootWt a (-x) ≤ 0 := neg_nonpos.mpr (by positivity)
    linarith only [h0, hm]
  · have e t : rootWt 0 t = 1 + t := by simp [rootWt, div_neg]
    rw [he, e, e, neg_neg, Real.rpow_one]
    linarith only [h0, hx']

lemma wt_dominates (h : RangePair a b d) {x y : ℝ} (hle : x ≤ y) :
    wt a b y ≤ wt a 0 x := by
  by_cases hx : 0 ≤ x
  · have hy := hx.trans hle
    rw [wt, wt, ite_eq_left hx, ite_eq_left hy, abs_of_nonneg hx, abs_of_nonneg hy]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr h.params.1.le)
  · refine (wt_mono h.params.1.le h.params.2.1 y).trans ?_
    simp [wt, hx]

def line (p : V 4) (t : ℝ) : V 4 := p + Pi.single 0 t

lemma line_zero (p : V 4) : line p 0 = p := by simp [line]

lemma line_mem {p : V 4} (hp : p ∈ annulus) (t : ℝ) : line p t ∈ annulus := by
  have e : sp (line p t) = sp p := by
    ext; simp [sp, line]
  exact (show rad (sp (line p t)) ∈ Ioo _ _ from e.symm ▸ hp)

lemma line_deriv (p : V 4) (t : ℝ) : HasDerivAt (line p) (Pi.single 0 1) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [line, Pi.add_apply, Pi.single_apply]
  split
  · exact (hasDerivAt_id' t).const_add _
  · exact hasDerivAt_const ..

structure FlowAt (f : V 4 → F) (p : V 4) : Prop where
  integrable : IntegrableOn (f ∘ line p) (Ioi 0)
  diff : DifferentiableAt ℝ (earlyIntegral f) p
  comm : ∀ i, pd i (earlyIntegral f) p = earlyIntegral (pd i f) p
  time : pd 0 (earlyIntegral f) p = f p

lemma flow [CompleteSpace F] {f : V 4 → F} {p : V 4} {C : ℝ}
    (hf : ∀ y ∈ annulus, ContDiffAt ℝ 1 f y ∧ jnorm 1 f y ≤ C * wt a b (y 0))
    (hc : 0 ≤ C) (h : RangePair a b d) (hp : p ∈ annulus) :
    FlowAt f p ∧ ‖earlyIntegral f p‖ ≤ 2 * C * wt (a-1) d (p 0) := by
  -- Integrability by decay and continuity.
  have bd x (hx : x ∈ annulus) t :
      jnorm 1 f (line x t) ≤ C * wt a b (x 0+t) := by
    simpa [line] using (hf _ (line_mem hx t)).2
  let μ := volume.restrict (Ioi (0:ℝ))
  have cf x (hx : x ∈ annulus) : Continuous (f ∘ line x) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hf _ (line_mem hx t)).1.continuousAt.comp (line_deriv x t).continuousAt
  let D := fun x => fderiv ℝ f ∘ line x
  have cD : Continuous (D p) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hf _ (line_mem hp t)).1.fderiv_right (m := 0) (by simp)).continuousAt.comp
        (line_deriv p t).continuousAt
  obtain ⟨iw, area⟩ := wt_area h (p 0)
  have wi : Integrable (fun t => C * wt a b (p 0+t)) μ := iw.const_mul _
  have fle t : ‖f (line p t)‖ ≤ C * wt a b (p 0+t) :=
    (norm_le_jnorm ..).trans (bd p hp t)
  have fi : Integrable (f ∘ line p) μ :=
    wi.mono' (cf p hp).aestronglyMeasurable (.of_forall fle)
  have dOK x (hx : x ∈ annulus) t : ‖D x t‖ ≤ C * wt a b (x 0+t) :=
    (fderiv_le_jnorm le_rfl).trans (bd x hx t)
  have di : Integrable (D p) μ :=
    wi.mono' cD.aestronglyMeasurable (.of_forall (dOK p hp))
  -- Value.
  refine ⟨?_, ?value⟩
  case value =>
    rw [earlyIntegral, norm_neg]
    apply (norm_integral_le_of_norm_le wi (.of_forall fle)).trans
    rw [integral_const_mul, mul_comm 2 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left area hc
  -- First derivative under the integral sign. Dominate locally by a
  -- weight with bounded late side.
  have der x (hx : x ∈ annulus) t : HasFDerivAt f (D x t) (line x t) :=
    ((hf _ (line_mem hx t)).1.differentiableAt one_ne_zero).hasFDerivAt
  have hd : HasFDerivAt (earlyIntegral f) (-(∫ t, D p t ∂μ)) p := by
    let r := p 0 - 1
    have set : annulus ∩ {x : V 4 | r < x 0} ∈ 𝓝 p :=
      inter_mem (open_annulus.mem_nhds hp)
        ((continuous_apply _).continuousAt.eventually (lt_mem_nhds (sub_one_lt _)))
    have ran : RangePair a 0 (-1) := ⟨h.1, .inr ⟨rfl, rfl⟩⟩
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x => f ∘ line x) set
      ((open_annulus.eventually_mem hp).mono fun x hx => (cf x hx).aestronglyMeasurable)
      fi di.1 ?_ ((wt_area ran r).1.const_mul C) ?_).neg
    · exact .of_forall fun t x hx => (dOK x hx.1 t).trans (mul_le_mul_of_nonneg_left
        (wt_dominates h (add_le_add_left (le_of_lt hx.2) t)) hc)
    · exact .of_forall fun t x hx =>
        (hasFDerivAt_comp_add_right (f := f) (x := x) (Pi.single 0 t)).mpr (der x hx.1 t)
  have comm i : pd i (earlyIntegral f) p = earlyIntegral (pd i f) p := by
    rw [pd, hd.fderiv, neg_apply, ContinuousLinearMap.integral_apply di]
    rfl
  refine ⟨fi, hd.differentiableAt, comm, ?_⟩
  -- Fundamental theorem along the line.
  have ii : IntegrableOn (pd 0 f ∘ line p) (Ioi 0) :=
    (ContinuousLinearMap.apply ℝ F (Pi.single 0 1 : V 4)).integrable_comp di
  have deriv t : HasDerivAt (f ∘ line p) ((pd 0 f ∘ line p) t) t :=
    (der p hp t).comp_hasDerivAt t (line_deriv p t)
  have lim : Tendsto (f ∘ line p) atTop (𝓝 0) := by
    have w := (wt_tendsto (b := b) h.params.1).comp (tendsto_atTop_add_const_left _ (p 0) tendsto_id)
    have u := w.const_mul C
    rw [mul_zero] at u
    exact squeeze_zero_norm fle u
  rw [comm]
  change -(∫ t in Ioi (0:ℝ), (pd 0 f ∘ line p) t) = _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => deriv t) ii lim, zero_sub, neg_neg,
    Function.comp_apply, line_zero]

lemma Symbol.uniform (hf : Symbol a b s f) :
    ∃ C : Hy ℝ, C ≲ s ∧ Ev (0 ≤ C) ∧
      Ev (∀ y ∈ annulus, ContDiffAt ℝ 1 f y ∧ jnorm 1 f y ≤ C * wt a b (y 0)) := by
  obtain ⟨c, h, hc, hh⟩ := jetAt_uniform .base (· ∈ annulus) (fun _ => 1)
    (fun y => s * wt a b (y 0)) (fun _ => f) id (fun _ hp => hf.normal hp 1)
  refine ⟨c * |s|, ?_, hc.mono fun hc => mul_nonneg hc.le (abs_nonneg _), ?_⟩
  · simpa only [one_mul] using (Budget.bound_base.mp h).mul (abs_same s).1
  · filter_upwards [hh] with _ h x hx
    simpa only [Nat.cast_one, abs_mul, abs_of_pos wt_pos, id_eq, mul_assoc] using h x hx

section Primitive
variable [CompleteSpace F]

lemma Symbol.flows (hf : Symbol a b s f) (h : RangePair a b d) :
    Ev (∀ p ∈ annulus, FlowAt f p) := by
  obtain ⟨_, _, hc, hh⟩ := hf.uniform
  filter_upwards [hc, hh] with _ hc hh p hp using (flow hh hc h hp).1

lemma Symbol.flows_near (hf : Symbol a b s f) (h : RangePair a b d) (hp : Ev (p ∈ annulus)) :
    Ev (∀ᶠ y in 𝓝 p, FlowAt f y) := by
  filter_upwards [hf.flows h, hp] with _ hh hp using (open_annulus.eventually_mem hp).mono hh

/-- Primitive from the early end. Purely angular derivatives go under the
integral; when we differentiate in time we hit a boundary term instead.
In particular late data of order zero is allowed. -/
lemma Symbol.integrate (hf : Symbol a b s f) (h : RangePair a b d) :
    Symbol (a-1) d s (earlyIntegral f) := by
  intro p hp n
  change Box n (a-1) d s _ p
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    have flows := hf.flows_near h hp
    refine box_induct (flows.mono fun h => h.mono fun _ hy => hy.diff) ?_ ?_
    · obtain ⟨_, bd, hc, hh⟩ := hf.uniform
      refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((bd.const_mul 2).mul .rfl)
      filter_upwards [hc, hh, hp] with _ hc hh hp using (flow hh hc h hp).2
    intro k hk i
    by_cases hi : i = 0
    · subst i
      simp only [charge, ↓reduceIte, sub_add_cancel]
      exact ((hf.box hp k).mono le_rfl h.params.2.2).congr
        (flows.mono fun h => h.mono fun _ hy => hy.time)
    · have di := hf.deriv i
      simp only [charge, ite_eq_right hi, add_zero] at di ⊢
      exact (ih k hk di).congr (flows.mono fun h => h.mono fun _ hy => hy.comm i)

end Primitive

/-! ## The full integral -/

lemma wt_neg (a b t : ℝ) : wt a b (-t) = wt b a t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [wt, ht.le, not_le.mpr ht]
  · simp [wt]
  · simp [wt, ht.le, not_le.mpr ht]

lemma wt_00 (t : ℝ) : wt 0 0 t = 1 := by simp [wt]

def flipTime (p : V 4) : V 4 := tx (-p 0) (sp p)

lemma flip_mem {p : V 4} (hp : p ∈ annulus) : flipTime p ∈ annulus := ring_tx _ hp

lemma flip_window (p y : V 4) :
    flipTime (window p y) = window (flipTime p) (flipTime y) := by
  ext i
  cases i using Fin.cases <;> simp [flipTime, window, step, sp]
  exact add_comm ..

lemma flip_tx (t : ℝ) (n : V 3) : flipTime (tx t n) = tx (-t) n := by simp [flipTime]

lemma Symbol.flip (h : Symbol a b s f) : Symbol b a s (f ∘ flipTime) := by
  have hz : Ev ((0 : V 4) = flipTime 0) :=
    .of_forall (by intro; ext i; cases i using Fin.cases <;> simp [flipTime])
  have hid : AllJetAt .base 1 (fun y : V 4 => y) 0 :=
    .id (by simp only [norm_zero]; exact .zero)
  have hf : AllJetAt .base 1 flipTime 0 := by
    refine .pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact (hid.apply 0).neg
    | succ i => exact hid.apply i.succ
  intro x hx
  have ht := hf.comp_left ((h (flipTime x) (hx.mono flip_mem)).congr_point hz)
  simp only [show ∀ p, flipTime p 0 = -p 0 from fun _ => rfl, wt_neg] at ht
  exact ht.congr (.of_forall (.of_forall fun _ => congrArg f (flip_window ..)))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.earlyIntegral_tx (u : V 4 → F) (t : ℝ) (n : V 3) :
    earlyIntegral u (tx t n) = -∫ v in Ioi t, u (tx v n) := by
  have e : (t + ·) ⁻¹' Ioi t = Ioi 0 := by ext x; simp
  rw [← (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (Homeomorph.addLeft t).measurableEmbedding, e]
  simp only [earlyIntegral, ← tx_single_zero, ← tx_add, add_zero]

lemma split_integral {u : V 4 → F} {p : V 4} (h : Integrable fun t => u (tx t (sp p))) :
    ∫ t, u (tx t (sp p)) =
      -earlyIntegral u p + -earlyIntegral (u ∘ flipTime) (flipTime p) := by
  conv_rhs => rw [← tx_sp p, flip_tx, earlyIntegral_tx, earlyIntegral_tx]
  simp only [Function.comp_apply, flip_tx, neg_neg]
  rw [integral_comp_neg_Ioi _ (fun t => u (tx t (sp p))), neg_neg, add_comm,
    intervalIntegral.integral_Iic_add_Ioi h.integrableOn h.integrableOn]

lemma pair_eq (ha : 2 ≤ a) : RangePair a a 0 :=
  ⟨ha, .inl ⟨rfl, rfl⟩⟩

lemma Symbol.integrable_ev [CompleteSpace F] (h : Symbol a a s f) (ha : 2 ≤ a) :
    Ev (∀ n ∈ ring3, Integrable (fun t => f (tx t n))) := by
  filter_upwards [h.flows (pair_eq ha), h.flip.flows (pair_eq ha)] with i hr hl n hn
  have ir := (hr _ (ring_tx 0 hn)).integrable
  have il := (hl _ (ring_tx 0 hn)).integrable
  simp only [Function.comp_def, line, ← tx_single_zero, ← tx_add, zero_add, add_zero,
    flip_tx] at ir il
  have il' : IntegrableOn (fun t => (@f i) (tx t n)) (Iic 0) := by
    apply ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage measurableEmbedding_neg).mp
    rw [show Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 by ext; simp]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi il
  simpa using il'.union ir

lemma Symbol.total [CompleteSpace F] (h : Symbol a a s f) (ha : 2 ≤ a) :
    Symbol 0 0 s (fun p => ∫ t, f (tx t (sp p))) := by
  have le : 0 ≤ a-1 := by linarith
  refine (((h.integrate (pair_eq ha)).mono le le_rfl).neg.add
    (((h.flip.integrate (pair_eq ha)).mono le le_rfl).flip.neg)).congr_ev ?_
  exact (h.integrable_ev ha).mono fun hi p hp => split_integral (hi _ hp)

/-! ## Back to ordinary data -/

section

abbrev Has (a b : ℝ) (f : V 4 → F) : Prop := Symbol a b 1 f

variable {f g : V 4 → F} {p : V 4}

lemma Symbol.integrable [CompleteSpace F] (h : Has a a f) (ha : 2 ≤ a)
    {n} (hn : n ∈ ring3) : Integrable (fun t => f (tx t n)) :=
  eventually_const.mp (h.integrable_ev ha) n hn

lemma Symbol.congr (hf : Has a b f) (he : ∀ p ∈ annulus, g p = f p) : Has a b g :=
  hf.congr_ev (.of_forall he)

lemma Symbol.cd (h : Has a b f) (hp : p ∈ annulus) : ContDiffAt ℝ ∞ f p :=
  contDiffAt_infty.mpr fun k => eventually_const.mp (Symbol.normal h (.of_forall hp) k).cd

lemma Symbol.diffAt (h : Has a b f) (hp : p ∈ annulus) : DifferentiableAt ℝ f p :=
  (h.cd hp).differentiableAt (by decide)

lemma Symbol.bound (h : Has a b f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ annulus, ‖f p‖ ≤ C * wt a b (p 0) := by
  obtain ⟨_, _, hc, hb⟩ := Symbol.uniform h
  obtain ⟨_, hc, hb⟩ := (hc.and hb).exists
  exact ⟨_, hc, fun _ hp => (norm_le_jnorm ..).trans (hb _ hp).2⟩

lemma Symbol.top (h : Has a b f) (ha : 0 < a) {n} (hn : n ∈ ring3) :
    Tendsto (fun t => f (tx t n)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := h.bound
  have lim := (wt_tendsto (b := b) ha).const_mul C
  rw [mul_zero] at lim
  exact squeeze_zero_norm (fun t => hC _ (ring_tx _ hn)) lim

lemma Symbol.flow [CompleteSpace F] {d} (h : Has a b f) (hr : RangePair a b d)
    (hp : p ∈ annulus) : FlowAt f p :=
  eventually_const.mp (Symbol.flows h hr) _ hp

lemma Symbol.bot (h : Has a b f) (hb : 0 < b) {n} (hn : n ∈ ring3) :
    Tendsto (fun t => f (tx t n)) atBot (𝓝 0) := by
  simpa only [Function.comp_def, flipTime, tx_zero, neg_neg, sp_tx] using
    (h.flip.top hb hn).comp tendsto_neg_atBot_atTop

end

lemma Symbol.limit {f : V 4 → F} (hf : Symbol a b 1 f) (ha : 1 < a) :
    EarlyZero f ∧ EarlyZero (fun p => p 0 • f p) := by
  refine ⟨fun n hn => hf.top (by linarith) (sky_ring hn), fun n hn => ?_⟩
  obtain ⟨C, _, bd⟩ := hf.bound
  have lim := (wt_tendsto (b := b - 1) (sub_pos.mpr ha)).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm ?_ lim
  intro t
  have e : wt (-1) (-1) t = 1 + |t| := by simp [wt]
  rw [norm_smul, tx_zero, Real.norm_eq_abs]
  refine (mul_le_mul (show |t| ≤ wt (-1) (-1) t from e.symm ▸ le_add_of_nonneg_left zero_le_one)
    (bd _ (ring_tx t (sky_ring hn))) (norm_nonneg _) wt_pos.le).trans ?_
  rw [tx_zero]
  rw [mul_left_comm, mul_comm (wt (-1) ..), wt_mul]
  exact le_rfl

/-! ## Estimate two inputs simultaneously, with improved estimate on their difference -/

section Duo

structure Duo (ε A : Hy ℝ) (f : Hy (Bool → V 4 → F)) (x : Hy (V 4)) : Prop where
  each : ∀ j : Bool, AllJetAt .base A (f j) x
  diff : AllJetAt .base (ε*A) (fun y => f true y - f false y) x

namespace Duo

variable {ε A B : Hy ℝ} {x : Hy (V 4)} {f g : Hy (Bool → V 4 → F)}

lemma both {h : Hy (V 4 → F)} (hh : AllJetAt .base A h x) : Duo ε A (fun _ => h) x where
  each _ := hh
  diff := by simp only [sub_self]; exact .zero

lemma const (c : F) : Duo ε 1 (fun _ _ => c) x := both (.const (Budget.bound_base.mpr (.const _)))

lemma mono (h : Duo ε A f x) (hb : A ≲ B) : Duo ε B f x where
  each j := (h.each j).mono (Budget.bound_base.mpr hb)
  diff := h.diff.mono (.mul .rfl (Budget.bound_base.mpr hb))

lemma congr (h : Duo ε A f x) (he : Ev (∀ j y, g j y = f j y)) : Duo ε A g x where
  each j := (h.each j).congr (he.mono fun h => .of_forall (h j))
  diff := h.diff.congr (he.mono fun h => .of_forall fun _ => by simp only [h])

lemma add (hf : Duo ε A f x) (hg : Duo ε A g x) : Duo ε A (fun j y => f j y + g j y) x where
  each j := (hf.each j).add (hg.each j)
  diff := (hf.diff.add hg.diff).congr (.of_forall (.of_forall fun _ => add_sub_add_comm ..))

lemma neg (h : Duo ε A f x) : Duo ε A (fun j y => -f j y) x where
  each j := (h.each j).neg
  diff := h.diff.neg.congr (.of_forall (.of_forall fun _ => (neg_sub' ..).symm))

lemma sub (hf : Duo ε A f x) (hg : Duo ε A g x) : Duo ε A (fun j y => f j y - g j y) x := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type*} [Fintype ι] {h : Hy (Bool → V 4 → ι → F)}
    (hh : ∀ i : ι, Duo ε A (fun j y => h j y i) x) :
    Duo ε A (fun j y => ∑ i, h j y i) x where
  each j := AllJetAt.sum (f := fun i y => h j y i) fun i _ => (hh i).each j
  diff := by
    simp only [← Finset.sum_sub_distrib]
    exact AllJetAt.sum (f := fun i y => h true y i - h false y i) fun i _ => (hh i).diff

lemma atIdx {ι : Type*} [Fintype ι] {h : Hy (Bool → V 4 → ι → F)}
    (hh : Duo ε A h x) (i : ι) : Duo ε A (fun j y => h j y i) x where
  each j := (hh.each j).apply i
  diff := hh.diff.apply i

lemma pi {ι : Type*} [Fintype ι] {h : Hy (Bool → V 4 → ι → F)}
    (hh : ∀ i : ι, Duo ε A (fun j y => h j y i) x) :
    Duo ε A h x where
  each j := .pi fun i => (hh i).each j
  diff := .pi fun i => (hh i).diff

lemma entry {n : ℕ} {h : Hy (Bool → V 4 → Mat n n)}
    (hh : Duo ε A h x) (i k : Fin n) : Duo ε A (fun j y => h j y i k) x := by
  change Duo ε A (fun j y => (h j y : Fin n → Fin n → ℝ)) x at hh
  exact (hh.atIdx i).atIdx k

lemma mat {n : ℕ} {h : Hy (Bool → V 4 → Mat n n)}
    (hh : ∀ i k : Fin n, Duo ε A (fun j y => h j y i k) x) :
    Duo ε A h x := by
  change Duo ε A (fun j y => (h j y : Fin n → Fin n → ℝ)) x
  exact .pi fun i => .pi fun k => hh i k

lemma bilin {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (Bool → V 4 → G)}
    (hf : Duo ε A f x) (hg : Duo ε B g x) : Duo ε (A*B) (fun j y => L (f j y) (g j y)) x where
  each j := (hf.each j).bilinear L (hg.each j)
  diff := by
    have h := (hf.diff.bilinear L (hg.each true)).mono (.of_ev_eq (.of_forall (mul_assoc ..)))
    refine (h.add (((hf.each false).bilinear L hg.diff).mono
      (.of_ev_eq (.of_forall (mul_left_comm ..))))).congr (.of_forall (.of_forall fun _ => ?_))
    dsimp only
    rw [map_sub, sub_apply, map_sub, sub_add_sub_cancel]

lemma smul {f : Hy (Bool → V 4 → ℝ)}
    (hf : Duo ε A f x) (hg : Duo ε B g x) : Duo ε (A*B) (fun j y => f j y • g j y) x :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

lemma left {f : Hy (Bool → V 4 → ℝ)}
    (hf : Duo ε 1 f x) (hg : Duo ε A g x) : Duo ε A (fun j y => f j y • g j y) x :=
  (hf.smul hg).mono (.of_ev_eq (.of_forall (one_mul _)))

lemma right {f : Hy (Bool → V 4 → ℝ)}
    (hf : Duo ε A f x) (hg : Duo ε 1 g x) : Duo ε A (fun j y => f j y • g j y) x :=
  (hf.smul hg).mono (.of_ev_eq (.of_forall (mul_one _)))

lemma half {f : Hy (Bool → V 4 → ℝ)} (h : Duo ε A f x) :
    Duo ε A (fun j y => f j y / 2) x := by
  simp only [div_eq_mul_inv]
  exact h.right (.const _)

lemma light {a b : ℝ} {t : Hy ℝ} (h : Duo ε (wt a b t) f x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Duo ε 1 f x :=
  h.mono (.of_le (.of_forall wt_pos.le) (.of_forall
    ((wt_mono ha hb _).trans (by simp [wt]))))

end Duo
end Duo

def Duet (a b : ℝ) (ε : Hy ℝ) (f : Hy (Bool → V 4 → F)) : Prop :=
  ∀ p : Hy (V 4), Ev (p ∈ annulus) →
    Duo ε (wt a b (p 0)) (fun j y => f j (window p y)) 0

namespace Duet
variable {ε : Hy ℝ} {f g : Hy (Bool → V 4 → F)}

lemma each (hf : Duet a b ε f) (j : Bool) : Symbol a b 1 (f j) := by
  intro p hp
  simp only [one_mul]
  exact (hf p hp).each j

lemma diff (hf : Duet a b ε f) : Symbol a b ε (fun y => f true y - f false y) :=
  fun p hp => (hf p hp).diff

lemma mk (h : ∀ j : Bool, Symbol a b 1 (f j))
    (hd : Symbol a b ε (fun y => f true y - f false y)) : Duet a b ε f := by
  intro p hp
  refine ⟨fun j => ?_, hd p hp⟩
  have hh := h j p hp
  simp only [one_mul] at hh
  exact hh

lemma mono {c d : ℝ} (hf : Duet a b ε f) (ha : c ≤ a) (hb : d ≤ b) :
    Duet c d ε f :=
  fun p hp => (hf p hp).mono (.of_le (.of_forall wt_pos.le) (.of_forall (wt_mono ha hb _)))

lemma local_congr (hf : Duet a b ε f)
    (he : ∀ p : Hy (V 4), Ev (p ∈ annulus) → ∀ j : Bool, Ev (g j =ᶠ[𝓝 p] f j)) :
    Duet a b ε g := by
  refine mk (fun j => (hf.each j).local_congr fun p hp => he p hp j) (hf.diff.local_congr ?_)
  intro p hp
  filter_upwards [he p hp true, he p hp false] with _ h₁ h₂ using h₁.sub h₂

lemma partials (hf : Duet a b ε f) (i : Fin 4) : Duet a b ε (fun j => pd i (f j)) := by
  have hi : 0 ≤ charge i := by unfold charge; split <;> simp
  refine mono (mk (fun j => (hf.each j).deriv i) ((hf.diff.deriv i).local_congr ?_))
    (le_add_of_nonneg_right hi) (le_add_of_nonneg_right hi)
  intro p hp
  filter_upwards [(hf.each true).diff hp, (hf.each false).diff hp] with _ h g
  filter_upwards [h, g] with _ h g using (pd_fun_sub h g).symm

lemma integrate [CompleteSpace F] (hf : Duet a b ε f) (h : RangePair a b d) :
    Duet (a-1) d ε (fun j => earlyIntegral (f j)) := by
  refine mk (fun j => (hf.each j).integrate h) ((hf.diff.integrate h).local_congr ?_)
  intro p hp
  filter_upwards [(hf.each true).flows_near h hp, (hf.each false).flows_near h hp] with _ h g
  filter_upwards [h, g] with y h g
  change -(∫ t in Ioi (0:ℝ), (f true ∘ line y) t) - (-(∫ t in Ioi (0:ℝ), (f false ∘ line y) t)) = _
  rw [← neg_sub', ← integral_sub h.integrable g.integrable]
  rfl

lemma dot [CompleteSpace F] (hf : Duet a b ε f) (h : RangePair a b d) :
    Duet a b ε (fun j => pd 0 (earlyIntegral (f j))) :=
  hf.local_congr fun _ hp j => ((hf.each j).flows_near h hp).mono fun h => h.mono fun _ d => d.time

lemma of_base (h : Symbol a b 1 (f false))
    (hd : Symbol a b ε (fun y => f true y - f false y))
    (he : ε ≲ 1) :
    Duet a b ε f := by
  refine mk ?_ hd
  intro j
  cases j
  · exact h
  · exact ((hd.scale he).add h).local_congr fun _ _ =>
      .of_forall (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma constant {f : Hy (V 4 → F)} (h : Symbol a b 1 f) : Duet a b ε (fun _ => f) := by
  intro p hp
  have hh := h p hp
  simp only [one_mul] at hh
  exact Duo.both hh

end Duet

end Symbols

variable {a b : ℝ} {ε : Hy ℝ}

/-! ## Symbol bookkeeping

We track a pair of inputs; require an improved bound (factor ε)
on the difference. At both ends use the following three weights.

* strong: early and late order a (decay) — news, differentiated shear;
* weak: early a−1, bounded at late — shear, mass and magnetic aspects;
* weaker: early a−2, growth at most linear at late —
  angular momentum aspect.

These are estimates in scaled jets. -/

lemma clipSp {p : Hy (V 4)} (hp : Ev (p ∈ annulus)) (i : Fin 3) :
    Duo ε 1 (fun _ y => sp (window p y) i) 0 := by
  have hv : ‖sp p‖ ≲[.base] 1 := by
    refine Budget.bound_base.mpr (bound_one_iff.mpr ⟨2, ?_⟩)
    filter_upwards [hp] with _ hp
    rw [abs_norm]
    exact (norm_le_rad _).trans hp.2.le
  apply Duo.both
  have hid : AllJetAt .base 1 (fun y : V 4 => y) 0 :=
    .id (by simp only [norm_zero]; exact .zero)
  refine (((AllJetAt.const hv).apply i).add (hid.apply i.succ)).congr ?_
  exact .of_forall (.of_forall fun _ => by simp [sp, window, step])

lemma clipQ {p : Hy (V 4)} (hp : Ev (p ∈ annulus)) (i j : Fin 3) :
    Duo ε 1 (fun _ y => q (window p y) i j) 0 := by
  simp only [q_apply]
  exact (Duo.const _).sub ((clipSp hp i).left (clipSp hp j))

lemma Duet.angle {f : Hy (Bool → V 4 → F)} (hf : Duet a b ε f) (i : Fin 3) :
    Duet a b ε (fun j => da i (f j)) := by
  intro p hp
  simp only [da_eq_sum]
  exact Duo.sum fun k => (clipQ hp k i).left (hf.partials k.succ p hp)

lemma Duet.diverge {σ : Hy (Bool → News)} (hs : Duet a b ε σ) :
    Duet a b ε (fun j => divT (σ j)) := by
  intro p hp
  exact Duo.pi fun i => Duo.sum fun k => (hs.angle k p hp).entry k i

structure Packet (a : ℝ) (ε : Hy ℝ) (f : Hy (Bool → News)) : Prop where
  rank : 3.9 ≤ a
  start : Duet a a ε f

variable {f : Hy (Bool → News)}

namespace Packet

variable (H : Packet a ε f)
include H

lemma pos : 0 ≤ a := le_trans (by norm_num) H.rank

lemma pos' : 0 ≤ a-1 := by linarith [H.rank]

lemma strong : RangePair a a 0 := ⟨le_trans (by norm_num) H.rank, .inl ⟨rfl, rfl⟩⟩

lemma weak : RangePair (a-1) 0 (-1) := ⟨by linarith [H.rank], .inr ⟨rfl, rfl⟩⟩

lemma source : Duet a a ε (fun j p => (-2 : ℝ)⁻¹ • f j p) :=
  fun p hp => (Duo.const _).left (H.start p hp)

lemma shear : Duet (a-1) 0 ε (fun j => dataS (f j)) := by
  simp only [dataS_eq]
  exact H.source.integrate H.strong

lemma dot : Duet a a ε (fun j => pd 0 (dataS (f j))) := by
  simp only [dataS_eq]
  exact H.source.dot H.strong

lemma radB_est : Duet a a ε (fun j => radB (dataS (f j))) :=
  fun p hp => (H.dot.diverge p hp).neg

lemma mag_est : Duet (a-1) 0 ε (fun j => mag (dataS (f j))) := by
  intro p hp
  have d := H.shear.diverge
  have ht := (H.dot p hp).light H.pos H.pos
  have half (i j : Fin 3) :=
    (((d.angle i p hp).atIdx j).add ((clipSp hp j).left ((d p hp).atIdx i))).neg
  refine Duo.mat fun i j => ?_
  unfold mag
  simp only [Matrix.of_apply]
  exact ((half i j).add (.sum fun k =>
    ((H.shear p hp).entry j k).right (ht.entry i k))).sub
    ((half j i).add (.sum fun k =>
    ((H.shear p hp).entry i k).right (ht.entry j k)))

lemma c_rhs : Duet a a ε (fun j => cDot (dataS (f j))) := by
  intro p hp
  have ht := (H.shear p hp).light H.pos' le_rfl
  unfold cDot
  exact (Duo.sum fun i => (H.radB_est.angle i p hp).atIdx i).neg.add
    (.sum fun i => .sum fun j => ((H.dot.partials 0 p hp).entry i j).right (ht.entry i j))

lemma c_est : Duet (a-1) 0 ε (fun j => dataC (f j)) := by
  simp only [dataC_eq]
  exact H.c_rhs.integrate H.strong

lemma b_rhs : Duet (a-1) 0 ε (fun j => bDot (dataS (f j)) (dataC (f j))) := by
  intro p hp
  have ht := (H.radB_est p hp).light H.pos H.pos
  refine Duo.pi fun i => ?_
  unfold bDot
  exact ((((H.c_est.angle i p hp).neg.sub ((H.mag_est.diverge p hp).atIdx i))).add
    ((Duo.const (4:ℝ)).left
      (.sum fun j => ((H.shear p hp).entry i j).right (ht.atIdx j)))).half

lemma b_est : Duet (a-1-1) (-1) ε (fun j => dataB (f j)) := by
  simp only [dataB_eq]
  exact H.b_rhs.integrate H.weak

end Packet

/-! ## The coefficient equations -/

lemma Packet.single {f : News} (hf : Smooth f) (hc : ∀ k, ∃ c, Control k a f c)
    (ha : 3.9 ≤ a) : Packet a 1 (fun _ => f) :=
  ⟨ha, Duet.constant (initial hf hc)⟩

end

variable {a b : ℝ} {ε : Hy ℝ} {f : Hy (Bool → News)}

open MeasureTheory in
public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.dataS_tx (f : News) (t : ℝ) (n : V 3) :
    dataS f (tx t n) = (2 : ℝ)⁻¹ • ∫ v in Ioi t, f (tx v n) := by
  rw [dataS_eq, earlyIntegral_tx, integral_smul, inv_neg, neg_smul, neg_neg]

open News.Power in
lemma preserve [FiniteDimensional ℝ F] {p : V 4} {u : V 4 → F}
    (hp : p ∈ cyl) (S : Submodule ℝ F) (h : ∀ x ∈ cyl, sp x = sp p → u x ∈ S) :
    earlyIntegral u p ∈ S := by
  rw [← tx_sp p, earlyIntegral_tx]
  refine S.neg_mem (integral_in _ _ fun t => h _ ?_ (sp_tx ..))
  change rad _ = _
  rw [sp_tx]
  exact hp

open News.Power in
public lemma Symbol.smooth_early {f : News} (h : Has a a f) (ha : 2 ≤ a) (hf : Smooth f) :
    Smooth (earlyIntegral f) := by
  have s := h.integrate (pair_eq ha)
  refine ⟨fun p hp => angular_at (s.cd (sub_annulus hp)) ?_, ?_, ?_⟩
  · exact preserve hp _ fun x hx e => e ▸ smooth_mem hf hx
  · intro p
    have e t : f (tx t (sp p)) = f (tx t (dir (sp p))) := by
      simpa using hf.degree (tx t (sp p))
    calc
      _ = earlyIntegral f (tx (p 0) (sp p)) := by rw [tx_sp]
      _ = _ := by simp only [earlyIntegral_tx, e]
  · intro t
    simp [earlyIntegral_tx, hf.zero]

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.HasDecay.shear_spec {f : News} (hf : HasDecay f) :
    Smooth (dataS f) ∧ Primitive (dataS f) f := by
  have H := Packet.single hf.1 hf.2 le_rfl
  have s := H.shear.each false
  refine ⟨?_, (s.limit (by norm_num)).1, ?_⟩
  · rw [dataS_eq]
    exact (H.source.each false).smooth_early H.strong.1 (hf.1.smul _)
  · intro p hp
    have fs := eventually_const.mp ((H.source.each false).flows H.strong)
    rw [dataS_eq, (fs p (sub_annulus hp)).time, smul_inv_smul₀ (by norm_num)]

lemma integrate [GAPI] {f : News} (hf : HasDecay f) :
    Angular (dataS f) ∧ Primitive (dataS f) f ∧
    (∀ p ∈ cyl, AspectsAt (dataS f) (dataC f) (dataB f) p) ∧
    CoeffDecay (dataS f) (dataC f) (dataB f) := by
  have H := Packet.single hf.1 hf.2 le_rfl
  have c := H.c_est.each false
  have b := H.b_est.each false
  have fc := eventually_const.mp ((H.c_rhs.each false).flows H.strong)
  have fb := eventually_const.mp ((H.b_rhs.each false).flows H.weak)
  have hs := hf.shear_spec.1.angular
  refine ⟨hs, hf.shear_spec.2, ?_, ?_⟩
  · intro p hp
    specialize fb p (sub_annulus hp)
    refine ⟨c.cd (sub_annulus hp), b.cd (sub_annulus hp), ?_, ?_, ?_⟩
    · let L : V 3 →ₗ[ℝ] ℝ := {
        toFun := fun v => sp p ⬝ᵥ v
        map_add' := dotProduct_add _
        map_smul' := fun _ _ => dotProduct_smul .. }
      rw [dataB_eq]
      refine preserve hp (LinearMap.ker L) (fun x hx he => ?_)
      change sp p ⬝ᵥ _ = _
      rw [← he]
      exact GAPI.bDot_tangent hx (eventually_nhdsWithin_of_forall hs) _
    · rw [dataC_eq]
      exact (fc p (sub_annulus hp)).time
    · rw [dataB_eq]
      exact fb.time
  · exact ⟨((H.radB_est.each false).limit (by norm_num)).2, (c.limit (by norm_num)).2,
      ((H.mag_est.each false).limit (by norm_num)).2, (b.limit (by norm_num)).2⟩

lemma cd_shift {T : SkyFrame} {σ : News} {p : V 4}
    (ht : SmoothAt T p) (hs : AngularAt σ p) :
    ContDiffAt ℝ ∞ (shift T σ) p := by
  have := hs.cd
  have := Proof.divT_cd hs.cd
  cases ht
  unfold shift
  smooth_at [cd_wedge]

lemma cd_goal {T : SkyFrame} {σ : News} {c : V 4 → ℝ} {b : V 4 → V 3} {p : V 4}
    (ht : SmoothAt T p) (hs : AngularAt σ p) (ha : AspectsAt σ c b p) :
    ContDiffAt ℝ ∞ (goalLV T σ c) p ∧ ContDiffAt ℝ ∞ (goalVA T σ c b) p := by
  have cB : ContDiffAt ℝ ∞ (radB σ) p := (Proof.divT_cd (hs.cd.pd 0 le_rfl)).neg
  have cm : ContDiffAt ℝ ∞ (mag σ) p := by
    have := hs.cd
    have := Proof.divT_cd hs.cd
    unfold mag
    sky_cd
  have := ha.cdC
  have := ha.cdB
  cases ht
  unfold goalLV goalVA
  constructor <;> smooth_at [cd_wedge, cd_q]

/-! ## Scaled estimates

Only the shear derivative term has full weight before accounting
for frame prices. Conjugate by the boost. A generator factor then
has one extra power for free (by `RoundSample.L`). Every other term
therefore also winds up full weight: early a, late 1.
-/

variable {T : SkyFrame} {p : Hy (V 4 → V 4)} {x : Hy (V 4)} {d : Hy ℝ}
variable (S : RoundSample T d p x)

lemma unitWt (t : ℝ) : wt 1 1 t = (1 + |t|)⁻¹ := by
  rw [wt, ite_self, Real.rpow_neg (by positivity), Real.rpow_one]

include S in
lemma unitStep : d ≐ wt 1 1 (p x 0) := by
  have h := S.size.mul (.rfl (x := ((1 + |p x 0|)⁻¹)))
  have e (t : ℝ) : (1+|t|) * (1+|t|)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  simpa only [unitWt, one_mul, mul_assoc, e, mul_one] using h

lemma powBound {u v : Hy ℝ} (h : u ≐ v)
    (hu : Ev (0 < u)) (hv : Ev (0 < v)) (r : ℝ) : u ^ r ≲ v ^ r :=
  Bound.of_big (Asymptotics.IsTheta.rpow
    (hu.mono fun h => h.le) (hv.mono fun h => h.le) ⟨h.1.big, h.2.big⟩).1

include S in
lemma reaches {r : ℝ} (ha : 1 ≤ a)
    (hr : d ≐ 1 ∨ r ≤ 1 ∨ (r ≤ a ∧ Ev (0 ≤ p x 0))) :
    wt a 1 (p x 0) ≲ d ^ r := by
  rcases hr with he | hr
  · have h : 1 ≲ d ^ r := by
      simpa only [Real.one_rpow] using powBound he.symm (.of_forall zero_lt_one) S.pos r
    refine Bound.trans (.of_le (.of_forall wt_pos.le) (.of_forall ?_)) h
    intro
    simpa [wt] using wt_mono (zero_le_one.trans ha) zero_le_one (p x 0)
  refine Bound.trans (.of_le (.of_forall wt_pos.le) ?_)
    (powBound (unitStep S).symm (.of_forall wt_pos) S.pos r)
  have e t : wt 1 1 t ^ r = wt r r t := by
    rw [unitWt, wt, ite_self, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  simp only [e]
  rcases hr with h | ⟨h,ht⟩
  · exact .of_forall (wt_mono (h.trans ha) h _)
  filter_upwards [ht] with _ ht
  simpa [wt,ht] using wt_mono h h (p x 0)

include S in
lemma step_sample (i : Fin 4) :
    AllJetAt .base (step (p x 0) i) (fun y => p y i - p x i) x := by
  suffices AllJetAt .base (step (p x 0) i) (fun y => p y i) x from
    this.sub (AllJetAt.const this.val)
  cases i using Fin.cases with
  | succ i =>
    simp only [step, ite_eq_right i.succ_ne_zero]
    exact S.ang.apply i
  | zero =>
    have hd : d⁻¹ ≲ step (p x 0) 0 := by
      simpa [step, unitWt] using (unitStep S).inv.1
    have h := S.time.const_smul (Budget.bound_base.mpr hd)
    simp only [mul_one] at h
    exact h.congr (S.pos.mono fun hd => .of_forall fun _ =>
      (inv_mul_cancel_left₀ hd.ne' _).symm)

include S in
lemma Duet.sample {g : Hy (Bool → V 4 → F)} (hg : Duet a b ε g) :
    Duo ε (wt a b (p x 0)) (fun j y => g j (p y)) x := by
  have h := hg (p x) (S.mem.mono fun hp => sub_annulus hp)
  exact ⟨fun j => plug (f := g j) (h.each j) (step_sample S),
    plug (f := fun p => g true p - g false p) h.diff (step_sample S)⟩

def wedgeLin : V 6 →L[ℝ] V 6 →L[ℝ] Mat 6 6 := by
  refine LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mk₂ ℝ wedge ?_ ?_ ?_ ?_))
  all_goals intros; tensor_linear unfolding [wedge,dyad]

lemma boost_wedge {d : ℝ} (hd : d ≠ 0) (u v : V 6) :
    boostAdj d (wedge u v) = wedge (boost d *ᵥ u) (boost d *ᵥ v) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have e (w : V 6) : boost d *ᵥ (boost d⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, ← boost_mul, mul_inv_cancel₀ hd, boost_one, Matrix.one_mulVec]
  rw [← e (Pi.single i 1), boostAdj_mulVec hd, wedge_mulVec, wedge_mulVec,
    pair_boost hd, pair_boost hd, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]

section Prices
open NP.Extensions

include S

lemma wings {u v : Hy (Bool → V 4 → V 6)} {A B C : Hy ℝ}
    (hu : Duo ε A (fun j y => boost d *ᵥ u j y) x)
    (hv : Duo ε B (fun j y => boost d *ᵥ v j y) x)
    (h : A * B ≲ C) :
    Duo ε C (fun j y => boostAdj d (wedge (u j y) (v j y))) x :=
  ((Duo.bilin wedgeLin hu hv).mono h).congr (S.pos.mono fun hd _ _ => boost_wedge hd.ne' _ _)

lemma xiWt : Duo ε 1 (fun _ y => boost d *ᵥ T.ξ (p y)) x := .both S.ξ

lemma eWt (i : Fin 3) : Duo ε 1 (fun _ y => boost d *ᵥ T.E i (p y)) x := .both (S.E i)

lemma lWt : Duo ε (wt 1 1 (p x 0)) (fun _ y => boost d *ᵥ T.L (p y)) x := by
  apply Duo.both
  have h := S.L.const_smul (Budget.bound_base.mpr (unitStep S).1)
  simp only [mul_one] at h
  exact h.congr (S.pos.mono fun hd => .of_forall fun _ => (smul_inv_smul₀ hd.ne' _).symm)

omit S in
lemma Duo.up {u : Hy (Bool → V 4 → ℝ)} {v : Hy (Bool → V 4 → F)} {t : Hy ℝ}
    (hu : Duo ε (wt (a-1) (b-1) t) u x)
    (hv : Duo ε (wt 1 1 t) v x) :
    Duo ε (wt a b t) (fun j y => u j y • v j y) x :=
  (hu.smul hv).mono (.of_ev_eq (.of_forall (by intro; rw [wt_mul, sub_add_cancel, sub_add_cancel])))

variable (H : Packet a ε f)
include H

omit S in
lemma rank_one : 1 ≤ a := le_trans (by norm_num) H.rank

lemma scaled_shift (i : Fin 3) :
    Duo ε (wt a 1 (p x 0))
      (fun j y => boostAdj d (shift T (dataS (f j)) (p y) i)) x := by
  simp only [shift, (lin_boostAdj _).map_sub, (lin_boostAdj _).map_fsum,
    (lin_boostAdj _).map_smul]
  have h := (H.dot.mono le_rfl (rank_one H)).sample S
  refine Duo.sub (Duo.sub (Duo.sum fun j => (h.entry i j).right ?_) (Duo.sum fun j => ?_)) ?_
  · exact wings S (xiWt S) (eWt S j) (.of_ev_eq (.of_forall (one_mul _)))
  · refine Duo.up ?_ (wings S (lWt S) (eWt S j) (.of_ev_eq (.of_forall (mul_one _))))
    rw [sub_self]
    exact (H.shear.sample S).entry i j
  · refine Duo.up ?_ (wings S (xiWt S) (lWt S) (.of_ev_eq (.of_forall (one_mul _))))
    rw [sub_self]
    exact (H.shear.diverge.sample S).atIdx i

lemma scaled_lv :
    Duo ε (wt a 1 (p x 0))
      (fun j y => boostAdj d (goalLV T (dataS (f j)) (dataC (f j)) (p y))) x := by
  unfold goalLV
  refine wings S (xiWt S) ?_ (.of_ev_eq (.of_forall (one_mul _)))
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
  have h := (H.radB_est.mono le_rfl (rank_one H)).sample S
  refine (Duo.sum fun j => (h.atIdx j).right (eWt S j)).add (Duo.up ?_ (lWt S))
  rw [sub_self]
  exact H.c_est.sample S

omit H in
lemma qWt (i j : Fin 3) : Duo ε 1 (fun _ y => q (p y) i j) x := by
  simp only [q_apply]
  exact (Duo.const _).sub ((Duo.both (S.ang.apply i)).left (.both (S.ang.apply j)))

lemma scaled_va (i : Fin 3) :
    Duo ε (wt a 1 (p x 0))
      (fun j y => d • boostAdj d (goalVA T (dataS (f j)) (dataC (f j)) (dataB (f j)) (p y) i)) x := by
  have hd : Duo ε (wt 1 1 (p x 0)) (fun _ _ => d) x :=
    .both (.const (Budget.bound_base.mpr ((unitStep S).1.abs)))
  refine (hd.smul (B := wt (a-1) 0 (p x 0)) ?_).mono
    (.of_ev_eq (.of_forall (by intro; rw [wt_mul, add_sub_cancel, add_zero])))
  unfold goalVA
  refine wings S (xiWt S) ?_ (.of_ev_eq (.of_forall (one_mul _)))
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine (Duo.sum fun j => ?_).add (Duo.up ?_ (lWt S))
  · have h := (H.c_est.sample S).right (qWt S i j)
    exact (h.sub ((H.mag_est.sample S).entry i j)).half.right (eWt S j)
  · rw [zero_sub]
    exact (H.b_est.sample S).atIdx i

end Prices

include S

lemma estimates {f : News} (hf : Smooth f) (hc : ∀ k, ∃ c, Control k a f c)
    (ha : 3.9 ≤ a) {r : ℝ} (hr : d ≐ 1 ∨ r ≤ 1 ∨ (r ≤ a ∧ Ev (0 ≤ p x 0))) :
    InputEst T f d p x (d ^ r) := by
  have H := Packet.single hf hc ha
  have h := reaches S (rank_one H) hr
  exact ⟨fun i => ((scaled_shift S H i).mono h).each false,
    ((scaled_lv S H).mono h).each false, fun i => ((scaled_va S H i).mono h).each false⟩

lemma difference {g : Hy News} {f : News} {r : ℝ}
    (hf : HasDecay f) (hg : Ev (Schwartz g))
    (he : ε ≲ 1) (hc : ∀ k : ℕ, Ev (Control k 3.9 (g - f) ε))
    (hr : d ≐ 1 ∨ r ≤ 1 ∨ (r ≤ 3.9 ∧ Ev (0 ≤ p x 0))) :
    InputDiff T g f d p x (ε * d ^ r) := by
  have H : Packet 3.9 ε (fun j => if j then g else f) :=
    ⟨le_rfl, .of_base (initial hf.1 hf.2) (initial_diff hf.1 hg hc) he⟩
  have h := reaches S (rank_one H) hr
  exact ⟨fun i => ((scaled_shift S H i).mono h).diff,
    ((scaled_lv S H).mono h).diff, fun i => ((scaled_va S H i).mono h).diff⟩

end Flux
end

public theorem integral_provider [GAPI] : IntegralAPI where
  integrate := Flux.integrate
  cd_shift := Flux.cd_shift
  cd_goal := Flux.cd_goal
  estimates hf hs := Flux.estimates hs hf.1 hf.2 le_rfl
  rapid hf hs ht r := Flux.estimates hs hf.toSmooth (fun k => hf.rapid k _)
    (le_max_left _ r) (.inr (.inr ⟨le_max_right .., ht⟩))
  difference hf hg _ he hc hs := Flux.difference hs hf hg he hc

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.G.integral_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G
