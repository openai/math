module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE.Layer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Preparation for incoming radiation: estimates for rapid transport

In clock coordinates each indicial correction on the cone solves a linear
transport system. We need a solution vanishing to all orders at the early
end; here we establish weighted estimates on such solutions. The stability
condition only concerns the **ends** of the cone, and allows triangular
limiting systems.

The main argument is scalar. If the bound fails, it still fails with some
extra weight factor growing very fast on finite intervals. Consider
maxima of each component relative to that increased weight, on one
generator up to the failure point. Among components whose maxima have
largest order, choose one with highest grade (then largest maximum in
that grade). At its maximum the logarithmic derivative of the component
would have to be at least that of the weight. Passing to shadows at
this point gives a contradiction: either it's a finite time, or it's one
of the ends where we apply the stability condition.

Then we construct rapid solutions using the estimate with a sufficiently
large weight exponent on the early end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE.Transport

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Ultra.Grow

open _root_.Set _root_.Filter Ultra Clock
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {ι : Type} [Fintype ι]

abbrev Op (ι : Type) [Fintype ι] := (ι → ℝ) →L[ℝ] (ι → ℝ)

structure Flow (A : V 4 → Op ι) (g f : V 4 → ι → ℝ) : Prop where
  coeff : ∀ c ∈ cyl, Sm A c
  source : ∀ c ∈ cyl, Sm g c
  fast : Fast f
  ode : ∀ c ∈ cyl, pd 0 f =ᶠ[𝓝 c] fun y => A y (f y) + g y

def Solves (A : V 4 → Op ι) (g f : V 4 → ι → ℝ) : Prop :=
  Flow (A ∘ toCyl) (g ∘ toCyl) f

/-- Condition on a limiting coefficient matrix at an end, for a
given weight rate. Only tests vectors supported up to a given grade;
stabilizes the system from higher grades to lower. -/
def Damped (r : ι → ℕ) (a : ℝ) (L : Op ι) : Prop :=
  ∀ (v : ι → ℝ) (i : ι), v i = 1 → (∀ j, r j = r i → |v j| ≤ 1) →
    (∀ j, r i < r j → v j = 0) → L v i < a

def Reached (P : Hy ℝ → Prop) (c : Hy (V 4)) : Prop :=
  Ev (c ∈ cyl) ∧ P (c 0)

/-- Conditions on the coefficient, through a specified time range. -/
structure Safe (A : Hy (V 4 → Op ι)) (P : Hy ℝ → Prop) (r : ι → ℕ) (a b : ℝ) : Prop where
  past {s t : Hy ℝ} : Ev (s ≤ t) → P t → P s
  cost (c : Hy (V 4)) : Reached P c → Cost 1 A c
  early (c : Hy (V 4)) : Reached P c → Near atBot (c 0) →
    ∀ L, Near (𝓝 L) (A c) → Damped r a L
  late (c : Hy (V 4)) : Reached P c → Near atTop (c 0) →
    ∀ L, Near (𝓝 L) (A c) → Damped r (-b) L

variable {r : ι → ℕ} {a b : ℝ} {P : Hy ℝ → Prop}

/-! ### The weight -/

def speed (a b τ : ℝ) : ℝ :=
  a * (1 - τ / topTime) - b * (τ / topTime)

def gauge (a b k s : ℝ) : ℝ :=
  weight a b s * Real.exp (k * tick s)

lemma speed_zero : speed a b 0 = a := by simp [speed]

lemma speed_top : speed a b topTime = -b := by simp [speed, top_pos.ne']

lemma speed_near {τ : Hy ℝ} {t : ℝ} (a b : ℝ) (ht : Near (𝓝 t) τ) :
    Near (𝓝 (speed a b t)) (speed a b τ) :=
  ht.map_nhds (by unfold speed; fun_prop)

lemma gauge_pos (a b k s : ℝ) : 0 < gauge a b k s :=
  mul_pos (weight_pos ..) (Real.exp_pos _)

lemma gauge_der (a b k s : ℝ) :
    HasDerivAt (gauge a b k)
      (gauge a b k s * (speed a b (tick s) + k * mesh s)) s := by
  refine ((d_weight a b s).mul ((d_tick s).const_mul k).exp).congr_deriv ?_
  dsimp only [speed, gauge]
  ring

lemma gauge_ne (a b : ℝ) (k s : Hy ℝ) : Ev (gauge a b k s ≠ 0) :=
  .of_forall (gauge_pos ..).ne'

lemma gauge_dom {k : Hy ℝ} (a b : ℝ) (hk : Ev (0 ≤ k)) (s : Hy ℝ) :
    weight a b s ≲ gauge a b k s :=
  .of_le (.of_forall (weight_pos ..).le) (hk.mono fun hk =>
    le_mul_of_one_le_right (weight_pos ..).le (Real.one_le_exp (mul_nonneg hk (tick_pos _).le)))

lemma enlarge {x s ε : Hy ℝ} (hx : ε * weight a b s ≺ x) :
    ∃ k : Hy ℝ, Near atTop k ∧ ε ≺ x / gauge a b k s := by
  have h (n : ℕ) : ε ≺ x / gauge a b n s := by
    have he : Real.exp (n * tick s) ≲ 1 :=
      bound_one_iff.mpr ⟨Real.exp (n * topTime), .of_forall
        ((abs_of_pos (Real.exp_pos _)).le.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (tick_lt _).le (Nat.cast_nonneg _))))⟩
    have hw : gauge a b n s ≲ weight a b s := by
      simpa only [mul_one] using! (Bound.refl (weight a b s)).mul he
    ugrow [hw, hx, gauge_ne a b n s]
  obtain ⟨n, hn, he⟩ := overspill (fun n => ¬ |x / gauge a b n s| ≤ n * |ε|)
    (fun n => ev_not.mpr fun h' => h n (.of_at n h'))
  have hk : Near (atTop (α := ℝ)) (Nat.cast n) := hn.map tendsto_natCast_atTop_atTop
  refine ⟨_, hk, ?_⟩
  rintro ⟨C, -, hC⟩
  refine ev_const.mp ?_
  filter_upwards [he, hC, near_atTop.mp hk C] with _ he hC hle
  exact he (hC.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)))

lemma pow_small {s : Hy ℝ} (hs : Near atBot s) {n : ℕ} (ha : a < n) :
    mesh s ^ n ≺ weight a b s := by
  have hn := (near_zero_iff.mpr (mesh_early hs)).map_nhds
    (Real.continuousAt_rpow_const _ (n - a) (.inr (sub_pos.mpr ha).le))
  rw [Real.zero_rpow (sub_pos.mpr ha).ne'] at hn
  have hm : mesh s ^ n ≲ mesh s ^ (n - a) * mesh s ^ a :=
    .of_ev_eq (.of_forall (by intro; rw [← Real.rpow_add (mesh_pos _), sub_add_cancel, Real.rpow_natCast]))
  ugrow [hm, near_zero_iff.mp hn, weight_early a b hs,
    show Ev (weight a b s ≠ 0) from .of_forall (weight_pos ..).ne']

/-! ### Maximum components -/

lemma max_abs {f : ℝ → ℝ} (h : Continuous f) (hl : Tendsto f atBot (𝓝 0)) (s : ℝ) :
    ∃ t ≤ s, ∀ u ≤ s, |f u| ≤ |f t| := by
  by_cases hz : ∀ u ≤ s, f u = 0
  · exact ⟨s, le_rfl, fun u hu => by rw [hz u hu, abs_zero]; exact abs_nonneg _⟩
  push Not at hz
  obtain ⟨y, hy, hn⟩ := hz
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hl.abs.eventually
    (gt_mem_nhds (show |(0 : ℝ)| < |f y| by simpa using hn)))
  have hya : a ≤ y := le_of_not_gt fun h' => lt_irrefl _ (ha y h'.le)
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a s).Nonempty from ⟨y, hya, hy⟩) h.abs.continuousOn
  refine ⟨t, ht.2, fun u hu => ?_⟩
  rcases le_total u a with h' | h'
  · exact le_trans (le_of_lt (ha u h')) (hm ⟨hya, hy⟩)
  · exact hm ⟨h', hu⟩

lemma max_der_nonneg {f : ℝ → ℝ} {t x : ℝ} (hf : HasDerivAt f x t)
    (hm : ∀ u ≤ t, f u ≤ f t) : 0 ≤ x := by
  apply ge_of_tendsto hf.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt hu))
    (sub_nonpos.mpr (hm _ (add_le_of_nonpos_right (le_of_lt hu))))

lemma max_ratio {f g : ℝ → ℝ} {t x y : ℝ} (hf : HasDerivAt f x t)
    (hg : HasDerivAt g (g t * y) t) (hp : ∀ u, 0 < g u) (hn : f t ≠ 0)
    (hm : ∀ u ≤ t, |f u / g u| ≤ |f t / g t|) : y ≤ x / f t := by
  rw [← mul_div_cancel_left₀ y (hp t).ne', ← sub_nonneg]
  refine max_der_nonneg ((hf.div_const _).sub (hg.div_const _)) ?_
  intro u hu
  dsimp only [Pi.sub_apply]
  rw [div_self hn, div_self (hp t).ne', sub_self, sub_nonpos]
  apply (le_abs_self _).trans
  rw [abs_div, div_le_div_iff₀ (abs_pos.mpr hn) (hp _), mul_comm (g u)]
  have he := hm u hu
  rwa [abs_div, abs_div, abs_of_pos (hp _), abs_of_pos (hp _),
    div_le_div_iff₀ (hp _) (hp _)] at he

def score (f : V 4 → ι → ℝ) (a b k : ℝ) (c : V 4) (i : ι) : ℝ :=
  f c i / gauge a b k (c 0)

/-- Order on a single generator. -/
def Past (c d : V 4) : Prop := c 0 ≤ d 0 ∧ sp c = sp d

lemma Past.refl (c : V 4) : Past c c := ⟨le_rfl, rfl⟩

lemma Past.trans {c d e} (h : Past c d) (j : Past d e) : Past c e :=
  ⟨h.1.trans j.1, h.2.trans j.2⟩

lemma Past.mem {c d} (h : Past c d) (hd : d ∈ cyl) : c ∈ cyl := by
  rwa [mem_cyl, h.2]

section
variable {f : V 4 → ι → ℝ} {c : V 4}

lemma score_max (a b : ℝ) {k : ℝ} (hf : Fast f) (hc : c ∈ cyl) (hk : 0 ≤ k) (i : ι) :
    ∃ d, Past d c ∧ ∀ y, Past y c → |score f a b k y i| ≤ |score f a b k d i| := by
  let F := fun t => f (tx t (sp c)) i / gauge a b k t
  have hm (t : ℝ) : tx t (sp c) ∈ cyl := tx_mem_cyl.mpr hc
  have hcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_tx_left ((hf.sm _ (hm t)).apply i).diff).continuousAt.div
        (gauge_der ..).continuousAt (gauge_pos ..).ne'
  have hl : Tendsto F atBot (𝓝 0) := by
    refine tendsto_iff_near.mpr fun t ht => near_zero_iff.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_gt a
    have hv : f (tx t (sp c)) i ≺ gauge a b k t :=
      (((hf.decay _ (.of_forall (hm _)) ht n).apply i).val'.trans_strict
        (pow_small (b := b) ht hn)).trans_bound (gauge_dom a b (.of_forall hk) t)
    unfold F
    ugrow [hv]
  obtain ⟨t, ht, hmax⟩ := max_abs hcont hl (c 0)
  refine ⟨tx t (sp c), ⟨ht, sp_tx ..⟩, fun y hy => ?_⟩
  have he := hmax (y 0) hy.1
  have hz : tx (y 0) (sp c) = y := by rw [← hy.2, tx_sp]
  unfold F at he
  rw [hz] at he
  exact he

lemma score_ineq {A : V 4 → Op ι} {g : V 4 → ι → ℝ} {k : ℝ} {i : ι}
    (h : Flow A g f) (hc : c ∈ cyl) (hn : f c i ≠ 0)
    (hm : ∀ y, Past y c → |score f a b k y i| ≤ |score f a b k c i|) :
    speed a b (tick (c 0)) + k * size c ≤ A c ((f c i)⁻¹ • f c) i + g c i / f c i := by
  have hder : HasDerivAt (fun t => f (tx t (sp c)) i) (A c (f c) i + g c i) (c 0) := by
    have he := hasDerivAt_tx_left (f := f) (t := c 0) (x := sp c)
      (by rw [tx_sp]; exact (h.fast.sm c hc).diff)
    rw [tx_sp, (h.ode c hc).self_of_nhds] at he
    exact hasDerivAt_pi.mp he i
  have he := max_ratio hder (gauge_der a b k _) (gauge_pos _ _ _)
    (by rw [tx_sp]; exact hn) (fun u hu => by
      rw [tx_sp]
      exact hm (tx u (sp c)) ⟨hu, sp_tx ..⟩)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, ← add_div]
  rw [tx_sp] at he
  exact he

end

structure Leading (r : ι → ℕ) (u : Hy (ι → ℝ)) (i : ι) : Prop where
  dom : ∀ j, u j ≲ u i
  same : ∀ j, r j = r i → Ev (|u j| ≤ |u i|)
  higher : ∀ j, r i < r j → u j ≺ u i

omit [Fintype ι] in
lemma Leading.mono {u v : Hy (ι → ℝ)} {i : ι} (h : Leading r u i)
    (he : ∀ j, Ev (|v j| ≤ |u j|)) (heq : Ev (u i = v i)) : Leading r v i where
  dom j := (Bound.of_abs_le (he j)).trans ((h.dom j).trans (.of_ev_eq heq))
  same j hj := by
    filter_upwards [he j, h.same j hj, heq] with _ he h heq using he.trans (heq ▸ h)
  higher j hj := (Bound.of_abs_le (he j)).trans_strict ((h.higher j hj).trans_bound (.of_ev_eq heq))

lemma abs_max (S : Finset ι) (hs : S.Nonempty) (u : Hy (ι → ℝ)) :
    ∃ i ∈ S, ∀ j ∈ S, Ev (|u j| ≤ |u i|) := by
  by_contra! hn
  have he : Ev (∀ i, ¬ (i ∈ S ∧ ∀ j ∈ S, |u j| ≤ |u i|)) := by
    rw [ev_all_finite]
    intro i
    rw [ev_not, ev_and, ev_const]
    rintro ⟨hi, h⟩
    obtain ⟨j, hj, hn⟩ := hn i hi
    exact hn (h.mono fun h => h j hj)
  obtain ⟨_, h⟩ := he.exists_point
  exact (S.exists_max_image (fun i => |u i|) hs).elim fun i => h i

lemma leading [Nonempty ι] (r : ι → ℕ) (u : Hy (ι → ℝ)) :
    ∃ i, Leading r u i := by
  classical
  obtain ⟨k, _, hk⟩ := abs_max Finset.univ Finset.univ_nonempty u
  have hdom (j) : u j ≲ u k := .of_abs_le (hk j (Finset.mem_univ _))
  let S := Finset.univ.filter fun j => u k ≲ u j
  have hs (j) : j ∈ S ↔ u k ≲ u j := by simp [S]
  obtain ⟨l, hl, hm⟩ := S.exists_max_image r ⟨k, (hs k).mpr .rfl⟩
  let T := Finset.univ.filter fun j => r j = r l
  have ht (j) : j ∈ T ↔ r j = r l := by simp [T]
  obtain ⟨i, hi, h⟩ := abs_max T ⟨l, (ht l).mpr rfl⟩ u
  have hki := ((hs l).mp hl).trans (.of_abs_le (h l ((ht l).mpr rfl)))
  rw [ht] at hi
  exact ⟨i, fun j => (hdom j).trans hki, fun j hj => h j ((ht j).mpr (hj.trans hi)),
    fun j hj hg => hj.not_ge (hi.symm ▸ hm j ((hs j).mpr (hki.trans hg)))⟩

omit [Fintype ι] in
lemma Leading.of_div {u : Hy (ι → ℝ)} {z : Hy ℝ} {i : ι} (hz : Ev (z ≠ 0))
    (h : Leading r (fun j => u j / z) i) : Leading r u i where
  dom j := by
    have h' := h.dom j
    ugrow [h', hz]
  same j hj := by
    filter_upwards [hz, h.same j hj] with _ hz he
    rwa [abs_div, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr hz)] at he
  higher j hj := by
    have h' := h.higher j hj
    ugrow [h', hz]

lemma Leading.shadow {u : Hy (ι → ℝ)} {i : ι} (h : Leading r u i) (hn : Ev (u i ≠ 0)) :
    ∃ v, Near (𝓝 v) ((u i)⁻¹ • u) ∧ v i = 1 ∧
      (∀ j, r j = r i → |v j| ≤ 1) ∧ (∀ j, r i < r j → v j = 0) := by
  have hb (j) : (u i)⁻¹ * u j ≲ 1 := by ugrow [h.dom j]
  choose v hv using fun j => (hb j).shadowOne
  refine ⟨v, near_pi.mpr hv, (hv i).eq_of_const (hn.mono inv_mul_cancel₀), ?_, ?_⟩
  · intro j hj
    refine ((hv j).map_nhds continuousAt_id.abs).le (.const 1) ?_
    filter_upwards [hn, h.same j hj] with _ hn he
    rwa [← div_eq_inv_mul, id_eq, abs_div, div_le_one (abs_pos.mpr hn)]
  · exact fun j hj => (hv j).unique (near_zero_iff.mpr (by ugrow [h.higher j hj]))

variable {A : Hy (V 4 → Op ι)} {g f : Hy (V 4 → ι → ℝ)}
  {ε k : Hy ℝ} {c : Hy (V 4)}

lemma peak (r : ι → ℕ) (hf : Ev (Fast f)) (hc : Ev (c ∈ cyl)) (hk : Ev (0 ≤ k))
    (l : ι) (hfail : ε ≺ score f a b k c l) :
    ∃ (d : Hy (V 4)) (i : ι), Ev (Past d c) ∧
      Ev (∀ y, Past y d → |score f a b k y i| ≤ |score f a b k d i|) ∧
      Leading r (f d) i ∧ ε * weight a b (d 0) ≺ f d i := by
  have he : Ev (∃ t : ι → V 4, ∀ j, Past (t j) c ∧
      ∀ y, Past y c → |score f a b k y j| ≤ |score f a b k (t j) j|) := by
    filter_upwards [hf, hc, hk] with _ hf hc hk
    exact Classical.axiomOfChoice (score_max a b hf hc hk)
  obtain ⟨t, ht⟩ := ev_exists.mp he
  let u : Hy (ι → ℝ) := fun j => score f a b k (t j) j
  let : Nonempty ι := ⟨l⟩
  obtain ⟨i, hi⟩ := leading r u
  refine ⟨t i, i, (ht.all i).left, ?_, ?_, ?_⟩
  · exact (ht.all i).mono fun h y hy => h.2 y (hy.trans h.1)
  · exact Leading.of_div (gauge_ne a b k (t i 0))
      (hi.mono (fun j => ht.mono fun h => (h j).2 _ (h i).1) (.of_forall rfl))
  · have hl : ε ≺ u l := hfail.trans_bound (.of_abs_le
      ((ht.all l).mono fun h => h.2 c (.refl _)))
    have hi : ε ≺ f (t i) i / gauge a b k (t i 0) := hl.trans_bound (hi.dom l)
    ugrow [hi, gauge_dom a b hk (t i 0)]

lemma rate_obstruction {s y : Hy ℝ} {x : ℝ} (hk : Near atTop k) (hy : Near (𝓝 x) y)
    (he : Near atBot s → x < a) (hl : Near atTop s → x < -b)
    (hi : Ev (speed a b (tick s) + k * mesh s ≤ y)) : False := by
  have hs : Ev (speed a b (tick s) ≤ y) := by
    filter_upwards [hi, near_atTop.mp hk 0] with _ hi hk using
      (le_add_of_nonneg_right (mul_nonneg hk (mesh_pos _).le)).trans hi
  rcases time_cases s with ht | ht | ⟨t, ht⟩
  · apply (he ht).not_ge
    simpa only [speed_zero] using (speed_near a b (ht.map tick_bot)).le hy hs
  · apply (hl ht).not_ge
    simpa only [speed_top] using (speed_near a b (ht.map tick_top)).le hy hs
  · obtain ⟨C, hC⟩ := exists_gt ((x - speed a b (tick t)) / mesh t)
    apply hC.not_ge
    rw [le_div_iff₀ (mesh_pos _), le_sub_iff_add_le']
    have ht' := speed_near a b (ht.map_nhds (d_tick t).continuousAt)
    have hm := ht.map_nhds (d_mesh t).continuousAt
    refine (ht'.add ((Near.const C).mul hm)).le hy ?_
    filter_upwards [near_atTop.mp hk C, hi] with _ hk hi using
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (mesh_pos _).le)).trans hi

/-! ### The estimate and higher derivatives -/

namespace Safe
variable (h : Safe A P r a b)
include h

lemma component (hf : Ev (Flow A g f))
    (hg : ∀ d : Hy (V 4), Reached P d → ∀ i, g d i ≲ ε * weight a b (d 0))
    (hc : Reached P c) (l : ι) : f c l ≲ ε * weight a b (c 0) := by
  by_contra hfail
  obtain ⟨k, hk, he⟩ := enlarge hfail
  obtain ⟨d, i, hp, hm, hi, hbig⟩ := peak r (a := a) (b := b)
    (hf.mono fun hf => hf.fast) hc.1 (near_atTop.mp hk 0) l he
  have hd : Reached P d := ⟨hc.1.mp (hp.mono fun h => h.mem),
    h.past (hp.mono fun h => h.1) hc.2⟩
  obtain ⟨L, hL⟩ := (h.cost d hd).shadow
  obtain ⟨v, hv, hv₁, hvs, hvh⟩ := hi.shadow hbig.nz
  have hg' : Near (𝓝 0) (g d i / f d i) :=
    near_zero_iff.mpr (by ugrow [hg d hd i, hbig])
  have hn := ((hL.clm_apply hv).apply i).add hg'
  rw [add_zero] at hn
  refine rate_obstruction hk hn
    (fun ht => h.early d hd ht L hL v i hv₁ hvs hvh)
    (fun ht => h.late d hd ht L hL v i hv₁ hvs hvh) ?_
  filter_upwards [hf, hd.1, hm, hbig.nz] with _ hf hd hm hn using score_ineq hf hd hn hm

end Safe

open ContinuousLinearMap in
def columns : (ι → E) →L[ℝ] (ι → ℝ) →L[ℝ] E :=
  ∑ i, (smulRightL ℝ _ E (ContinuousLinearMap.proj i)).comp (.proj i)

lemma columns_apply (t : ι → E) (v : ι → ℝ) : columns t v = ∑ i, v i • t i := by
  simp [columns]

lemma columns_of [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] E) :
    columns (fun i => L (Pi.single i 1)) = L := by
  apply ContinuousLinearMap.ext
  intro v
  rw [columns_apply]
  exact (clm_apply_eq_sum ..).symm

lemma columns_single [DecidableEq ι] (t : ι → E) (i : ι) :
    columns t (Pi.single i 1) = t i := by
  simp [columns_apply, Pi.single_apply, ite_smul]

lemma Flow.derivative {A : V 4 → Op ι} {g f : V 4 → ι → ℝ}
    (h : Flow A g f) (j) :
    Flow A (fun y => pd j A y (f y) + pd j g y) (pd j f) where
  coeff := h.coeff
  source c hc := (((h.coeff c hc).pd j).clm (h.fast.sm c hc)).add ((h.source c hc).pd j)
  fast := ⟨fun c hc => (h.fast.sm c hc).pd j, fun c hc ht n => (h.fast.decay c hc ht n).pd j⟩
  ode c hc := by
    filter_upwards [(h.fast.sm c hc).eventually, (h.coeff c hc).eventually, (h.source c hc).eventually,
      (h.ode c hc).eventuallyEq_nhds] with _ hf ha hg he
    rw [pd_comm (hf.cd.of_le (by decide)), he.pd_eq]
    rw [pd_fun_add (ha.clm hf).diff hg.diff, pd_clm_apply ha.diff hf.diff, add_assoc, add_left_comm]

lemma jet_step {u : Hy (V 4 → E)} {w : Hy ℝ} {n : ℕ}
    (hs : Ev (Sm u c)) (h : JetAt .base n w u c)
    (hj : ∀ j : Fin 4, JetAt .base n w (pd j u) c) :
    JetAt .base (n + 1) w u c := by
  have hc : JetAt .base n w (fun y j => pd j u y) c := .pi hj
  refine (hc.map columns).of_hasFDerivAt h.val ?_
  filter_upwards [hs] with _ hs
  filter_upwards [hs.eventually] with _ hs
  unfold pd
  rw [columns_of]
  exact hs.diff.hasFDerivAt

lemma flow_sm (hf : Ev (Flow A g f)) (hc : Ev (c ∈ cyl)) : Ev (Sm f c) :=
  hc.mp (hf.mono fun h => h.fast.sm _)

namespace Safe

variable (h : Safe A P r a b)
include h

lemma jet (hf : Ev (Flow A g f)) (n : ℕ)
    (hg : ∀ d : Hy (V 4), Reached P d → JetAt .base n (ε * weight a b (d 0)) g d)
    (hc : Reached P c) :
    JetAt .base n (ε * weight a b (c 0)) f c := by
  induction n generalizing f g c with
  | zero =>
    apply JetAt.pi
    intro i
    refine JetAt.of_order_zero ((flow_sm hf hc.1).mono fun hs =>
      (hs.apply i).cd.of_le (by decide)) (Budget.bound_base.mpr (h.component hf ?_ hc i).abs)
    exact fun d hd j => (abs_same _).2.trans (Budget.bound_base.mp ((hg d hd).apply j).val)
  | succ n ih =>
    have h0 := fun {d : Hy (V 4)} => ih hf (fun e he =>
      (hg e he).of_le (.of_forall n.le_succ)) (c := d)
    refine jet_step (flow_sm hf hc.1) (h0 hc) fun j => ih (hf.mono (fun h => h.derivative j)) ?_ hc
    intro d hd
    refine JetAt.add ?_ ((hg d hd).pd j)
    simpa only [one_mul] using (((h.cost d hd).pd j).jet n).clm_apply (h0 hd) (.const _)

lemma estimate (hf : Ev (Flow A g f))
    (hg : ∀ d : Hy (V 4), Reached P d → Cost (ε * weight a b (d 0)) g d)
    (hc : Reached P c) :
    Cost (ε * weight a b (c 0)) f c :=
  ⟨flow_sm hf hc.1, fun n => h.jet hf n (fun d hd => (hg d hd).jet n) hc⟩

end Safe

lemma project_cost {g : Hy (V 4 → E)} {w : Hy ℝ} (hc : Ev (c ∈ cyl))
    (hg : Cost w g c) : Cost w (g ∘ toCyl) c :=
  (hg.point (hc.mono (fun hc => (toCyl_eq hc).symm))).comp_center
    (cost_toCyl zero_lt_one (hc.mono (fun h => cyl_subset_tube le_rfl h)))

lemma Safe.project (h : Safe A P r a b) : Safe (A ∘ toCyl) P r a b where
  past := h.past
  cost c hc := project_cost hc.1 (h.cost c hc)
  early c hc ht L hL := h.early c hc ht L (hL.congr (hc.1.mono (fun hc => congrArg A (toCyl_eq hc))))
  late c hc ht L hL := h.late c hc ht L (hL.congr (hc.1.mono (fun hc => congrArg A (toCyl_eq hc))))

/-- Uniform weighted estimate for rapid solutions. -/
lemma Safe.cost_solution (h : Safe A P r a b) (hf : Ev (Solves A g f))
    (hg : ∀ d : Hy (V 4), Reached P d → Cost (ε * weight a b (d 0)) g d)
    (hc : Reached P c) :
    Cost (ε * weight a b (c 0)) f c :=
  h.project.estimate hf (fun d hd => project_cost hd.1 (hg d hd)) hc

namespace Solves
variable {A : V 4 → Op ι} {g f : V 4 → ι → ℝ} {c : V 4}

lemma rapid (h : Solves A g f) : Fast f := h.fast

lemma equation (h : Solves A g f) (hc : c ∈ cyl) : pd 0 f c = A c (f c) + g c := by
  simpa only [Function.comp_apply, toCyl_eq hc] using (h.ode c hc).self_of_nhds

end Solves

end

/-! ### Ordinary IVP -/

lemma axis_ev {c : V 4} (hc : sp c ≠ 0) : ∀ᶠ y in 𝓝 c, sp y ≠ 0 :=
  continuous_sp.continuousAt.eventually_ne hc

lemma project_sm {g : V 4 → E} (hg : ∀ c ∈ cyl, Sm g c) {c : V 4} (hc : sp c ≠ 0) :
    Sm (g ∘ toCyl) c :=
  (hg _ (toCyl_mem hc)).comp (sm_toCyl hc)

lemma ivp [CompleteSpace E] {A : V 4 → E →L[ℝ] E} {g : V 4 → E} {s : ℝ}
    (hA : ∀ c, sp c ≠ 0 → Sm A c) (hg : ∀ c, sp c ≠ 0 → Sm g c)
    (hz : ∀ c, sp c ≠ 0 → c 0 ≤ s → g c = 0) :
    ∃ f, ∀ c : V 4, sp c ≠ 0 →
      Sm f c ∧ pd 0 f c = A c (f c) + g c ∧ (c 0 ≤ s → f c = 0) := by
  let D := {z : ℝ × V 3 × E | z.2.1 ≠ 0}
  let v := fun z : ℝ × V 3 × E =>
    ((0 : V 3), A (tx z.1 z.2.1) z.2.2 + g (tx z.1 z.2.1))
  have hd : IsOpen D := isOpen_ne_fun continuous_snd.fst continuous_const
  have hv (z) (hz : z ∈ D) : ContDiffAt ℝ ∞ v z := by
    have hn : sp (tx z.1 z.2.1) ≠ 0 := by rw [sp_tx]; exact hz
    have ht : ContDiffAt ℝ ∞ (fun z => tx z.1 z.2.1) z :=
      contDiffAt_fst.tx contDiffAt_snd.fst
    exact contDiffAt_const.prodMk ((((hA _ hn).cd.comp z ht).clm_apply contDiffAt_snd.snd).add
      ((hg _ hn).cd.comp z ht))
  let P := ode D v
  have h : P.Good := ode_good_of_contDiffOn hd
    (fun z hz => ((hv z hz).of_le (by simp)).contDiffWithinAt)
  have hall (x : V 3) (hx : x ≠ 0) (t) :
      P.Lives s (x, 0) t ∧ (P.flow s (x, 0) t).1 = x := by
    have hn (u) : sp (tx u x) ≠ 0 := by rwa [sp_tx]
    have ht : Continuous (fun u => tx u x) := continuous_id.tx continuous_const
    obtain ⟨γ, h0, hγ⟩ := exists_linear_ode (A := fun u => A (tx u x)) (b := fun u => g (tx u x))
      isPreconnected_univ
      (fun u _ => ((hA _ (hn u)).cont.comp (f := fun u => tx u x) ht.continuousAt).continuousWithinAt)
      (fun u _ => ((hg _ (hn u)).cont.comp (f := fun u => tx u x) ht.continuousAt).continuousWithinAt)
      (mem_univ s) 0
    have hs : P.Sol (fun u => (x, γ u)) univ := fun u hu =>
      ⟨hx, (hasDerivWithinAt_const _ _ _).prodMk (hγ u hu)⟩
    rw [← h0]
    exact ⟨h.lives_of_sol isPreconnected_univ hs trivial trivial,
      congrArg Prod.fst (h.eq_of_sol isPreconnected_univ hs trivial trivial)⟩
  let f := fun c => (P.flow s (sp c, 0) (c 0)).2
  refine ⟨f, fun c hc => ?_⟩
  have hsm : Sm f c := by
    filter_upwards [axis_ev hc] with y hy
    have he : P.Lives s (sp y, 0) (y 0) := (hall _ hy _).1
    have hcd := h.contDiffAt_flowMap (k := ∞) he (by simp) (by simp)
      (fun u _ => hv _ (h.finish (hall _ hy u).1))
    exact (hcd.comp (f := fun z => (s, (sp z, 0), z 0)) y
      (contDiffAt_const.prodMk ((contDiff_sp.contDiffAt.prodMk contDiffAt_const).prodMk
        (contDiff_apply ..).contDiffAt))).snd
  refine ⟨hsm, ?_, ?_⟩
  · have h₁ := hasDerivAt_tx_left (f := f) (t := c 0) (x := sp c) (by rw [tx_sp]; exact hsm.diff)
    rw [tx_sp] at h₁
    simp only [f, sp_tx] at h₁
    have he := h₁.unique (h.hasDerivAt (hall _ hc (c 0)).1).snd
    dsimp only [v] at he
    rw [(hall _ hc _).2, tx_sp] at he
    exact he
  · intro ht
    have hs : P.Sol (fun _ => (sp c, 0)) (Iic s) := by
      intro u hu
      refine ⟨hc, ?_⟩
      dsimp only [v]
      rw [hz _ (by rwa [sp_tx]) hu, map_zero, add_zero]
      exact hasDerivWithinAt_const ..
    exact congrArg Prod.snd (h.eq_of_sol isPreconnected_Iic hs self_mem_Iic ht)

variable {ι : Type} [Fintype ι] {A : V 4 → Op ι} {g : V 4 → ι → ℝ}

lemma solve_cut {s : ℝ}
    (hA : ∀ c ∈ cyl, Sm A c) (hg : ∀ c ∈ cyl, Sm g c)
    (hz : ∀ c ∈ cyl, c 0 ≤ s → g c = 0) :
    ∃ f, Solves A g f := by
  obtain ⟨f, hf⟩ := ivp (s := s) (fun _ => project_sm hA) (fun _ => project_sm hg)
    (fun _ hx => hz _ (toCyl_mem hx))
  refine ⟨f, fun c hc => project_sm hA (cyl_sp_ne hc), fun c hc => project_sm hg (cyl_sp_ne hc),
    ⟨fun c hc => (hf _ (cyl_sp_ne hc)).1, ?_⟩,
    fun c hc => (axis_ev (cyl_sp_ne hc)).mono fun y hy => (hf _ hy).2.1⟩
  intro c hc ht n
  apply Cost.zero.congr
  filter_upwards [hc, ht.ev (eventually_lt_atBot s)] with _ hc ht
  filter_upwards [axis_ev (cyl_sp_ne hc),
    (continuous_apply (A := fun _ => ℝ) (0 : Fin 4)).continuousAt.eventually
      (eventually_le_nhds ht)] with y hy ht using (hf _ hy).2.2 ht

def chopped (k : ℝ) (g : V 4 → E) (c : V 4) := cut (k * c 0) • g c

lemma solve_chopped {k : ℝ} (hk : 0 < k)
    (hA : ∀ c ∈ cyl, Sm A c) (hg : ∀ c ∈ cyl, Sm g c) : ∃ f, Solves A (chopped k g) f := by
  refine solve_cut (s := -1/k) hA (fun c hc =>
    (((Sm.const.mul (Sm.id.apply 0)).then_cd cd_cut).smul (hg c hc))) ?_
  intro c _ ht
  rw [chopped, cut_off, zero_smul]
  have he := (le_div_iff₀ hk).mp ht
  rw [Real.norm_eq_abs, mul_comm]
  exact le_trans (le_neg.mp he) (neg_le_abs _)

lemma chop_cost {k : Hy ℝ} {f : V 4 → E} {w : Hy ℝ} {c : Hy (V 4)}
    (hk : k ≲ 1) (hf : Cost w f c) : Cost w (chopped k f) c := by
  have hs : Ev (Sm (fun y => k * y 0) c) := .of_forall (Sm.const.mul (Sm.id.apply _))
  suffices Cost 1 (fun y => cut (k * y 0)) c from this.smul hf
  by_cases h : k * c 0 ≲ 1
  · have hd : Cost 1 (fun y => y - c) c := ⟨.of_forall (Sm.id.sub .const), jets_delta c⟩
    have he := ((Cost.const' hk).mul (hd.apply 0)).add (.const' h)
    simp only [Pi.sub_apply, mul_sub, sub_add_cancel] at he
    exact he.then_cd cd_cut
  · apply Cost.zero.congr
    filter_upwards [StrictBound.lt h, hs] with _ h hs
    rw [abs_one, ← Real.norm_eq_abs] at h
    exact (hs.cont.norm.eventually (eventually_ge_nhds h)).mono fun _ he => cut_off he

/-! ### Uniform estimates for cutoff solutions -/

def before (s : Hy ℝ) : Prop := ¬ Near atTop s

lemma before_past {s t : Hy ℝ} (h : Ev (s ≤ t)) (ht : before t) : before s := by
  intro hs
  refine ht (near_atTop.mpr ?_)
  intro u
  filter_upwards [h, near_atTop.mp hs u] with _ h he using he.trans h

lemma before_finite {s : Hy ℝ} {t : ℝ} (h : Near (𝓝 t) s) : before s :=
  fun he => mesh_late he (mesh_finite h).2

variable {c : Hy (V 4)}

lemma before_cases (hc : Reached before c) :
    Near atBot (c 0) ∨ ∃ d ∈ cyl, Near (𝓝 d) c := by
  rcases time_cases (c 0) with ht | ht | ⟨t, ht⟩
  · exact .inl ht
  · exact (hc.2 ht).elim
  obtain ⟨x, he, _, hx⟩ := tube_shadow zero_lt_one
    (hc.1.mono (fun h => cyl_subset_tube le_rfl h))
  rw [abs_nonpos_iff, sub_eq_zero] at he
  refine .inr ⟨tx t x, tx_mem_cyl.mpr he, ?_⟩
  simpa only [tx_sp] using
    (ht.prodMk hx).map_nhds (continuousAt_fst.tx continuousAt_snd)

lemma before_cost {f : V 4 → E} (hf : Fast f) (hc : Reached before c) (n : ℕ) :
    Cost (size c ^ n) f c := by
  rcases before_cases hc with ht | ⟨_, hd, hn⟩
  · exact hf.decay c hc.1 ht n
  · exact (Cost.near (hf.sm _ hd) hn).mono
      (by simpa only [one_pow] using! (mesh_finite (hn.apply 0)).2.pow n)

lemma weight_n (s : Hy ℝ) (n : ℕ) : weight n n s ≐ mesh s ^ n := by
  have h : topTime ^ n ≐ 1 := (Near.const _).orderOne (pow_ne_zero _ top_pos.ne')
  simp only [weight, Real.rpow_natCast, mesh_symm, div_pow, mul_pow]
  ugrow [h]

def initial (c : V 4) : Prop := c ∈ cyl ∧ c 0 ≤ 0

lemma initial_reached (hc : Ev (initial c)) : Reached before c :=
  ⟨hc.mono fun h => h.1, before_past (hc.mono fun h => h.2) (before_finite (.const 0))⟩

lemma initial_of (hc : Ev (c ∈ cyl)) (ht : Near atBot (c 0)) : Ev (initial c) :=
  hc.and (ht.ev (eventually_le_atBot _))

lemma damped_of_norm {a : ℝ} {L : Op ι} (h : ‖L‖ < a) : Damped (fun _ => 0) a L := by
  intro v i _ hv _
  have hn : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => hv j rfl)
  exact lt_of_le_of_lt ((le_abs_self _).trans ((norm_le_pi_norm _ i).trans
    ((L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hn)))) h

structure Early (A : V 4 → Op ι) : Prop where
  sm : ∀ c ∈ cyl, Sm A c
  cost (c : Hy (V 4)) : Ev (c ∈ cyl) → Near atBot (c 0) → Cost 1 A c

lemma Early.safe (h : Early A) (n : ℕ) :
    ∃ m : ℕ, Safe A before (fun _ => 0) (n+m) (n+m) := by
  have ha (c : Hy (V 4)) (hc : Reached before c) : Cost 1 A c := by
    rcases before_cases hc with ht | ⟨_, hd, hn⟩
    · exact h.cost c hc.1 ht
    · exact Cost.near (h.sm _ hd) hn
  obtain ⟨C, _, hC⟩ := uniformizeBound initial (fun c => ‖A c‖) (fun _ => 1)
    (fun c hc => (ha c (initial_reached hc)).val)
  simp only [abs_one, mul_one, abs_norm] at hC
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨m, before_past, ha, ?_, fun c hc ht => (hc.2 ht).elim⟩
  intro c hc ht L hL
  have hle := hL.norm.le (Near.const C) ((initial_of hc.1 ht).mp (hC.all c))
  exact damped_of_norm ((hle.trans_lt hm).trans_le (le_add_of_nonneg_left (Nat.cast_nonneg n)))

lemma chopped_cost (h : Early A) (hg : Fast g) {k : Hy ℝ} (hk : k ≲ 1)
    {f : Hy (V 4 → ι → ℝ)} (hf : Ev (Solves A (chopped k g) f))
    (hc : Reached before c) (n : ℕ) : Cost (size c ^ n) f c := by
  obtain ⟨m, hm⟩ := h.safe n
  rw [← Nat.cast_add] at hm
  refine (hm.cost_solution (ε := 1) hf ?_ hc).mono ?_
  · intro d hd
    simp only [one_mul]
    exact (chop_cost hk (before_cost hg hd (n+m))).mono (weight_n _ _).2
  · simp only [one_mul]
    refine (weight_n _ _).1.trans ?_
    simpa only [pow_add, one_pow, mul_one] using!
      (Bound.refl (size c ^ n)).mul ((mesh_bound (c 0)).pow m)

/-! ### Passing to standard part -/

lemma shadow_limit [FiniteDimensional ℝ E] {f : Hy (V 4 → E)} {x : V 4}
    (hf : ∀ c : Hy (V 4), Near (𝓝 x) c → Cost 1 f c) (n : ℕ) :
    TendsCAt n uf @f (fun y => limUnder uf (fun i => @f i y)) x := by
  obtain ⟨C, _, s, hs, he⟩ := uniformizeBound_near (fun _ => True) (jnorm (n+1) f) (fun _ => 1)
    (fun c hc _ => Budget.bound_base.mp (((hf c hc).jet _).bound))
  simp only [true_implies, abs_one, mul_one] at he
  apply TendsCAt.ascoli (B := C)
  have hp : ∀ c : Hy (V 4), Near (𝓝 x) c →
      Ev (ContDiffAt ℝ (n + 1) f c ∧ jnorm (n+1) f c ≤ C) := by
    intro c hc
    filter_upwards [((hf c hc).jet (n+1)).cd, he, hc.mem hs] with _ hf he hs using
      ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hf, (le_abs_self _).trans (he _ hs)⟩
  exact (eventually_prod_near (fun c => ContDiffAt ℝ (n+1) f c ∧ jnorm (n+1) f c ≤ C)).mpr hp

lemma fast_limit {f : Hy (V 4 → E)} {u : V 4 → E}
    (hl : ∀ x, sp x ≠ 0 → ∀ n : ℕ, TendsCAt n uf @f u x)
    (hf : ∀ c : Hy (V 4), Reached before c → ∀ n : ℕ, Cost (size c ^ n) f c) : Fast u := by
  have hs (x) (hx : x ∈ cyl) : Sm u x :=
    (axis_ev (cyl_sp_ne hx)).mono fun y hy =>
      contDiffAt_infty.mpr fun n => (hl y hy n).contDiffAt
  refine ⟨hs, fun c hc ht n => ⟨hc.mono (hs _), fun j =>
    ⟨hc.mono (fun h => (hs _ h).cd_nat j), Budget.bound_base.mpr ?_⟩⟩⟩
  obtain ⟨C, _, he⟩ := uniformizeBound initial (jnorm j f) (fun d => size d ^ n)
    (fun d hd => Budget.bound_base.mp ((hf d (initial_reached hd) n).jet j).bound)
  have hb (x) (hx : initial x) : |jnorm j u x| ≤ C * |size x ^ n| := by
    have hh : Near (𝓝 (jnorm j u x)) (jnorm j f x) :=
      (Near.const x).index_pair.map ((hl x (cyl_sp_ne hx.1) j).tendsto_jnorm le_rfl)
    exact (hh.map_nhds continuousAt_id.abs).le (.const _) (he.mono fun he => he _ hx)
  exact .of_at C ((initial_of hc ht).mono (hb _))

lemma projected_equation {f : V 4 → ι → ℝ} (hf : Solves A g f)
    {x : V 4} (hx : sp x ≠ 0) :
    pd 0 (f ∘ toCyl) x = A (toCyl x) (f (toCyl x)) + g (toCyl x) := by
  rw [pd_comp (hf.fast.sm _ (toCyl_mem hx)).diff (df_toCyl hx), pd0_toCyl hx]
  exact hf.equation (toCyl_mem hx)

/-- Existence of solutions flat to all orders at the early end, if
the coefficient has bounded jets there and forcing has rapid decay.
Construct by starting ordinary solutions further and further back
and using the estimates and smooth Ascoli. -/
theorem solve (h : Early A) (hg : Fast g) : ∃ f, Solves A g f := by
  obtain ⟨k, hk⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨f, hf⟩ : ∃ f : Hy (V 4 → ι → ℝ), Ev (Solves A (chopped k g) f) :=
    ev_exists.mp (hk.mem_of_within.mono fun hk => solve_chopped hk h.sm hg.sm)
  have hb (c : Hy (V 4)) := chopped_cost h hg hk.of_within.boundOne hf (c := c)
  let F : Hy (V 4 → ι → ℝ) := f ∘ toCyl
  let u := fun x => limUnder uf (fun i => @F i x)
  have hl (x) (hx : sp x ≠ 0) (n : ℕ) : TendsCAt n uf @F u x := by
    refine shadow_limit (fun c hc => ?_) n
    have hr : Reached before (toCyl c) :=
      ⟨(hc.ev (axis_ev hx)).mono toCyl_mem, before_finite (hc.apply 0)⟩
    simpa only [pow_zero] using! (hb _ hr 0).comp (.near (sm_toCyl hx) hc)
  refine ⟨u, fun _ hc => project_sm h.sm (cyl_sp_ne hc),
    fun _ hc => project_sm hg.sm (cyl_sp_ne hc),
    fast_limit hl (fun c hc n => project_cost hc.1 (hb c hc n)), fun c hc => ?_⟩
  filter_upwards [axis_ev (cyl_sp_ne hc)] with x hx
  have hd : Near (𝓝 (fderiv ℝ u x)) (fderiv ℝ F x) :=
    ((hl x hx 1).fderiv_right (m := 0) (by simp)).near (.const x)
  have hp : Near (𝓝 (pd 0 u x)) (pd 0 F x) := hd.clm_apply (.const _)
  have hv := (hl x hx 1).near (.const x)
  have hk' : Near (𝓝 0) (k * toCyl x 0) := by
    simpa only [zero_mul] using hk.of_within.mul (.const (toCyl x 0))
  change pd 0 u x = A (toCyl x) (u x) + g (toCyl x)
  refine hp.eq_of_eq (((Near.const _).clm_apply hv).add (.const _)) ?_
  filter_upwards [hf, hk'.ev cut_near] with _ hf hk
  exact (projected_equation hf hx).trans (by rw [chopped, hk, one_smul]; rfl)

/-- Triangular limiting systems, checked column by column. -/
lemma damped_of_triangle [DecidableEq ι] {r : ι → ℕ} {a : ℝ} {L : Op ι}
    (σ : ι → ℝ) (hσ : ∀ i, σ i < a)
    (h : ∀ j i, r j ≤ r i →
      L (Pi.single j 1) i = σ j * (Pi.single j 1 : ι → ℝ) i) :
    Damped r a L := by
  intro v i hi _ hv
  rw [clm_apply_eq_sum L v, Finset.sum_apply, Finset.sum_eq_single i]
  · simpa only [Pi.smul_apply, hi, one_smul, h i i le_rfl, Pi.single_eq_same, mul_one] using hσ i
  · intro j _ hn
    rw [Pi.smul_apply]
    rcases le_or_gt (r j) (r i) with hj | hj
    · rw [h j i hj, Pi.single_eq_of_ne hn.symm, mul_zero, smul_zero]
    · rw [hv j hj, zero_smul]
  · simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE.Transport
