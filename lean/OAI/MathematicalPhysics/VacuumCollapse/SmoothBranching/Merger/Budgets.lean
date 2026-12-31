module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerAccuracy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.CodeCalendarAsymptotics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Expansion budgets

* Comparisons of jets with a budget (`Near`).
* Year asymptotics: `β` (inverse fourth power of year index) is the
  overall budget. It goes to zero, consecutive ratios tend to 1; its
  inverse, like that of `h`, grows sublinearly in cycle index; positive
  powers of `h` easily fit even in the square budget.
* Budgets in windows of expansion cycles (tracking the **page** i.e.
  calendar cycle to consult), transporting comparisons from one
  representative window to all points, and related depth asymptotics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

open SmoothBranching.Extensions

/-! ### Jet comparison with a budget -/

section

variable {E F G I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Two families converge, with a weighted difference vanishing;
think weight `c` the inverse of an error budget. -/
structure Near (k : ℕ) (l : Filter I) (c : I → ℝ)
    (f g : I → E → F) (z : E → F) (x : E) : Prop where
  left : TendsCAt k l f z x
  right : TendsCAt k l g z x
  small : TendsCAt k l (fun i y => c i • (f i y - g i y)) 0 x

namespace Near

variable {k m : ℕ} {l : Filter I} {c d : I → ℝ} {f g : I → E → F} {z : E → F} {x : E}

lemma of_le (h : Near k l c f g z x) (hm : m ≤ k) : Near m l c f g z x :=
  let le := Nat.cast_le (α := ℕ∞ω) |>.mpr hm
  ⟨h.left.of_le le, h.right.of_le le, h.small.of_le le⟩

lemma filter_mono (h : Near k l c f g z x) {t} (ht : t ≤ l) : Near k t c f g z x :=
  ⟨h.left.filter_mono ht, h.right.filter_mono ht, h.small.filter_mono ht⟩

lemma reindex (h : Near k l c f g z x) {J : Type*} {t : Filter J} {a : J → I}
    (ha : Tendsto a t l) :
    Near k t (fun i => c (a i)) (fun i => f (a i)) (fun i => g (a i)) z x :=
  ⟨h.left.reindex ha, h.right.reindex ha, h.small.reindex ha⟩

lemma congr (h : Near k l c f g z x) {f' g' : I → E → F} {z' : E → F}
    (hf : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 = f' p.1 p.2)
    (hg : ∀ᶠ p in l ×ˢ 𝓝 x, g p.1 p.2 = g' p.1 p.2)
    (hz : z =ᶠ[𝓝 x] z') : Near k l c f' g' z' x := by
  refine ⟨h.left.congr hf hz, h.right.congr hg hz, h.small.congr ?_ (.refl ..)⟩
  filter_upwards [hf, hg] with p hf hg
  rw [hf, hg]

lemma refl (h : TendsCAt k l f z x) : Near k l c f f z x := by
  refine ⟨h, h, ?_⟩
  simp only [sub_self, smul_zero]
  exact tendsCAt_fixed

lemma symm (h : Near k l c f g z x) : Near k l c g f z x := by
  refine ⟨h.right, h.left, ?_⟩
  simpa only [← smul_neg, neg_sub, Pi.zero_apply, neg_zero] using! h.small.neg

lemma trans (h : Near k l c f g z x) {f'} (h' : Near k l c g f' z x) :
    Near k l c f f' z x := by
  refine ⟨h.left, h'.right, ?_⟩
  simpa only [← smul_add, sub_add_sub_cancel, Pi.zero_apply, add_zero] using! h.small.add h'.small

lemma of_small (hc : Tendsto c l atTop) (hz : TendsCAt k l g z x)
    (h : TendsCAt k l (fun i y => c i • (f i y - g i y)) 0 x) :
    Near k l c f g z x := by
  refine ⟨(((tendsCAt_const (tendsto_inv_atTop_zero.comp hc)).smul h).add hz).congr ?_ ?_,
    hz, h⟩
  · filter_upwards [tendsto_fst.eventually (hc.eventually (eventually_gt_atTop 0))]
      with ⟨i, y⟩ hi
    rw [Function.comp_apply, inv_smul_smul₀ hi.ne', sub_add_cancel]
  · filter_upwards with y
    rw [zero_smul, zero_add]

lemma ratio (h : Near k l c f g z x)
    (hc : ∀ᶠ i in l, c i ≠ 0) {r : ℝ}
    (hr : Tendsto (fun i => d i / c i) l (𝓝 r)) : Near k l d f g z x := by
  refine ⟨h.left, h.right, ((tendsCAt_const hr).smul h.small).congr ?_ ?_⟩
  · filter_upwards [tendsto_fst.eventually hc] with ⟨i, y⟩ hi
    rw [smul_smul, div_mul_cancel₀ _ hi]
  · filter_upwards with y
    simp only [Pi.zero_apply, smul_zero]

lemma prodMk (h : Near k l c f g z x) {f' g' : I → E → G} {z'}
    (h' : Near k l c f' g' z' x) :
    Near k l c (fun i y => (f i y, f' i y)) (fun i y => (g i y, g' i y))
      (fun y => (z y, z' y)) x :=
  ⟨h.left.prodMk h'.left, h.right.prodMk h'.right, h.small.prodMk h'.small⟩

lemma pre {y : G} {φ : I → G → E} {φ₀ : G → E}
    (h : Near k l c f g z (φ₀ y)) (hφ : TendsCAt k l φ φ₀ y) :
    Near k l c (fun i y => f i (φ i y)) (fun i y => g i (φ i y))
      (fun y => z (φ₀ y)) y :=
  ⟨hφ.andThen h.left, hφ.andThen h.right, hφ.andThen h.small⟩

lemma map [CompleteSpace G] (h : Near k l c f g z x)
    {φ : I → F → G} {φ₀} (hφ : TendsCAt (k+1) l φ φ₀ (z x)) :
    Near k l c (fun i y => φ i (f i y)) (fun i y => φ i (g i y))
      (fun y => φ₀ (z y)) x := by
  have low := hφ.of_le le_self_add
  refine ⟨h.left.andThen low, h.right.andThen low, ?_⟩
  simpa only [Pi.zero_apply, map_zero] using!
    (h.right.smul_sub_post h.left h.small hφ le_rfl (by simp))

lemma post [CompleteSpace G] (h : Near k l c f g z x)
    {φ : F → G} (hφ : ContDiffAt ℝ (k+1) φ (z x)) :
    Near k l c (fun i y => φ (f i y)) (fun i y => φ (g i y)) (fun y => φ (z y)) x :=
  h.map hφ.tendsCAt

lemma fderiv_right (h : Near k l c f g z x) (hm : m + 1 ≤ k) :
    Near m l c (fun i => fderiv ℝ (f i)) (fun i => fderiv ℝ (g i)) (fderiv ℝ z) x := by
  have le : (m : ℕ∞ω) + 1 ≤ k := by exact_mod_cast hm
  have one : (1 : ℕ∞ω) ≤ k := le_add_self.trans le
  refine ⟨h.left.fderiv_right le, h.right.fderiv_right le, (h.small.fderiv_right le).congr ?_ ?_⟩
  · filter_upwards [h.left.eventually_differentiableAt one,
      h.right.eventually_differentiableAt one] with ⟨i, y⟩ hf hg
    rw [fderiv_fun_const_smul (hf.fun_sub hg), fderiv_fun_sub hf hg]
  · simp

end Near

end

/-! ### Year asymptotics -/

open Era

section

variable [Era]

def β (n : ℕ) := (Y n ^ 4)⁻¹

/-- Weight for comparing to the square of the E budget. -/
def price (n : ℕ) := (β n ^ 2)⁻¹

/-- A weight for comparing to wavelength powers. -/
def cost (a : ℝ) (n : ℕ) := (h n ^ a)⁻¹

lemma tendsto_year : Tendsto year atTop atTop :=
  cal.tendsto_yearOfCycle.comp tendsto_natCast_atTop_atTop

lemma Y_pos (n : ℕ) : 0 < Y n := by unfold Y; positivity

lemma tendsto_Y : Tendsto Y atTop atTop :=
  tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp tendsto_year)

lemma β_pos (n : ℕ) : 0 < β n :=
  inv_pos.mpr (pow_pos (Y_pos _) _)

lemma β_anti : Antitone β := by
  intro i j h
  refine inv_anti₀ (pow_pos (Y_pos _) _) ?_
  exact pow_le_pow_left₀ (Y_pos _).le
    (add_le_add_left (Nat.cast_le.mpr (cal.yearOfCycle_monotone (Int.ofNat_le.mpr h))) _) _

lemma tendsto_β : Tendsto β atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide)).comp tendsto_Y)

lemma β_ratio : Tendsto (fun n => β n / β (n+1)) atTop (𝓝 1) := by
  have r : Tendsto (fun n => Y (n+1) / Y n) atTop (𝓝 1) := by
    simp only [Y, year, Nat.cast_add, Nat.cast_one]
    exact cal.tendsto_yearOfCycle_ratio.comp tendsto_natCast_atTop_atTop
  simpa only [β, inv_div_inv, div_pow, one_pow] using r.pow 4

lemma h_pos (n) : 0 < h n := cal.h_pos _

lemma tendsto_h : Tendsto h atTop (𝓝 0) :=
  cal.tendsto_h.comp tendsto_year

lemma price_pos (n) : 0 < price n := inv_pos.mpr (pow_pos (β_pos _) _)

lemma tends_price : Tendsto price atTop atTop := by
  apply tendsto_atTop_mono (fun n => le_of_eq ?_)
    ((tendsto_pow_atTop (n := 4*2) (by decide)).comp tendsto_Y)
  simp only [Function.comp_apply, price, β, inv_pow, inv_inv, pow_mul]

lemma cost_pos (a n) : 0 < cost a n :=
  inv_pos.mpr (Real.rpow_pos_of_pos (h_pos _) _)

lemma tends_cost {a : ℝ} (ha : 0 < a) : Tendsto (cost a) atTop atTop := by
  have t : Tendsto (fun n => (h n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (cal.tendsto_h_pos.comp tendsto_year)
  refine ((tendsto_rpow_atTop ha).comp t).congr ?_
  exact fun n => Real.inv_rpow (h_pos n).le _

lemma price_cost {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => price n / cost a n) atTop (𝓝 0) := by
  simp only [price, cost, inv_div_inv]
  simp only [β, inv_pow, div_inv_eq_mul,
    ← pow_mul]
  exact (cal.tendsto_h_rpow_mul_add_one_pow ha _).comp tendsto_year

lemma cost_le (a : ℝ) : ∀ᶠ n in atTop, cost a n ≤ n := by
  have t : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ a) atTop atTop := by
    simpa only [Function.comp_def, Int.cast_natCast] using!
      (cal.tendsto_cycle_mul_h_rpow a).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 1)] with n hn
  exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos (h_pos n) _)).mpr hn

lemma slow_cost (a : ℝ) : Slow (atTop : Filter ℕ) (fun i => i) (cost a) := by
  apply slow_time.of_le_real
  filter_upwards [cost_le a] with i hi
  rwa [Real.norm_of_nonneg (cost_pos ..).le]

lemma invβ_le : ∀ᶠ n in atTop, (β n)⁻¹ ≤ n := by
  have t : Tendsto (fun n => h n / β n) atTop (𝓝 0) := by
    have := (cal.tendsto_h_rpow_mul_add_one_pow zero_lt_one 4).comp tendsto_year
    simpa only [Function.comp_def, β, Real.rpow_one, div_inv_eq_mul] using! this
  filter_upwards [t.eventually (ge_mem_nhds zero_lt_one), cost_le 1] with n hn h
  simp only [cost, Real.rpow_one] at h
  exact (inv_anti₀ (h_pos n) ((div_le_one (β_pos n)).mp hn)).trans h

lemma slow_invβ : Slow (atTop : Filter ℕ) (fun i => i) (fun i => (β i)⁻¹) := by
  apply slow_time.of_le_real
  filter_upwards [invβ_le] with i hi
  rwa [Real.norm_of_nonneg (inv_pos.mpr (β_pos i)).le]

lemma h_close (ℓ : ℕ) {n m : ℕ} (hle : m ≤ n + ℓ) :
    h n * cal.h ℓ ≤ h m := by
  have step (i) : year (i + 1) ≤ year i + 1 := by
    simp only [year, Nat.cast_add, Nat.cast_one]
    exact cal.yearOfCycle_add_one_le _
  have shift j : year (n + j) ≤ year n + j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (step (n+j)).trans (Nat.succ_le_succ ih)
  unfold h
  rw [← cal.h_add]
  exact cal.h_strictAnti.antitone ((cal.yearOfCycle_monotone (Int.ofNat_le.mpr hle)).trans
    (shift _))

/-- A smaller exponent absorbs the cost even with a bounded adverse shift. -/
lemma cost_close {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {I : Type*} {l : Filter I} {n m : I → ℕ}
    (hn : Tendsto n l atTop) (j : ℕ) (hj : ∀ᶠ i in l, m i ≤ n i + j) :
    Tendsto (fun i => cost a (m i) / cost b (n i)) l (𝓝 0) := by
  have t := (tendsto_inv_atTop_zero.comp ((tends_cost (sub_pos.mpr hab)).comp hn)).div_const
    (cal.h j ^ a)
  rw [zero_div] at t
  apply squeeze_zero' (.of_forall fun _ => (div_pos (cost_pos ..) (cost_pos ..)).le) _ t
  filter_upwards [hj] with i hi
  have h := mul_pos (h_pos (n i)) (cal.h_pos j)
  simp only [Function.comp_apply, cost, inv_div_inv, inv_inv,
    Real.rpow_sub (h_pos _)]
  rw [div_div, ← Real.mul_rpow (h_pos _).le (cal.h_pos _).le]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (h_pos _).le _)
    (Real.rpow_pos_of_pos h _) (Real.rpow_le_rpow h.le (h_close j hi) ha)

end

/-! ### Price in expansion windows -/

/-- Launch and cycle, the indexing of `deep`. -/
abbrev Slot := ℕ × ℤ

def page (i : Slot) := pageIndex i.1 i.2

def move (d : ℤ) (i : Slot) : Slot := (i.1, i.2 + d)

def deepen (i : Slot) : ℕ × ℕ := (i.1, (-i.2).toNat)

lemma move_tendsto (d : ℤ) : Tendsto (move d) deep deep :=
  (tendsto_atBot_add_const_right _ d tendsto_id).deeper

lemma tendsto_toNat : Tendsto (fun k : ℤ => (-k).toNat) atBot atTop :=
  tendsto_atTop.mpr fun n =>
    (eventually_le_atBot (-(n : ℤ))).mono fun k hk => by omega

lemma deepen_tendsto : Tendsto deepen deep deepI := tendsto_toNat.deeper

lemma add_tendsto : Tendsto (fun i => i.1 + i.2) deepI atTop := by
  apply tendsto_sup.mpr
  exact ⟨tendsto_atTop_mono (fun i => le_self_add) tendsto_comap,
    tendsto_atTop_mono (fun i => le_add_self) tendsto_comap⟩

lemma page_tendsto : Tendsto page deep atTop :=
  add_tendsto.comp deepen_tendsto

section

variable [Era]

def weight (i : Slot) := price (page i)

lemma weight_pos (i : Slot) : 0 < weight i := price_pos _

lemma tends_weight : Tendsto weight deep atTop := tends_price.comp page_tendsto

lemma price_ratio : Tendsto (fun n => price (n+1) / price n) atTop (𝓝 1) := by
  simpa only [price, inv_div_inv, div_pow, one_pow] using β_ratio.pow 2

end

lemma move_add (d e : ℤ) (i : Slot) : move (d+e) i = move e (move d i) := by
  simp only [move, add_assoc]

lemma move_zero (i : Slot) : move 0 i = i := by simp [move]

lemma page_prev (i : Slot) :
    page (move (-1) i) = page i ∨ page (move (-1) i) = page i + 1 := by
  simp only [page, pageIndex, move]
  omega

private lemma propagate_moves (Q : ℤ → Prop)
    (base : Q 0) (pulse : Q (-1))
    (add : ∀ d e, Q d → Q e → Q (d+e))
    (neg : ∀ d, Q d → Q (-d)) (d : ℤ) : Q d := by
  induction d using Int.induction_on with
  | zero => exact base
  | succ _ ih => exact add _ _ ih (by simpa only [neg_neg] using neg _ pulse)
  | pred _ ih => exact add _ _ ih pulse

lemma move_ratio [Era] (d : ℤ) :
    Tendsto (fun i => weight (move d i) / weight i) deep (𝓝 1) := by
  induction d using propagate_moves with
  | base =>
    simp only [move_zero, div_self (weight_pos _).ne']
    exact tendsto_const_nhds
  | pulse =>
    intro s hs
    have h := (price_ratio.comp page_tendsto).eventually hs
    refine h.mono fun i hi => ?_
    change weight (move (-1) i) / weight i ∈ s
    unfold weight
    rcases page_prev i with e|e
    · rw [e, div_self (price_pos _).ne']
      exact mem_of_mem_nhds hs
    · rw [e]
      exact hi
  | add d e hd he =>
    have h := (he.comp (move_tendsto d)).mul hd
    rw [one_mul] at h
    refine h.congr fun i => ?_
    rw [Function.comp_apply, move_add, div_mul_div_cancel₀ (weight_pos _).ne']
  | neg d hd =>
    have h := (hd.comp (move_tendsto (-d))).inv₀ one_ne_zero
    simpa only [Function.comp_apply, ← move_add, neg_add_cancel, move_zero, inv_div, inv_one]
      using h

lemma move_ratio' [Era] (d : ℤ) :
    Tendsto (fun i => weight i / weight (move d i)) deep (𝓝 1) := by
  simpa only [inv_div, inv_one] using (move_ratio d).inv₀ one_ne_zero

section

variable {E F I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter I} {k : ℕ}

private lemma tc_sup {m : ℕ∞ω} {l' : Filter I}
    {f : I → E → F} {z : E → F} {x}
    (h : TendsCAt m l f z x) (h' : TendsCAt m l' f z x) :
    TendsCAt m (l ⊔ l') f z x := by
  refine ⟨h.contDiffAt, fun le ne => ?_, fun j hj => ?_⟩
  · rw [sup_prod, eventually_sup]
    exact ⟨h.eventually_contDiffAt le ne, h'.eventually_contDiffAt le ne⟩
  · rw [sup_prod, tendsto_sup]
    exact ⟨h.tendsto_jet j hj, h'.tendsto_jet j hj⟩

lemma Near.split {c : I → ℝ} {f g : I → E → F} {z} {x} (p : I → Prop)
    (h : ∀ l' ≤ l, (∀ᶠ i in l', p i) → Near k l' c f g z x)
    (g' : ∀ l' ≤ l, (∀ᶠ i in l', ¬ p i) → Near k l' c f g z x) :
    Near k l c f g z x := by
  let s := {i | p i}
  have h₁ := h (l ⊓ principal s) inf_le_left (mem_inf_of_right (mem_principal_self _))
  have h₂ := g' (l ⊓ principal sᶜ) inf_le_left (mem_inf_of_right (mem_principal_self _))
  rw [show l = (l ⊓ principal s) ⊔ (l ⊓ principal sᶜ) by
    rw [← inf_sup_left, sup_principal, union_compl_self, principal_univ, inf_top_eq]]
  exact ⟨tc_sup h₁.left h₂.left, tc_sup h₁.right h₂.right, tc_sup h₁.small h₂.small⟩

variable [Era]

lemma Near.moveBy {f g : Slot → E → F} {z} {x}
    (h : Near k deep weight f g z x) (d : ℤ) :
    Near k deep weight (fun i => f (move d i)) (fun i => g (move d i)) z x :=
  (h.reindex (move_tendsto d)).ratio (.of_forall fun _ => (weight_pos _).ne') (move_ratio' d)

lemma Near.pages {b : ℕ → E → F} {z} {x}
    (h : Near k atTop price (fun n => b (n+1)) b z x) (d : ℤ) :
    Near k deep weight (fun i => b (page (move d i))) (fun i => b (page i)) z x := by
  have ref : Near k deep weight (fun i => b (page i)) (fun i => b (page i)) z x :=
    .refl (h.right.reindex page_tendsto)
  induction d using propagate_moves with
  | base => simpa only [move_zero]
  | pulse =>
    refine Near.split (fun i => page (move (-1) i) = page i) ?_ ?_
    · intro l le hl
      refine (ref.filter_mono le).congr ?_ (.of_forall fun _ => rfl) (.refl ..)
      filter_upwards [tendsto_fst.eventually hl] with ⟨i, y⟩ hi
      rw [hi]
    · intro l le hl
      refine ((h.reindex page_tendsto).filter_mono le).congr ?_
        (.of_forall fun _ => rfl) (.refl ..)
      filter_upwards [tendsto_fst.eventually hl] with ⟨i, y⟩ hi
      rw [(page_prev i).resolve_left hi]
  | add d e hd he =>
    simp only [move_add]
    exact (he.moveBy d).trans hd
  | neg d hd =>
    simpa only [← move_add, neg_add_cancel, move_zero] using (hd.moveBy (-d)).symm

end

/-! ### Associated time shifts -/

open BaseStation (P)

section

variable [BaseStation]

/-- Read the metric etc. in a window at cycle `k` by translating. -/
def wake (k : ℤ) (p : V 4) : V 4 :=
  tx (k * P) 0 + p

lemma cd_wake {m : ℕ∞ω} (k) : ContDiff ℝ m (wake k) :=
  contDiff_const.add contDiff_id

lemma time_wake (k p) : wake k p 0 = k * P + p 0 := rfl

lemma sp_wake (k p) : sp (wake k p) = sp p := by
  rw [wake, sp_add, sp_tx, zero_add]

lemma wake_before (i d : ℤ) (p) : wake (i+d) (wake (-d) p) = wake i p := by
  simp only [wake, ← add_assoc, ← tx_add, Int.cast_add, Int.cast_neg,
    ← add_mul, add_neg_cancel_right, zero_add]

lemma periodic_wake {F : Type*} {f : V 4 → F} (h : Function.Periodic f (tx P 0))
    (k : ℤ) (p) : f (wake k p) = f p := by
  have e : tx (k * P) 0 = k • tx (n := 3) P 0 := by
    ext j
    cases j using Fin.cases <;> simp
  rw [wake, e, add_comm]
  exact h.zsmul k p

lemma exists_phase [BaseOK] (a : ℝ) (p : V 4) :
    ∃ k, wake (-k) p 0 ∈ Ico (a-P) a := by
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico BaseOK.P_pos (p 0) (a-P)
  refine ⟨-k, ?_⟩
  rw [neg_neg, time_wake, add_comm]
  simpa only [zsmul_eq_mul, sub_add_cancel] using hk

/-- Representation of a sequence of fields by their shifted windows. -/
def spread {F : Type*} (f : ℕ → V 4 → F) (i : Slot) (p : V 4) : F :=
  f i.1 (wake i.2 p)

/-- Extending the square-budget comparison by recentering the window. -/
lemma near_spread [Era] [BaseOK] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f b : ℕ → V 4 → F} {z : V 4 → F} (a : ℝ)
    (ref : Function.Periodic z (tx P 0)) (per : ∀ n, Function.Periodic (b n) (tx P 0))
    (h : ∀ p : V 4, p 0 ∈ Ico (a-P) a →
      Near k deep weight (spread f) (fun i => b (page i)) z p)
    (p : V 4) (step : Near k atTop price (fun n => b (n+1)) b z p) :
    Near k deep weight (spread f) (fun i => b (page i)) z p := by
  obtain ⟨d, hd⟩ := exists_phase a p
  refine Near.trans ?_ (step.pages d)
  refine (((h _ hd).moveBy d).pre (cd_wake _).contDiffAt.tendsCAt).congr ?_
    (.of_forall fun _ => periodic_wake (per _) _ _)
    (.of_forall fun _ => periodic_wake ref _ _)
  filter_upwards with ⟨i, y⟩
  simp only [spread, move, wake_before]

end

/-! ### Schedule consequences -/

section

-- Assumptions on the full schedule; some fields use fewer classes.

set_option linter.unusedSectionVars false

variable [Era] [BaseStation] [Issue] [Target] [BiSeries] [BiGauge] [ECore] [Interior.Scene]
  [OnSchedule]

lemma delta (n t) : BiSeries.δ n t = β (page (n, cycle P t)) :=
  OnSchedule.slack n t

lemma slack_eq (n) : slack n = β n := by
  rw [slack, delta]
  simp [page, pageIndex, cycle]

lemma tends_delta [BaseOK] :
    Tendsto (fun i => BiSeries.δ i.1 i.2) deepTime (𝓝 0) := by
  simp only [delta]
  exact tendsto_β.comp (page_tendsto.comp (tendsto_cycle_deep BaseOK.P_pos))

lemma delta_pos (n t) : 0 < BiSeries.δ n t :=
  (delta n t).symm ▸ β_pos _

lemma delta_mono [BaseOK] (n) : Monotone (BiSeries.δ n) := by
  intro s t le
  rw [delta, delta]
  exact β_anti (Nat.add_le_add le_rfl (Int.toNat_le_toNat (neg_le_neg
    (Int.floor_mono (div_le_div_of_nonneg_right le BaseOK.P_pos.le)))))

theorem makeDepth : Depth where
  pos := by simpa only [slack_eq] using β_pos
  anti := by rw [funext slack_eq]; exact β_anti
  tends := by rw [funext slack_eq]; exact tendsto_β
  ratio := by simpa only [slack_eq] using β_ratio
  frozen n t := by rw [delta, slack_eq]; rfl

theorem makeESeries : ESeries where
  witness := ⟨Issue.e, OnSchedule.book⟩

theorem makeSpeed : Speed where
  q_pos := OnSchedule.q_pos
  h_pos := OnSchedule.wave.mono fun n hn => hn.symm ▸ h_pos n
  h_small := tendsto_h.congr' (EventuallyEq.symm OnSchedule.wave)
  h_slow := by
    refine (slow_cost 1).congr ?_
    filter_upwards [OnSchedule.wave] with n hn
    rw [hn, cost, Real.rpow_one]
  cost a ha := by
    refine (price_cost ha).congr' ?_
    filter_upwards [OnSchedule.wave] with n hn
    rw [hn, cost, price, inv_div_inv, slack_eq]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.makeDepth SmoothBranching.Merger.makeESeries
  SmoothBranching.Merger.makeSpeed

end

/-! ### Budget available for an anchor with quantitative strictness -/

section

variable [BaseStation]

def anchorScale (n : ℕ) : ℝ := ((n : ℝ) + 1 + P⁻¹)⁻¹

lemma anchorScale_pos [BaseOK] (n) : 0 < anchorScale n :=
  inv_pos.mpr (add_pos (by positivity) (inv_pos.mpr BaseOK.P_pos))

lemma anchorScale_le [Era] [BaseOK] :
    ∀ᶠ i in deepTime, anchorScale i.1 / (1 + |i.2|) ≤ β (page (i.1, cycle P i.2)) := by
  filter_upwards [(page_tendsto.comp (tendsto_cycle_deep BaseOK.P_pos)).eventually invβ_le]
    with ⟨n, t⟩ h
  have hP := BaseOK.P_pos
  have age : ((-cycle P t).toNat : ℝ) ≤ 1 + |t| * P⁻¹ := by
    rw [← Int.cast_natCast, Int.ofNat_toNat, Int.cast_max, Int.cast_zero, max_le_iff, Int.cast_neg]
    refine ⟨?_, by positivity⟩
    have bound := Int.lt_floor_add_one (t / P)
    change _ < (cycle P t : ℝ) + _ at bound
    rw [div_eq_mul_inv] at bound
    have := mul_le_mul_of_nonneg_right (neg_le_abs t) (inv_pos.mpr hP).le
    rw [neg_mul] at this
    linarith only [this, bound]
  have pagebound : (page (n, cycle P t) : ℝ) ≤ ((n : ℝ)+1+P⁻¹) * (1+|t|) := by
    simp only [page, pageIndex, Nat.cast_add]
    linarith only [age, show 0 ≤ ((n : ℝ)+1) * |t| by positivity, inv_pos.mpr hP]
  change anchorScale n / _ ≤ _
  rw [anchorScale, div_eq_mul_inv, ← mul_inv]
  exact (inv_le_comm₀ (by positivity) (β_pos _)).mpr (h.trans pagebound)

end

/-! ### Tapering in time -/

/-- Taper is 1 through a/4, zero above a/2 for a positive. -/
def taper (a t : ℝ) := Real.smoothTransition (2 - 4*t/a)

lemma cd_taper (a : ℝ) : ContDiff ℝ ∞ (taper a) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma taper_one {a t} (ha : 0 < a) (ht : t ≤ a/4) : taper a t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_comm, div_le_iff₀ ha]
  linarith

lemma taper_zero {a t} (ha : 0 < a) (ht : a/2 ≤ t) : taper a t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ ha).mpr ?_))
  linarith

/-- Prove a window comparison by cases according to which profile
of the time taper can matter. In the active case we can assume a
nonpositive cycle number; this pairs well with `deepen` (conversion
to interior window indices). -/
lemma taper_cases [BaseStation] [BaseOK] [Era] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : a ∈ Ioo 0 P) {p : V 4} (hp : p 0 ∈ Ico (a-P) a)
    {k : ℕ} {f g : Slot → V 4 → F} {z : V 4 → F}
    (off : ∀ l ≤ deep,
      (∀ᶠ ix in l ×ˢ 𝓝 p, taper a (wake ix.1.2 ix.2 0) = 0) →
      Near k l weight f g z p)
    (onCase : ∀ l ≤ deep, (∀ᶠ i in l, i.2 ≤ 0) →
      ∀ χ : V 4 → ℝ, ContDiff ℝ ∞ χ →
      (∀ᶠ ix in l ×ˢ 𝓝 p, taper a (wake ix.1.2 ix.2 0) = χ ix.2) →
      Near k l weight f g z p) :
    Near k deep weight f g z p := by
  have hp' : ∀ᶠ q : V 4 in 𝓝 p, q 0 ∈ Ioo (a/2-P) a :=
    (continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds
      (lt_of_lt_of_le (by linarith only [ha.1]) hp.1) hp.2)
  apply Near.split (fun i => i.2 ≤ 0)
  · intro l le late
    apply Near.split (fun i => i.2 < 0)
    · intro l' le' neg
      refine onCase l' (le'.trans le) (late.filter_mono le') (fun _ => 1) contDiff_const ?_
      filter_upwards [tendsto_fst.eventually neg, tendsto_snd.eventually hp'] with ⟨i,q⟩ hi hq
      rw [time_wake]
      dsimp only at hi
      have neg1 : (i.2 : ℝ) ≤ -1 := by exact_mod_cast show i.2 ≤ -1 by omega
      exact taper_one ha.1 (by
        linarith only [mul_le_mul_of_nonneg_right neg1 BaseOK.P_pos.le, hq.2, ha.2, ha.1])
    · intro l' le' non
      refine onCase l' (le'.trans le) (late.filter_mono le') _ ((cd_taper a).comp
        (contDiff_apply ℝ ℝ 0)) ?_
      filter_upwards [tendsto_fst.eventually non,
        tendsto_fst.eventually (late.filter_mono le')] with ⟨i,q⟩ hi hi'
      dsimp only at hi hi'
      simp only [time_wake, hi'.antisymm (not_lt.mp hi), Int.cast_zero, zero_mul, zero_add,
        Function.comp_apply]
  · intro l le late
    refine off l le ?_
    filter_upwards [tendsto_fst.eventually late, tendsto_snd.eventually hp'] with ⟨i,q⟩ hi hq
    rw [time_wake]
    dsimp only at hi
    have pos1 : (1 : ℝ) ≤ i.2 := by exact_mod_cast show (1:ℤ) ≤ i.2 by omega
    exact taper_zero ha.1 (by
      linarith only [mul_le_mul_of_nonneg_right pos1 BaseOK.P_pos.le, hq.1])

/-! ### Cosmological term

The square-budget smallness at launch survives multiplication by the
squared length unit. In a window, split into growth from the anchor
and local growth; to control the anchor piece use discrete
decay: cost-price ratios tend to one, and length decreases geometrically
into the tip. This is for nonpositive cycle numbers. `taper` handles
the rest.
-/

private lemma contracts (u : ℕ → ℕ → ℝ) {q : ℝ} (hq : q ∈ Ico 0 1)
    (start : Tendsto (fun n => u n 0) atTop (𝓝 0))
    (step : ∀ᶠ i in deepI, ‖u i.1 (i.2+1)‖ ≤ q * ‖u i.1 i.2‖) :
    Tendsto (fun i => u i.1 i.2) deepI (𝓝 0) := by
  have ⟨late, each⟩ := eventually_deeper.mp step
  rw [tendsto_deeper_iff]
  refine ⟨?_, ?_⟩
  · refine squeeze_zero_norm' ?_ ((tendsto_zero_iff_norm_tendsto_zero.mp start).comp
      tendsto_comap)
    filter_upwards [tendsto_comap.eventually late] with ⟨n, k⟩ h
    change ∀ j, ‖u n (j+1)‖ ≤ q * ‖u n j‖ at h
    change ‖u n k‖ ≤ ‖u n 0‖
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (h k).trans ((mul_le_of_le_one_left (norm_nonneg _) hq.2.le).trans ih)
  · intro n
    obtain ⟨k, hk⟩ := eventually_atTop.mp (each n)
    rw [← tendsto_add_atTop_iff_nat k]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const ‖u n k‖
    rw [zero_mul] at h
    refine squeeze_zero_norm (fun j => ?_) h
    change ‖u n (j+k)‖ ≤ q^j * ‖u n k‖
    induction j with
    | zero => simp
    | succ j ih =>
      rw [add_right_comm, pow_succ', mul_assoc]
      exact (hk (j+k) (Nat.le_add_left ..)).trans (mul_le_mul_of_nonneg_left ih hq.1)

section

variable [Era] [BaseStation]

/-- Twice log length. -/
def dbl (c : ℝ → ℝ) (t : ℝ) := 2 * stamp c (-t)

def rise (c : ℕ → ℝ → ℝ) (i : Slot) (p : V 4) :=
  dbl (c i.1) (wake i.2 p 0) - dbl (c i.1) (i.2 * P)

private def early (i : ℕ × ℕ) : Slot := (i.1, -(i.2:ℤ))

omit [Era] [BaseStation] in
private lemma early_tendsto : Tendsto early deepI deep :=
  (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).deeper

private def charge (Λ : ℕ → ℝ) (c : ℕ → ℝ → ℝ) (i : Slot) :=
  (weight i * Λ i.1) * Real.exp (dbl (c i.1) (i.2 * P))

private lemma decays [BaseOK] {Λ c}
    (tiny : Tendsto (fun n => price n * Λ n) atTop (𝓝 0))
    (starts : ∀ᶠ n in atTop, c n 0 = 0)
    (t : Tendsto (fun i => rise c i (tx (-P) 0)) deep (𝓝 (2 * -P))) :
    Tendsto (charge Λ c ∘ early) deepI (𝓝 0) := by
  obtain ⟨q, lo, hi⟩ := exists_between
    (show Real.exp (2 * -P) < 1 from Real.exp_lt_one_iff.mpr (by linarith only [BaseOK.P_pos]))
  apply contracts (fun n j => charge Λ c (early (n, j)))
    ⟨(Real.exp_pos _).le.trans lo.le, hi⟩
  · refine tiny.congr' ?_
    filter_upwards [starts] with n hn
    simp [charge, early, dbl, stamp, hn, weight, page, pageIndex]
  · have t := (move_ratio (-1)).mul t.rexp
    rw [one_mul] at t
    filter_upwards [early_tendsto.eventually (t.eventually (ge_mem_nhds lo))]
      with ⟨n, j⟩ h
    rw [show early (n, j+1) = move (-1) (early (n, j)) by
      simp [early, move, add_comm]]
    generalize early (n, j) = i at *
    let r := Real.exp (rise c i (tx (-P) 0))
    change weight (move (-1) i) / weight i * r ≤ q at h
    apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hr : 0 ≤ weight (move (-1) i) / weight i * r :=
      (mul_pos (div_pos (weight_pos _) (weight_pos _)) (Real.exp_pos _)).le
    nth_rw 1 [← Real.norm_of_nonneg hr, ← norm_mul]
    suffices weight (move (-1) i) / weight i * r * charge Λ c i =
        charge Λ c (move (-1) i) by rw [this]
    rw [charge, charge, mul_mul_mul_comm, ← mul_assoc _ (weight i),
      div_mul_cancel₀ _ (weight_pos i).ne']
    dsimp [r]
    rw [← Real.exp_add, rise, sub_add_cancel, time_wake, tx_zero]
    simp only [move, Int.cast_add, Int.cast_neg, Int.cast_one, add_mul, neg_mul, one_mul]

/-- Smallness of the potential. `Λ` is tapered in the artificial extension;
`exp (dbl ...)` adjusts to normalized variables. -/
lemma near_potential [BaseOK] {Λ : ℕ → ℝ} {c : ℕ → ℝ → ℝ}
    (tiny : Tendsto (fun n => price n * Λ n) atTop (𝓝 0))
    (starts : ∀ᶠ n in atTop, c n 0 = 0)
    {k : ℕ} (hr : ∀ p, TendsCAt k deep (rise c) (fun x => 2 * x 0) p)
    {a : ℝ} (ha : a ∈ Ioo 0 P) (p : V 4) :
    Near k deep weight
      (spread fun n x => Λ n * taper a (x 0) * Real.exp (dbl (c n) (x 0))) 0 0 p := by
  have ch := decays tiny starts
    ((hr (tx (-P) 0)).tendsto_apply tendsto_const_nhds)
  refine near_spread (b := 0) a (fun _ => rfl) (fun _ _ => rfl) ?_ p (.refl tendsCAt_fixed)
  intro p hp
  change Near _ _ _ _ (fun _ _ => 0) 0 p
  apply taper_cases ha hp
  · intro l _ off
    refine Near.refl tendsCAt_fixed |>.congr ?_ (.of_forall fun _ => rfl) (.refl ..)
    filter_upwards [off] with ⟨i, y⟩ e
    simp [spread, e]
  · intro l le earlySlots χ hχ eqn
    apply Near.of_small (tends_weight.mono_left le) tendsCAt_fixed
    have t : Tendsto (charge Λ c) l (𝓝 0) := by
      refine (ch.comp (deepen_tendsto.mono_left le)).congr' ?_
      filter_upwards [earlySlots] with i hi
      rw [Function.comp_apply, Function.comp_apply,
        show early (deepen i) = i by
          simp [early, deepen, Int.toNat_of_nonneg (neg_nonneg.mpr hi)]]
    have hx :=
      (hχ.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := p)
    refine (((tendsCAt_const t).mul hx.tendsCAt).mul
      (((hr p).filter_mono le).post (g := Real.exp) (by fun_prop))).congr ?_ ?_
    · filter_upwards [eqn] with ⟨i, y⟩ e
      simp only [charge, spread, e, sub_zero, smul_eq_mul]
      rw [mul_right_comm _ (Real.exp (dbl _ _)) (χ _), mul_assoc _ (Real.exp _) _,
        ← Real.exp_add, rise, add_sub_cancel]
      simp only [mul_assoc]
    · filter_upwards with y
      simp

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
