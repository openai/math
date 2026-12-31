module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase.Join
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.ReflectDecay

/-!
# Using a dispersed model

This file culminates in `PotentialOK` and `ImageOK`.

At a station, an era gives a net of rays ("cash"). We need
its prices including the one with a full derivative on the
weight, and an integrated approximation for the density
(against the fine tests) under the era law.

We work in the galaxy of the era law's pane. (In particular,
to evaluate the two-ended phase kernel we use that both ends
are together.) Thus the wide window is essentially one at
the station.

Compare ADS Xray and Yearly ("Replacing the hard pair by an energy density").
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section
section

open Ultra Micro RM Years Action Front WGeo Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Years.TimePrice RM.BudgetPrice

/-! ## Price with a full derivative -/

open Front.Tcook

theorem expense_mul {v : ℝ → ℝ} {w : ℝ → ℂ} {tc R A B : ℝ}
    (hw : ShortPath tc R A w)
    (hv : Tpath v) (hb : ∀ t, ‖v t‖ ≤ B) (hd : lpNorm (deriv v) 2 volume ≤ B) :
    lpNorm (v • w) 2 volume / √R + √R * lpNorm (deriv (v • w)) 2 volume ≤ 3 * A * B := by
  have hr := Real.sqrt_pos_of_pos hw.radius.1
  have h₁ : √R ≤ 1 := Real.sqrt_le_one.mpr hw.radius.2
  have ha := (norm_nonneg _).trans (hw.bound tc)
  have hb₀ := (norm_nonneg _).trans (hb tc)
  calc
    _ ≤ B * lpNorm w 2 volume / √R +
        √R * (B * lpNorm (deriv w) 2 volume + A * lpNorm (deriv v) 2 volume) := by
      gcongr
      · refine lp_mono_mul hb₀ hw.path.memLp fun t => ?_
        rw [Pi.smul_apply', norm_smul]
        exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)
      · refine lp_mono_mul₂ hb₀ ha hw.path.memLp_deriv hv.memLp_deriv fun t => ?_
        rw [deriv_smul (hv.differentiable _) (hw.path.differentiable _)]
        apply (norm_add_le ..).trans
        rw [norm_smul,norm_smul,mul_comm _ ‖w t‖]
        gcongr
        · exact hb t
        · exact hw.bound t
    _ ≤ B * (A * √R) / √R + √R * (B * (A / √R) + A * B) := by
      gcongr
      · exact hw.lp
      · exact hw.lp_deriv
    _ = B * A + B * A + √R * (A * B) := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ hr.ne', mul_add,
        mul_left_comm √R B,mul_div_cancel₀ _ hr.ne',← add_assoc]
    _ ≤ B * A + B * A + A * B :=
      add_le_add le_rfl (mul_le_of_le_one_left (by positivity) h₁)
    _ = _ := by ring

theorem cost_le_expense {e : Event} (hr : e.tile.R ∈ Ioc 0 1)
    {w : Strand} (hw : Tpath w.weight) : w.cost e ≤ w.expense e := by
  have hp := hr.1
  refine (T_le_atom _ hw).trans ?_
  unfold Tatom Tgraph pathMass Strand.expense
  rw [max_eq_right ((one_le_inv₀ hp).mpr hr.2)]
  generalize hx : lpNorm w.weight 2 volume = x
  generalize hy : lpNorm (deriv w.weight) 2 volume = y
  have hx₀ : 0 ≤ x := hx ▸ lpNorm_nonneg
  have hy₀ : 0 ≤ y := hy ▸ lpNorm_nonneg
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [sq]
  nth_rw 2 [show x/e.tile.R.sqrt + e.tile.R.sqrt*y =
      e.tile.R.sqrt * (e.tile.R⁻¹ * x + y) by
        field_simp; rw [Real.sq_sqrt hp.le]; ring]
  rw [← mul_assoc, add_mul, div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

/-! ## Cash -/

variable [Request] [Design]
section
variable [Moment]
local notation "L" => Period.len

def delta (e : Event) := fold e.center.1 - e.center.1

def bill (e : Event) (f : Flash) : Strand where
  path t := f.path (t + delta e)
  weight := (fun t => f.energy (t + delta e)) • (fun t => ((patch e).cutoff t : ℂ))

def cash (e : Event) (z : Era) : Net := z.map (bill e)

variable {g : Ray.Metric} {e : Event} (hg : Air g) (hr : e.tile.R ∈ Ioc 0 1)
local notation "R" => e.tile.R
local notation "tc" => Prod.fst e.center
local notation "χ" => LocalScale.cutoff (patch e)

theorem delta_deck (u : Event) : ∃ n : ℤ, delta u = n • L := by
  obtain ⟨n,h⟩ := exists_fold u.center.1
  exact ⟨n,by rw [delta,h]; ring⟩

theorem tight_fold {t} (h : |fold t| + |t| < L) : fold t = t := by
  obtain ⟨n,hn⟩ := exists_fold t
  by_cases hn₀ : n = 0
  · simp [hn, hn₀]
  have h₁ : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn₀
  have hh : |fold t - t| < L := (abs_sub ..).trans_lt h
  rw [hn, add_sub_cancel_left, zsmul_eq_mul, abs_mul, abs_of_pos Period.len_pos] at hh
  exact (hh.not_ge (le_mul_of_one_le_left Period.len_pos.le h₁)).elim

omit [Request] [Design] [Moment] in
theorem flash_nn (f : Flash) : 0 ≤ f.cost := add_nonneg lpNorm_nonneg lpNorm_nonneg

section
variable {f : Flash} (hf : f.Good (Ray.flow g))
include hf

theorem energy_path : Tpath f.energy :=
  ⟨hf.smooth,.of_support_subset_isCompact isCompact_Icc
    (fun _ ht => abs_le.mp (hf.supp _ ht))⟩

theorem energy_bound (t) : ‖f.energy t‖ ≤ f.cost := by
  apply le_of_sq_le_sq _ (flash_nn _)
  rw [sq f.cost]
  exact ((energy_path hf).eval_sq t).trans (mul_le_mul
    (le_add_of_nonneg_right lpNorm_nonneg) (le_add_of_nonneg_left lpNorm_nonneg)
    lpNorm_nonneg (flash_nn f))

include hr
open LocalScale

theorem bill_path : Tpath (bill e f).weight :=
  ((energy_path hf).shift _).smul ((patch e).cutoff_short hr).ofReal.path

theorem bill_price : (bill e f).expense e ≤ 3 * cutoffFee * f.cost := by
  have h := energy_path hf
  apply expense_mul ((patch e).cutoff_short hr).ofReal (h.shift _)
    (fun _ => energy_bound hf _)
  rw [h.deriv_shift, lp_shift _ h.memLp_deriv]
  exact le_add_of_nonneg_left lpNorm_nonneg

include hg
variable [Ray.FlowTheory]

omit hr in
theorem bill_fly : Fly (Ray.flow g) (bill e f).path := by
  change Fly _ (fun t => f.path (t + delta e))
  obtain ⟨n,hn⟩ := delta_deck e
  rw [hn]
  exact Fly.shift hf.ray hg n

theorem bill_good : (bill e f).Good e (Ray.flow g) where
  c1 := (bill_path hr hf).1
  supp := by
    intro t ht
    refine (patch e).cutoff_supp hr.1 t fun hn => ht ?_
    simp [bill,hn]
  ray _ _ := bill_fly hg hf _ _

end

def flashVal (f : Flash) (K : Surface) (t : ℝ) : ℂ :=
  f.energy t • K (t,(f.path t).1) (f.path t).2

def sectionAt (K : Surface) (t : ℝ) (v : Directions) : ℂ := K (t,v.1) v.2

variable [Ray.FlowTheory] {K : Surface} (hz : Zone e K)

section
variable {f : Flash} (hf : f.Good (Ray.flow g))
include hf

theorem flash_integrable (h : Ray.Good g) (hc : Continuous (Function.uncurry K)) :
    Integrable (flashVal f K) := by
  have hp := Fly.continuous hf.ray h
  exact ((energy_path hf).continuous.smul
    (hc.comp ((continuous_id.prodMk hp.fst).prodMk hp.snd))).integrable_of_hasCompactSupport
      (.smul_right (energy_path hf).supp)

include hg hr hz

omit [Ray.FlowTheory] hf hg hr in
theorem flash_shift (t : ℝ) : flashVal f K (t+delta e) =
    f.energy (t+delta e) • sectionAt K t (f.path (t+delta e)) := by
  obtain ⟨n,hn⟩ := delta_deck e
  unfold flashVal sectionAt
  rw [hn,show ∀ x, K (t + n • L,x) = K (t,x) from
    fun x => (hz.per.periodic x).zsmul n t]

omit [Ray.FlowTheory] in
theorem flash_center {t} (ht : flashVal f K (t + delta e) ≠ 0) : χ t = 1 := by
  rw [flash_shift hz] at ht
  obtain ⟨ht₁,ht₂⟩ := smul_ne_zero_iff.mp ht
  have hp : |t+delta e| ≤ L/4 := hf.supp _ ht₁
  have hq : |t - tc| ≤ 3*L/4 := by
    rw [show t - tc = (t + delta e) - fold tc by unfold delta; ring]
    exact (abs_sub ..).trans ((add_le_add hp (fold_bound _)).trans_eq (by ring))
  have h : |fold (t - tc)| ≤ 0.000001 * R := (le_max_left ..).trans (hz.pin _ _ ht₂)
  rw [tight_fold (by linarith only [hg.len,hr.2,h,hq])] at h
  exact (patch e).cutoff_one hr.1
    (h.trans (mul_le_mul_of_nonneg_right (by norm_num) hr.1.le))

theorem bill_integral : (bill e f).integral K = ∫ t, flashVal f K t := by
  rw [strand_integral hg.good hz.continuous (bill_good hg hr hf), ← slide (delta e) (flashVal f K)]
  congr 1
  funext t
  calc
    _ = χ t • flashVal f K (t + delta e) := by
      rw [flash_shift hz]
      simp only [bill, Pi.smul_apply', sectionAt, Complex.real_smul]
      ring
    _ = _ := by
      by_cases h : flashVal f K (t + delta e) = 0
      · rw [h,smul_zero]
      · rw [flash_center hg hr hz hf h, one_smul]

omit [Ray.FlowTheory] in
theorem flash_fold {t} (ht : t ∈ (patch e).time) :
    flashVal f K (t + delta e) =
      f.energy (fold t) • sectionAt K t (f.path (fold t)) := by
  obtain ⟨n,hn⟩ := delta_deck e
  rw [flash_shift hz, ← show fold (t + delta e) = fold t by rw [hn,fold_add_zsmul]]
  by_cases he : fold (t + delta e) = t + delta e
  · rw [he]
  have h : |t + delta e| ≤ L/2 + 0.001 := by
    rw [show t + delta e = fold tc + (t - tc) by unfold delta; ring]
    exact (abs_add_le ..).trans (add_le_add (fold_bound _) (ht.trans
      (mul_le_of_le_one_right (by norm_num) hr.2)))
  have hh := fold_bound (t + delta e)
  have hd := le_of_not_gt (mt tight_fold he)
  have hs (u) (hu : L / 4 < |u|) : f.energy u = 0 :=
    by_contra fun hn => hu.not_ge (hf.supp _ hn)
  rw [hs (t+delta e) (by linarith only [hg.len,hh,hd]),
    hs (fold _) (by linarith only [hg.len,h,hd]),
    zero_smul,zero_smul]

end

omit [Ray.FlowTheory] [Request] [Design] [Moment] in
theorem era_nn (z : Era) : 0 ≤ z.cost :=
  List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨_,_,rfl⟩; apply flash_nn)

variable {z : Era} (hf : ∀ f ∈ z, Flash.Good f (Ray.flow g))

include hf
omit [Ray.FlowTheory] in
theorem era_abs (t) {A : Directions → ℂ} (ha : ∀ v, ‖A v‖ ≤ 1) :
    ‖z.measure t A‖ ≤ z.cost := by
  induction z with
  | nil => simp [Era.cost, Era.measure]
  | cons f z ih =>
    simp only [List.forall_mem_cons] at hf
    change ‖f.energy t • A _ + Era.measure z t A‖ ≤ f.cost + Era.cost z
    refine (norm_add_le ..).trans (add_le_add ?_ (ih hf.2))
    rw [norm_smul]
    simpa only [mul_one] using mul_le_mul (energy_bound hf.1 t) (ha (f.path t))
      (norm_nonneg _) (flash_nn f)

include hg hr
theorem cash_good : (cash e z).Good e (Ray.flow g) := by
  intro w hw
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp hw
  exact bill_good hg hr (hf f hm)

omit [Ray.FlowTheory] hg in
theorem cash_price : (cash e z).credit e ≤ 3 * LocalScale.cutoffFee * z.cost := by
  rw [Net.credit,cash,List.map_map,Era.cost,← List.sum_map_mul_left]
  exact List.sum_le_sum fun f hm =>
    (cost_le_expense hr (bill_path hr (hf f hm))).trans (bill_price hr (hf f hm))

include hz
theorem cash_integral : (cash e z).integral K = z.integral K := by
  rw [Net.integral,cash,List.map_map, Era.integral]
  exact congrArg List.sum (List.map_congr_left fun f hm => bill_integral hg hr hz (hf f hm))

def tick (e' : Event) (z' : Era) (K' : Surface) (t : ℝ) :=
  (z'.map fun f => flashVal f K' (t+delta e')).sum

omit hr in
theorem era_tick : Integrable (tick e z K) ∧ (∫ t, tick e z K t) = z.integral K := by
  induction z with
  | nil =>
    change Integrable (fun _ : ℝ => (0:ℂ)) ∧ (∫ _ : ℝ, (0:ℂ)) = 0
    simp
  | cons f z ih =>
    simp only [List.forall_mem_cons] at hf
    obtain ⟨hi,he⟩ := ih hf.2
    have hf' := flash_integrable hf.1 hg.good hz.continuous
    have hi' := ((measurePreserving_add_right volume (delta e)).integrable_comp hf'.1).mpr hf'
    refine ⟨hi'.add hi, (integral_add hi' hi).trans ?_⟩
    rw [he]
    exact congrArg (· + _) (slide (delta e) (flashVal f K))

omit [Ray.FlowTheory]
theorem tick_center {t} (h : tick e z K t ≠ 0) : χ t = 1 := by
  by_contra hn
  refine h (List.sum_eq_zero ?_)
  simp only [List.mem_map]
  rintro _ ⟨f,hm,rfl⟩
  exact by_contra fun hh => hn (flash_center hg hr hz (hf f hm) hh)

theorem tick_fold (t) :
    tick e z K t = χ t ^ 2 • z.measure (fold t) (sectionAt K t) := by
  have h₁ : tick e z K t = χ t ^ 2 • tick e z K t := by
    by_cases h : tick e z K t = 0
    · rw [h,smul_zero]
    · rw [tick_center hg hr hz hf h,one_pow,one_smul]
  refine h₁.trans ?_
  by_cases h : χ t = 0
  · simp [h]
  have ht := (patch e).cutoff_supp hr.1 _ h
  exact congrArg (_ • ·) (congrArg List.sum
    (List.map_congr_left fun f hm => flash_fold hg hr hz (hf f hm) ht))

end

theorem era_sum [Moment] [Ray.FlowTheory] {g : Ray.Metric} (hg : Ray.Good g)
    {z : Era} (hf : ∀ f ∈ z, Flash.Good f (Ray.flow g))
    {J : Type} (s : Finset J) (K : J → Surface)
    (hc : ∀ j ∈ s, Continuous (Function.uncurry (K j))) :
    z.integral (∑ j ∈ s, K j) = ∑ j ∈ s, z.integral (K j) := by
  induction z with
  | nil => simp [Era.integral]
  | cons f z ih =>
    simp only [List.forall_mem_cons] at hf
    have eqn (u) : Era.integral (f::z) u =
        (∫ t, flashVal f u t) + Era.integral z u := rfl
    simp only [eqn,Finset.sum_add_distrib, ih hf.2]
    rw [← integral_finsetSum s (fun j hj => flash_integrable hf.1 hg (hc j hj))]
    simp only [flashVal, Finset.sum_apply, Finset.smul_sum]

/-! ## Redeeming the model -/
section
variable [Moment]

omit [Request] [Design] [Moment] in
theorem norm_cancel_test {a : ℝ} {x : ℂ} {d' : ℝ} (hd : 0 ≤ d')
    (h : ‖x‖ ≤ a * d') : ‖a⁻¹ • x‖ ≤ d' := by
  by_cases ha : a ≤ 0
  · have hx := norm_le_zero_iff.mp (h.trans (mul_nonpos_of_nonpos_of_nonneg ha hd))
    rwa [hx, smul_zero,norm_zero]
  · have hp := lt_of_not_ge ha
    rwa [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp]

theorem test_unit {e : Event} (hr : 0 < e.tile.R)
    {K : Surface} (hp : Pin e K) {a} (hq : QueryLip e K a) (t) :
    Test (patch e) (a⁻¹ • sectionAt K t) ∧
    sectionAt K t = a • (a⁻¹ • sectionAt K t) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro v
    rw [Pi.smul_apply]
    apply norm_cancel_test zero_le_one
    rw [mul_one]; exact hq.size ..
  · intro v w
    change _ ≤ _ / e.tile.R + _
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]
    refine norm_cancel_test (by positivity) ?_
    apply (hq.diff ..).trans_eq
    simp [queryDist,cdist,dist_nonneg]
  · intro v hv
    rw [Pi.smul_apply] at hv
    exact (le_max_right ..).trans ((hp _ _ (smul_ne_zero_iff.mp hv).2).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hr.le))
  · by_cases h : a = 0
    · subst a; rw [zero_smul]
      exact funext fun _ => norm_le_zero_iff.mp (hq.size ..)
    rw [smul_inv_smul₀ h]

theorem density_smul [StagePt] [RakePt] (s G ψ θ t A) (a : ℝ) :
    density s G ψ θ t (a • A) = a • density s G ψ θ t A := by
  simp only [density, densityPair, Finset.smul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_smul_comm,smul_comm]

omit [Request] [Design] [Moment] in
theorem era_smul (z : Era) (t A) (a : ℝ) :
    z.measure t (a • A) = a • z.measure t A := by
  simp only [Era.measure, Pi.smul_apply, Complex.real_smul, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun _ _ => mul_left_comm ..)

end

variable [Scene]

variable {e : Hy Event} {z : Hy Era} {K : Hy Surface} {a : Hy ℝ}
local notation "R" => e.tile.R
local notation "χ" => LocalScale.cutoff (patch e)

theorem central [PaneAPI] [GalaxyAPI] [BrightSky]
    (hr : Ev (R ≤ 1)) {i : HPane} (hi : Galaxy i (lord e))
    {t : Hy ℝ} (ht : Ev (t ∈ (patch e).time)) :
    WideFn i t ^ 2 - 1 ≺[coarse] 1 := by
  have hu : arc t e.center.1 ≲ 1 := by
    apply Bound.of_le (.of_forall (arc_nonneg ..))
    filter_upwards [ht, hr] with _ ht hr
    exact (arc_le ..).trans (ht.trans (show 0.001 * R ≤ 1 by linarith))
  have ha : arc t (mark i) ≲ d ^ (-0.5 : ℝ) := by
    apply (arc_tri_bound ..).trans (Bound.add _ hi.symm)
    exact (arc_tri_bound ..).trans ((hu.add (lord_cost' e)).trans (by price []))
  have hw : 1 - WideFn i t ≺[coarse] 1 := by
    simpa only [iteratedDeriv_zero, Pi.sub_apply, Pi.one_apply] using
      WideFn_center 0 (i := i) (t := t) (by price [ha])
  have eq : Ev (WideFn i t ^ 2 - 1 = (1-WideFn i t)^2 - 2*(1-WideFn i t)) :=
    .of_forall (by intro; ring)
  price [eq,hw]

variable [Yard]
local notation "flow" => Ray.flow Yard.dome

theorem cash_paid [Climate] [Ray.FlowTheory] (hr : Ev (R ∈ Ioc 0 1)) (hc : Cheap z flow) :
    Paid e (cash e z) z.cost where
  good := by
    filter_upwards [Climate.air,hr,hc.good] with _ g r h using cash_good g r h
  credit := by
    refine (Budget.Bound.of_le (.of_forall (page_credit_nn ..))
      (hr.and hc.good |>.mono fun ⟨r,h⟩ => cash_price r h)).trans ?_
    price []

theorem redeem [Climate] [Ray.FlowTheory] (hr : Ev (R ∈ Ioc 0 1)) (hc : Cheap z flow)
    (hz : Ev (Zone e K)) :
    Ev ((cash e z).integral K = z.integral K) := by
  filter_upwards [Climate.air,hr,hz,hc.good] with _ g r hz h using cash_integral g r hz h

variable [Pace] [Mosaic] [Stage] [RakeData]
variable {i : HPane} {x : Hy RunField}
local notation "G" => e.tile.G

class Teller [Kit] : Prop where
  replace [Span] [GoodSpan] {i : HPane} {u : Hy Event} {x : Hy RunField} {z : Hy Era}
      (he : Station u) (hi : Galaxy i (lord u))
      (hx : Acceptable x) (hc : Cheap z flow) (hm : EraLaw i (wavePart x) z)
      {K : Hy Surface} {a : Hy ℝ} (hk : Fine u K a) :
    ‖(deposit u x x).integral K - m • z.integral K‖ ≲[faint] m * a * N ^ (-1000 * nullGain)

section
variable [PaneAPI] [GalaxyAPI] [BrightSky] [SiteAPI]

section
variable [Span] [GoodSpan]
variable (he : Station e) (hi : Galaxy i (lord e))
variable (hc : Cheap z flow) {ψ : Hy Wave} (hm : EraLaw i ψ z)
include he hi hc hm

local notation "nudge" => (m * N ^ (-1 / (c 5.5 : ℝ)))

theorem redeem_test {t : Hy ℝ} (ht : Ev (t ∈ (patch e).time))
    {A : Hy (Directions → ℂ)} (ha : Ev (Test (patch e) A)) :
    ‖density (patch e) G ψ ψ t A - m • z.measure (fold t) A‖ ≲[faint] nudge := by
  have ha' : ‖z.measure (fold t) A‖ ≲[faint] N ^ (100 * b) := by
    refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hc.cost
    filter_upwards [ha,hc.good] with _ h g using era_abs g _ h.bound
  have hb := hm _ (he.play hi.halo).visit G (he.gear.mono And.left)
    (by price [he.same hi.halo]) _ ht _ ha
  apply (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub _ (z.model i t A) _))).trans
  refine hb.add ?_
  simp only [Era.model, ← sub_smul, ← mul_sub_one, norm_smul, Real.norm_eq_abs]
  price [ha', central (he.radius.mono And.right) hi ht]

def shake [UIdx] (u : Event) (x : Wave) (z : Era) (K : Surface) (t : ℝ) :=
  beat u x x K t - m • tick u z K t

variable [Climate] (hk : Fine e K a)
include hk
local notation "rate" => (nudge * (a * softTax / R))

section
omit [PaneAPI] [GalaxyAPI] [BrightSky] [GoodSpan] hi hm

theorem shake_eq :
    Ev (∀ t, shake e ψ z K t = χ t ^ 2 •
      (density (patch e) G ψ ψ t (sectionAt K t) - m • z.measure (fold t) (sectionAt K t))) := by
  filter_upwards [Climate.air,he.radius,hc.good,hk.zone (he.radius.mono And.left)]
    with _ g r h hz
  intro t
  rw [shake,tick_fold g r hz h,smul_sub,smul_comm m,beat_density]
  rfl

theorem shake_supp : Ev (Function.support (shake e ψ z K) ⊆ (patch e).time) := by
  filter_upwards [shake_eq (ψ := ψ) he hc hk,he.radius] with _ h r
  intro t ht
  refine (patch e).cutoff_supp r.1 t (fun hn => ht ?_)
  rw [h,hn]; simp

end

theorem shake_bound (t : Hy ℝ) : ‖shake e ψ z K t‖ ≲[faint] rate := by
  rcases ev_or.mp (.of_forall (Classical.em (t ∈ (patch e).time))) with ht | ht
  · obtain ⟨d',hd,hq⟩ := hk.query (he.radius.mono And.left)
    let A : Hy (Directions → ℂ) := d'⁻¹ • sectionAt K t
    have ha : Ev (Test (patch e) A ∧ sectionAt K t = d' • A) := by
      filter_upwards [he.radius,hk.pin,hq] with _ r p q using test_unit r.1 p q _
    have hb := redeem_test he hi hc hm ht (ha.mono And.left)
    refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
      ((hd.abs.mul hb).trans (.of_ev_eq (.of_forall (mul_comm ..))))
    filter_upwards [ha,shake_eq (ψ := ψ) he hc hk] with _ ha h
    rw [h,ha.2,density_smul,era_smul, smul_comm m, ← smul_sub, norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ ((patch e).cutoff_nonneg _) ((patch e).cutoff_le_one _))
  · refine (Budget.Bound.of_ev_eq ?_).trans .zero
    filter_upwards [ht,shake_supp (ψ := ψ) he hc hk] with _ ht h
    exact norm_eq_zero.mpr (by_contra fun hn => ht (h hn))

theorem shake_payment : ‖∫ t, shake e ψ z K t‖ ≲[faint] m * a * N ^ (-1000 * nullGain) := by
  obtain ⟨s,hs,hb,h⟩ := collect_unit (f := fun t => ‖shake e ψ z K t‖) (shake_bound he hi hc hm hk)
  have hx : Ev (‖∫ t, shake e ψ z K t‖ ≤ s * R) := by
    filter_upwards [h,hs,he.radius,shake_supp (ψ := ψ) he hc hk] with _ h hs hr hh
    exact patch_integral_bound hr.1.le hs hh (fun _ _ => h _)
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) hx).trans ?_
  unfold nullGain
  unfold softTax at hb
  price [hb,he.radius]

end

theorem teller [Kit] [Dues] [Climate] [Ray.FlowTheory] [Pages] [TimeAPI] [BaseAPI] :
    Teller where
  replace := by
    intro _ _ i e x z he hi hx hc hm K a hk
    refine (Budget.Bound.of_ev_eq ?_).trans (shake_payment he hi hc hm hk)
    have hz := hk.zone (he.radius.mono And.left)
    have hf := (Dues.paper_in hx).one.fits
    filter_upwards [Climate.air,hz,hf,hc.good,he.volumeLaw] with _ g hz hf h v
    have ht := hf.wmono (temp_le_full zero_le_one)
    obtain ⟨hi,he⟩ := era_tick g hz h
    have h₁ := v.beat_integrable ht ht hz.continuous
    have h₂ : Integrable (fun t => m • tick e z K t) := hi.smul m
    unfold deposit shake
    rw [beat_integral,hintegral_eq _ h₁,integral_sub h₁ h₂,
      integral_smul,he]

end

/-! ## A saving off the wall -/

omit [Request] [Design] [Scene] [Yard] [Pace] [Mosaic] [Stage] [RakeData] in
theorem flash_sum {z : Era} {F : Flash → ℂ} {b : ℝ} (h : ∀ f ∈ z, ‖F f‖ ≤ f.cost * b) :
    ‖(z.map F).sum‖ ≤ z.cost * b := by
  induction z with
  | nil => simp [Era.cost]
  | cons f z ih =>
    simp only [List.forall_mem_cons] at h
    change ‖F f + _‖ ≤ (f.cost + Era.cost z) * _
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add h.1 (ih h.2))

variable [Kit] [RawKit] [TieSym] [Span] [GoodSpan]

theorem cash_gain [Climate] [Ray.FlowTheory] [RayAPI]
    (he : Ready i e) (hr : Ev (R ∈ Ioc 0 1))
    (hs : Spacious e) (far : Ev (0.1 ≤ |ESU.z e.center|))
    (hx : Player i x) (hc : Cheap z flow) :
    ‖(cash e z).integral (rayPlate x e)‖ ≲[faint] z.cost * N ^ (-1000 * nullGain) := by
  let u : Hy ℝ := N ^ (-1000 * nullGain)
  let F : Hy (Flash → ℂ) := fun f => (bill e f).integral (rayPlate x e)
  have h (f : Hy Flash) (hf : Ev (f ∈ z)) : ‖F f‖ ≲[faint] f.cost * u := by
    have hg := hc.good.and hf |>.mono (fun ⟨h, hh⟩ => h _ hh)
    have hw : Ev ((bill e f).Good e flow) := by
      filter_upwards [Climate.air,hr,hg] with _ g r h using bill_good g r h
    have hp : (bill e f).expense e ≲[faint] f.cost := by
      refine (Budget.Bound.of_le ?_ (hr.and hg |>.mono
        (fun ⟨r,h⟩ => bill_price r h))).trans (by price [])
      refine .of_forall (add_nonneg (div_nonneg lpNorm_nonneg (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg))
    have hh := RayAPI.smooth he hs far hw hx
    simp only [crossA, Net.integral, List.map, List.sum_cons,List.sum_nil,add_zero] at hh
    exact hh.trans (hp.mul .rfl)
  have : Nonempty Flash := ⟨⟨fun _ => Classical.ofNonempty,0⟩⟩
  obtain ⟨C,hC,_,hb⟩ := faint.uniform (fun f => f ∈ z) (fun f => ‖F f‖) (fun f => f.cost * u) h
  have ht : Ev (‖(cash e z).integral (rayPlate x e)‖ ≤ z.cost * (C * |u|)) := by
    filter_upwards [hb] with _ hb
    rw [Net.integral,cash,List.map_map]
    apply flash_sum
    intro f hf
    refine (le_abs_self _).trans ((hb f hf).trans_eq ?_)
    rw [abs_mul,abs_of_nonneg (flash_nn _),mul_left_comm]
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ht).trans
    (.mul .rfl ((faint.bound_one.mpr hC).mul_left (.abs .rfl)))

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.teller

/-!
# Sharpening the phase budget

* A bandwidth argument shows that high-frequency waves are invisible
  to a point probe.
* When the two-ended kernel consumes a modeled wave pair, we can
  estimate it using the small cash credit instead. (The two ends are
  in the same galaxy.)
* Use both on a localized input and invoke the reduction in Join.
-/

section

open Ultra Micro RM Years Action Front WGeo Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Years.TimePrice RM.BudgetPrice

/-! ## Probe is blind to high frequency -/

section
variable [Period]

def bottom {I : Type} (p : ℝ) (x : CField I) : CField I :=
  fun j => if -p < -lam j.1 then x j else 0

def coneFee (n : ℕ) : ℝ := (1 + 3 * (1 - 0.3 : ℝ)⁻¹) ^ |(n:ℝ)|

variable {x : Wave} {p A B : ℝ}

theorem full_small (n : ℕ) (hp : 0 < p) (hx : Ball 1 x A) (hb : Ball 1 (bottom p x) B) :
    Ball (full (-(n:ℝ))) x (B + (p⁻¹)^n * A) := by
  have hlo := hb.wmono (full.le_one (neg_nonpos_of_nonneg (Nat.cast_nonneg n)))
  rw [← add_sub_cancel (bottom p x) x]
  refine hlo.add (hx.dom_mul (by positivity) fun j => ?_)
  rw [full_apply]
  simp only [Wt.one_apply,one_mul,Pi.sub_apply,bottom]
  split
  · rw [sub_self,norm_zero,mul_zero]; positivity
  · rename_i h
    rw [sub_zero, Real.rpow_neg (lam_pos _).le, Real.rpow_natCast, inv_pow]
    gcongr
    linarith

theorem temp_small [JointAPI] {x : RunField} {E : ℝ} (n : ℕ) (hp : 0 < p)
    (hx : Ball 1 x A) (hb : Ball 1 (bottom p (wavePart x)) B) (he : Ball 1 (ellPart x) E)
    (hc : InCone 0.3 (wavePart x)) :
    Ball (temp (n:ℝ))⁻¹ x (coneFee n * (B + (p⁻¹)^n * A) + E) := by
  have h₀ : Ball 1 (wavePart x) A := ((mbd_sumLeft 1).ap hx).mono (one_mul _).le
  have h := (mbd_coneCut_temp_full (show (0.3:ℝ) < 1 by norm_num) n).dag
  rw [dag_coneCut, ← full.neg, ← temp.neg] at h
  have hw := h.ap (full_small n hp h₀ hb)
  rw [hc.fixed] at hw
  have he' := he.wmono (temp.le_one (neg_nonpos_of_nonneg (Nat.cast_nonneg n)))
  rw [← temp.neg, ← sumPair_parts x]
  exact (((mbd_sumLeft_dag (tempFreq _)).ap hw).mono (one_mul _).le).add
    (((mbd_sumRight_dag (tempFreq _)).ap he').mono (one_mul _).le)

end

variable [Request] [Design] [Scene]

theorem Coin.pow {a : Hy ℝ} (h : Coin a) (n : ℕ) : Coin (a^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem high_tiny [Leak.BandAPI] [JointAPI] {x z : Hy RunField} {p k : Hy ℝ}
    (hx : Acceptable x) (hi : HighBand p (wavePart x)) (he : Moot (ellPart x))
    (hz : Leak.Bw N k z) (hp : Coin p) (hs : k ≺[faint] p) :
    ‖cbra x z‖ ≺[coarse] 1 := by
  have hb : Moot (bottom p (wavePart x)) := hi
  have wx := hx.motif.ball
  obtain ⟨X,hX,hx'⟩ := Coin.envelope wx.norm
  obtain ⟨Z,hZ,hz'⟩ := Coin.envelope hz.oball.norm
  have wz : OBall faint 1 z Z := RBall.iff.mpr ⟨hz.fits,hz'⟩
  have hm : k * p⁻¹ ≺[faint] 1 := by price [hp.pos,hs]
  refine Budget.decay hm (hX.mul hZ).poly.1 fun n => ?_
  have w := hz.temp_ball wz hZ.poly.2 n
  have h : Ev (‖cbra x z‖ ≤
      (coneFee n * (wnorm 1 (bottom p (wavePart x)) + (p⁻¹)^n * wnorm 1 x)
        + wnorm 1 (ellPart x)) * wnorm (temp n) z) := by
    filter_upwards [hp.pos,wx.fits,hb.fits,he.fits,hx.cone,w.fits]
      with _ hp hx hb he hc hz
    exact ((temp_small n hp hx.self hb.self he.self hc).cbar
      ((BarEven.temp _).inv)).pair_le hz.self
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) h).trans ?_
  have hp' : Coin p⁻¹ := by simpa only [one_div] using Coin.one.div hp
  have hC := (hp'.pow n).mul hX
  have hlo := hC.of_tiny (strict_of_little_one hb.norm)
  have hell := hC.of_tiny (strict_of_little_one he.norm)
  refine (Budget.Bound.mul (Budget.Bound.add
    ((Budget.Bound.const _).mul_left (hlo.add (.mul .rfl hx'))) hell) w.norm).trans ?_
  exact .of_ev_eq (.of_forall (by intro; rw [mul_pow]; ring))

variable [Kit] [Stage] [Pace] [Mosaic] [RawKit] [TieSym] [Yard]
  [SiteAPI] [PaneAPI] [RatesAPI] [Climate] [Ray.FlowTheory]
variable {e f : Hy Event} {i : HPane} {x y : Hy RunField} {z : Hy Era}

local notation "pe" => P (mark (lord e))
local notation "flow" => Ray.flow Yard.dome

section
variable [Span] [GoodSpan]

theorem dim_high [Leak.BandAPI] [JointAPI] [Timing] [KernelAPI]
    (he : Station e) (hx : Acceptable x)
    (hi : HighBand (pe * N ^ (-0.7 : ℝ)) (wavePart x))
    (hm : Moot (ellPart x)) {a} (ha : Coin a) :
    Gauss e (rayPlate x e) a := by
  have hp : Coin (pe * N ^ (-0.7 : ℝ)) :=
    (Coin.pace _).mul ⟨by price [],by price []⟩
  have hs : e.k ≺[faint] pe * N ^ (-0.7 : ℝ) := by price [he.head (.refl (lord e))]
  exact he.dim hx.motif (fun _ hz => high_tiny hx hi hm hz hp hs) ha

end

/-! ## Model in a plate -/

variable [RakeData] [Books] [Teller]
section
variable [Span] [GoodSpan]

theorem wire_model {w : Wire}
    (he : Station e) (hf : Station f) (hj : Ev (joins w e f))
    (hx : Acceptable x) (hc : Cheap z flow) (hm : EraLaw (lord e) (wavePart x) z) :
    Gauss e (link w e f (deposit f x x)) (m * N ^ (100 * b)) := by
  let K : Hy Surface := link w e f (deposit f x x)
  let L : Hy Surface := m • link w e f (cash f z)
  have hp := he.radiusCoin.pos
  have hk : Ev (Zone e K) :=
    (he.rates.transmit hf hj (Books.paid hf.toScheduled hx hx)).zone hp
  have hl : Glow e L (m * N ^ (100 * b)) :=
    ((he.rates.transmit hf hj (cash_paid hf.radius hc)).trans hc.cost).smul m
  have herr : Gauss e (K-L) (m * N ^ (100 * b)) := by
    refine gauss_abs weather hp ?_ fun y u => ?_
    · filter_upwards [hk,hl.zone hp] with _ h g using h.continuous.sub g.continuous
    have h := he.rates.reverse hf hj y u
    have hr := Teller.replace hf (wire_galaxy hj) hx hc hm h
    have eq := redeem hf.radius hc (h.zone hf.radiusCoin.pos)
    change ‖(deposit f x x).integral _ - m • (cash f z).integral _‖ ≲[faint] _
    refine (Budget.Bound.of_ev_eq ?_).trans (hr.trans ?_)
    · filter_upwards [eq] with _ h
      rw [h]
    · unfold nullGain
      price [hp]
  exact (herr.add hl.toGauss).congr (.of_forall (sub_add_cancel ..))

theorem duo_model
    (he : Station e) (hx : Acceptable x)
    (hc : Cheap z flow) (hm : EraLaw (lord e) (wavePart x) z) :
    Gauss e (duoPlate x x e) (m * N ^ (100 * b)) :=
  wheel_gauss fun _ _ hf hj => wire_model he hf hj hx hc hm

end

variable [Illuminated] [CastAPI] [Timing]
local notation "cost" => (N ^ ((10 : ℝ)^40 * b))
local notation "lamp" => (cost / pe)
local notation "small" => (N ^ ((10:ℝ)^30 * b) / pe)
local notation "big" => (N ^ (1000 * Years.eta) / pe)
local notation "trail" => (N ^ (-0.1 * eps) / pe)

section
variable [Span] [GoodSpan]

omit [Climate] [Ray.FlowTheory] [Teller] [Illuminated] [Timing] in
theorem strip_duo
    (he : Station e) {v sf tail : Hy RunField}
    (heq : Ev (x = v + sf + tail))
    (hf : Acceptable sf)
    (hh : Confined lam (pe * N ^ (-0.1 : ℝ)) (wavePart sf))
    (ht : Native (lord e) tail trail)
    (hy : Native (lord e) y big)
    (ha : Coin lamp)
    (hv : Gauss e (duoPlate v y e) lamp) : Gauss e (duoPlate x y e) lamp := by
  have g := (he.duo_confined .rfl hf (native_accept hy) hh _ ha).toGauss
  have t : Gauss e (duoPlate tail y e) lamp :=
    (he.duo_native .rfl ht hy).toGauss.trans (by price [])
  refine ((hv.add g).add t).congr ?_
  filter_upwards [heq] with _ h
  simp only [h,duoPlate,map_add,Pi.add_apply]

end

variable [Leak.BandAPI] [JointAPI] [KernelAPI]

theorem lamp_sharp [Span] [GoodSpan]
    (he : Station e) (hx : Native (lord e) x big)
    (extra : Native (lord e) x small ∨ Sharpen (lord e) x) :
    LampBudget e x cost := by
  rcases extra with h | h
  · exact (he.paid h (by price []) (by price [])).1
  have hp := Coin.pace (mark (lord e))
  have ha : Coin lamp := Coin.div ⟨by price [],by price []⟩ hp
  refine ⟨native_accept hx, ?_, ?_⟩
  · obtain ⟨z,hz,hi,hm⟩ := h.low
    have g := dim_high he ((native_accept hx).sub (native_accept hz)) hi hm ha
    refine (g.add ((he.ray_native hz).toGauss.trans (by price []))).congr ?_
    exact .of_forall (by intro; rw [map_sub,Pi.sub_apply,sub_add_cancel])
  · obtain ⟨v,sf,tail,z,heq,hv,hf,ht,hh,hm,hc⟩ := h.model
    have g : Gauss e (duoPlate v v e) lamp :=
      (duo_model he (native_accept hv) hc hm).trans
        (by price [Timing.P_upper (mark (lord e)),hp.pos])
    refine strip_duo he heq (native_accept hf) hh ht hx ha ?_
    exact (strip_duo he heq (native_accept hf) hh ht hv ha g).congr
      (Illuminated.lighting.mono fun s => congrFun (s.duo_swap ..) _)

attribute [local instance] recipe

theorem potentialOK [Press] [Certification] : PotentialOK where
  mirror := Certification.mirror
  scalar _ rF hx rx := Certification.scalar rF hx.motif.conorm rx
  pilot := Certification.pilot
  sharp hF hx wide extra :=
    Certification.budget hF hx ⟨by price [],by price []⟩ (by price [])
      fun _ he => lamp_sharp he (wide _) (extra _)

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.potentialOK

/-!
# The low soft force and its model

Finishes `ImageOK` (ADS Xray, Yearly).

* Project the test onto wall parity. This preserves localization
  in time or frequency.
* The kernel is a small sum of station kernels testing this projected
  state.
* In the soft force, to keep low events only, gain at higher
  frequencies:
    * near wall apply dispersion gain in the ray estimate;
    * off wall apply density replacement to reach smoother ray
      weights (on which one gains).
-/

section

open Ultra Micro RM Years Action Front WGeo Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Years.TimePrice RM.BudgetPrice

/-! ## Through the mirror -/

section
variable [Period] {I J : Type}

structure Walk (T : COp I I) : Prop where
  fin : T.RowFin
  pick (x) (q) : T x q ≠ 0 → ∃ p, x p ≠ 0 ∧ lam p.1 ≤ lam q.1 + 6

theorem Walk.block {T : COp I I} {U : COp J J} (h : Walk T) (g : Walk U) :
    Walk (sumDiag T U) where
  fin := rowFin_sumDiag h.fin g.fin
  pick x q hq := by
    rw [sumDiag_ap h.fin g.fin] at hq
    rcases q with ⟨k,i|j⟩
    · rw [← sumLeft_ap (sumPair _ _) (k,i),sumLeft_sumPair] at hq
      obtain ⟨p,hp,hs⟩ := h.pick _ _ hq
      rw [sumLeft_ap] at hp
      exact ⟨_,hp,hs⟩
    · rw [← sumRight_ap (sumPair _ _) (k,j),sumRight_sumPair] at hq
      obtain ⟨p,hp,hs⟩ := g.pick _ _ hq
      rw [sumRight_ap] at hp
      exact ⟨_,hp,hs⟩

theorem walk_of_mirror [Fintype I] [DecidableEq I] [Swap I] {R : Reflection → COp I I}
    {d' M} (h : MirrorAction d' M R) (hd : d' ≤ 6) (r) : Walk (R r) where
  fin := h.rowFin r
  pick x q hq := by
    obtain ⟨p,hp,hx⟩ := exists_of_ap_ne hq
    obtain ⟨he,_,hs⟩ := h.support r hp
    refine ⟨p,hx,?_⟩
    have hb : slam p.1.2 ≤ slam q.1.2 + 6 := by
      unfold slam
      exact_mod_cast (by omega : S3.deg p.1.2 + 1 ≤ S3.deg q.1.2 + 1 + 6)
    have ht := pow_le_pow_left₀ (slam_pos _).le hb 2
    apply le_of_sq_le_sq _ (by linarith [lam_pos q.1])
    rw [lam_sq,← he]
    linarith [lam_sq q.1,slam_le_lam q.1]

variable [MirrorOK]

theorem wall_walk : Walk (reflectRun .wall) := by
  have g := walk_of_mirror MirrorOK.state le_rfl .wall
  have h := walk_of_mirror MirrorOK.wave (by decide) .wall
  rw [reflectRun,reflectEll]
  exact h.block (g.block g)

theorem wall_bottom {p q : ℝ} (hs : q + 6 ≤ p) (x : RunField) (j) :
    ‖bottom q (testMirror x) j‖ ≤ ‖testMirror (bottom p x) j‖ := by
  rw [bottom]
  split
  · rename_i hj
    have hx (i) (hi : lam i.1 ≤ lam j.1 + 6) : bottom p x i = x i := by
      rw [bottom,ite_eq_left (by linarith)]
    have h : reflectRun .wall x j = reflectRun .wall (bottom p x) j := by
      by_contra hn
      have g : reflectRun .wall (x - bottom p x) j ≠ 0 := by
        rw [map_sub, Pi.sub_apply]; exact sub_ne_zero.mpr hn
      obtain ⟨i,g,hi⟩ := wall_walk.pick _ _ g
      exact g (by rw [Pi.sub_apply,hx i hi,sub_self])
    simp only [testMirror,Pi.smul_apply,Pi.add_apply]
    rw [h,hx j (by linarith)]
  · rw [norm_zero]; positivity

end

variable [Request] [Design] [Scene]
variable {i : HPane} {x : Hy RunField}

section
variable [Pace] [Kit] [CastAPI]

theorem wall_omb : OMB coarse 1 1 (reflectRun .wall) 1 :=
  .of_mbd (.of_forall Cast.Wall.reflect_mbd)

theorem mirror_near [GalaxyAPI] [BrightSky] (hx : Player i x) (hn : RM.Near x i) :
    RM.Near (testMirror x) i :=
  (hn.add (hn.op Cast.Wall.deep wall_omb hx.motif.ball)).smul (.const _)

theorem mirror_moot (hx : Moot x) : Moot (testMirror x) := by
  have hr : Moot (reflectRun .wall x) := (RBd.ap_right wall_omb hx).trans (by price [])
  exact ((hx.add hr).smul (.const _)).trans (by price [])

theorem mirror_high [MirrorOK] (hx : HighBand (N ^ (zed / 50)) x) :
    HighBand (N ^ (zed / 75)) (testMirror x) := by
  have h : Moot (testMirror (bottom (N ^ (zed / 50)) x)) := mirror_moot hx
  have hs : Ev (N ^ (zed / 75) + 6 ≤ N ^ (zed / 50)) := by price []
  change Moot (bottom _ _)
  refine h.dom fun j => ?_
  simp only [Wt.one_apply, one_mul]
  exact .of_le (.of_forall (norm_nonneg _)) (hs.mono fun h => wall_bottom h x j)

end

/-! ## Low station sum -/

attribute [local instance] recipe

variable [Mosaic]
section
variable [UIdx]

def small : Finset Event := events.filter fun u => u.k ≤ lowRadius

theorem mem_small (u) : u ∈ small ↔ u ∈ events ∧ u.k ≤ lowRadius := Finset.mem_filter

variable [Horizon]

def shelf := (stops tT).filter fun u => u.k ≤ lowRadius

variable [Kit] [Stage] [TieSym] [RawKit]

abbrev paneRay (e : Event) (x : RunField) := rayPlate (testMirror x) e

theorem low_small (x) : lowKern x = ∑ e ∈ small, paneRay e x := by
  funext y u
  rw [lowKern,lowProbe]
  simp only [Finset.sum_apply]; rfl

theorem low_linear : IsLinearMap ℂ lowKern where
  map_add x y := by
    simp only [low_small, ← Finset.sum_add_distrib,paneRay]
    change ∑ _e ∈ small, rayPlate (looking (x+y)) _e = _
    rw [map_add,map_add]; rfl
  map_smul c x := by
    simp only [low_small,Finset.smul_sum,paneRay]
    change ∑ _e ∈ small, rayPlate (looking (c • x)) _e = _
    rw [map_smul,map_smul]; rfl

theorem low_shelf (hs : small ⊆ spine) (x) :
    lowKern x = ∑ e ∈ shelf, paneRay e x := by
  rw [low_small]; symm
  refine Finset.sum_subset ?_ fun e he h => ?_
  · intro e he
    obtain ⟨he,h⟩ := Finset.mem_filter.mp he
    exact (mem_small _).mpr ⟨((mem_spine _).mp ((mem_stops ..).mp he).1).1,h⟩
  · refine silent_ray _ e (hs he) (by_contra fun hn => h ?_)
    exact Finset.mem_filter.mpr ⟨(mem_stops ..).mpr ⟨hs he,hn⟩,((mem_small _).mp he).2⟩

end

variable [Kit] [Stage] [TieSym] [RawKit]

theorem low_base [OpticsAPI] :
    Ev (∀ [Horizon], (∀ x : RunField, Per (lowKern x)) ∧ IsLinearMap ℂ lowKern) := by
  filter_upwards [OpticsAPI.actual] with _ h
  intro _
  refine ⟨fun x y => ?_,low_linear⟩
  funext u
  simp only [low_small,Finset.sum_apply]
  refine Finset.sum_congr rfl fun e he => ?_
  have g := h e ((mem_small _).mp he).1
  exact congrFun (congrFun (g.probe_per y) u) _

variable [Pace] [SiteAPI]
section
variable [Span]

theorem shelf_sum (x : Hy RunField) :
    Ev (lowKern x = ∑ e ∈ shelf, paneRay e x) := by
  have hs : Ev (∀ e ∈ small, e ∈ spine) := by
    rw [ev_forall]
    intro e
    rw [ev_imp]
    intro he
    have h := he.mono (fun h => (mem_small _).mp h)
    exact (scheduled_low (h.mono And.left) (h.mono And.right)).1.mem
  exact hs.mono fun h => low_shelf (fun _ hj => h _ hj) x

omit [Kit] [Stage] [TieSym] [RawKit] in
theorem few_shelf : Few shelf :=
  few_stops.subset (.of_forall fun he => (Finset.mem_filter.mp he).1)

omit [Kit] [Stage] [TieSym] [RawKit] in
theorem at_shelf {e : Hy Event} (h : Ev (e ∈ shelf)) :
    Station e ∧ Ev (e.k ≤ lowRadius) ∧ Ev (e.tile.R = 1) :=
  have he := h.mono fun h => Finset.mem_filter.mp h
  have g := station_of_mem (he.mono And.left)
  have hk := he.mono And.right
  ⟨g,hk,(scheduled_low g.event hk).2⟩

end

variable [Yard] [CastAPI] [RatesAPI]
variable {e : Hy Event} {z : Hy Era}
local notation "flow" => Ray.flow Yard.dome
local notation "liftTax" => (N ^ (1 / (c 5.6 : ℝ)))

section
variable [Span] [GoodSpan]

omit [SiteAPI] in
theorem Station.pane (he : Station e) (hx : Player i x) : Glow e (paneRay e x) 1 :=
  he.rates.player hx.mirror

theorem panes_cont (hx : Player i x) :
    Ev (∀ e ∈ shelf, Continuous (Function.uncurry (paneRay e x))) := by
  rw [ev_forall]
  intro e
  rw [ev_imp]
  intro h
  have g := (at_shelf h).1
  exact ((g.pane hx).zone g.radiusCoin.pos).mono fun hz => hz.continuous

section
variable [Climate] [Ray.FlowTheory]

theorem low_ray {f : Hy Flash} (hx : Player i x) (hf : Ev (f.Ray flow))
    {w : Hy (ℝ → ℂ)} (hw : Ev (SmallTest w)) :
    ‖∫ t, w t * lowKern x (t,(f.path t).1) (f.path t).2‖ ≲[faint] payment w := by
  let F : Hy (Event → ℝ → ℂ) :=
    fun e t => w t * paneRay e x (t,(f.path t).1) (f.path t).2
  have h : ‖∑ e ∈ shelf, ∫ t, F e t‖ ≲[faint] payment w := by
    refine few_shelf.norm_sum fun e he => ?_
    have g := (at_shelf he).1
    have glow := g.pane hx
    exact (glow.toGauss.ray g.radius (glow.zone g.radiusCoin.pos) hf hw).trans (by price [])
  refine (Budget.Bound.of_ev_eq ?_).trans h
  filter_upwards [shelf_sum x,panes_cont hx,weather,hf,hw] with _ he hc g h w'
  simp only [he, Finset.sum_apply, Finset.mul_sum]
  refine congrArg _ (integral_finsetSum _ fun e he => ?_)
  have hp := Fly.continuous h g
  exact (w'.path.continuous.mul
    ((hc e he).comp ((continuous_id.prodMk hp.fst).prodMk hp.snd))).integrable_of_hasCompactSupport
    (w'.path.supp.mul_right)

theorem via_era (hx : Player i x) (hc : Cheap z flow) :
    Ev (z.integral (lowKern x) = ∑ e ∈ shelf, z.integral (paneRay e x)) := by
  filter_upwards [shelf_sum x,panes_cont hx,weather,hc.good] with _ he h g hc
  rw [he]
  exact era_sum g hc _ _ h

omit [CastAPI] [RatesAPI] [GoodSpan] in
theorem era_leaf (he : Station e) {a : Hy ℝ} (hg : Glow e (paneRay e x) a)
    (hc : Cheap z flow) :
    ‖z.integral (paneRay e x)‖ ≲[faint] a * z.cost :=
  (Budget.Bound.of_ev_eq ((redeem he.radius hc (hg.zone he.radiusCoin.pos)).mono
    fun h => congrArg norm h.symm)).trans (hg.toGauss.testPaid (cash_paid he.radius hc))

theorem low_era (hx : Player i x) (hc : Cheap z flow) :
    ‖z.integral (lowKern x)‖ ≲[faint] z.cost :=
  (Budget.Bound.of_ev_eq ((via_era hx hc).mono (congrArg norm))).trans (few_shelf.norm_sum
    fun _ h =>
      have g := (at_shelf h).1
      (era_leaf g (g.pane hx) hc).trans (by price []))

end

theorem low_lip (hx : Player i x) :
    Ev (∀ y y' a a',
      ‖lowKern x y a‖ ≤ liftTax ∧
      ‖lowKern x y a - lowKern x y' a'‖ ≤ liftTax * (cdist y y' + dist a a')) := by
  simp only [ev_forall,ev_and]
  intro y y' a a'
  constructor
  · have h : ‖∑ e ∈ shelf, paneRay e x y a‖ ≲[faint] softTax := by
      refine few_shelf.norm_sum fun e he => ?_
      obtain ⟨g,_,hr⟩ := at_shelf he
      exact ((g.pane hx).size y a).trans (by price [hr])
    have hs : Ev (‖∑ e ∈ shelf, paneRay e x y a‖ ≤ liftTax) := by
      unfold softTax at h; price [h]
    filter_upwards [shelf_sum x,hs] with _ he h
    simpa only [he,Finset.sum_apply]
  · have h : ‖∑ e ∈ shelf, (paneRay e x y a - paneRay e x y' a')‖ ≲[faint]
        softTax * (cdist y y' + dist a a') := by
      refine few_shelf.norm_sum fun e he => ?_
      obtain ⟨g,_,hr⟩ := at_shelf he
      exact ((g.pane hx).diff y a y' a').trans
        (.of_ev_eq (hr.mono fun h => by rw [queryDist,h,div_one,div_one,one_mul]))
    have hs : Ev (‖∑ e ∈ shelf, (paneRay e x y a - paneRay e x y' a')‖ ≤
        liftTax * (cdist y y' + dist a a')) := by
      have hd : Ev (0 ≤ cdist y y' + dist a a') :=
        .of_forall (add_nonneg (cdist_nn ..) dist_nonneg)
      unfold softTax at h
      price [h,hd]
    filter_upwards [shelf_sum x,hs] with _ he h
    simpa only [he,Finset.sum_apply,← Finset.sum_sub_distrib]

omit [Yard] [RatesAPI] in
theorem low_medium [MirrorOK] [KernelAPI]
    (hx : Player i x) (hm : HighBand (N ^ (zed / 50)) x)
    (y : Hy ESU) (a : Hy S2) :
    ‖lowKern x y a‖ ≲[faint] N ^ (-zed / 500) := by
  have h := few_shelf.norm_sum (f := fun e => paneRay e x y a) fun e he =>
    (KernelAPI.probe (at_shelf he).1.cheap).medium (at_shelf he).2.1 hx.mirror
      (mirror_high hm) y a
  refine (Budget.Bound.of_ev_eq ?_).trans h
  filter_upwards [shelf_sum x] with _ he
  simp only [he,Finset.sum_apply]

theorem low_far [PaneAPI] [GalaxyAPI] [BrightSky]
    (hx : Player i x) (y : Hy ESU) (a : Hy S2)
    (h : ¬(arc (mark i) y.1 ≲ d ^ (-2 : ℝ)) ∨
      (RM.Near x i ∧ ¬(arc (mark i) y.1 ≲ d ^ (-0.5 : ℝ)))) :
    ‖lowKern x y a‖ ≺[coarse] 1 := by
  refine Coin.tiny fun t ht => ?_
  have hk : ‖∑ e ∈ shelf, paneRay e x y a‖ ≲[faint] t := by
    refine few_shelf.norm_sum fun e he => ?_
    obtain ⟨g,_,hr⟩ := at_shelf he
    rcases ev_or.mp (.of_forall (eq_or_ne (paneRay e x y a) 0)) with h₀|hne
    · exact (Budget.Bound.of_ev_eq (h₀.mono norm_eq_zero.mpr)).trans .zero
    have hc : arc (mark (lord e)) y.1 ≲ 1 := by
      refine (arc_tri_bound ..).trans ((lord_cost e).add (.of_le (.of_forall (arc_nonneg ..)) ?_))
      filter_upwards [hne,(g.pane hx).pin,hr] with _ hx hp hr
      rw [arc_comm]
      exact (le_max_left ..).trans ((hp _ _ hx).trans (by rw [hr]; norm_num))
    have ha : Agree (testMirror x) 0 (lord e) := by
      rcases h with h|⟨hn,h⟩
      · exact hx.mirror.around.away fun hg =>
          h ((arc_tri_bound ..).trans (Bound.add hg (hc.trans (by price []))))
      · exact (mirror_near hx hn).away fun hg =>
          h ((arc_tri_bound ..).trans (Bound.add hg (hc.trans (by price []))))
    have hb := g.rates.agree hx.mirror.motif ha _ (ht.div Coin.tax)
    exact (hb.size y a).trans (by price [hr,Coin.tax.pos])
  refine (Budget.Bound.of_ev_eq ?_).trans hk
  filter_upwards [shelf_sum x] with _ he
  simp only [he,Finset.sum_apply]

end

/-! ## Soft force -/

variable [RakeData] [PaneAPI] [EntryAPI] [RayAPI] [Pages] [DyadAPI]
variable {y : Hy RunField} {l : Hy ℝ}
local notation "priceAt" => P (mark i)
local notation "mass" => (m + priceAt * l ^ 2)
local notation "save" => (N ^ (-1000 * nullGain))
local notation "cost" => (mass * N ^ (-nullGain))

section
variable [Span] [GoodSpan]

omit [RatesAPI] [Pages] in
theorem base_player
    (he : Station e) (hi : Halo i (lord e))
    (hb : BaseRadius i e) (hs : Spacious e)
    (hy : Player i y) (hd : Dispersed i (wavePart y)) (hx : Player i x) :
    ‖(deposit e y y).integral (paneRay e x)‖ ≲[faint] priceAt * save := by
  simp only [deposit,book_integral]
  refine (few_pairs e).norm_sum fun z hz => ?_
  have h := he.shape hz
  have c := EntryAPI.credit h hy hy
  have s := EntryAPI.spread h (he.session hi hz hb) hy hy (.inl hd)
  exact ((RayAPI.probe (he.ready hi) ⟨c.1,c.2⟩ hx.mirror).gain (.inl ⟨hb,hs,s⟩)).trans
    (by price [he.size hz,he.same hi])

omit [RatesAPI] in
theorem base_event
    (he : Station e) (hi : Halo i (lord e))
    (hb : BaseRadius i e) (hs : Spacious e)
    (hy : Native i y l) (hd : Dispersed i (wavePart (l⁻¹ • y))) (hx : Player i x) :
    ‖(deposit e y y).integral (paneRay e x)‖ ≲[faint] cost := by
  let v : Hy RunField := l⁻¹ • y
  have g := base_player he hi hb hs (y := v) hy.player hd hx
  have eq : Ev (‖(deposit e y y).integral (paneRay e x)‖ =
      l ^ 2 * ‖(deposit e v v).integral (paneRay e x)‖) := by
    have hv : Ev ((l : ℂ) • v = y) := by
      simp only [Complex.coe_smul]; exact native_restore hy
    filter_upwards [hv,he.volumeLaw] with _ hv h
    rw [← hv]
    unfold deposit
    rw [map_smul,book_smul,h.book_symm,book_smul,norm_smul,norm_smul,
      Complex.norm_real,← mul_assoc, ← sq,Real.norm_eq_abs,sq_abs]
  unfold nullGain at *
  price [eq,g]

end

variable [GalaxyAPI] [BrightSky] [Books] [Climate] [Ray.FlowTheory] [Teller]

section
variable [Span] [GoodSpan]

def savedValue [UIdx] (e : Event) (z : Era) (x : RunField) :=
  if e.k ≤ lowRadius then m • z.integral (paneRay e x) else 0

omit [PaneAPI] [EntryAPI] [RayAPI] [Pages] [DyadAPI] [Teller] in
theorem far_event (he : Station e) (hi : ¬ Galaxy i (lord e))
    (hy : Native i y l) (hc : Cheap z flow)
    (hx : Player i x) (hn : RM.Near x i) :
    ‖(deposit e y y).integral (paneRay e x) - savedValue e z x‖ ≲[faint] cost := by
  have ha := native_accept hy
  have hd : Dark e (paneRay e x) :=
    he.rates.agree hx.mirror.motif ((mirror_near hx hn).away hi)
  have h : ‖(deposit e y y).integral (paneRay e x)‖ ≺[coarse] 1 :=
    Coin.tiny_mul (he.poly_book ha ha) fun _ ht =>
      (hd _ ht).test (Books.paid he.toScheduled ha ha).good
  have r : ‖z.integral (paneRay e x)‖ ≺[coarse] 1 := by
    refine Coin.tiny_mul (b := z.cost) ?_ fun _ ht => era_leaf he (hd _ ht) hc
    price [hc.cost.mono (Budget.subpow_le_poly ..)]
  have hle : Ev (‖(deposit e y y).integral (paneRay e x) - savedValue e z x‖ ≤
      ‖(deposit e y y).integral (paneRay e x)‖ + |m| * ‖z.integral (paneRay e x)‖) := by
    refine .of_forall ?_
    intro
    refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
    rw [savedValue]
    split
    · rw [norm_smul,Real.norm_eq_abs]
    · rw [norm_zero]; positivity
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) hle).trans ?_
  unfold nullGain
  price [h,r]

theorem station_event (he : Station e)
    (hy : Native i y l) (hd : Dispersed i (wavePart (l⁻¹ • y)))
    (hm : EraLaw i (wavePart y) z) (hc : Cheap z flow)
    (hx : Player i x) (hn : RM.Near x i) :
    ‖(deposit e y y).integral (paneRay e x) - savedValue e z x‖ ≲[faint] cost := by
  by_cases hi : Galaxy i (lord e)
  case neg => exact far_event he hi hy hc hx hn
  have hp := he.pane hx
  have h : ‖(deposit e y y).integral (paneRay e x) - m • z.integral (paneRay e x)‖ ≲[faint] cost :=
    (Teller.replace he hi (native_accept hy) hc hm hp.toFine).trans (by unfold nullGain; price [])
  rcases ev_or.mp (.of_forall (le_or_gt e.k lowRadius)) with hk | hk
  · exact (Budget.Bound.of_ev_eq (hk.mono fun h => by rw [savedValue,ite_eq_left h])).trans h
  have hs := he.spacious hk
  suffices g : ‖(deposit e y y).integral (paneRay e x)‖ ≲[faint] cost from
    (Budget.Bound.of_ev_eq (hk.mono fun h => by rw [savedValue,ite_eq_right h.not_ge,sub_zero])).trans g
  rcases ev_or.mp (.of_forall (le_total |ESU.z e.center| 0.1)) with near|far
  · exact base_event he hi.halo (he.base near) hs hy hd hx
  have hz := redeem he.radius hc (hp.zone he.radiusCoin.pos)
  have h' : ‖z.integral (paneRay e x)‖ ≲[faint] z.cost * save :=
    (Budget.Bound.of_ev_eq (hz.mono fun h => congrArg norm h.symm)).trans
      (cash_gain (he.ready hi.halo) he.radius hs far hx.mirror hc)
  have hg : ‖m • z.integral (paneRay e x)‖ ≲[faint] cost := by
    simp only [norm_smul,Real.norm_eq_abs]
    unfold nullGain at *
    price [h',hc.cost]
  simpa only [sub_add_cancel] using nadd h hg

theorem low_soft
    (hy : Native i y l) (hd : Dispersed i (wavePart (l⁻¹ • y)))
    (hm : EraLaw i (wavePart y) z) (hc : Cheap z flow)
    (hx : Player i x) (hn : RM.Near x i) :
    ‖softTerm y y x - m • z.integral (lowKern x)‖ ≲[faint] cost := by
  have h : ‖∑ e ∈ stops tT, ((deposit e y y).integral (paneRay e x) - savedValue e z x)‖
      ≲[faint] cost :=
    few_stops.norm_sum fun _ he => station_event (station_of_mem he) hy hd hm hc hx hn
  refine (Budget.Bound.of_ev_eq ?_).trans h
  filter_upwards [via_era hx hc] with _ he
  rw [soft_eq,he,Finset.smul_sum,shelf, Finset.sum_filter, Finset.sum_sub_distrib]
  rfl

end

theorem imageOK [OpticsAPI] [MirrorOK] [KernelAPI] : ImageOK where
  soft := low_soft
  low_base := low_base
  low_ray hx hf _ hw h := low_ray hx hf ((hw.and h).mono fun g => ⟨g.1,g.2⟩)
  low_era := low_era
  low_lip := low_lip
  low_far hx a h := (low_far hx _ a h).little
  low_medium := low_medium

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.imageOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase
