module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.BridgeDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Hidden
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BridgeLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerHours
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCanals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Prepared
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Deck
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Naked geometry for feedback

On each lane the geometry is ready before feedback: it determines
an initial rack (including clocks), and budget for anchor training.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Ell J.Anchor Glide Stage

open T.Round

section Budget
variable [Request] [Design] [Forecast] [Block]

def budget (l : Lane) : Purse where
  freq := firstF l
  pos := mul_pos l.startWt_pos (Nat.cast_pos.mpr (zero_lt_one.trans firstMenu.one_lt_ratio))
  fee := match l with | .main => s 579.2 | .disk _ => s 471
  target := match l with | .main => s 579.5 | .disk _ => s 471.8

/-- Budget arithmetic. -/
scoped macro "bridge_budget " "[" args:term,* "]" : tactic =>
  `(tactic| (
    try simp (disch := decide +kernel) only
      [Purse.E, Purse.top, budget, firstF, Lane.startWt, reduceCtorEq, ↓reduceIte,
       Menu.ratio, firstMenu_v]
    all_goals price [$args,*]
  ))

lemma budget_good [Forecast.Ready] (l : Lane) : (budget l).Good := by
  cases l <;> constructor <;> bridge_budget []

lemma budget_charge [Forecast.Ready] (l : Lane) (r : ℝ) :
    charge l r = r * (budget l).E := by
  rw [charge, firstMenu_v (by decide +kernel)]
  exact mul_left_comm ..

section
variable [Bell]
variable (l : Lane)

lemma budget_par :
    (Ext.Dawn.slip l).year.junction = (budget l).par := by
  unfold Year.junction Purse.par
  congr 1
  · exact Ext.Dawn.page_eq _
  · dsimp only [Slip.year, Year.f]
    rw [Ext.Dawn.page_eq, Ext.Dawn.x_eq]
    rfl

/-- Axial frequency multiplier. -/
def cogwheel : K := if l = .main then 1 else mzZ

lemma axle_ok [Forecast.Ready] :
    (Ext.Dawn.slip l).Axle (cogwheel l) := by
  have e :
      (budget l).par.fy (-(budget l).par.geom) ≤ mzVal := by
    rw [J.Params.geom, (budget l).v (by decide +kernel)]
    change (budget l).freq * _ ≤ -(3/2) * hVal
    cases l <;> bridge_budget []
  constructor
  · unfold cogwheel
    split; exact zero_lt_one; exact mz_pos
  · unfold cogwheel
    split; exact .one; exact mz_int
  · rw [budget_par]
    apply Price.mono _ e
    unfold cogwheel
    split
    · exact Price.one.mono mzVal_neg.le
    · exact mz_exact.price

def rack (n : Naked) : Rack where
  p := (budget l).par
  clk := (Ext.Dawn.slip l).junction (cogwheel l)
  spine := n.spine
  spot := n.spot
  lam := 0
  ε := s 410

lemma rack_valid [Forecast.Ready] [Ridge] [Loop] {n : Naked} (h : n.Good l) :
    (rack l n).Valid where
  pos := show (0 : ℝ) < s 410 by price []
  width := le_trans
    (show (s 410 : ℝ) ≤ (budget l).fee by price [(budget_good l).bottom])
    ((budget l).par_min (budget_good _))
  spine := h.regular.toRegular
  flown := h.flown
  spot := h.j
  clk := show (rack l n).clk.Valid (budget l).par from
    budget_par l ▸ (Ext.Dawn.timing _).junction_valid (axle_ok l)
  axial := (axle_ok l).int
  fast := (Ext.Dawn.timing _).junction_fast
  lam := Price.zero
  vac := h.vacuum

lemma rack_fee [Forecast.Ready] (n : Naked) :
    toll * (rack l n).ε ≤ (budget l).fee := by
  change 2 ^ 100 * (s 410 : ℝ) ≤ _
  price [(budget_good l).bottom]

end

end Budget

/-! ## A trip at constant pitch -/

section Loop

variable [Zoom] {b : Spine K} {w : ℝ}

private lemma angle (x : K) : ∃ a, |a| ≤ 4 ∧ Turn (x + a) := by
  let p := 2*K.pi
  obtain ⟨z, hz, le⟩ := IntK.exists_nearest (x / p)
  have pos : 0 < p := mul_pos zero_lt_two K.pi_pos
  refine ⟨z*p - x, ?_, ?_⟩
  · rw [abs_sub_comm]
    have e := mul_le_mul_of_nonneg_right le pos.le
    rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, sub_mul, div_mul_cancel₀ _ pos.ne'] at e
    have hi : K.pi ≤ (4 : K) := by
      simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
    exact e.trans (by unfold p; karith [hi])
  · change IntK ((x+(z*p-x))/p)
    rw [add_sub_cancel, mul_div_cancel_right₀ _ pos.ne']
    exact hz

private lemma chart_eqtor (reg : b.Regular w) {q} (hq : q ∈ b.band) (t : Turn (q 3)) :
    b.chart q 3 = 0 := by
  let u := slide (-2 * q 0) (-2 * q 1) q
  have h : b.chart u = b.chart (Glide.flip q) := by
    have h₁ : u 2 = q 2 := add_zero _
    have hu : u ∈ b.band := show b.Wide (u 2) from h₁.symm ▸ hq
    apply (reg.chart_eq hu (show Glide.flip q ∈ b.band from hq)).mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((q 0 + -2 * q 0) - -q 0) = 0; karith
    · show IntK (((q 1 + -2 * q 1) - -q 1) / _)
      rw [show _ - -q 1 = 0 from by karith, zero_div]
      exact IntK.zero
    · exact sub_eq_zero.mpr h₁
    · show IntK (((q 3 + 0) - -q 3) / _)
      rw [add_zero, sub_neg_eq_add, add_div]
      exact IntK.add t t
  rw [reg.chart_slide hq, reg.chart_flip hq] at h
  have eq : b.chart q 3 = -b.chart q 3 := congrFun h 3
  karith [eq]

variable [IntegrationTheory] [GenericAPI.SizeTheory]

lemma lip {f f' : K → KV 4} {c : K} (hc : 0 ≤ c) (lift : LiftsOn f Set.univ)
    (dg : ∀ t i, HasDifZ (fun u => f u i) t 1 (f' t i))
    (bound : ∀ t i, |f' t i| ≤ c) (t u : K) :
    Cart.size (f u - f t) ≤ c * |u - t| := by
  rw [Cart.size_le_iff]
  refine ⟨mul_nonneg hc (abs_nonneg _), ?_⟩
  rintro ⟨i, ⟨⟩⟩
  change |f u i - f t i| ≤ _
  wlog h : t ≤ u generalizing t u
  · rw [abs_sub_comm u, abs_sub_comm]
    exact this _ _ (le_of_not_ge h)
  rcases h.eq_or_lt with e|lt
  · subst u; simp
  obtain ⟨v, _, eq⟩ := mean_valueZ lt ((lift.apply i).mono (Set.subset_univ _))
    (f' := fun t => f' t i) (fun x _ => dg x i)
  rw [eq, abs_mul]
  exact mul_le_mul_of_nonneg_right (bound v i) (abs_nonneg _)

lemma trip [ArcTheory]
    {h : K} (reg : b.Regular w) (short : b.len ≤ h.sqrt.sqrt)
    (jacobi : ∀ q ∈ b.band, ∀ i, |Glide.jac b.chart q i 3| ≤ 3*b.len)
    {x} (hx : x ∈ b.tube) :
    ∃ y : KV 4, y 3 = 0 ∧ b.pitch y = b.pitch x ∧
      Canals.Trail h {z | b.pitch z = b.pitch x} x y 12 := by
  obtain ⟨q, hq, rfl⟩ := reg.onto hx
  obtain ⟨a, ha, ang⟩ := angle (q 3)
  let v : KV 4 := a • Pi.single 3 1
  let line (t : K) := q + t • v
  let f := b.chart ∘ line
  have fix2 (t) : line t 2 = q 2 := by simp [line, v]
  have inside (t) : line t ∈ b.band := show b.Wide _ from fix2 t ▸ hq
  have angle1 : Turn (line 1 3) := by simpa [line, v] using ang
  have lift : LiftsOn f Set.univ :=
    reg.chart_reg.lifts.comp ((LiftsOn.const q).add (.smul .id (.const v))) (fun _ _ => inside _)
  refine ⟨f 1, chart_eqtor reg (inside _) angle1,
    (reg.pitch_chart (inside _)).trans ((fix2 _).trans (reg.pitch_chart hq).symm),
    .single ?_⟩
  refine ⟨by norm_num, f, by simp [f, line], rfl, ?_, lift.mono (Set.subset_univ _), ?_⟩
  · intro t _
    exact (reg.pitch_chart (inside t)).trans ((fix2 t).trans (reg.pitch_chart hq).symm)
  intro s _ t _
  rw [map_ofNat]
  have pos := reg.len.pos
  have cost : Cart.size (f t - f s) ≤ 12 * b.len * |t-s| := by
    refine lip (f' := fun u i => a * Glide.jac b.chart (line u) i 3) (by karith [pos]) lift ?_ ?_ s t
    · intro u i
      have df : HasDifZ line u 1 v := by
        simpa using ((HasDifZ.const q).add ((HasDifZ.id (x := u) (v := 1)).smul (.const v)))
      have hol : HolAt (fun q => b.chart q i) (line u) :=
        ⟨_, (reg.chart_reg.hol _ (inside u)).apply i⟩
      exact (hol.hasDifZ_comp df).congr_value (hol.difZ_dir_smul _ _)
    · intro u i
      rw [abs_mul]
      exact (mul_le_mul ha (jacobi _ (inside u) i) (abs_nonneg _) (by karith)).trans (by karith)
  exact ⟨cost.trans (mul_le_mul_of_nonneg_right (by karith [reg.len_small]) (abs_nonneg _)),
    fun _ _ => cost.trans (by karith [short * abs_nonneg (t-s)])⟩

end Loop

/-! ## Invariant level sets -/

open Ultra

section
variable [Zoom]

def Score (f : KV 4 → K) : Prop :=
  ∃ g : Hy (V 4 → ℝ), Ev (PlainPitch g) ∧ ModelsOn f g Set.univ

namespace Score

variable {f g : KV 4 → K}

lemma const (c : K) : Score (fun _ => c) :=
  ⟨fun [_] _ => rep c,
    .of_forall ⟨continuous_const, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
    fun _ _ _ _ => Reads.rep c⟩

lemma sub (hf : Score f) (hg : Score g) : Score (fun x => f x - g x) := by
  obtain ⟨f, hf, mf⟩ := hf
  obtain ⟨g, hg, mg⟩ := hg
  refine ⟨fun [_] x => f x - g x, ?_, fun _ hx _ r => (mf hx r).sub (mg hx r)⟩
  exact (hf.and hg).mono fun ⟨a, b⟩ => ⟨a.continuous.sub b.continuous,
    fun t x => congrArg₂ _ (a.time t x) (b.time t x),
    fun z x => congrArg₂ _ (a.rot z x) (b.rot z x),
    fun x => congrArg₂ _ (a.rev x) (b.rev x)⟩

lemma lesser (hf : Score f) (hg : Score g) : Score (fun x => min (f x) (g x)) := by
  obtain ⟨f, hf, mf⟩ := hf
  obtain ⟨g, hg, mg⟩ := hg
  refine ⟨fun [_] x => min (f x) (g x), ?_, fun _ hx _ r => (mf hx r).min (mg hx r)⟩
  exact (hf.and hg).mono fun ⟨a, b⟩ => ⟨a.continuous.min b.continuous,
    fun t x => congrArg₂ _ (a.time t x) (b.time t x),
    fun z x => congrArg₂ _ (a.rot z x) (b.rot z x),
    fun x => congrArg₂ _ (a.rev x) (b.rev x)⟩

lemma level [AxK.Theory] {ι : Type} [Finite ι] {f : ι → KV 4 → K}
    (hf : ∀ i, Score (f i)) :
    ∃ S : Hy (Set (V 4)), Ev (Region S) ∧
      (∀ {x}, x ∈ hull S → ∃ i, 0 ≤ f i x) ∧
      ∀ {x}, AxK.srad x ∈ Set.Ioo (11/4) 4 → (∃ i, 0 < f i x) → x ∈ Canals.kernel S := by
  choose g hg mg using hf
  let S : Hy (Set (V 4)) := fun [_] =>
    {x | Ax.srad x ∈ Set.Ioo (11/4) 4 ∧ ∃ i, 0 < g i x}
  refine ⟨S, ?_, ?_, ?_⟩
  · have all : Ev (∀ i, PlainPitch (g i)) := Filter.eventually_all.mpr hg
    filter_upwards [all] with u G
    exact ⟨fun _ hx => ⟨le_trans (by norm_num) hx.1.1.le, hx.1.2.le⟩,
      fun _ _ ⟨a, i, b⟩ => ⟨by rwa [Ax.srad_shiftT], i, by rwa [(G i).time]⟩,
      fun _ _ ⟨a, i, b⟩ => ⟨by rwa [Ax.srad_rot], i, by rwa [(G i).rot]⟩,
      fun _ ⟨a, i, b⟩ => ⟨by rwa [Ax.srad_rev], i, by rwa [(G i).rev]⟩⟩
  · rintro x ⟨y, r, ev⟩
    by_contra! h
    have all : Ev (∀ i, g i y < 0) :=
      Filter.eventually_all.mpr (fun i => (mg i trivial r).ev_lt .zero (h i))
    obtain ⟨u, b, _, i, c⟩ := (all.and ev).exists_point
    exact (b i).asymm c
  · rintro x hx ⟨i, hi⟩ y r
    have reads := AxK.model_srad trivial r
    have q : Reads (11/4 : K) (fun [_] => (11/4 : ℝ)) :=
      (Reads.ofNat 11).div (.ofNat 4) (by norm_num : (4 : K) ≠ 0)
    filter_upwards [q.ev_lt reads hx.1, reads.ev_lt (.ofNat 4) hx.2,
      (mg i trivial r).ev_pos hi] with u a b c
    exact ⟨⟨a, b⟩, i, c⟩

end Score

lemma tube_rad [AxK.Theory] {b : Spine K} {w : ℝ} (reg : b.Regular w)
    {x} (hx : x ∈ b.tube) :
    AxK.srad x ∈ Set.Ioo (11/4) 4 := by
  obtain ⟨c, z⟩ := reg.locus hx
  have c := abs_lt.mp c
  have z := abs_lt.mp z
  constructor
  · karith [AxK.cylrad_le x, c.1]
  · have c₁ : AxK.cylrad x < 3.1 := by karith [c.2]
    have c₂ : 0 < 3.1 + AxK.cylrad x := by karith [c.1]
    apply lt_of_not_ge
    intro h
    karith [AxK.srad_sq' x, c₁*c₂, z.1*z.2, h, sq_nonneg (AxK.srad x - 4)]

end

/-! ## Routes -/

namespace Deck
open scoped Extensions.Matrix

variable [Request] [Design] [Forecast] [Block]
variable {ι : Type} {d : Deck ι} {r : ℝ} {z : Side} {x y : KV 4}

/-- Extra geometry of the racks. -/
structure Navigable (d : Deck ι) : Prop where
  score (i) : Score (d.pitch i)
  short (i) : (d.rack i).spine.len ≤ hZ.sqrt.sqrt
  bound (i) : ∀ q ∈ (d.rack i).spine.band, ∀ j,
    |Glide.jac (d.rack i).spine.chart q j 3| ≤ 3*(d.rack i).spine.len

private def signed (d : Deck ι) (z : Side) (i) (x) :=
  match z with
  | .pos => d.pitch i x
  | .neg => 0 - d.pitch i x

private def depth (d : Deck ι) (z : Side) (i) (x) :=
  min (d.signed z i x) (mon d.b.fee - d.signed z i x)

private lemma shell_iff : x ∈ d.shell z r ↔ ∃ i, mon r ≤ d.depth z i x := by
  refine exists_congr (fun i => ?_)
  rw [depth, le_min_iff, le_sub_iff_add_le']
  cases z <;> simp only [signed, Side.has, zero_sub]
  all_goals constructor
  · rintro ⟨a, b, c⟩; rw [abs_of_nonneg c] at a b; exact ⟨b, a⟩
  · rintro ⟨a, b⟩; have c := (mon_pos r).le.trans a; rw [abs_of_nonneg c]; exact ⟨b, a, c⟩
  · rintro ⟨a, b, c⟩; rw [abs_of_nonpos c] at a b; exact ⟨b, a⟩
  · rintro ⟨a, b⟩
    have c := neg_nonneg.mp ((mon_pos r).le.trans a)
    rw [abs_of_nonpos c]
    exact ⟨b, a, c⟩

private lemma score_depth (nav : d.Navigable) (i) : Score (d.depth z i) := by
  have h : Score (d.signed z i) := by
    cases z
    · exact nav.score i
    · exact (Score.const _).sub (nav.score i)
  exact h.lesser ((Score.const _).sub h)

namespace Qualified

variable [KRespond] (g : d.Qualified)
include g
variable {i : ι}

private lemma depth_tube (hx : mon r ≤ d.depth z i x) :
    x ∈ (d.rack i).spine.tube := by
  apply g.tube i (g.pitch_berth _)
  obtain ⟨a, b⟩ := le_min_iff.mp hx
  apply abs_le.mpr
  cases z <;> simp only [signed] at a b <;> constructor <;> karith [a, b, mon_pos r]

private lemma cube_depth [GenericAPI.SizeTheory] (hr : d.b.fee ≤ r)
    (hx : mon r ≤ d.depth z i x)
    (hy : y ∈ Canals.cube x (mon (10^20 * r)).sqrt) :
    mon (2*r) < d.depth z i y := by
  rw [K.sqrt_mon] at hy
  have hy' : y ∈ disc (3*r) x :=
    (show Price _ (y-x) from fun j =>
      Price.of_mon ((Cart.size_le_iff.mp hy).2 ⟨j, ()⟩)).high (by karith [hr, g.fee_pos])
  have hd : High (2*r) (d.signed z i y - d.signed z i x) := by
    have h := g.pitch_diff i hy' (r := 2*r) (by karith [hr])
    cases z
    · exact h
    · simp only [signed, zero_sub, neg_sub_neg]
      exact h.sub_symm
  obtain ⟨a, b⟩ := le_min_iff.mp hx
  obtain ⟨l, h⟩ := abs_lt.mp hd.abs_lt_mon
  have sm := (le_abs_self _).trans_lt (((Price.mon (2*r)).add (Price.mon (2*r))).high
    (show r < 2*r by karith [hr, g.fee_pos])).abs_lt_mon
  exact lt_min (by karith [sm, l, a]) (by karith [sm, h, b])

end Qualified

omit [Forecast] in
lemma tiny_scale (r : ℝ) (hr : 0 < r) : hZ < K.real r := by
  have h : High 0 hZ := (Price.mon hVal).high (by price [])
  exact (le_abs_self _).trans_lt ((h.abs_lt (ExactPrice.real hr.ne').low).trans_eq
    (abs_of_pos (by simpa only [map_zero] using K.real_strictMono hr)))

-- At the transport width we need raw witnesses. Use actual block scales
-- as readings (also for clearance).

omit [Forecast] in
lemma scales (e : ℝ) (he : 11*hVal ≤ e) :
    Canals.Scales hZ (mon e) h (fun [_] => (SmoothBranching.ADS.d ^ e)) := by
  refine ⟨mon_pos _, mon_pos _, hZ_reads, mon_reads _, ?_, ?_⟩
  · refine ((mon_reads e).ev_lt (hZ_reads.pow 10) ?_).mono (fun h => h.le)
    have a := (Price.mon e).high (show ((10:ℕ):ℝ) * hVal < e by price [he])
    exact (le_abs_self _).trans_lt ((a.abs_lt ((ExactPrice.mon hVal).pow 10).low).trans_eq
      (abs_of_pos (pow_pos (mon_pos _) _)))
  · have s := tiny_scale _ (Real.exp_pos (-(10^200)))
    filter_upwards [hZ_reads.ev_lt (.real _) s, hZ_reads.ev_pos (mon_pos _)] with u b p
    exact le_neg.mpr (((Real.log_lt_log p b).trans_eq (Real.log_exp _)).le)

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Nominal geometry for the solver. -/
def Stocked [Respond] [KRespond] (d : Deck ι) : Prop :=
  ∀ r, d.b.Allowed r →
    let e := 10^20 * r
    ∃ gd : Hy FieldM,
      Ev (NomCap h holeSpin (SmoothBranching.ADS.d ^ e) gd) ∧
      ModelsOn (d.field d.start) gd kBelt ∧ RateZ gd kBelt 0 e

lemma Qualified.routes [ArcTheory] [GenericAPI.SizeTheory] [IntegrationTheory]
    [Canals.Theory] [AxK.Theory] [Respond] [KRespond] [Finite ι]
    (g : d.Qualified) (nav : d.Navigable) (stock : d.Stocked) :
    d.Routes := by
  intro r hr z
  let e := 10 ^ 20 * r
  have lo : d.b.fee ≤ r := by price [hr.1, g.fee_pos]
  have he : 11*hVal ≤ e := by unfold e; price [lo, g.budget.bottom]
  obtain ⟨gd, cap, model, rate⟩ := stock r hr
  obtain ⟨S, reg, outer, inner⟩ := Score.level
    (fun i => (score_depth (z := z) nav i).sub (Score.const (mon (2*r))))
  have symm : Ev (Canals.Symm S) := reg.mono fun h => ⟨h.time, h.axial, h.rev⟩
  obtain ⟨W, basin, sub, capture⟩ :=
    Canals.voxel (scales _ he) tiny_scale reg symm

  refine ⟨W, _, ⟨by price [lo, g.fee_pos], mon_pos _, (Price.mon _).high (by price []),
    _, _, _, gd, hZ_reads, Atlas.spin_reads, ⟨_, mon_reads e, .mon e⟩,
    basin.and cap, model, rate⟩, ?_, ?_⟩
  · intro x hx
    apply Canals.kernel_subset_hull (S := W)
    refine capture x ?_ ?_
    · obtain ⟨i, hx⟩ := shell_iff.mp hx
      have kernel {y} (hy : (d.rack i).spine.pitch y = (d.rack i).spine.pitch x) :
          Canals.cube y (mon e).sqrt ⊆ Canals.kernel S := by
        have eq : d.depth z i y = d.depth z i x := by
          cases z <;> simp only [depth, signed, pitch, hy]
        intro v hv
        have a := g.cube_depth lo (hx.trans_eq eq.symm) hv
        exact inner (tube_rad (g.valid i).spine (g.depth_tube a.le))
          ⟨i, sub_pos.mpr a⟩
      obtain ⟨y, eq, pitch, t⟩ := trip (g.valid i).spine (nav.short i)
        (nav.bound i) (g.depth_tube hx)
      exact ⟨y, eq, kernel pitch, 12, t.mono (fun _ h => kernel h)⟩
    · show Cart.size (x-x) ≤ _
      rw [sub_self, Cart.size_zero, K.sqrt_mon, K.sqrt_mon]
      exact mul_nonneg (mon_pos _).le (mon_pos _).le
  · intro x hx
    obtain ⟨i, h⟩ := outer (Canals.hull_mono sub hx)
    exact shell_iff.mpr ⟨i, sub_nonneg.mp h⟩

end Deck

/-! ## Geometry of the naked racks -/

section
variable [Zoom] {w : ℝ} {x a : K}

lemma pos_low (p : Pos w a) : Low w a := by
  simpa only [inv_inv, neg_neg] using p.inv.inv (inv_ne_zero p.pos.ne')

lemma high_lt (p : Pos w a) (h : High w x) : |x| < a :=
  (h.abs_lt (pos_low p)).trans_eq (abs_of_pos p.pos)

lemma high_tube {b : Spine K} (sz : b.Sizes w) {x}
    (h : High 0 (b.pitch x - b.p₀)) : x ∈ b.tube :=
  high_lt sz.wide h

end

variable [Request] [Design] [Forecast] [Block]

/-- Difference from the center, as opposed to the variable used in
`Deck` which is relative to the station. -/
abbrev phase (n : Naked) (x : KV 4) :=
  n.spine.pitch x - n.spine.p₀

abbrev room (l : Lane) (n : Naked) :=
  zone n.spine n.spot.pJ ((budget l).fee / 10)

variable [Ridge] [Loop] {l : Lane} {n : Naked} {x : KV 4} (g : n.Good l)
include g

lemma room_high (hx : x ∈ room l n) :
    High ((budget l).fee / 10) (phase n x) :=
  High.sub_trans hx (g.pJ_price.high (by cases l <;> bridge_budget []))

lemma room_tube : room l n ⊆ n.spine.tube :=
  fun _ hx => high_tube g.regular.toSizes
    ((room_high g hx).mono (by cases l <;> bridge_budget []))

lemma room_ann [AxK.Theory] : room l n ⊆ kSourceAnn := by
  intro x hx
  obtain ⟨a, b⟩ := tube_rad g.regular.toRegular (room_tube g hx)
  exact ⟨(by karith [a]), b.le⟩

lemma tube_area : n.spine.tube ⊆ (Belt.base l).area := by
  intro X h
  obtain ⟨q, hq, rfl⟩ := g.regular.onto h
  exact ⟨_, g.position.box _ hq, _, _, (g.position.chart hq).symm⟩

lemma phase_score : Score (phase n) :=
  Score.sub ⟨_, g.pitch_raw.plain, g.pitch_raw.model⟩ (.const _)

lemma naked_short : n.spine.len ≤ hZ.sqrt.sqrt := by
  rw [g.position.len, Belt.len]
  change mon DVal * _ ≤ (mon hVal).sqrt.sqrt
  rw [K.sqrt_mon, K.sqrt_mon]
  have h := (Price.mon DVal).mul (Price.real (Loop.L l))
  exact (le_abs_self _).trans ((h.high (by price [])).abs_lt_mon.le)

omit g in
lemma Deck.navigable [Bell] {ι : Type} (d : Deck ι)
    (h : ∀ i, ∃ l n, Naked.Good l n ∧ d.rack i = Bridge.rack l n) :
    d.Navigable where
  score i := by
    obtain ⟨l, n, g, e⟩ := h i
    unfold pitch
    rw [e]
    exact Score.sub ⟨_, g.pitch_raw.plain, g.pitch_raw.model⟩ (.const _)
  short i := by
    obtain ⟨_, _, g, e⟩ := h i
    rw [e]; exact naked_short g
  bound i := by
    obtain ⟨_, _, g, e⟩ := h i
    rw [e]; exact fun _ hq _ => g.position.jac hq _ 3 (by decide)

end

/-!
## Anchors through finalized quiet data

Feedback uses coarse seams for spatial localization; the final annulus
may be significantly finer than that. We show:

* Depth (using that final annulus) near zero is still within the
  seam where we have credit for the anchor.
* At the annulus width we can use **one** anchor move to
  the new quiet germ, knowing only its forecast near there.
* We retain the precision for the ready criterion against the
  venue field. The latter is itself vacuum, still at zero cosmological
  constant, through the original seam zone.
-/

open ZoomCalc Ell J.Anchor Glide Stage

open Fill

section
variable [Zoom] {U V : Set (KV 4)} {w r : ℝ} {f : MetricK} {lam : K}

private lemma weaken_rate (h : Rate w U f) (p : w ≤ r) (d : V ⊆ U) : Rate r V f :=
  let t := h.mono p
  ⟨⟨t.lifts.mono d, fun _ hx => t.hol _ (d hx)⟩, fun _ hx => t.val _ (d hx)⟩

private lemma weaken_patch (h : Patch w U lam f) (p : w ≤ r) (d : V ⊆ U) : Patch r V lam f :=
  ⟨weaken_rate h.rate p d, fun _ hx => h.symm _ (d hx), fun _ hx => h.toric _ (d hx),
    fun _ hx => h.rev _ (d hx), fun _ hx => h.vac _ (d hx)⟩

end

section
variable [Request] [Design] [Forecast] [Block]

/-- Final deck width exponent. -/
abbrev endpoint (l : Lane) := 10^30 * (budget l).target

/-- Pitch half-width of the final sleeve (exponent). -/
def sleeve : Lane → ℝ
| .main => s 580
| .disk _ => s 475

omit [Forecast] in
lemma quiet_eq (l : Lane) : quiet .base l = mon (sleeve l) := by cases l <;> rfl

abbrev site (l : Lane) (n : Naked) :=
  zone n.spine n.spot.pJ (endpoint l)

abbrev tune (l : Lane) := firstF l * (firstMenu.v 231.94 : ℝ)

structure Credit [Bell] [Oracle] (l : Lane) (n : Naked) (cold hot : MetricK) : Prop where
  patch : Patch (annWidth l) (site l n) 0 hot
  earned : ∃ k, Good (rack l n) .tanner k ∧ k.w ≤ endpoint l ∧ k.lam = 0 ∧
    Close (site l n) (tune l) k.cold cold ∧ Close (site l n) (tune l) k.hot hot

variable (l : Lane)

lemma endpoint_pos : 0 < endpoint l := by
  cases l <;> unfold endpoint <;> bridge_budget []

lemma sleeve_room : endpoint l < sleeve l := by
  cases l <;> dsimp only [endpoint, sleeve] <;> bridge_budget []

lemma sleeve_pos : 0 < sleeve l := (endpoint_pos l).trans (sleeve_room l)

omit [Forecast] in
lemma sleeve_width : sleeve l < annWidth l := by
  cases l <;> dsimp only [annWidth, sleeve] <;> price []

lemma ann_pos : 0 < annWidth l := (sleeve_pos l).trans (sleeve_width l)

variable [Forecast.Ready]

lemma sleeve_energy : sleeve l < (budget l).E := by
  cases l <;> dsimp only [sleeve] <;> bridge_budget []

lemma move_room : toll * annWidth l ≤ ceiling (budget l).par := by
  rw [ceiling, (budget l).v (by decide +kernel)]
  change 2^100 * _ ≤ (budget l).freq * _
  cases l <;> dsimp only [annWidth] <;> bridge_budget []

lemma start_room : 2 * annWidth l ≤ startWidth (budget l).par := by
  rw [startWidth, (budget l).v (by decide +kernel)]
  change _ ≤ (budget l).freq * _
  cases l <;> dsimp only [annWidth] <;> bridge_budget []

lemma out_room : toll * annWidth l ≤ outWidth (budget l).par := by
  rw [outWidth, (budget l).v (by decide +kernel)]
  change 2^100 * _ ≤ (budget l).freq * _
  cases l <;> dsimp only [annWidth] <;> bridge_budget []

lemma out_small : outWidth (budget l).par < (budget l).E := by
  rw [outWidth, (budget l).v (by decide +kernel)]
  change (budget l).freq * _ < (budget l).freq * _
  price [(budget l).pos]

lemma out_band : annWidth l ≤ outWidth (budget l).par / 10 := by
  have h := out_room l
  unfold toll at h
  karith [h, ann_pos l]

lemma tune_goal : (budget l).par.fy ((budget l).par.v 231.92) ≤ tune l := by
  rw [tune, (budget l).v (by decide +kernel), firstMenu_v (by decide +kernel)]
  change (budget l).freq * _ ≤ (budget l).freq * _
  price [(budget l).pos]

lemma tune_top : tune l ≤ (budget l).top / 2 := by
  rw [tune, firstMenu_v (by decide +kernel)]
  change (budget l).freq * _ ≤ (budget l).freq * _ / 2
  price [(budget l).pos]

lemma tune_floor : Step.tanner.floor (budget l).par ≤ tune l := by
  refine le_trans ?_ (tune_goal l)
  rw [Step.floor, length, J.Params.cost,
    (budget l).v (by decide +kernel), (budget l).v (by decide +kernel),
    (budget l).v (by decide +kernel)]
  change (budget l).freq * _ ≤ (budget l).freq * _
  price [(budget l).pos]

lemma tune_energy : 2 * (budget l).E ≤ tune l := by
  rw [tune, firstMenu_v (by decide +kernel)]
  change 2 * ((budget l).freq * _) ≤ (budget l).freq * _
  price [(budget l).pos]

lemma lam_price : Price (budget l).top (lambda .base) := by
  change Price _ (-3 * (mon (s 800)) ^ 2)
  apply ((Price.ofNat 3).neg.mul ((Price.mon _).pow _)).mono
  cases l <;> bridge_budget []

variable {l} [Ridge] [Loop]

omit [Forecast.Ready] in
lemma station_high {n : Naked} (g : n.Good l) :
    High (sleeve l) (n.spot.pJ - n.ann.p₀) := by
  apply g.pJ_price.high
  cases l <;> dsimp only [sleeve, Lane.startWt] <;> price []

section

open Ultra
variable [Fleet]

local notation "n" => (Fleet.naked l)
local notation "p" => Purse.par (budget l)

omit [Forecast.Ready] in
lemma tick_site {X} (h : |tick l X| ≤ 1/4) : X ∈ site l n := by
  change |phase n X / _| ≤ _ at h
  rw [quiet_eq, abs_div, abs_of_pos (mon_pos _),
      div_le_iff₀ (mon_pos _)] at h
  have hp : Price (sleeve l) (phase n X) := Price.of_mon (by karith [h, mon_pos (sleeve l)])
  exact (Price.sub_trans hp (station_high (Fleet.good l)).sub_symm.price).high (sleeve_room _)

variable [Cap] {b : Ann K} {raw : Hy (Ann ℝ)} {z : Glide.Spot K}
variable (e : Echoed (.base l) b raw (annWidth l)) (rel : Related l b z)

include rel

lemma pitch_delta (X) :
    High (outWidth p) (b.pitch X - (Fleet.naked l).spine.pitch X) := by
  apply (rel.compare.pitch X).high
  rw [budget_charge]; karith [out_small l, (budget l).E_pos]

lemma phase_delta (X) :
    High (sleeve l) (phase n X - (b.pitch X - b.p₀)) := by
  unfold phase
  rw [rel.p₀, sub_sub_sub_cancel_right]
  apply (pitch_delta rel X).sub_symm.mono
  karith [sleeve_width l, ann_pos l, out_band l]

include e

lemma station_match : J.Anchor.Match p z.pJ b.toSpine (Fleet.naked l).spine := by
  have wide {q : K} (hq : High (outWidth p / 10) (q - z.pJ)) :
      b.Wide q ∧ (Fleet.naked l).spine.Wide q := by
    rw [rel.spot] at hq
    have h := ((hq.mono ((sleeve_width l).le.trans (out_band l))).sub_trans
      (station_high (Fleet.good l))).mono (sleeve_pos l).le
    exact ⟨high_lt e.regular.toSizes.wide (by rwa [rel.p₀]),
      high_lt (Fleet.good l).regular.toSizes.wide h⟩
  have cost : (p).fy (p).cost ≤ charge l 1.59 := by
    rw [Purse.par_cost, budget_charge]
    karith [(budget l).E_pos]
  exact ⟨fun _ h => (rel.compare.chart (wide h).1 (wide h).2).mono cost,
    fun _ _ h => (rel.compare.k _ (wide h).1 (wide h).2).mono cost⟩

lemma reach_tick {X} (h : X ∈ reach b (startWidth p)) : |tick l X| ≤ 1/4 := by
  -- From high depth to high pitch displacement about pdag.
  have mul := High.mul_price h e.regular.toSizes.a.inv
  change High _ ((b.a * _) * b.a⁻¹) at mul
  rw [mul_right_comm, mul_inv_cancel₀ e.regular.toSizes.a.pos.ne', one_mul] at mul
  have d : High (sleeve l) (phase n X - (b.pdag - b.p₀)) := by
    apply (phase_delta rel X).sub_trans
    rw [sub_sub_sub_cancel_right]
    exact mul.mono (by karith [sleeve_width l, start_room l])
  have d8 : High (sleeve l) ((phase n X - (b.pdag - b.p₀)) * 8) :=
    (d.mul_price (Price.ofNat 8)).mono (by karith)
  have gap := e.regular.pdag
  rw [e.quiet, quiet_eq] at gap
  change |phase n X / _| ≤ _
  rw [quiet_eq, abs_div, abs_of_pos (mon_pos _), div_le_iff₀ (mon_pos _)]
  obtain ⟨a, c⟩ := abs_le.mp gap
  obtain ⟨a', c'⟩ := abs_lt.mp d8.abs_lt_mon
  exact abs_le.mpr ⟨by karith [a, a'], by karith [c, c']⟩

local notation "update" => zone (Naked.spine (Fleet.naked l))
  (Glide.Spot.pJ (Naked.spot (Fleet.naked l))) (annWidth l)

omit e rel [Cap] [Forecast.Ready] in
lemma update_phase {X} (h : X ∈ update) : High (sleeve l) (phase n X) :=
  (High.mono h (sleeve_width l).le).sub_trans (station_high (Fleet.good _))

omit e rel [Cap] [Forecast.Ready] in
lemma update_tick {X} (h : X ∈ update) : |tick l X| ≤ 1/4 := by
  change |phase n X / _| ≤ _
  rw [quiet_eq, abs_div, abs_of_pos (mon_pos _), div_le_iff₀ (mon_pos _)]
  have d : High (sleeve l) (phase n X * 4) :=
    ((update_phase h).mul_price (Price.ofNat _)).mono (by karith)
  obtain ⟨a, c⟩ := abs_lt.mp d.abs_lt_mon
  exact abs_le.mpr ⟨by karith [a], by karith [c]⟩

lemma update_calm {X} (h : X ∈ update) : X ∈ b.toSpine.tube ∧ b.Quiet (b.pitch X) := by
  have d : High (sleeve l) (b.pitch X - b.p₀) := by
    rw [← sub_add_cancel (b.pitch X - _) (phase n X)]
    exact (phase_delta rel X).sub_symm.add (update_phase h)
  refine ⟨high_tube e.regular.toSizes (d.mono (sleeve_pos l).le), ?_⟩
  unfold Spine.Quiet
  rw [e.quiet, quiet_eq]
  exact d.abs_lt_mon

lemma update_patch : Patch (2*annWidth l) update (lambda .base) b.gCart where
  rate := weaken_rate e.regular.cart_reg (by karith [ann_pos l])
    (fun _ hx => (update_calm e rel hx).1)
  symm _ hx := e.regular.cart_symm (update_calm e rel hx).1
  toric _ hx := e.regular.toric (update_calm e rel hx).1
  rev _ hx := e.regular.rev (update_calm e rel hx).1
  vac _ hx := e.vacuum _ (update_calm e rel hx).2

variable [Bell] [Oracle] [Laws]
local notation "rk" => rack l (Fleet.naked l)

lemma Credit.startup {cold hot} (c : Credit l n cold hot)
    (f : ∀ X, |tick l X| ≤ 1/4 → Price (tune l) (b.gCart X - cold X)) :
    Startup p (rk).clk b z.pJ (lambda .base) hot := by
  have reach : reach b (startWidth p) ⊆ site l n :=
    fun _ hx => tick_site (reach_tick e rel hx)
  have upd : update ⊆ site l n := fun _ hx => tick_site (update_tick hx)

  obtain ⟨k, good, kw, lam, cold_ok, hot_ok⟩ := c.earned
  have cool {X} (hx : |tick l X| ≤ 1/4) : Price (tune l) (b.gCart X - k.cold X) :=
    (f X hx).sub_trans (cold_ok X (tick_site hx)).sub_symm
  have valid := rack_valid l (Fleet.good _)

  refine ⟨weaken_patch c.patch (by karith [ann_pos l, start_room l]) reach, ?_, ?_⟩
  · intro X hx
    have hr := Laws.regular valid good
    have hit := hr.jump X (High.mono (reach hx) kw)
    have cost (r) : (p).fy (r * (p).cost) = r * (budget l).E := by
      rw [← Purse.par_cost]; exact mul_left_comm ..
    have low : (p).fy (1.72 * (p).cost) ≤ tune l := by
      rw [cost]; karith [(budget l).E_pos, tune_energy l]
    apply ((hot_ok X (reach hx)).sub_symm.mono low).sub_trans
    refine (hit.mono ?_).sub_trans (((cool (reach_tick e rel hx)).mono low).sub_symm)
    change _ ≤ (p).fy (1.8 * (p).cost)
    rw [cost, cost]; karith [(budget l).E_pos]

  -- Now update the anchor, keeping the jump to price tune.
  have tq := (tune_top l).trans (half_le_self (budget l).top_pos.le)
  have changeOk : Change rk .tanner k (tune l) (annWidth l) (lambda .base) b.gCart :=
    ⟨kw.trans ((sleeve_room _).trans (sleeve_width _)).le, move_room _,
      update_patch e rel, tune_floor _, tq.trans (Purse.par_max _),
      by rw [lam, sub_zero]; exact (lam_price l).mono tq, fun _ h => cool (update_tick h)⟩
  obtain ⟨g, earned, jump⟩ := Laws.move valid good changeOk
  refine ⟨rk, valid, rfl, rfl, congrArg Glide.Spot.pJ rel.spot.symm,
    station_match e rel, _, g, earned, ?_⟩

  intro X hx
  rw [rel.spot] at hx
  have hit := (pitch_delta rel X).sub_symm.sub_trans hx
  have u : X ∈ update := hit.mono (by karith [out_band l, ann_pos l])
  have j : Price (tune l) (g X - b.gCart X - (k.hot X - k.cold X)) := by
    apply (jump X (hit.mono (out_room l))).mono
    change tune l ≤ tune l + (p).fy (p).cost
    rw [Purse.par_cost]; karith [(budget l).E_pos]
  have agree : Price (tune l) (g X - k.hot X) := by
    have h := j.add (cool (update_tick u))
    rw [sub_sub_sub_comm, sub_add_cancel] at h
    exact h
  exact ((agree.sub_trans (hot_ok _ (upd u))).sub_symm).mono (tune_goal _)

end

open Silo

lemma prepared_of_credit [Bell] [Oracle] [Laws] [Fleet] [Vista] [Table]
    (credit : ∀ l, Credit l (Fleet.naked l) (mood l) (readCloth (Vista.venue l))) : Prepared where
  startup {_ l b r z} e rel f := by
    dsimp only
    rw [budget_par]
    exact Credit.startup e rel (credit l) f

end

namespace Deck
open EE.Spot

private lemma patch_eq [Zoom] [Cal.ZoomTheory] {w} {U} {lam} {f g : MetricK}
    (p : Patch w U lam f) (r : Round U) (v : Set.MapsTo AxK.rev U U)
    (discIn : ∀ x ∈ U, disc w x ⊆ U) (e : Set.EqOn f g U) :
    Patch w U lam g where
  rate := ⟨⟨p.rate.lifts.congr e, fun x hx => (p.rate.hol x hx).congr (e.mono (discIn x hx))⟩,
    fun x hx y hy => by rw [← e (discIn x hx hy)]; exact p.rate.val x hx y hy⟩
  symm _ hx := by rw [← e hx]; exact p.symm _ hx
  toric _ hx := ⟨fun t => by rw [← e (r.time t hx), ← e hx, (p.toric _ hx).time],
    fun z => by rw [← e (r.rot z hx), ← e hx, (p.toric _ hx).axial]⟩
  rev _ hx := by unfold AxK.ReversibleAt; rw [← e (v hx), ← e hx, p.rev _ hx]
  vac x hx := by
    have nice : Cal.niceM f x := Cal.niceM_zoom.mpr ⟨_, p.rate.hol x hx⟩
    have eq := Filter.eventually_of_mem (mem_nhdsZ.mpr ⟨w, discIn x hx⟩) e
    rw [← e hx, ← p.vac _ hx]
    unfold ricci
    rw [e hx, dm_congr nice eq, ddm_congr nice eq]

variable [Request] [Design] [Forecast] [Block]

lemma Qualified.credit [Bell] [Oracle] [KRespond] [Forecast.Ready]
    [Screw.Theory] [AxK.Theory] [Cal.ZoomTheory]
    {ι : Type} {d : Deck ι} (g : d.Qualified) {X Y} (b : d.Bridged X Y)
    (s : d.Serviced d.endWidth Y)
    {l n} (i : ι) (rack : d.rack i = Bridge.rack l n) (purse : d.b = Bridge.budget l)
    {cold hot} (c : Close (site l n) (tune l) (d.view X i) cold)
    (a : Set.EqOn (d.view Y i) hot (site l n)) :
    Credit l n cold hot := by
  have z : d.zone i d.endWidth = site l n := by
    unfold zone endWidth; rw [rack, purse]; rfl
  have lo : d.b.fee ≤ d.endWidth := by
    unfold endWidth; price [g.budget.length, g.budget.bottom]
  have high : 2*d.endWidth ≤ annWidth l := by
    unfold endWidth; rw [purse]; cases l <;> dsimp only [annWidth] <;> bridge_budget []

  rw [← z] at c a
  constructor
  · rw [← z]
    have zero : Set.EqOn Y.S 0 (d.zone i d.endWidth) :=
      fun _ hx => of_not_not fun h => g.shell_not_zone (b.neg_support h) lo i hx
    have round := g.round_zone i lo
    have p := s.patch (i := i) b.zero round ((zone_center lo).trans center_neck)
      (g.fee_pos.le.trans lo) (show d.endWidth ≤ annWidth l by karith [g.fee_pos, lo, high]) zero
    refine patch_eq p round ?_ ?_ a
    · intro _ hx; rw [mem_zone, g.pitch_rev]; exact hx
    · exact fun _ hx => g.zone_disc hx (by karith [lo, high])

  · obtain ⟨k, hk, w, lam, quiet, active⟩ := b.earned i
    rw [← z]
    rw [rack] at hk
    have small : tune l ≤ d.b.top / 2 := purse ▸ tune_top _
    refine ⟨k, hk, ?_, lam, fun x hx => ((quiet x hx).mono small).sub_trans (c x hx),
      fun x hx => by rw [← a hx]; exact (active x hx).mono small⟩
    unfold endWidth at w
    rwa [purse] at w

end Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
