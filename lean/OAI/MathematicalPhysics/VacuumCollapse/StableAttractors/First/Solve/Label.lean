module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveCamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Assembly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Tiles
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.CoatAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Annulus

/-!
# Multiplier choices near a limit profile

On a metric label space, choose the high prescription (`Garb`)
and low prescription (`Band`) to get the multiplier with local
Lipschitz control (`Band.shift`). Here the period is fixed. Also
handle stationary (CSS) case. These choices will work for families
of actual setups near the profiles:

* `garb_exists`, `Garb.crest`: choose symbols assuming ray damping;
  they give `Crest` as label and metrics tend to their limits.
* `choose_band`: given low solvability around each limiting label,
  choose `Band` so we have `Stage`, ready to run the solver.

Context: Peak.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price

open Red Filter Topology
open scoped FastGear

variable {n h k : ℕ} {v css : Bool} {I : Set ℝ} {e : ℝ}
variable {J X : Type}

lemma sat_cv [TopologicalSpace X] [FirstCountableTopology X]
    (x : ℋ (J → X)) (y : X) : Sat fun j : ℋ J => Cv (x j) y :=
  sat_follows _ _

/-! ## Load and blending -/

lemma load_cost {K : ℋ ℕ} {E : ℋ ℝ} {C : ℝ} (hc : 0 < C)
    {L : ℋ LiftOp} (hl : Ev (Lift.Cost v E K h L C)) : Load h v K E L :=
  fun f hf =>
    ⟨by evt [hf, hl]; exact (hl _ hf).1,
     C, hc, by evt [hf, hl]; exact (hl _ hf).2⟩

lemma Load.lower {K : ℋ ℕ} {E E' : ℋ ℝ} {L : ℋ LiftOp}
    (l : Load h v K E L) (hn : n ≤ h) (he : Ev (E' ≤ E)) : Load n v K E' L := by
  intro f hf
  obtain ⟨a, b⟩ := l f hf
  refine ⟨?_, b.lower (Nat.cast_le.mpr hn)⟩
  evt [a, he]
  exact a.lower he

lemma sum_equi (S : Finset X) (r : X → ℝ) (l : X → LiftOp)
    (h : ∀ i, Lift.Equi k (l i)) :
    Lift.Equi k (∑ i ∈ S, r i • l i) := by
  intro f hf a ha
  change _ = Gear.scaleLinear a _
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h i _ hf _ ha]
  rfl

lemma blend_bound (S : Finset X) (r : ℋ (X → ℝ)) (l : X → LiftOp)
    (hl : ∀ i, Load h v k e (l i))
    {d : ℋ ℝ} (dn : Ev (0 ≤ d)) (hr : ∀ i ∈ S, ordinary.Dom (r i) d)
    {L : ℋ LiftOp} (eq : Ev (L = ∑ i ∈ S, r i • l i))
    {f : ℋ Met} (hf : Ev (Gear.Has k 0 f)) :
    Ev ((L f).Allowed v e) ∧ Gear.O k h (L f) (d * Mn k 0 f) := by
  constructor
  · have a : Ev (∀ i ∈ S, (l i f).Allowed v e) :=
      (eventually_all_finset _).mpr fun i _ => (hl i f hf).1
    evt [eq, a]
    rw [eq, LinearMap.sum_apply]
    exact Frame.Allowed.sum fun i hi => (a i hi).smul _
  have pos : Ev (0 ≤ d * Mn k 0 f) :=
    dn.mono fun dn => mul_nonneg dn (Gear.norm_nonneg ..)
  have b i (hi : i ∈ S) : Gear.O k h (r i • (l i f)) (d * Mn k 0 f) :=
    ((hl i _ hf).2.smul (r i)).dom ((hr i hi).abs_left.mul_right _) pos
  apply (Gear.pace_sum (a := fun i => r i • (l i f)) pos b).congr
  evt [eq]
  rw [eq, LinearMap.sum_apply]
  rfl

def mix (w : X → X → ℝ) (l : X → LiftOp) (y : X) : LiftOp :=
  ∑ᶠ i, w i y • l i

lemma mix_eq (w : X → X → ℝ) (l : X → LiftOp) (S : Finset X)
    (y : X) (hw : ∀ i ∉ S, w i y = 0) :
    mix w l y = ∑ i ∈ S, w i y • l i :=
  finsum_eq_sum_of_support_subset _ fun i hi =>
    by_contra fun h => hi (show w i y • l i = 0 by rw [hw i h, zero_smul])

variable [MetricSpace X]

/-- A low multiplier with controlled label dependence, for a fixed period
and cone. -/
structure Band (css : Bool) (h : ℕ) (v : Bool) (k : ℕ) (e : ℝ) (L : X → LiftOp) : Prop where
  low {y₀ : X} {y : ℋ X} : Cv y y₀ → Load h v k e (L y)
  equi (y) : css = true → Lift.Equi k (L y)
  lip {y₀ : X} {y z : ℋ X} {d : ℋ ℝ} :
    Cv y y₀ → Cv z y₀ → Ev (0 ≤ d) → ordinary.Dom (dist y z) d →
      ∀ f : ℋ Met, Ev (Gear.Has k 0 f) →
        Gear.O k h (L z f - L y f) (d * Mn k 0 f)

/-- Glue the low prescriptions with locally Lipschitz weights. -/
lemma band_mix {U : X → Set X} {w : X → X → ℝ} (hw : Tiles U w) (l : X → LiftOp)
    (hl : ∀ i, Load h v k e (l i))
    (he : ∀ i, css = true → Lift.Equi k (l i)) :
    Band css h v k e (mix w l) where
  low {y₀ y} hy f hf := by
    obtain ⟨S, V, v, _, _, _, a, _⟩ := hw y₀
    have ey : Ev (y ∈ V) := hy v
    have hr i (hi : i ∈ S) : ordinary.Dom (w i y) 1 := by
      apply Gauge.Dom.of_le
      evt [ey]
      obtain ⟨nn, total, _⟩ := a _ ey
      rw [Real.norm_eq_abs, abs_of_nonneg (nn _), abs_one]
      exact (Finset.single_le_sum (fun i _ => nn i) hi).trans_eq total
    simpa only [one_mul] using blend_bound S (fun i => w i y) l hl (Ev.all zero_le_one) hr
      (ey.mono fun e => mix_eq _ _ _ _ (a _ e).2.2) hf
  equi y c := by
    obtain ⟨S, _, v, _, _, _, a, _⟩ := hw y
    rw [mix_eq w l S y (a _ (mem_of_mem_nhds v)).2.2]
    exact sum_equi S _ l fun i => he i c
  lip {y₀ y z d} hy hz dn hd f hf := by
    obtain ⟨S, V, v, C, _, _, a, b⟩ := hw y₀
    have ey : Ev (y ∈ V) := hy v
    have ez : Ev (z ∈ V) := hz v
    change Gear.O k h ((mix w l z - mix w l y : LiftOp) f) _
    refine (blend_bound S (fun i => w i z - w i y) l hl dn (fun i _ => ?_) ?_ hf).2
    · apply Gauge.Dom.trans _ hd
      apply Gauge.Dom.of_const (C := C)
      evt [ey, ez]
      rw [Real.norm_eq_abs, abs_of_nonneg (dist_nonneg (x := y)), abs_sub_comm]
      exact b _ ey _ ez _
    · evt [ey, ez]
      rw [mix_eq _ _ _ y (a _ ey).2.2, mix_eq _ _ _ z (a _ ez).2.2,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => (sub_smul ..).symm)

section choose

variable {P : (ℋ J) → Prop}

/-- Global low-frequency choice near prescribed limits.

`j` indexes all actual setups used near the labels. Fixing a limit label
`y` specializes the challenge of Assembly to the (saturated) family of
setups near `y`. We suppose this challenge can be solved on each such
family with a *constant* low prescription. It then has a sufficient
property (level-zero coercivity) in a whole neighborhood, again by
saturation. That is a convex condition, so prescriptions glue. -/
theorem choose_band (sat : Sat P) (label : ℋ (J → X))
    (a : ℋ (J → Anchor)) (x : ℋ (J → Cell)) (p : ℋ (J → Coat)) (hn : n ≤ h)
    (hp : ∀ y, ∀ j : ℋ J, P j → Cv (label j) y →
      Peak n v I k (a j) (x j) (p j) ∧ Ev ((a j).e ≤ e))
    (hl : ∀ y (A : Atom.Choir) (D ε : ℝ), 0 < ε →
      ∃ l : LiftOp, Load h v k e l ∧ (css = true → Lift.Equi k l) ∧
        ∀ j : ℋ J, P j → Cv (label j) y →
          Ev (Lift.Cert A D ε k (fill (a j).ref (x j)) (a j).g l)) :
    ∃ L : X → LiftOp, Band css h v k e L ∧
      ∀ y, ∀ j : ℋ J, P j → Cv (label j) y →
        Stage n v I k (a j) (x j) (p j) (L (label j)) := by
  have loc (y : X) : ∃ l : LiftOp,
      Load h v k e l ∧ (css = true → Lift.Equi k l) ∧
      ∃ c > (0 : ℝ), ∃ U ∈ 𝓝 y, ∀ j : ℋ J, P j → Ev (label j ∈ U) →
        Ev (Loud k 0 id (opLin k v (a j) (x j) (p j) l) c) := by
    obtain ⟨A, D, ε, hε, c, hc, hb⟩ :=
      challenge (fun _ => k) a x p (sat.and (sat_cv label y))
        (fun j t => (hp y j t.1 t.2).1)
    obtain ⟨l, ll, le, lc⟩ := hl y A D ε hε
    exact ⟨l, ll, le, c, hc, thicken
      (q := fun j => Loud k 0 id (opLin k v (a j) (x j) (p j) l) c) label sat fun j pj cj =>
        hb j ⟨pj, cj⟩ l (ll.lower hn (hp y j pj cj).2) (lc j pj cj)⟩
  choose l ll le c pos U nu lc using loc
  obtain ⟨w, hw⟩ := exists_tiles nu
  have t := band_mix hw l ll le
  refine ⟨mix w l, t, fun y j pj cj => ?_⟩
  obtain ⟨pk, size⟩ := hp y j pj cj
  refine ⟨pk, (t.low cj).lower hn size, Spillover.right fun d hd _ => ?_⟩
  obtain ⟨S, V, near, _, _, sub, b, _⟩ := hw y
  have ev : Ev (label j ∈ V) := cj near
  have r : Ev (∀ i ∈ S, Loud k 0 id (opLin k v (a j) (x j) (p j) (l i)) d) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    evt [lc i j pj (ev.mono fun g => sub i hi g), hd.eventually (gt_mem_nhds (pos i))] with q z
    exact q.less z.le
  evt [ev, r]
  obtain ⟨nn, one, supp⟩ := b _ ev
  rw [mix_eq _ _ _ _ supp]
  exact (convex_loud ..).sum_mem (fun i _ => nn i) one r

end choose

/-! ## Label continuity in symbols -/

lemma ev_phase {z : ℋ Loc} {z₀ : Loc} (hz : Cv z z₀) (p : z₀ ∈ phase) :
    Ev (z ∈ phase) :=
  hz (isOpen_phase.mem_nhds p)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : X → Loc → E} {t : X} {y z : ℋ X}

lemma ParamLip.diff (h : ParamLip u) (hy : Cv y t) (hz : Cv z t)
    {a : ℋ Loc} {b : Loc} (p : b ∈ phase) (ha : Cv a b) (w : List (PDO.Letter 4)) :
    ordinary.Dom (pds w (u z) a - pds w (u y) a) (dist y z) := by
  obtain ⟨δ, C, d, g⟩ := h t b p w
  apply Gauge.Dom.of_const (C := C)
  have near {x : ℋ X} (l : Cv x t) : Ev (dist x t < δ) := l (Metric.ball_mem_nhds t d)
  have l : Ev (dist a b < δ) := ha (Metric.ball_mem_nhds b d)
  evt [near hy, near hz, l] with r s l
  rw [abs_of_nonneg dist_nonneg, dist_comm]
  exact g _ _ _ s r l

lemma ParamLip.cv (h : ParamLip u) (g : ∀ t, COn ⊤ (u t) phase)
    (hy : Cv y t) : PhaseCv (u y) (u t) := by
  intro b p a ha
  refine ⟨UCAt.of_ev ((ev_phase ha p).mono fun q => g _ _ q), g _ _ p, fun w _ => ?_⟩
  have c : Cv (dist t y) 0 := by
    simpa only [dist_self] using (cv_const (a := t)).dist hy
  have h₁ := (h.diff cv_const hy p ha w).cv_zero c
  have h₂ := ha.post ((g t b p).pds (l := 0) w le_top).continuousAt
  simpa only [zero_add, sub_add_cancel] using h₁.add h₂

lemma ParamLip.size (h : ParamLip u) (g : ∀ t, COn ⊤ (u t) phase)
    (hy : Cv y t) (hz : Cv z t) {d : ℋ ℝ} (hd : ordinary.Dom (dist y z) d) :
    PhaseSize (u z - u y) d := by
  intro b p a ha
  refine ⟨((h.cv g hz b p a ha).sub (h.cv g hy b p a ha)).1, fun w _ _ => ?_⟩
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
  apply ((h.diff hy hz p ha w).trans hd).congr
  evt [ev_phase ha p] with q
  exact (pds_sub w ((g _ _ q).lower le_top) ((g _ _ q).lower le_top)).symm

end

/-! ## Fixed-period profiles -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℝ}

lemma Conic.rebased {f : Loc → E} (h : Conic css k m f) (i : ℤ) :
    rebase (((2 : ℝ) ^ k) ^ i) f = f :=
  funext fun z => Annulus.scale (h.per z.2) i z.1

lemma ParamLip.cv_rebased {u : X → Loc → E} (h : ParamLip u)
    (g : ∀ t, Conic css k m (u t))
    {y : ℋ X} {b : X} (hy : Cv y b) (i : ℋ ℤ) :
    PhaseCv (rebase (((2 : ℝ) ^ k) ^ i) (u y)) (u b) := by
  simp only [fun t => (g t).rebased]
  exact h.cv (fun t => (g t).smooth) hy

lemma ParamLip.light {u : X → Loc → E} (h : ParamLip u) (hk : 0 < k)
    (g : ∀ t, Conic css k m (u t))
    {y z : ℋ X} {b : X} (hy : Cv y b) (hz : Cv z b) {d : ℋ ℝ} (hd : ordinary.Dom (dist y z) d) :
    Light (u z - u y) d := by
  intro x hx
  obtain ⟨i, x₀, p, c⟩ := Annulus.probe (one_lt_pow₀ one_lt_two hk.ne') hx
  refine ⟨_, _, Ev.all (zpow_pos (pow_pos zero_lt_two k) i), p, c, ?_⟩
  change PhaseSize (rebase (((2 : ℝ) ^ k) ^ i) (u z) - rebase (((2 : ℝ) ^ k) ^ i) (u y)) d
  simp only [fun t => (g t).rebased]
  exact h.size (fun t => (g t).smooth) hy hz hd

lemma Conic.period {css' : Bool} {k' : ℕ} {f : Loc → E} (h : Conic css k m f)
    (c : css' = true → css = true) (l : k' = k ∨ css = true) :
    Conic css' k' m f := by
  refine { h with stat := fun b => h.stat (c b), per := ?_ }
  rcases l with rfl | eq
  · exact h.per
  · exact fun ξ x => h.stat eq _ (pow_pos zero_lt_two _) x ξ

end

open scoped Matrix.Norms.Elementwise

lemma Coat.Style.period {css' : Bool} {k' : ℕ} {p : Coat} (h : Style css k I p)
    (c : css' = true → css = true) (l : k' = k ∨ css = true) :
    Style css' k' I p :=
  { h with
    b_reg := h.b_reg.period c l
    lift_reg := h.lift_reg.period c l
    S_reg := fun s hs => (h.S_reg s hs).period c l }

lemma frost_period {g : ℋ Met} {g₀ : Met} {m : ℕ∞} (h : Frost m g g₀)
    (hp : Ev (Gear.Periodic k g)) (i : ℋ ℤ) :
    Frost m (Gear.scale (((2 : ℝ) ^ k) ^ i) g) g₀ := by
  intro x hx y hy
  apply (h _ hx _ hy).congr _ EventuallyEq.rfl
  evt [hp]
  have p : DSS.Per k g := congrFun hp
  exact Eventually.of_forall (Annulus.scale p i)

/-- A high prescription at a family of limit profiles. -/
structure Garb (css : Bool) (k : ℕ) (I : Set ℝ) (bg g : X → Met) (p : X → Coat) : Prop
    extends Keys I, Coat.Continuous I p where
  pos : 0 < k
  tb (y) : Temp (bg y)
  tg (y) : Temp (g y)
  good (y) : Coat.Good css k I (bg y) (g y) (p y)

variable {bg g : X → Met} {p : X → Coat} {y z : ℋ X} {y₀ : X}

/-- Good probes when the label and metrics converge as prescribed.
Rebase by powers of the fixed period to normalize the observation point.
For CSS symbols we can even target varying period `k'`. -/
lemma Garb.crest (h : Garb css k I bg g p)
    (hy : Cv y y₀) {a x : ℋ Met} (pa : Ev (Gear.Periodic k a)) (px : Ev (Gear.Periodic k x))
    (ha : Frost 10 a (bg y₀)) (hx : Frost 10 x (g y₀))
    {k' : ℋ ℕ} (kp : Ev (k' = k ∨ css = true)) :
    Crest I k' a x (p y) := by
  refine ⟨h.toKeys, kp.mono (fun l => (h.good _).toStyle.period (by simp) l), ?_⟩
  intro f fn
  obtain ⟨i, b, bn, c⟩ := Annulus.probe (one_lt_pow₀ one_lt_two h.pos.ne') fn
  exact ⟨_, _, Ev.all (zpow_pos (pow_pos zero_lt_two k) i), bn, c,
    bg y₀, g y₀, p y₀, h.tb _, h.tg _,
    ⟨frost_period ha pa i, frost_period hx px i,
      h.b.cv_rebased (fun y => (h.good y).b_reg) hy i,
      h.lift.cv_rebased (fun y => (h.good y).lift_reg) hy i,
      fun s hs => (h.S s hs).cv_rebased (fun y => (h.good y).S_reg s hs) hy i⟩,
    _, _, h.good _⟩

/-- Lipschitz control locally in label, fixed period. -/
lemma Band.shift {j : ℕ} {L : X → LiftOp} (l : Band css h v k e L)
    (u : Garb css k I bg g p) (hy : Cv y y₀) (hz : Cv z y₀)
    {d : ℋ ℝ} (dn : Ev (0 ≤ d)) (hd : ordinary.Dom (dist y z) d) (hj : j ≤ h) :
    Shift j k (p y) (L y) (p z) (L z) d :=
  ⟨dn, u.b.light u.pos (fun y => (u.good y).b_reg) hy hz hd,
    u.lift.light u.pos (fun y => (u.good y).lift_reg) hy hz hd,
    fun f hf => (l.lip hy hz dn hd f hf).lower (Nat.cast_le.mpr hj)⟩

lemma Band.still {a : ℋ Anchor} {L : X → LiftOp} (l : Band true h v k e L)
    (u : Garb true k I bg g p) (ha : Ev (Gear.CSS a.g)) :
    Still I k a (p y) (L y) :=
  ⟨ha, Ev.all (u.good y).toStyle, Ev.all (l.equi y rfl)⟩

/-- High prescription (`coat`). -/
theorem garb_exists (HK : Keys I) (n : ℕ) (hr : ∀ s ∈ I, s ≤ n) (hk : 0 < k)
    (hm : ∀ y, Gear.Has k 20 (g y) ∧ Gear.Has k 20 (bg y) ∧ Temp (g y) ∧ Temp (bg y))
    (hs : css = true → ∀ y, Gear.CSS (g y) ∧ Gear.CSS (bg y))
    (hc : Gear.ContinuousOn k 20 g Set.univ)
    (hb : Gear.ContinuousOn k 20 bg Set.univ)
    (hd : ∀ y, Damps n (g y)) :
    ∃ p, Garb css k I bg g p := by
  obtain ⟨p, c, b⟩ := coat css k n hk I HK.fin HK.zero
    (fun s i => ⟨HK.nn i, hr s i⟩) bg g hm hs hc hb hd
  exact ⟨p, HK, c, hk, fun y => (hm y).2.2.2, fun y => (hm y).2.2.1, b⟩

lemma damps_of_gentle {f : Met} (g : Gentle f (rate n)) : Damps n f := by
  obtain ⟨K, k, μ, b, r⟩ := g
  have l : rate n ≤ 1 / (n + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨μ, ⟨b.1, b.2.trans_lt ((sub_lt_self _ (one_div_pos.mpr
      (one_pos.trans_le k))).trans_le l)⟩, K,
    fun z hz s hs => (r z hz s hs).1⟩

lemma css_garb (HK : Keys I) (n : ℕ) (hr : ∀ s ∈ I, s ≤ n)
    (hm : ∀ y, Gear.Has 1 20 (g y) ∧ Temp (g y) ∧ Gear.CSS (g y) ∧ Gentle (g y) (rate n))
    (hc : Gear.ContinuousOn 1 20 g Set.univ) :
    ∃ p, Garb true 1 I g g p :=
  garb_exists HK n hr Nat.one_pos
    (fun y => by obtain ⟨r, t, _⟩ := hm y; exact ⟨r, r, t, t⟩)
    (fun _ y => ⟨(hm y).2.2.1, (hm y).2.2.1⟩) hc hc
    (fun y => damps_of_gentle (hm y).2.2.2)

/-! ## Helpers for applications -/

def ladder (n : ℕ) : Set ℝ := Nat.cast '' (Set.Iic n)

lemma ladder_mem (hle : h ≤ n) : (h : ℝ) ∈ ladder n := ⟨_, hle, rfl⟩

lemma ladder_max (n : ℕ) : ∀ s ∈ ladder n, s ≤ n := by
  rintro _ ⟨i, l, rfl⟩
  exact Nat.cast_le.mpr l

lemma ladder_keys (n : ℕ) : Keys (ladder n) where
  fin := (Set.finite_Iic n).image _
  zero := ⟨0, Nat.zero_le n, Nat.cast_zero⟩
  nn := by rintro _ ⟨i, _, rfl⟩; exact Nat.cast_nonneg i

lemma active_ladder {m n : ℕ} (lo : 100 ≤ m) (hi : m + 50 ≤ n) :
    Active n (ladder n) m := ⟨lo, hi, ladder_mem (by price only [hi])⟩

lemma Camp.temporal {k : ℋ ℕ} {a : ℋ Anchor} {x : ℋ Cell}
    (b : Camp n v k a x) : Ev (Temp x.g ∧ Temp a.g) :=
  b.entry.mono fun r => ⟨r.base.choose_spec.temp, r.dock.choose_spec.temp⟩

/-- Criterion to obtain a Lipschitz estimate with a huge constant, on
output difference `w` in terms of label distance and field difference `z`.
If distance tends to zero, need small output difference and stability on
infinitesimal scales. -/
lemma lip_of_small
    {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Gear.Lawful F]
    {z : ℋ F} {w : ℋ Frame} {s t : ℝ} {C : ℋ ℝ} (hc : Huge C)
    {i j : ℋ X} (hz : Ev (Gear.Has k s z))
    (bounded : Gear.O k t w 1)
    (small : Cv (dist i j) 0 →
      Gear.o k t w 1 ∧
      ∀ d : ℋ ℝ, Cv d 0 → ordinary.Dom (dist j i) d → Gear.o k s z d → Gear.o k t w d) :
    Ev (Gear.norm k t w ≤ C * (dist i j + Gear.norm k s z)) := by
  have ai : Ev (0 ≤ dist i j) := Ev.all dist_nonneg
  have az : Ev (0 ≤ Gear.norm k s z) := Ev.all (Gear.norm_nonneg ..)
  have aw : Ev (0 ≤ Gear.norm k t w) := Ev.all (Gear.norm_nonneg ..)
  have h : ordinary.Dom (Gear.norm k t w) (dist i j + Gear.norm k s z) := by
    by_contra h
    have l : Soft (dist i j) (Gear.norm k t w) := by dominance only [h, ai, az]
    obtain ⟨a, b⟩ := small (l.right bounded.norm_dom).cv
    exact (b _ a.norm_cv (l.congr (Ev.all (dist_comm ..))).dom
      (Gear.little hz (by dominance only [h, ai, az]) aw)).norm_soft (l.pos aw) Gauge.Dom.refl
  exact (hc.bound h (Ev.all (add_nonneg dist_nonneg (Gear.norm_nonneg ..)))).mono
    fun l => (le_abs_self _).trans l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
