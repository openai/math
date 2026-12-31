module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Focus
import OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Fine
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout

open Filter Set Topology
open Three (Knobs Dim)
open scoped RealInnerProductSpace FastNormed FastBox

variable {α : Type} {F : Filter α}

/-! ### Determinants and clearance -/

section

variable {D : Dim}

def det (x y : V D.d) :=
  ⟪e0 D, x⟫ * ⟪e1 D, y⟫ - ⟪e0 D, y⟫ * ⟪e1 D, x⟫

lemma det_wedge (x y : V D.d) : |det x y| ≤ ‖wedge x y‖ := by
  have h : ‖wedge (e0 D) (e1 D)‖ ≤ 1 :=
    (norm_wedge_le _ _).trans (by rw [norm_e0, e1, norm_axis (d1 D), mul_one])
  rw [det, ← inner_wedge_wedge]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)

namespace Lens.Vec

variable {L : Lens D F} {x y : α → V D.d} {r t s u : ℝ}
    (hx : L.Vec x r t) (hy : L.Vec y s u) {δ : α → ℝ}

include hx hy

lemma limit_det :
    Tendsto (fun a => det (x a) (y a) / L.w a) F (𝓝 (r * u - t * s)) := by
  have h := (hx.first.mul (hy.divided (i1 D))).sub ((hx.divided (i1 D)).mul hy.first)
  have one : e1 D (i1 D) = 1 := by rw [e1, axis_apply, ite_eq_left rfl]
  rw [one, one_smul, one_smul] at h
  have alg (w l a b c d : ℝ) :
      a * (w⁻¹ • (d - l • c)) - (w⁻¹ • (b - l • a)) * c =
      (a * d - c * b) / w := by simp only [smul_eq_mul, div_eq_mul_inv]; ring
  apply h.congr
  intro a
  simp only [det, e0, e1, inner_axis_left (d0 D), inner_axis_left (d1 D)]
  exact alg ..

variable (ne : r * u - t * s ≠ 0) (small : Tendsto (fun a => δ a / L.w a) F (𝓝 0))
include ne small

lemma det_lower : ∀ᶠ a in F, δ a < |det (x a) (y a)| := by
  filter_upwards [small.eventually_lt (hx.limit_det hy).abs (abs_pos.mpr ne), L.pos] with a h hp
  rwa [abs_div, abs_of_pos hp, div_lt_div_iff_of_pos_right hp] at h

lemma wedge_lower : ∀ᶠ a in F, δ a < ‖wedge (x a) (y a)‖ :=
  (hx.det_lower hy ne small).mono fun _ h => h.trans_le (det_wedge _ _)

lemma clearance : ∀ᶠ a in F, ∀ τ : ℝ, δ a ≤ ‖x a + τ • y a‖ := by
  have h : Tendsto (fun a => δ a * ‖y a‖ / L.w a) F (𝓝 0) := by
    simpa only [div_mul_eq_mul_div, zero_mul] using small.mul hy.limit.norm
  filter_upwards [hx.wedge_lower hy ne h] with a ha τ
  apply le_of_not_gt
  intro bad
  apply ha.not_ge
  have w := norm_wedge_le (x a + τ • y a) (y a)
  rw [map_add, map_smul, add_apply, smul_apply,
    wedge_self, smul_zero, add_zero] at w
  exact w.trans (mul_le_mul_of_nonneg_right bad.le (norm_nonneg _))

end Lens.Vec
end

/-! ### Concentration near one line -/

section

variable {D : Dim} {L : Lens D F}

lemma Lens.nonzero (L : Lens D F) : ∀ᶠ a in F, L.line a ≠ 0 :=
  L.line_limit.eventually_ne (norm_pos_iff.mp (by rw [norm_e0]; exact zero_lt_one))

lemma off_le {e z : V D.d} (he : e ≠ 0) (r : ℝ) :
    ‖offLine (unitDir e) (r • e + z)‖ ≤ ‖z‖ := by
  rw [offLine, real_inner_comm, ← orthoRem]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  rw [← norm_wedge_eq, map_add, map_smul, wedge_self, smul_zero, zero_add]
  exact norm_wedge_le _ _

lemma Lens.Vec.off {x : α → V D.d} {r t} (hx : L.Vec x r t)
    {p : α → ℝ} (hp : ∀ᶠ a in F, 0 < p a)
    (thin : Tendsto (fun a => p a * L.w a) F (𝓝 0)) :
    ∀ᶠ a in F, ‖offLine (unitDir (L.line a)) (x a)‖ ≤ (p a)⁻¹ := by
  have lim := thin.mul hx.transverse.norm
  rw [zero_mul] at lim
  filter_upwards [hp, L.decompose x, L.nonzero, L.pos,
    lim.eventually (ge_mem_nhds zero_lt_one)] with a pa eq ne pos h
  rw [← eq]
  apply (off_le ne _).trans
  rw [norm_smul, Real.norm_of_nonneg pos.le, ← one_div]
  exact (le_div_iff₀' pa).mpr (by rw [← mul_assoc]; exact h)

end

/-! ### On both ends of a leg -/

variable {P : Problem}
open Problem.Query

lemma path_gap (q : P.Query) (s i j τ) :
    Y.gap i (q.path s τ) - Y.gap j (q.path s τ) =
      Y.gap i (q.startSites s) - Y.gap j (q.startSites s) +
      τ • (s.time (q.ownTime s) • (Y.vel P.sep (q.startSites s) i -
        Y.vel P.sep (q.startSites s) j)) := by
  have h : s.time (q.ownTime s * τ) = τ * s.time (q.ownTime s) := by
    rw [mul_comm (q.ownTime s)]
    cases s
    · rfl
    · exact (mul_neg ..).symm
  rw [path, Y.gap_free, Y.gap_free, add_sub_add_comm, ← smul_sub,
    sub_sub_sub_cancel_right, h, mul_smul]

structure Avoid (q : P.Query) (s : Side) (δ : ℝ) : Prop where
  apart {i j} : Y.collapse q.site i ≠ Y.collapse q.site j →
    Y.collapse (q.across s).site i ≠ Y.collapse (q.across s).site j →
    ∀ τ, δ ≤ ‖Y.gap i (q.path s τ) - Y.gap j (q.path s τ)‖
  origin (i τ) : δ ≤ ‖Y.pos P.sep (q.path s τ) i‖

lemma Avoid.reverse {q : P.Query} {δ : ℝ}
    (h : Avoid q .future (q.gain.1 * δ)) (hk : Ready P q.k) :
    Avoid q.next .past δ := by
  have aux {x : V P.D.d} (hx : q.gain.1 * δ ≤ ‖x‖) : δ ≤ ‖q.gain.1⁻¹ • x‖ := by
    have pos := (gain_pos q).1
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le, ← div_eq_inv_mul]
    exact (le_div_iff₀' pos).mpr hx
  constructor
  · intro i j hi hj τ
    rw [hk.reverse_path, Y.gap_scale, Y.gap_scale, ← smul_sub]
    rw [across, next_prev] at hj
    exact aux (h.apart hj hi _)
  · intro i τ
    rw [hk.reverse_path, Y.pos_scale, Pi.smul_apply]
    exact aux (h.origin i _)

namespace View

variable {q : α → P.Query} (v : View F q)
include v

lemma avoid {δ : α → ℝ} (small : Tendsto (fun a => δ a / v.L.w a) F (𝓝 0)) :
    ∀ᶠ a in F, Avoid (q a) .future (δ a) := by
  have ap := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun (h : v.l.Apart i j) =>
      (v.separation i j).clearance (v.velocity i j) (v.test.safe.det h) small
  have org := eventually_all.mpr fun i =>
    (v.start_pos i).clearance (v.start_vel i) (v.test.safe.origin i) small
  filter_upwards [v.src, v.dst, ap, org] with a src dst h g
  constructor
  · intro i j hi hj τ
    rw [src] at hi
    rw [across, dst] at hj
    rw [path_gap, smul_smul]
    exact h i j ⟨hi, hj⟩ _
  · intro i τ
    rw [path, Y.pos_free P.sepMass_pos]
    exact g i _

lemma avoid_past :
    ∀ᶠ a in F, Avoid (q a).next .past (q a).next.relief := by
  have gain : Tendsto (fun a => (q a).gain.1) F (𝓝 v.g.1) :=
    tendsto_const_nhds.congr' (v.gain.mono fun _ h => (congrArg Prod.fst h).symm)
  have small := gain.mul v.relief'
  simp only [mul_zero, ← mul_div_assoc] at small
  filter_upwards [v.avoid small, v.ready] with _ h hk using h.reverse hk

lemma det_clear :
    ∀ᶠ a in F, (q a).relief ≤ |det ((q a).vel .future) ((q a).next.vel .past)| := by
  have h := mul_ne_zero (inv_pos.mpr v.pos.2).ne' (v.test.det_ne P.sepMass_pos)
  rw [mul_sub, mul_left_comm v.g.2⁻¹, mul_left_comm v.g.2⁻¹] at h
  exact (v.split_speed.det_lower v.end_speed h v.relief).mono fun _ h => h.le

lemma rank :
    ∀ᶠ a in F, (q a).relief ≤
      ‖wedge (Gauge.gapL 0 (q a).y) (Gauge.gapL 1 (q a).y)‖ := by
  have p1 : 1 < P.D.p := P.hp
  have p0 : 0 < P.D.p := Nat.zero_lt_of_lt p1
  simp only [Gauge.gapL, dite_eq_left p0, dite_eq_left p1]
  have ne : (⟨0, p0⟩ : P.D.Ext) ≠ ⟨1, p1⟩ := fun h =>
    (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  exact ((v.gap (some ⟨0, p0⟩)).wedge_lower (v.gap (some ⟨1, p1⟩))
    (v.test.src.gap_det ne) v.relief).mono
    fun _ h => h.le

lemma off (hp : ∀ᶠ a in F, 0 < ((q a).h : ℝ) ^ 25) :
    ∀ᶠ a in F, ∃ e : V P.D.d, ‖e‖ = 1 ∧ ∀ i,
      ‖offLine e (Y.pos P.sep ((q a).startSites .future) i)‖ ≤ (((q a).h : ℝ) ^ 25)⁻¹ ∧
      ‖offLine e (Y.vel P.sep ((q a).startSites .future) i)‖ ≤ (((q a).h : ℝ) ^ 25)⁻¹ := by
  have ev := eventually_all.mpr fun i =>
    ((v.start_pos i).off hp v.decay).and ((v.start_vel i).off hp v.decay)
  filter_upwards [v.L.nonzero, ev] with _ hn he using ⟨_, norm_unitDir hn, he⟩

variable {C : α → ℝ} (hc : Tendsto C F atTop)
include hc

lemma pivot :
    ∀ᶠ a in F, ∀ j, (C a)⁻¹ ≤ |⟪Y.gap (some j) (q a).y, Y.mom (some j) (q a).y⟫| := by
  refine eventually_all.mpr fun j => lower hc
    ((v.gap (some j)).limit.inner (𝕜 := ℝ) (v.mom (some j)).limit).abs (abs_pos.mpr ?_)
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_e0, one_pow, mul_one, SiteRow.gap_some, SiteRow.mom_some]
  exact mul_ne_zero (v.test.src.gap_pos j).ne' (v.test.src.mom_ne j)

end View

/-! ### Before the target -/

lemma before_target {q : P.Query} (h : q.Exact) (s) (τ : ℝ) :
    Y.gap Y.traveler (q.path s τ) - Y.gap (Y.station (q.across s).site) (q.path s τ) =
      (1 - τ) • (Y.gap q.site q.y - Y.gap (q.across s).site q.y) := by
  have e := sub_eq_zero.mpr (h.target_hit s)
  rw [path_gap, one_smul] at e
  rw [path_gap, eq_neg_of_add_eq_zero_right e, gap_start, gap_start,
    Y.collapse_traveler, Y.collapse_station, smul_neg, sub_smul, one_smul, ← sub_eq_add_neg]

lemma View.target {q : α → P.Query} (v : View F q)
    {C : α → ℝ} (hc : Tendsto C F atTop) :
    ∀ᶠ a in F, ∀ s, ∀ τ : ℝ, τ ≤ 2 / 3 →
      (C a)⁻¹ ≤ ‖Y.gap Y.traveler ((q a).path s τ) -
        Y.gap (Y.station ((q a).across s).site) ((q a).path s τ)‖ := by
  have g i j (ne : i ≠ j) :
      ∀ᶠ a in F, (C a)⁻¹ ≤ 1 / 3 * ‖Y.gap i (q a).y - Y.gap j (q a).y‖ := by
    apply lower hc (((v.gap i).limit.sub (v.gap j).limit).norm.const_mul _)
    rw [← sub_smul, norm_smul, norm_e0, mul_one]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr ((gap_inj v.test.src).ne ne)))
  filter_upwards [v.ok, eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr (g i j)] with a h ha s τ hτ
  rw [before_target h, norm_smul, Real.norm_eq_abs]
  have h1 : 1 / 3 ≤ 1 - τ := by linarith only [hτ]
  exact (ha _ _ (h.distinct s)).trans
    (mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) (norm_nonneg _))

/-! ### Projection estimates -/

def Directed (D : Dim) (F : Filter α) (x : α → V D.d) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ Tendsto x F (𝓝 (r • e0 D))

lemma Directed.scale {D : Dim} {x y : α → V D.d}
    (hx : Directed D F x) {c : ℝ} (hc : c ≠ 0) (he : ∀ᶠ a in F, y a = c • x a) :
    Directed D F y := by
  obtain ⟨r, h, tx⟩ := hx
  refine ⟨c * r, mul_ne_zero hc h, ?_⟩
  rw [mul_smul]
  exact (tendsto_const_nhds.smul tx).congr' (EventuallyEq.symm he)

lemma Directed.lower {D : Dim} {x : α → V D.d} (hx : Directed D F x)
    {n : α → V D.d} {n₀} (hn : Tendsto n F (𝓝 n₀)) (hp : ⟪n₀, e0 D⟫ ≠ 0)
    {C : α → ℝ} (hc : Tendsto C F atTop) :
    ∀ᶠ a in F, (C a)⁻¹ ≤ |⟪n a, x a⟫| := by
  obtain ⟨_, h, t⟩ := hx
  refine Layout.lower hc ((hn.inner (𝕜 := ℝ) t).abs) (abs_pos.mpr ?_)
  rw [real_inner_smul_right]; exact mul_ne_zero h hp

structure Aimed (F : Filter α) (q : α → P.Query) (s : Side) : Prop where
  rel : Directed P.D F (fun a => (q a).vel s)
  vel (i) : Directed P.D F (fun a => Y.vel P.sep ((q a).startSites s) i)
  sub (i j) : i ≠ j → Directed P.D F (fun a => Y.vel P.sep ((q a).startSites s) i -
    Y.vel P.sep ((q a).startSites s) j)

namespace View

variable {q : α → P.Query} (v : View F q)
include v

lemma gap_dir (i j) (ne : i ≠ j) :
    Directed P.D F (fun a => Y.gap i (q a).y - Y.gap j (q a).y) := by
  have t := (v.gap i).limit.sub (v.gap j).limit
  rw [← sub_smul] at t
  exact ⟨_, sub_ne_zero.mpr ((gap_inj v.test.src).ne ne), t⟩

lemma aim : Aimed F q .future where
  rel := ⟨_, v.test.splitVS_ne P.sepMass_pos, v.split_speed.limit⟩
  vel i := ⟨_, v.test.safe.velocity_ne i, (v.start_vel i).limit⟩
  sub i j h := ⟨_, sub_ne_zero.mpr (v.test.safe.velocities.ne h), (v.velocity i j).limit⟩

lemma aim_past : Aimed F (fun a => (q a).next) .past := by
  have eq : ∀ᶠ a in F, Y.vel P.sep ((q a).next.startSites .past) =
      v.g.2⁻¹ • Y.vel P.sep ((q a).startSites .future) := by
    filter_upwards [v.ok, v.gain] with a h hg
    rw [← h.path, Y.vel_scale, path, Y.vel_free, hg]
  have nz := (inv_pos.mpr v.pos.2).ne'
  constructor
  · exact ⟨_, mul_ne_zero nz v.test.endVS_ne, v.end_speed.limit⟩
  · exact fun i => (v.aim.vel i).scale nz (eq.mono fun _ h => congrFun h i)
  · intro i j h
    apply (v.aim.sub i j h).scale nz
    filter_upwards [eq] with a ha
    rw [ha, smul_sub]; rfl

end View

lemma cones {u : Ultrafilter α} {q : α → P.Query}
    (v : View u q) {s : Side} (ha : Aimed u q s)
    {C : α → ℝ} (hc : Tendsto C u atTop) :
    ∀ᶠ a in u, ∀ n, ‖n‖ = 1 → 1 / 2 ≤ ⟪n, e0 P.D⟫ → (q a).Cones (C a) s n := by
  refine anyValue fun n => given fun unit => given fun top => ?_
  obtain ⟨n₀, tn⟩ := limit_exists (unit.mono fun _ h => h.le)
  have hp : ⟪n₀, e0 P.D⟫ ≠ 0 := ((half_pos zero_lt_one).trans_le <|
    ge_of_tendsto (tn.inner tendsto_const_nhds) top).ne'
  have gap := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun h => (v.gap_dir i j h).lower tn hp hc
  filter_upwards [ha.rel.lower tn hp hc, eventually_all.mpr fun i =>
    (ha.vel i).lower tn hp hc, eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun h => (ha.sub i j h).lower tn hp hc, gap] with a h1 h2 h3 h4
  refine ⟨h1, h2, fun {i j} => h3 i j, ?_⟩
  intro i j h
  rw [gap_start, gap_start]
  exact h4 _ _ h

/-! ### Putting clearance together -/

lemma Ready.clear {k : Knobs} (hk : Ready P k) :
    ∃ C : ℝ, ∀ᶠ q in focus P k, q.Clear C := by
  apply Eventually.exists (f := atTop)
  refine byLimits fun {α} u C q hc hq => ?_
  obtain ⟨v⟩ := hk.view hq
  obtain ⟨z⟩ := hk.view (q := fun a => (q a).prev) (focus_prev.comp hq)
  have aim : ∀ s, Aimed u q s
    | .future => v.aim
    | .past => by simpa only [prev_next] using z.aim_past
  have con := eventually_all.mpr fun s => cones v (aim s) hc
  have avoid : ∀ᶠ a in u, ∀ s, Avoid (q a) s (q a).relief := by
    refine eventually_all.mpr ?_
    intro s; cases s
    · exact v.avoid v.relief
    · simpa only [prev_next] using z.avoid_past
  have ht : Tendsto (fun a => (q a).h) u atTop :=
    tendsto_atTop_mono (fun a => (q a).c_le_h) (focus_c.comp hq)
  have off := v.off ((ht.eventually (eventually_gt_atTop 0)).mono
    fun _ h => pow_pos (Nat.cast_pos.mpr h) _)
  filter_upwards [hc.eventually (eventually_ge_atTop 1), con, avoid, off,
    v.target hc, v.det_clear, v.rank, v.pivot hc] with a one co av line tg dt rk pv
  exact ⟨one, fun s {n} => co s n, fun s => (av s).apart, line, fun s => (av s).origin,
    fun s {τ} => tg s τ, dt, rk, pv⟩

theorem clear (hb : P.Blueprints) (hp : P.Posed) :
    ∃ C : Knobs → ℝ, ∀ᶠ q in P.queries, q.Clear (C q.k) := by
  let C k := select fun c => ∀ᶠ q in focus P k, q.Clear c
  refine ⟨C, of_focus (p := fun k q => q.Clear (C k)) hb hp fun _ hk => ?_⟩
  exact select_spec hk.clear

/-! ## Sensor geometry -/

/-! ### Hint order, sign and rank at the leading pair -/

def flipSign (f : Bool) : ℝ := if f then -1 else 1

lemma flipSign_ne (f) : flipSign f ≠ 0 := by cases f <;> simp [flipSign]

section

variable (D : Dim) {m : Mass (StationIx D.p)} {i R T}
    (h : VisitTest m i R T) (f : Bool)
include h

open SiteRow

lemma sorted {a b} (hab : a < b) :
    let p := (orderHint D m i R T f).perm
    |relPos i (p b) R| < |relPos i (p a) R| := by
  let k : Fin D.p → ℝ := fun j => |relPos i j R|
  have ex : ∃ p : Equiv.Perm (Fin D.p), ∀ a b, a < b → k (p b) < k (p a) := by
    refine ⟨Tuple.sort (-k), fun a b h' => lt_of_le_of_ne ?_ ?_⟩
    · exact neg_le_neg_iff.mp (Tuple.monotone_sort (-k) h'.le)
    · exact h.rel_dist.ne ((Tuple.sort (-k)).injective.ne h'.ne')
  exact select_spec ex a b hab

lemma signed (j) :
    0 < (orderHint D m i R T f).sign j * (flipSign f * residual m i R T j) := by
  rcases (residual_ne h j).lt_or_gt with h' | h'
  · cases f <;> simpa [Three.Prony.Labels.sign, orderHint, flipSign, h'.not_gt]
  · cases f <;> simp [Three.Prony.Labels.sign, orderHint, flipSign, h']

lemma rel_rank (hp : 2 ≤ D.p) :
    ∃ a b, relPos i a R * relPos i b T - relPos i a T * relPos i b R ≠ 0 := by
  have : Nontrivial D.Ext := Fin.nontrivial_iff_two_le.mpr hp
  cases i with
  | none =>
    obtain ⟨a, b, hne⟩ := exists_pair_ne D.Ext
    refine ⟨a, b, ?_⟩
    simpa only [relPos_apply, Y.other_none, gap_none, sub_zero, gap_some] using h.gap_det hne
  | some j =>
    obtain ⟨k, hne⟩ := exists_ne j
    obtain ⟨a, ha⟩ := Y.exists_other (some j) (show none ≠ some j by nofun)
    obtain ⟨b, hb⟩ := Y.exists_other (some j)
      (show some k ≠ some j from fun h => hne (Option.some.inj h))
    refine ⟨b, a, ?_⟩
    simp only [relPos_apply, ha, hb, gap_none, gap_some]
    have alg (x y z w : ℝ) : (y - x) * (0 - z) - (w - z) * (0 - x) = x * w - z * y := by ring
    rw [alg]
    exact h.gap_det hne.symm

end

/-! ### Node projection -/

section

variable {D : Dim}

open Three.Harmonic (minus minus_apply)

def modNode (x : V D.d) : ℝ := ‖minus x‖ / ‖x‖ ^ 2

/-- No vertical relative position: we have a vector orthogonal to it
with nonzero vertical component (in space). -/
lemma horiz_ne {x z : V D.d} (hx : x ≠ 0) (hz : ⟪z, x⟫ = 0)
    (pin : D.d = 3 → ⟪z, axis D.d 2⟫ ≠ 0) :
    minus x ≠ 0 := by
  intro h
  simp only [minus_apply, Complex.ext_iff, Complex.sub_re, Complex.sub_im,
    Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, neg_zero, sub_zero, zero_sub, neg_eq_zero] at h
  have hd := D.hd
  generalize D.d = d at *
  have g := sum_axis_inner x
  apply hx
  obtain rfl | rfl := hd
  · simpa [Fin.sum_univ_two, h] using g.symm
  · simp [Fin.sum_univ_succ, h] at g
    rw [← g] at hz ⊢
    rw [real_inner_smul_right] at hz
    rw [(mul_eq_zero.mp hz).resolve_right (pin rfl), zero_smul]

lemma node_scale (r : ℝ) (x : V D.d) (hr : r ≠ 0) :
    modNode (r • x) = modNode x / |r| := by
  rw [modNode, modNode, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq |r|, mul_assoc, mul_div_mul_left _ _ (abs_ne_zero.mpr hr), mul_comm |r|, div_div]

lemma lim_node {c : α → D.CF} {i : D.Ext} {r : ℝ} {x : V D.d}
    (t : Tendsto (fun a => (c a).X i) F (𝓝 (r • x))) (hr : r ≠ 0) (hx : x ≠ 0) :
    Tendsto (fun a => ‖(c a).scene.node i‖) F (𝓝 (modNode x / |r|)) := by
  rw [← node_scale _ _ hr]
  have td := ((minus.continuous.tendsto _).comp t).norm.div (t.norm.pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (smul_ne_zero hr hx)))
  refine td.congr fun a => ?_
  rw [Three.Prony.Scene.node, Three.Prony.Site.node, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rfl

end

/-! ### Reading off the transverse velocity -/

section

variable {D : Dim}

/-- Cancel first coordinate (of a velocity `y`) by subtracting a
multiple (of the relative position `x`). After dividing by the width
the limit is along axis two. -/
lemma Lens.Vec.divide {L : Lens D F} {x y : α → V D.d} {r t s u : ℝ}
    (hx : L.Vec x r t) (hy : L.Vec y s u) (hr : r ≠ 0) :
    ∃ z, Tendsto z F (𝓝 ((u - s / r * t) • e1 D)) ∧
      ∀ᶠ a in F, ∃ c : ℝ, y a = c • x a + L.w a • z a := by
  let c a := y a (i0 D) / x a (i0 D)
  refine ⟨fun a => L.residual y a - c a • L.residual x a, ?_, ?_⟩
  · rw [sub_smul, mul_smul]
    exact hy.transverse.sub ((hy.first.div hx.first hr).smul hx.transverse)
  filter_upwards [L.decompose y, L.decompose x, hx.first.eventually_ne hr] with a ey ex ne
  refine ⟨c a, ?_⟩
  have ratio : c a * x a (i0 D) = y a (i0 D) := div_mul_cancel₀ _ ne
  rw [← ey, ← ex, smul_add, smul_sub, smul_smul (c a), ratio, smul_comm (c a) (L.w a)]
  abel

lemma transverse_eq {p : D.CF} {i : D.Ext} (hx : p.X i ≠ 0) {w : ℝ} (hw : w ≠ 0)
    {c : ℝ} {z : V D.d} (h : p.T i = c • p.X i + w • z) :
    w⁻¹ • p.scene.transverse i = z - (⟪p.X i, z⟫ / ‖p.X i‖ ^ 2) • p.X i := by
  change w⁻¹ • (p.T i - (⟪p.X i, p.T i⟫ / ‖p.X i‖ ^ 2) • p.X i) = _
  rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)), mul_div_assoc,
    add_smul, add_sub_add_left_eq_sub, mul_smul, ← smul_sub, inv_smul_smul₀ hw]

lemma transverse_limit {p : α → D.CF} {i : D.Ext}
    {w : α → ℝ} (hw : ∀ᶠ a in F, 0 < w a)
    {x : V D.d} (hx : Tendsto (fun a => (p a).X i) F (𝓝 x)) (nx : x ≠ 0)
    {z : α → V D.d} {y}
    (hz : Tendsto z F (𝓝 y)) (orth : ⟪x, y⟫ = 0)
    (eq : ∀ᶠ a in F, ∃ c : ℝ, (p a).T i = c • (p a).X i + w a • z a) :
    Tendsto (fun a => (w a)⁻¹ • (p a).scene.transverse i) F (𝓝 y) := by
  have t := hz.sub (((hx.inner (𝕜 := ℝ) hz).div (hx.norm.pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr nx))).smul hx)
  rw [orth, zero_div, zero_smul, sub_zero] at t
  apply t.congr'
  filter_upwards [hw, hx.eventually_ne nx, eq] with a ha hn ⟨c, h⟩
  exact (transverse_eq hn ha.ne' h).symm

end

/-! ### Measurements along a viewed leg -/

local notation "Mat" => V P.D.d →L[ℝ] V P.D.d

/-- CF measurements from the layout, in limiting-valid configurations.
`U` takes spatial vectors **into** measurement axes; `b`, `g` are the
position and velocity scales with inversion included. -/
structure Measurement (F : Filter α) (q : α → P.Query) (p : α → P.D.CF) (f : Bool) where
  U : α → Mat
  U₀ : Mat
  tu : Tendsto U F (𝓝 U₀)
  orth : IsOrth U₀
  orthogonal : ∀ᶠ a in F, IsOrth (U a)
  up : P.D.d = 3 → 0 < ⟪U₀ (e1 P.D), axis P.D.d 2⟫
  b : α → ℝ
  g : α → ℝ
  b₀ : ℝ
  g₀ : ℝ
  tb : Tendsto b F (𝓝 b₀)
  tg : Tendsto g F (𝓝 (flipSign f * g₀))
  nonzero : b₀ ≠ 0
  pos : 0 < g₀
  x : ∀ᶠ a in F, ∀ i, (p a).X i = b a • U a (Y.relPos (q a).site (q a).y i)
  t : ∀ᶠ a in F, ∀ i, (p a).T i =
    g a • U a (Y.relVel (Y.joined P.sep (q a).site) (q a).site (q a).y i)

namespace Measurement

variable {q : α → P.Query} {p : α → P.D.CF} {f : Bool}
variable (m : Measurement F q p f) (v : View F q)

open SiteRow

local notation "r" => fun i => relPos v.l.src i v.R
local notation "res" => residual v.joined v.l.src v.R v.T

/-- Limit direction for CF positions (actual limits multiply this by
signed collinear distances). -/
def X := m.b₀ • m.U₀ (e0 P.D)

/-- Limit of divided transverse velocity. -/
def Z (i) := (flipSign f * m.g₀) • m.U₀ (res i • e1 P.D)

lemma X_ne : m.X ≠ 0 :=
  smul_ne_zero m.nonzero ((map_eq_zero_iff _ m.orth.injective).not.mpr
    (norm_pos_iff.mp (by rw [norm_e0]; exact zero_lt_one)))

lemma ortho : ⟪m.U₀ (e1 P.D), m.X⟫ = 0 := by
  rw [X, real_inner_smul_right, m.orth.inner_map_map, e1, e0, inner_axis_axis]
  simp

lemma node_pos : 0 < modNode m.X := by
  have hh := horiz_ne m.X_ne m.ortho (fun e => (m.up e).ne')
  exact div_pos (norm_pos_iff.mpr hh) (pow_pos (norm_pos_iff.mpr m.X_ne) _)

lemma lim_X (i) : Tendsto (fun a => (p a).X i) F (𝓝 (r i • m.X)) := by
  have h := m.tb.smul (tendsto_clm m.tu (v.rel_pos i).limit)
  rw [map_smul, smul_comm] at h
  exact h.congr' (m.x.mono fun _ e => (e i).symm)

lemma lim_transverse (i) :
    Tendsto (fun a => (v.L.w a)⁻¹ • (p a).scene.transverse i) F (𝓝 (m.Z v i)) := by
  have hr := v.test.src.rel_ne i
  obtain ⟨z, hz, eq⟩ := (v.rel_pos i).divide (v.rel_vel i) hr
  apply transverse_limit v.L.pos (m.lim_X v i) (smul_ne_zero hr m.X_ne)
    (m.tg.smul (tendsto_clm m.tu hz))
  · rw [map_smul, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm, m.ortho, mul_zero, mul_zero, mul_zero]
  filter_upwards [eq, m.x, m.t, m.tb.eventually_ne m.nonzero] with a ⟨c, he⟩ hx ht hb
  refine ⟨(m.g a * c) / m.b a, ?_⟩
  rw [hx, ht, he, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul (_ / _),
    div_mul_cancel₀ _ hb, smul_comm (m.g a)]

local notation "o" => orderHint P.D v.joined v.l.src v.R v.T f

lemma vertical_pos (d : P.D.d = 3) (i) :
    0 < (o).sign i * ⟪axis P.D.d 2, m.Z v i⟫ := by
  rw [Z, map_smul, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm, mul_comm (flipSign f), mul_assoc m.g₀, mul_left_comm _ m.g₀,
    ← mul_assoc (flipSign f), ← mul_assoc ((o).sign i)]
  exact mul_pos m.pos (mul_pos (signed P.D v.test.src f i) (m.up d))

include m v

lemma vertical {C : α → ℝ} (hc : Tendsto C F atTop) (d : P.D.d = 3) (i) :
    ∀ᶠ a in F, (q a).relief ≤ (p a).scene.vertical (o) i ∧
      ‖(p a).scene.transverse i‖ ≤ C a * (p a).scene.vertical (o) i := by
  have tr := m.lim_transverse v i
  have pos := m.vertical_pos v d i
  have ver : Tendsto (fun a => (p a).scene.vertical (o) i / v.L.w a) F
      (𝓝 ((o).sign i * ⟪axis P.D.d 2, m.Z v i⟫)) := by
    refine ((tendsto_const_nhds.inner (𝕜 := ℝ) tr).const_mul _).congr fun a => ?_
    rw [real_inner_smul_right, mul_left_comm, Three.Prony.Scene.vertical,
      Three.Harmonic.height_apply, div_eq_inv_mul]
  have t := tr.norm.mul hc.inv_tendsto_atTop
  rw [mul_zero] at t
  filter_upwards [v.relief.eventually_lt ver pos, t.eventually_lt ver pos, v.L.pos,
    hc.eventually (eventually_gt_atTop 0)] with a h₁ h₂ hw ha
  refine ⟨((div_lt_div_iff_of_pos_right hw).mp h₁).le, (div_le_iff₀' ha).mp ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hw).le, mul_assoc,
    ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hw] at h₂
  rw [div_eq_mul_inv]
  exact h₂.le

lemma rank : ∀ᶠ a in F, ∃ i j, (q a).relief ≤ ‖wedge ((p a).X i) ((p a).X j)‖ := by
  obtain ⟨i, j, ne⟩ := rel_rank P.D v.test.src P.hp
  have small : Tendsto (fun a => ((q a).relief / (m.b a) ^ 2) / v.L.w a) F (𝓝 0) := by
    have t := v.relief.div (m.tb.pow 2) (pow_ne_zero _ m.nonzero)
    rw [zero_div] at t
    exact t.congr fun _ => div_right_comm ..
  have hi := (v.rel_pos i).wedge_lower (v.rel_pos j) ne small
  filter_upwards [hi, m.x, m.orthogonal, m.tb.eventually_ne m.nonzero] with a h hx hu hb
  refine ⟨i, j, ?_⟩
  rw [hx, hx, map_smul, map_smul, smul_apply, smul_smul, ← sq, ← wedgeMap_wedge,
    norm_smul, hu.norm_wedgeMap, Real.norm_of_nonneg (sq_nonneg _)]
  exact ((div_lt_iff₀' (sq_pos_of_ne_zero hb)).mp h).le

lemma geometry {C : α → ℝ} (hc : Tendsto C F atTop) :
    ∀ᶠ a in F, (p a).Geometry (C a) (q a).relief
      (P.hint (q a).k (P.poseRow (q a).k).1 f (q a).song (q a).i) := by
  have hn i := lim_node (m.lim_X v i) (v.test.src.rel_ne i) m.X_ne
  have hr i := abs_pos.mpr (v.test.src.rel_ne i)
  have node := eventually_all.mpr fun i => lower hc (hn i) (div_pos m.node_pos (hr i))
  have gap := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun h => lower hc ((hn _).sub (hn _)) (sub_pos.mpr
      (div_lt_div_of_pos_left m.node_pos (hr _) (sorted P.D v.test.src f (a := i) (b := j) h)))
  filter_upwards [v.hint f, node, gap, m.rank v, eventually_all.mpr fun d =>
    eventually_all.mpr (m.vertical v hc d)] with a he n g rk h
  rw [he]
  exact ⟨⟨n, g, fun d i => (h d i).1, fun d i => (h d i).2⟩, fun _ => rk⟩

end Measurement

lemma Ready.sensor {k : Knobs} (hk : Ready P k) (D : ℝ) :
    ∃ C, ∀ᶠ q in focus P k, q.Sensor C D := by
  apply Eventually.exists (f := atTop)
  refine byLimits fun {α} u C q hc hq => ?_
  refine (hc.eventually (eventually_ge_atTop 1)).and (eventually_all.mpr fun hd =>
    anyValue fun p => eventually_all.mpr fun f => anyValue fun R =>
    anyValue fun x => anyValue fun y => given fun rot => given fun up =>
    given fun ix => given fun iy => given fun hx => given fun hy => ?_)
  obtain ⟨v⟩ := hk.view hq
  obtain ⟨R₀, r₀, tr⟩ := limit_in isCompact_isRot rot
  change IsRot R₀ at r₀
  obtain ⟨b, ib, tb⟩ := limit_in isCompact_Icc ix
  obtain ⟨g, ig, tg⟩ := limit_in isCompact_Icc iy
  have lo := inv_pos.mpr (zero_lt_one.trans_le hd)
  apply Measurement.geometry _ v hc
  exact {
    U := fun a => vadj (R a)
    U₀ := vadj R₀
    tu := (vadj.continuous.tendsto R₀).comp tr
    orth := r₀.isOrth.vadj
    orthogonal := rot.mono fun _ h => h.isOrth.vadj
    up := by
      intro d
      rw [vadj_inner_left]
      exact (half_pos zero_lt_one).trans_le (ge_of_tendsto
        (tendsto_const_nhds.inner (tendsto_clm tr tendsto_const_nhds))
        (up.mono fun _ h => h d))
    b := fun a => flipSign f * x a
    g := fun a => flipSign f * y a
    b₀ := flipSign f * b
    g₀ := g
    tb := tb.const_mul _
    tg := tg.const_mul _
    nonzero := mul_ne_zero (flipSign_ne _) (lo.trans_le ib.1).ne'
    pos := lo.trans_le ig.1
    x := hx
    t := hy
  }

/-! ## The layout geometry -/

/-- Geometry guarantees on actual layouts. -/
public theorem geometry (P : Problem) (hb : P.Blueprints) (hp : P.Posed) : P.Layouts := by
  refine ⟨of_focus (p := fun _ q => q.Exact) hb hp fun _ hk => focus_exact hk,
    clear hb hp, ?_, regular hb hp⟩
  intro D
  let C (o : P.Outer) := select fun c => ∀ᶠ q in focus P o.k, q.Sensor c (D o)
  refine ⟨C, focus_outer (p := fun o q => q.Sensor (C o) (D o)) hp ?_⟩
  filter_upwards [P.outer_k.eventually (ready hb hp)] with o ho
  exact select_spec (ho.sensor (D o))

end OAI.MathematicalPhysics.NewtonianGravity.One.Layout
