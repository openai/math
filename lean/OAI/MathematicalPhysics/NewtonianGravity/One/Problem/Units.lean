module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Query
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Setup
public import OAI.MathematicalPhysics.NewtonianGravity.One.Outer
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.Invariants
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.FarRule
public import OAI.MathematicalPhysics.NewtonianGravity.One.FlightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Hyper
public import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import all OAI.MathematicalPhysics.NewtonianGravity.One.Problem.FarRule -- for opaque cutoff

/-!
# Triple units and remoteness

Proof that the chosen rule suffices after any suitable unit conversion.
Also coarse bounds on the units in layouts, used in the installation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Far

open Set
open Three (Knobs)

variable (P : Problem) (k : Knobs)

lemma cutoff_spec (h : K.Spec) {j : ℝ} (hj : 1 ≤ j) :
    1 ≤ cutoff P j ∧ ∀ S, ∃ C, K.Range P.t P.D.d j (cutoff P j) S C :=
  select_spec ((h.flights P.t P.D.hd).valid j hj)

open Filter Triple

variable {P k} {H j : ℝ}

lemma unitsBox_pos {u : Scale} (hu : u ∈ unitsBox P k) : u.Pos := by
  have h := inv_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 2) (P.layoutCap_pos k))
  exact ⟨h.trans_le hu.1.1, h.trans_le hu.2.1⟩

private lemma vel_pos {u : Scale} (hu : u ∈ unitsBox P k) : 0 < u.vel :=
  mul_pos (Real.sqrt_pos.2 (unitsBox_pos hu).1) (unitsBox_pos hu).2

private lemma pos_pos {u : Scale} (hu : u ∈ unitsBox P k) : 0 < u.pos :=
  mul_pos (Real.sqrt_pos.2 (unitsBox_pos hu).1)
    (div_pos (unitsBox_pos hu).1 (pow_pos (unitsBox_pos hu).2 _))

private lemma large_enough {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) (hH : 0 < H) {f : X → ℝ} (hc : ContinuousOn f s)
    (hp : ∀ x ∈ s, 0 < f x) :
    ∀ᶠ j : ℝ in atTop, ∀ x ∈ s, f x ∈ Icc (j⁻¹ * H) (j / H) := by
  have LO : ContinuousOn (fun x => H / f x) s :=
    continuousOn_const.div hc (fun x hx => (hp x hx).ne')
  have HI : ContinuousOn (fun x => f x * H) s := hc.mul continuousOn_const
  obtain ⟨a, ha⟩ := hs.bddAbove_image LO
  obtain ⟨b, hb⟩ := hs.bddAbove_image HI
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b, eventually_gt_atTop 0]
    with j ja jb hj x hx
  constructor
  · rw [inv_mul_le_iff₀ hj, ← div_le_iff₀ (hp x hx)]
    exact (ha (mem_image_of_mem _ hx)).trans ja
  · rw [le_div_iff₀ hH]
    exact (hb (mem_image_of_mem _ hx)).trans jb

lemma boost_spec (P : Problem) (k : Knobs) (hH : 0 < H) :
    Enough P k H (boost P k H) := by
  have hs : IsCompact (unitsBox P k) := isCompact_Icc.prod isCompact_Icc
  have hm : ContinuousOn Scale.mass (unitsBox P k) := continuous_fst.continuousOn
  have hv : ContinuousOn Scale.speed (unitsBox P k) := continuous_snd.continuousOn
  have a : ContinuousOn Scale.pos (unitsBox P k) :=
    hm.sqrt.mul (hm.div (hv.pow _) fun _ hu => pow_ne_zero _ (unitsBox_pos hu).2.ne')
  have b : ContinuousOn Scale.vel (unitsBox P k) := hm.sqrt.mul hv
  have masses : ∀ᶠ j : ℝ in atTop, ∀ i, P.m i ∈ Ioo j⁻¹ j := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop (P.m i)⁻¹, eventually_gt_atTop (P.m i)]
      with j hj hj'
    exact ⟨(inv_lt_comm₀ ((P.m_pos i).trans hj') (P.m_pos i)).mpr hj, hj'⟩
  suffices ∀ᶠ j in atTop, Enough P k H j from select_spec this.exists
  filter_upwards [
    eventually_ge_atTop (4 * P.layoutCap k), masses,
    large_enough hs hH a (fun _ => pos_pos),
    large_enough hs hH b (fun _ => vel_pos),
    large_enough hs hH (a.mul b) (fun _ hu => mul_pos (pos_pos hu) (vel_pos hu)),
    large_enough hs hH (a.mul (b.pow 2)) (fun _ hu =>
      mul_pos (pos_pos hu) (pow_pos (vel_pos hu) _))] with j c m p v ang bind
  exact ⟨c, m, v, p, fun u h => (ang u h).1, fun u h => (bind u h).1⟩

lemma Enough.one_le (h : Enough P k H j) : 1 ≤ j :=
  (one_le_mul_of_one_le_of_one_le (by norm_num) (P.one_le_layoutCap k)).trans h.large

open scoped RealInnerProductSpace

private lemma dir_transform {d : ℕ} {Q : V d →L[ℝ] V d} (hQ : IsOrth Q)
    {a : ℝ} (ha : 0 < a) (x : V d) :
    unitDir (a • Q x) = Q (unitDir x) := by
  rw [unitDir, norm_smul_of_nonneg ha.le, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ ha.ne', mul_one, unitDir, map_smul, hQ]

private lemma wedge_transform {d : ℕ} {Q : V d →L[ℝ] V d} (hQ : IsOrth Q)
    {a b : ℝ} (ha : 0 ≤ a * b) (x y : V d) :
    ‖wedge (a • Q x) (b • Q y)‖ = (a * b) * ‖wedge x y‖ := by
  rw [map_smul wedge, smul_apply, map_smul, smul_smul,
    ← wedgeMap_wedge, norm_smul_of_nonneg ha, hQ.norm_wedgeMap]

private lemma side_mul (s : Side) (a b : ℝ) : s.time (a * b) = a * s.time b := by
  cases s <;> simp [Side.time]

private lemma lower {a x : ℝ} (hH : 0 < H) (ha : 0 < a)
    (h : j⁻¹ * H ≤ a) (hx : 1 / H < x) :
    j⁻¹ < a * x := by
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hx ha)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hH]
  exact h

private lemma upper {a x : ℝ} (hH : 0 < H) (ha : 0 < a)
    (h : a ≤ j / H) (hx : x < H) :
    a * x < j :=
  (mul_lt_mul_of_pos_left hx ha).trans_le ((le_div_iff₀ hH).mp h)

private lemma distant {a x R : ℝ} (hj : 0 < j) (hH : 1 ≤ H)
    (hR : 0 ≤ R) (ha : 0 < a) (h : j⁻¹ * H ≤ a)
    (hx : j * R < x) : R < a * x := by
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hx ha)
  rw [← mul_assoc, mul_comm a]
  exact le_mul_of_one_le_left hR (hH.trans ((inv_mul_le_iff₀ hj).mp h))

private lemma apo {a b r v k₁ k₂ : ℝ} (hH : 0 < H) (hab : 0 < a * b^2)
    (h : j⁻¹ * H ≤ a * b^2) (hx : r * v^2 < k₁ - 1/H)
    (hk : k₂ = a * b^2 * k₁) :
    a * r * (b * v)^2 < k₂ - j⁻¹ := by
  rw [mul_pow, mul_mul_mul_comm, hk]
  refine (mul_lt_mul_of_pos_left hx hab).trans_le ?_
  rw [mul_sub, ← mul_div_assoc, mul_one]
  exact sub_le_sub_left ((le_div_iff₀ hH).mpr h) _

theorem Enough.cone (h : Enough P k H j) (hH : 1 < H)
    {R : ℝ} (hR : 0 ≤ R) {u : Scale} (hu : u ∈ unitsBox P k)
    {s : Split} {m : M} {side : Side} {z : Pt P.D.d}
    (hz : Two.EndRange s m side H (j * R) z)
    (hk : P.t.k P.m = u.pos * u.vel^2 * s.k m)
    {Q : V P.D.d →L[ℝ] V P.D.d} (hQ : IsOrth Q) :
    K.Cone P.t P.m side (u.pt (mapPt Q z)) j R := by
  let x := z.1.1
  let y := z.1.2
  let v := z.2.1
  let w := z.2.2
  have H0 := zero_lt_one.trans hH
  have j0 := zero_lt_one.trans_le h.one_le
  have a := pos_pos hu
  have b := vel_pos hu
  have ap := h.pos u hu
  have bp := h.vel u hu
  constructor
  · exact h.mass
  · change max ‖u.vel • Q v‖ ‖u.vel • Q w‖ < j
    rw [norm_smul_of_nonneg b.le, norm_smul_of_nonneg b.le, hQ, hQ]
    exact max_lt (upper H0 b bp.2 hz.vx) (upper H0 b bp.2 hz.vy)
  · change R < ‖u.pos • Q x‖
    rw [norm_smul_of_nonneg a.le, hQ]
    exact distant j0 hH.le hR a ap.1 hz.radius
  · change j⁻¹ < side.time ⟪unitDir (u.pos • Q x), u.vel • Q v⟫
    rw [dir_transform hQ a, real_inner_smul_right, hQ.inner_map_map, side_mul]
    exact lower H0 b bp.1 hz.radial
  · change ‖u.pos • Q y‖ ∈ Ioo j⁻¹ j
    rw [norm_smul_of_nonneg a.le, hQ]
    exact ⟨lower H0 a ap.1 hz.binary_lo, upper H0 a ap.2 hz.binary_hi⟩
  · change j⁻¹ < ‖wedge (u.pos • Q y) (u.vel • Q w)‖
    have ab := mul_pos a b
    rw [wedge_transform hQ ab.le]
    exact lower H0 ab (h.angular u hu) hz.inner
  · change ‖u.pos • Q y‖ * ‖u.vel • Q w‖^2 < P.t.k P.m - j⁻¹
    rw [norm_smul_of_nonneg a.le, norm_smul_of_nonneg b.le, hQ, hQ]
    exact apo H0 (mul_pos a (pow_pos b _)) (h.binding u hu) hz.rad hk

open scoped Topology

private lemma time_cts {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (s : Side) (h : ContinuousAt f x) :
    ContinuousAt (fun y => s.time (f y)) x := by
  cases s
  · exact h
  · exact h.neg

lemma open_cone {ι κ : Type} {d : ℕ} (T : Train ι κ) (m : Mass ι)
    (s : Side) (j : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IsOpen {z : Pt d | K.Cone T m s z j R} := by
  refine isOpen_iff_mem_nhds.mpr fun z (h : K.Cone ..) => ?_
  have a : ContinuousAt (fun z => z.1) z := continuousAt_fst
  have b : ContinuousAt (fun z => z.2) z := continuousAt_snd
  have x := a.fst.norm
  have e : ContinuousAt (fun z => unitDir z.1.1) z :=
    (x.inv₀ (hR.trans_lt h.far).ne').smul a.fst
  have v := time_cts s (e.inner (𝕜 := ℝ) b.fst)
  have w := ((continuousAt_const (y := wedge (d := d))).clm_apply a.snd).clm_apply b.snd
  have y := a.snd.norm
  have k := y.mul (b.snd.norm.pow 2)
  filter_upwards [
    b.norm.eventually (gt_mem_nhds h.vel),
    x.eventually (lt_mem_nhds h.far),
    v.eventually (lt_mem_nhds h.radial),
    y.eventually (isOpen_Ioo.mem_nhds h.radius),
    w.norm.eventually (lt_mem_nhds h.angular),
    k.eventually (gt_mem_nhds h.kepler)] with z a b c d e f
  exact ⟨h.masses, a, b, c, d, e, f⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Far
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

/-! ## Triple units of the layout

The formulas with zero field express the synthetic convention used
in the straight flight comparison.
-/

open Three Set Filter
open scoped Topology

variable (P : Problem) (i : Option P.D.Ext) (e : ℝ)

/-- Zero-field parameters. -/
def simple : P.D.Inputs :=
  (0,(P.setup i).w,e)

lemma simple_B {s : ℝ} (hs : |s| = 1) (y : P.D.Stick) :
    (P.simple i e).B (P.setup i).idx (s • y) = Y.kinetic (Y.joined P.sep i) y - e := by
  change Y.H ((P.t.dock i).site (P.setup i).m) 0 (s • y) - e = _
  rw [setup_m, Train.site_dock, Y.H_zero, Y.kinetic_smul, ← sq_abs s, hs, one_pow, one_mul]

lemma simple_units {s : ℝ} (hs : |s| = 1) (y : P.D.Stick) :
    (P.simple i e).units (P.setup i).idx (s • y) = P.t.units P.m i y e := by
  have hM : (P.simple i e).w.M = Y.joined P.sep i i :=
    (P.setup_M i).trans (P.t.M_dock_joined _ _)
  rw [Dim.Inputs.units, Dim.Inputs.c, hM, simple_B _ _ _ hs]
  rfl

/-- The docking properties of the layout that we need at a limit. -/
structure DockStop (C : ℝ) (i : Option P.D.Ext) (y : P.D.Stick) : Prop where
  gap {j j'} : j ≠ j' → C⁻¹ ≤ ‖Y.gap j y - Y.gap j' y‖
  mass : (P.t.units P.m i y 0).mass ∈ Icc C⁻¹ C
  speed : (P.t.units P.m i y 0).speed ∈ Icc C⁻¹ C

lemma continuous_speed :
    Continuous (fun y => (P.t.units (d := P.D.d) P.m i y e).speed) :=
  ((((Y.contDiff_kinetic (n := 1) _).continuous.sub continuous_const).const_mul 2).div_const _).sqrt

variable {P i} {C : ℝ} {y : P.D.Stick}

lemma DockStop.pos (h : P.DockStop C i y) (hc : 0 < C) :
    (P.t.units P.m i y 0).Pos :=
  ⟨(inv_pos.mpr hc).trans_le h.mass.1, (inv_pos.mpr hc).trans_le h.speed.1⟩

lemma DockStop.good (h : P.DockStop C i y) (hc : 0 < C)
    {s : ℝ} (hs : |s| = 1) {w : Spinor P.D.d} (hw : w ≠ 0) :
    (P.simple i 0).Good (P.setup i).idx (s • y, w) := by
  have hs' : s ≠ 0 := abs_pos.mp (hs.symm ▸ zero_lt_one)
  refine ⟨(P.setup i).pos, ?_, hw, ?_⟩
  · intro j j' he
    dsimp only at he
    rw [map_smul,map_smul] at he
    by_contra hne
    have := h.gap hne
    rw [smul_right_injective _ hs' he, sub_self, norm_zero] at this
    exact (inv_pos.mpr hc).not_ge this
  · have hp := h.pos hc
    rw [← P.simple_units _ _ hs] at hp
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hp.1).mp (Real.sqrt_pos.mp hp.2))
      (by norm_num)

private lemma enlarge (hc : 0 < C) :
    Icc C⁻¹ C ⊆ Icc (2*C)⁻¹ (2*C) := by
  have h : C ≤ 2*C := le_mul_of_one_le_left hc.le one_le_two
  exact Icc_subset_Icc (inv_anti₀ hc h) h

lemma DockStop.box {k : Knobs} (h : P.DockStop (P.layoutCap k) i y) :
    P.t.units P.m i y 0 ∈ Far.unitsBox P k :=
  ⟨enlarge (P.layoutCap_pos k) h.mass, enlarge (P.layoutCap_pos k) h.speed⟩

variable {α : Type} {l : Filter α}

private lemma dock_limit {i' : α → Option P.D.Ext} {y' : α → P.D.Stick} [l.NeBot]
    (h : ∀ᶠ n in l, P.DockStop C (i' n) (y' n))
    (hi : ∀ᶠ n in l, i' n = i) (hy : Tendsto y' l (𝓝 y)) :
    P.DockStop C i y := by
  have hh : ∀ᶠ n in l, P.DockStop C i (y' n) := (h.and hi).mono fun _ hn => hn.2 ▸ hn.1
  constructor
  · intro j j' hj
    exact ge_of_tendsto ((((Y.gap j).continuous.tendsto _).comp hy).sub
      (((Y.gap j').continuous.tendsto _).comp hy)).norm (hh.mono fun _ hn => hn.gap hj)
  · obtain ⟨_,ha⟩ := hh.exists
    exact ha.mass
  · exact isClosed_Icc.mem_of_tendsto (((P.continuous_speed i 0).tendsto y).comp hy)
      (hh.mono fun _ hn => hn.speed)

/-- Stable constants at design-wise limits. -/
lemma Layouts.limit_box (hl : P.Layouts) {q : α → P.Query} {g : α → Gr P.D.d}
    (hq : Tendsto q l P.queries) (hg : ∀ᶠ i in l, g i ∈ Gr.box P.D.d) :
    ∀ᶠ z in fibers l (fun i => (q i).o), ∃ i y,
      P.DockStop (P.layoutCap z.1.k) i y ∧
      (∀ᶠ n in z.2, (q n).site = i) ∧
      Tendsto (fun n => (g n).act (q n).y) z.2 (𝓝 y) := by
  let o n := (q n).o
  have h := (hq.eventually hl.exact).and hg
  have hb : OuterBound l o (fun n => (g n).act (q n).y) :=
    ⟨fun d => P.layoutCap d.k, h.mono fun _ hn => (hn.1.capped .future _ hn.2).norm⟩
  filter_upwards [hb.fibers, fibers_self l o, fibers_eventually o h,
    fibers_finite (o := o) (x := fun i => (q i).site) (fun _ => finite_univ)
      (Eventually.of_forall fun _ => trivial)] with z hy ho hg hi
  obtain ⟨y,hy⟩ := hy
  obtain ⟨i,-,hi⟩ := hi
  refine ⟨i,y,dock_limit ?_ hi hy,hi,hy⟩
  filter_upwards [ho,hg] with n ho hn
  rw [←ho]
  have cap := hn.1.capped .future _ hn.2
  exact ⟨cap.gap,cap.mass,cap.speed⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
