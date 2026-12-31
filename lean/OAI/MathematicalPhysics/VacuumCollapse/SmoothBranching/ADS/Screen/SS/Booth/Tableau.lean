module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Relay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Rows

/-!
# The stationary square operator

Smoothness, price estimates and symmetries. The square unknown consists of
a bulk tensor, a Knob (one field on the sphere and two scalar slots), and four
scalar slots. The right hand side is a bulk tensor plus arbitrary screen data:
kinematics, work (a dual Knob), gauge trace, and four normalization tests.
We equip these spaces with their price bounds at fixed decay rates, to run
Neumann iteration (`Relay`). Close to Schwarzschild in pilot price implies
close on these spaces, including the boundary rows. `Song.base` starts
that iteration, eliminating the conformal knob at Schwarzschild to
use `AxisTheory`. Thus all parts of `Square` except the specific
compatibility/gauge conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

open Filter

variable {w : ℝ}

/-! ## Spaces -/

def shotEquiv : Shot ≃ Ten × Knob × KV 4 where
  toFun u := (u.h, u.b, u.c)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩

def loadEquiv :
    Load ≃ Ten × (KS2 → KMat 4 4) × Knob × (KS2 → KV 4) × KV 4 where
  toFun f := (f.bulk, f.kin, f.work, f.gauge, f.test)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩

scoped instance : AddCommGroup Shot :=
  { shotEquiv.addCommGroup with add := (· + ·) }
scoped instance : Module K Shot :=
  { shotEquiv.addEquiv.module K with smul := (· • ·) }
scoped instance : AddCommGroup Load :=
  { loadEquiv.addCommGroup with add := (· + ·) }
scoped instance : Module K Load :=
  { loadEquiv.addEquiv.module K with smul := (· • ·) }

def board (w : ℝ) : Studio Shot where
  fee q u := u.OK w ∧ u.Bound w q
  lift := Shot.Lifts w

def page (w : ℝ) : Studio Load where
  fee q f := f.OK w ∧ f.Bound w q
  lift := Load.Lifts w

section
variable {a b : Knob} {k : ℕ} {p q : ℝ}

theorem knob_add (h : KnobOK w a) (g : KnobOK w b) : KnobOK w (a+b) :=
  ⟨h.reg.add g.reg, fun n => congrArg₂ (· + ·) (h.even n) (g.even n)⟩

theorem knob_sub (h : KnobOK w a) (g : KnobOK w b) : KnobOK w (a-b) :=
  ⟨h.reg.sub g.reg, fun n => congrArg₂ (· - ·) (h.even n) (g.even n)⟩

theorem knob_smul (h : KnobOK w a) (c : K) : KnobOK w (c • a) :=
  ⟨(RegularZ.const c).smul h.reg, fun n => congrArg (c • ·) (h.even n)⟩

theorem knob_weaken (h : BoundK k q a) (l : p ≤ q) : BoundK k p a :=
  ⟨weaken h.1 l, h.2.mono l⟩

theorem sphere_order {E : Type} [Sub E] [SMul K E] [Prices E] {f : KS2 → E}
    (h : BoundS k p f) {j} (l : j ≤ k) : BoundS j p f :=
  fun n i hi => h n i (hi.trans l)

theorem knob_order (h : BoundK k q a) {j} (l : j ≤ k) : BoundK j q a :=
  ⟨sphere_order h.1 l, h.2⟩

variable [KinToolsTheory]

theorem point_bound (h : BoundK k q a) (n) : Price q (a.point n) :=
  ⟨h.1.val n, h.2⟩

theorem equal_knob (h : ∀ q, BoundK k q (a-b)) : a = b :=
  Prod.ext (equal_S (fun q => (h q).1)) (eq_of_price fun q => (h q).2)

theorem eventually_knob [GenericTheory] (h : KnobOK w a) (hw : 0 ≤ w) (j) :
    ∀ᶠ q in atBot, BoundK j q a :=
  (eventually_boundS h.reg hw j).and (eventually_price _)

end

section
variable [AxK.Theory] [KinToolsTheory] [AFTheory]

theorem board_rules : Rules (board w) where
  mono h l := ⟨h.1, h.2.h.mono l, knob_weaken h.2.b l, h.2.c.mono l⟩
  zero {p} := ⟨⟨Good.zero (k := .m), ⟨p, .zero⟩, .const _, fun _ => rfl⟩,
    .zero, ⟨sphere_zero, .zero⟩, .zero⟩
  sub h g :=
    have b := h.2.h.sub g.2.h h.1.h.toRegAF g.1.h.toRegAF
    ⟨⟨Good.sub (k := .m) h.1.h g.1.h, ⟨_, b.order (by decide)⟩, knob_sub h.1.b g.1.b⟩,
      b, ⟨h.2.b.1.sub g.2.b.1 h.1.b.reg g.1.b.reg, h.2.b.2.sub g.2.b.2⟩, h.2.c.sub g.2.c⟩
  lift_sub h g := ⟨h.h.sub g.h, h.b.sub g.b, h.c.sub g.c⟩

theorem page_rules : Rules (page w) where
  mono h l :=
    ⟨h.1, h.2.bulk.mono l, weaken h.2.kin l, knob_weaken h.2.work l, weaken h.2.gauge l, h.2.test.mono l⟩
  zero {p} :=
    ⟨⟨Good.zero (k := .m), ⟨p, .zero⟩, ⟨.const _, fun _ => rfl⟩, .const _,
       fun _ => Matrix.isSymm_zero, fun n => (cut_linear n).map_zero,
       fun _ => show 0 = _ * 0 * _ by rw [mul_zero, zero_mul],
       .const _, fun _ => by rw [← parityM_mulVec]; exact (Matrix.mulVec_zero parityM).symm⟩,
      .zero, sphere_zero, ⟨sphere_zero, .zero⟩, sphere_zero, .zero⟩
  lift_sub h g :=
    ⟨h.bulk.sub g.bulk, h.kin.sub g.kin, h.work.sub g.work, h.gauge.sub g.gauge, h.test.sub g.test⟩
  sub {p x y} h g := by
    have b := h.2.bulk.sub g.2.bulk h.1.bulk.toRegAF g.1.bulk.toRegAF
    refine ⟨⟨Good.sub (k := .m) h.1.bulk g.1.bulk, ⟨_, b⟩, knob_sub h.1.work g.1.work,
      h.1.reg_kin.sub g.1.reg_kin, fun n => (h.1.symm_kin n).sub (g.1.symm_kin n),
      fun n => ((cut_linear n).map_sub ..).trans
        (congrArg₂ (· - ·) (h.1.cut_kin n) (g.1.cut_kin n)),
      fun n => ?_, h.1.reg_gauge.sub g.1.reg_gauge, fun n => ?_⟩,
      b, h.2.kin.sub g.2.kin h.1.reg_kin g.1.reg_kin,
      ⟨h.2.work.1.sub g.2.work.1 h.1.work.reg g.1.work.reg, h.2.work.2.sub g.2.work.2⟩,
      h.2.gauge.sub g.2.gauge h.1.reg_gauge g.1.reg_gauge, h.2.test.sub g.2.test⟩
    · exact (congrArg₂ (· - ·) (h.1.even_kin n) (g.1.even_kin n)).trans (by
        rw [← sub_mul, ← mul_sub]; rfl)
    · exact (congrArg₂ (· - ·) (h.1.even_gauge n) (g.1.even_gauge n)).trans (by
        simp only [← parityM_mulVec, ← Matrix.mulVec_sub]; rfl)

end

omit [Zoom] in
private theorem price_complete {X : Type} [AddCommGroup X] [Prices X]
    [PriceGroup X] [PriceComplete X] {u : ℝ → X}
    (h : ∀ p q, p ≤ q → Price p (u p - u q)) :
    ∃ v, LimZ atTop u v ∧ ∀ p, Price p (u p - v) :=
  let ⟨v, l⟩ := priced_limit h
  ⟨v, l, fun p => (l.sub_price ((eventually_ge_atTop p).mono
    (fun _ i => (h p _ i).sub_symm))).sub_symm⟩

section
variable [KinToolsTheory] [ArcTheory]

private theorem knob_complete {b : ℝ → Knob} {k}
    (hw : 0 ≤ w) (g : ∀ p, KnobOK w (b p))
    (h : ∀ p q, p ≤ q → BoundK k p (b p - b q)) :
    ∃ a, KnobOK w a ∧ ∀ p, BoundK k p (b p - a) := by
  obtain ⟨e, _, ne⟩ := price_complete (u := fun p => (b p).2) (fun _ _ l => (h _ _ l).2)
  choose v lv nv using fun n => price_complete (u := fun p => (b p).1 n)
    (fun _ _ l => (h _ _ l).1.val n)
  have reg : RegularZ w v Set.univ := {
    lifts := .limit (fun p => ⟨_, (g p).reg.lifts, fun n _ => nv n p⟩)
    hol := fun n hn _ a s => arc_of_limZ
      (.of_forall fun p => (g p).reg.hol n hn a s) (fun _ _ => lv _) }
  refine ⟨(v, e), ⟨reg, fun n =>
    ((lv (-n)).congr (.of_forall fun p => (g p).even n)).uniq (lv n)⟩,
    fun p => ⟨?_, ne p⟩⟩
  let t := p + k*w
  have b0 : BoundS 0 t ((b t).1 - v) := BoundS.of_val (fun n => nv n t)
  have nb := b0.more ((g t).reg.sub reg) hw k
  rw [zero_add, add_sub_cancel_right] at nb
  simpa only [Prod.fst_sub, sub_add_sub_cancel] using
    (h p t (by unfold t; simp; positivity)).1.add nb
      ((g p).reg.sub (g t).reg) ((g t).reg.sub reg)

theorem board_complete [AxK.Theory] [AFTheory] (hw : 0 ≤ w) :
    Complete (board w) where
  complete {x q} g h := by
    obtain ⟨f, hf⟩ := (space_complete (k := .m) (d := 0.8) hw (by norm_num)).complete
      (x := fun p => (x p).h) (fun p => ⟨(g p).1.h, (g p).2.h⟩)
      (fun _ _ l => ⟨(h _ _ l).1.h, (h _ _ l).2.h⟩)
    obtain ⟨b, r, n⟩ := knob_complete hw (fun p => (g p).1.b) (fun _ _ l => (h _ _ l).2.b)
    obtain ⟨c, _, m⟩ := price_complete (u := fun p => (x p).c) (fun _ _ l => (h _ _ l).2.c)
    exact ⟨⟨f, b, c⟩, fun p => ⟨⟨(hf p).1, ⟨_, (hf p).2.order (by decide)⟩,
      knob_sub (g p).1.b r⟩, (hf p).2, n p, m p⟩⟩
  limit h := by
    choose y l b using h
    exact ⟨.limit fun p => ⟨_, (l p).h, fun _ i =>
        point_price (k := .m) hw (by norm_num) (b p _ i.1).2.h i.2⟩,
      .limit fun p => ⟨_, (l p).b, fun _ i => point_bound (b p _ i.1).2.b _⟩,
      .limit fun p => ⟨_, (l p).c, fun i h => (b p i h).2.c⟩⟩

end

variable {u v : Shot} {f g : Load} {P : Pilot}

section
variable [AFTheory] [KinToolsTheory] [GenericTheory]

theorem board_entry (hw : 0 ≤ w) (h : u.OK w) : ∃ q, (board w).fee q u := by
  obtain ⟨_, b, c, d⟩ := ((eventually_boundAF h.h.toRegAF h.decay hw 2).and
    ((eventually_knob h.b hw 2).and (eventually_price u.c))).exists
  exact ⟨_, h, b, c, d⟩

theorem page_entry (hw : 0 ≤ w) (h : f.OK w) : ∃ q, (page w).fee q f := by
  obtain ⟨_, b, c, d, e, i⟩ := ((eventually_boundAF h.bulk.toRegAF h.decay hw 0).and
    ((eventually_boundS h.reg_kin hw 2).and ((eventually_knob h.work hw 1).and
      ((eventually_boundS h.reg_gauge hw 1).and (eventually_price f.test))))).exists
  exact ⟨_, h, b, c, d, e, i⟩

end

/-! ## Equations and linearity -/

def write (P : Pilot) (u : Shot) : Load where
  bulk := App P u.h
  kin := Kin.clin P u.h u.b 0
  work := Kin.reply P u.h u.b 0
  gauge n := B P u.h (ring 3 n) - post u.c n
  test := dial u.h

section
variable [AFTheory] {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  [Cart E] [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
  {x y : KV 4 → E} {d : ℝ}

theorem decay_add (hx : RegAF w x) (hy : RegAF w y)
    (h : ∃ q, BoundAF w 0 d q x) (k : ∃ q, BoundAF w 0 d q y) :
    ∃ q, BoundAF w 0 d q (x+y) :=
  let ⟨p, b⟩ := h; let ⟨q, c⟩ := k
  ⟨_, (b.mono (min_le_left p q)).add (c.mono (min_le_right ..)) hx hy⟩

theorem decay_smul (hx : RegAF w x)
    (h : ∃ q, BoundAF w 0 d q x) (c : K) :
    ∃ q, BoundAF w 0 d q (c • x) :=
  let ⟨_, b⟩ := h; let ⟨_, p⟩ := exists_price c
  ⟨_, b.const_smul p hx⟩

end

section
variable [AxK.Theory] [AFTheory] [RowsTheory] [LinearTheory]

theorem solves_add (hp : Okay P w) (h : Solves P w f u) (k : Solves P w g v) :
    Solves P w (f+g) (u+v) := by
  have r := h.h.toRegAF
  have s := k.h.toRegAF
  have a := hp.kin_add r h.b.reg s k.b.reg
  exact {
    h := Good.add (k := .m) h.h k.h
    decay := decay_add r s h.decay k.decay
    b := knob_add h.b k.b
    eq_bulk := fun _ e => (hp.linear.App.add r s e).trans
      (congrArg₂ (· + ·) (h.eq_bulk e) (k.eq_bulk e))
    eq_kin T := (a T).1.trans (congrArg₂ (· + ·) (h.eq_kin _) (k.eq_kin _))
    eq_work T := (a T).2.trans (congrArg₂ (· + ·) (h.eq_work _) (k.eq_work _))
    eq_gauge n := by
      change B P (u.h+v.h) _ - post (u.c+v.c) n = _
      rw [hp.linear.B.add r s (ring_mem n), post_linear.map_add, Pi.add_apply, Pi.add_apply,
        add_sub_add_comm, h.eq_gauge, k.eq_gauge]
      rfl
    eq_test := (dial_linear.map_add ..).trans (congrArg₂ (· + ·) h.eq_test k.eq_test) }

theorem solves_smul (hp : Okay P w) (h : Solves P w f u) (c : K) :
    Solves P w (c • f) (c • u) := by
  have r := h.h.toRegAF
  have a := hp.kin_smul r h.b.reg c
  exact {
    h := Good.smul (k := .m) h.h c
    decay := decay_smul r h.decay c
    b := knob_smul h.b c
    eq_bulk := fun _ e => (hp.linear.App.smul r c e).trans
      (congrArg (c • ·) (h.eq_bulk e))
    eq_kin T := (a T).1.trans (congrArg (c • ·) (h.eq_kin _))
    eq_work T := (a T).2.trans (congrArg (c • ·) (h.eq_work _))
    eq_gauge n := by
      change B P (c • u.h) _ - post (c • u.c) n = _
      rw [hp.linear.B.smul r c (ring_mem n), post_linear.map_smul, Pi.smul_apply, Pi.smul_apply,
        ← smul_sub, h.eq_gauge]
      rfl
    eq_test := (dial_linear.map_smul ..).trans (congrArg (c • ·) h.eq_test) }

theorem solves_sub (hp : Okay P w) (h : Solves P w f u) (k : Solves P w g v) :
    Solves P w (f-g) (u-v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using solves_add hp h (solves_smul hp k (-1))

/-- Arbitrary finite linear residual. -/
theorem solves_residual (hp : Okay P w) (h : Solves P w f u)
    {I : Type} {y : I → Load} {x : I → Shot} (k : ∀ i, Solves P w (y i) (x i))
    (c : I → K) (s : Finset I) :
    Solves P w (f - ∑ i ∈ s, c i • y i) (u - ∑ i ∈ s, c i • x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ← sub_sub, ← sub_sub, sub_right_comm f, sub_right_comm u]
    exact solves_sub hp ih (solves_smul hp (k i) (c i))

end

/-! ## Symmetries -/

section
open Kin Kin.Rock

variable [AxK.Theory] [CovTheory]

omit [AxK.Theory] in
/-- Restriction of screw covariance to shifts and orthogonal symmetries. -/
private theorem tumble_rule (hp : Okay P w) (g : u.OK w)
    (T δ φ : K) (b : Bool) :
    (∀ n, clin P (tumble b φ δ u.h) (wheel b φ u.b) T n =
      (moveM b φ)ᵀ * clin P u.h u.b (T+δ) (move b φ n) * moveM b φ) ∧
      reply P (tumble b φ δ u.h) (wheel b φ u.b) T =
        wheel b φ (reply P u.h u.b (T+δ)) :=
  have a := atPilot hp.good.toShape
  ⟨fun _ => a.clin_tumble .., a.reply_tumble T δ
    (regularity.gentleAF g.h.toRegAF g.h.symm _) g.b.reg.smoothZ _ _⟩

section
variable [RowsTheory]

/-- Time independence. -/
theorem rows_zero_time (hp : Okay P w) (g : u.OK w) (T : K) :
    clin P u.h u.b T = clin P u.h u.b 0 ∧
      reply P u.h u.b T = reply P u.h u.b 0 := by
  have hwh (a) : wheel false 0 a = a :=
    Prod.ext (funext fun n => congrArg a.1 (move_zero n)) rfl
  have h : Set.EqOn u.h (tumble false 0 (-T) u.h) (extAF w) := fun x hx => by
    simpa only [tumble, moveM_zero, Matrix.transpose_one, Matrix.one_mulVec,
      one_mul, mul_one] using (g.h.sta x hx (-T)).symm
  obtain ⟨c, r⟩ := tumble_rule hp g T (-T) 0 false
  simp only [hwh, add_neg_cancel, move_zero, moveM_zero, Matrix.transpose_one, one_mul,
    mul_one] at c r
  obtain ⟨i, j⟩ := hp.kin_congr h u.b T
  exact ⟨i.trans (funext c), j.trans r⟩

theorem solves_write (hp : Okay P w) (g : u.OK w) :
    Solves P w (write P u) u :=
  ⟨g, fun _ _ => rfl,
    fun T => (rows_zero_time hp g T).1, fun T => (rows_zero_time hp g T).2,
    fun _ => rfl, rfl⟩

theorem rows_even (hp : Okay P w) (g : u.OK w) (n : KS2) :
    clin P u.h u.b 0 (-n) = parityM * clin P u.h u.b 0 n * parityM ∧
      (reply P u.h u.b 0).1 (-n) = (reply P u.h u.b 0).1 n := by
  have hwh : wheel true 0 u.b = u.b :=
    Prod.ext (funext fun n => (congrArg _ (move_parity n)).trans (g.b.even n)) rfl
  have h : Set.EqOn u.h (tumble true 0 0 u.h) (extAF w) := fun x hx => by
    rw [tumble, moveM_parity, transpose_parityM, shiftT_zero, parityM_mulVec, g.h.even x hx]
    simp only [← mul_assoc, parityM_mul_self, one_mul]
    rw [mul_assoc, parityM_mul_self, mul_one]
  obtain ⟨c, r⟩ := tumble_rule hp g 0 0 0 true
  obtain ⟨i, j⟩ := hp.kin_congr h u.b 0
  rw [hwh, ← i, add_zero, moveM_parity, transpose_parityM] at c
  rw [hwh, ← j, add_zero] at r
  rw [c (-n), move_parity, show - -n = n from Subtype.ext (neg_neg _)]
  refine ⟨rfl, ?_⟩
  simpa only [wheel, Function.comp_apply, move_parity] using
    congrArg (fun a => a.1 n) r.symm

end

variable [KGeom]

omit [CovTheory] in
theorem turn_knob (hw : 0 ≤ w) {a : Knob} (g : KnobOK w a) (z) :
    KnobOK w (turnKnob z a) := by
  have h := tight_move false z
  refine ⟨g.reg.comp (h.regularZ hw) (Set.mapsTo_univ ..) (h.mapsTo hw), fun n => ?_⟩
  change a.1 (move false z (-n)) = a.1 (move false z n)
  rw [← move_parity, ← move_comp, add_comm z, Bool.xor_comm,
    move_comp, move_parity, g.even]

theorem solves_turn [ToolsTheory] [LinearTheory] [KAreaSym]
    (hp : Okay P w) (h : Solves P w f u) (z) :
    Solves P w (f.turn z) (u.turn z) := by
  have hw := hp.facts.width
  have r := h.h.toRegAF
  have t : tumble false z 0 u.h = turnTen z u.h := by
    funext x
    rw [tumble, shiftT_zero, turnTen, ← rotM_mulVec]
    rfl
  have a T := tumble_rule hp h.toOK T 0 z false
  simp only [t, add_zero, h.eq_kin, h.eq_work] at a
  exact {
    h := turnTen_ok hw h.h z
    decay := let ⟨_, b⟩ := h.decay; ⟨_, turnTen_bound hw r b z⟩
    b := turn_knob hw h.b z
    eq_bulk := fun _ hx => (hp.linear.turn_App r h.h.symm z hx).trans (by
      rw [turnTen, h.eq_bulk (rot_mem hx z)]
      rfl)
    eq_kin T := funext (a T).1
    eq_work T := (a T).2
    eq_gauge n := by
      change B P (turnTen z u.h) _ - post ((rotM z)ᵀ *ᵥ u.c) _ = _
      rw [hp.linear.turn_B r z (ring_mem n), turnVec, ← ring_turn, post_turn, ← Matrix.mulVec_sub,
        h.eq_gauge]
      rfl
    eq_test := (dial_turn r.lifts z).trans (by rw [h.eq_test]; rfl) }

end

section
open Matrix
variable [AxK.Theory] [AFTheory] [ToolsTheory]

omit [AxK.Theory] in
theorem bg_ok (hp : Okay P w) : TenOK w P.g where
  toRegAF := hp.facts.reg
  sta _ hx := (hp.good.toric _ (extAF_mono hp.width hx)).1
  symm _ hx := hp.good.symm _ (extAF_mono hp.width hx)
  even _ hx := hp.good.even _ (extAF_mono hp.width hx)

omit [AxK.Theory] in
theorem metric_ok (hp : Okay P w) {x} (hx : x ∈ extAF w) : EE.IsMetric (P.g x) :=
  ⟨(bg_ok hp).symm x hx, .mk0 _ (hp.facts.det hx).1.ne⟩

/-- Inverse metric respects the same parity. -/
theorem up_even (hp : Okay P w) {x} (hx : x ∈ extAF w) :
    (P.g (parity x))⁻¹ = parityM * (P.g x)⁻¹ * parityM := by
  rw [(bg_ok hp).even x hx, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    inv_eq_right_inv parityM_mul_self, Matrix.mul_assoc]

theorem reverse_ok (hp : Okay P w) {h : Ten} (g : TenOK w h) :
    TenOK w (reverse P h) where
  toRegAF := hp.facts.reverse_reg g.toRegAF
  sta x hx t := by rw [reverse, (bg_ok hp).sta x hx t, g.sta x hx t]; rfl
  symm x hx := EE.rev_isSymm ((bg_ok hp).symm x hx) _ (g.symm x hx)
  even x hx := by
    have e : EE.pair (P.g (parity x))⁻¹ (h (parity x)) = EE.pair (P.g x)⁻¹ (h x) := by
      rw [up_even hp hx, g.even x hx, EE.pair_eq_trace, EE.pair_eq_trace,
        transpose_mul, transpose_mul, transpose_parityM]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc parityM parityM,
        parityM_mul_self, Matrix.one_mul]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc, parityM_mul_self, Matrix.mul_one]
    rw [EvenAt, reverse, EE.rev, e, g.even x hx, (bg_ok hp).even x hx, reverse, EE.rev,
      mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]

end

/-! ## The post and the operator estimates -/

section
variable [ToolsTheory] [KGeom]

theorem post_lifts : Lifts (Function.uncurry post) := by
  have l := (schwarz_okay (le_refl 0)).facts.reg.lifts
  exact (l.comp (LiftsOn.id.snd.post face_lifts) (fun _ _ => ring_mem _)).mulVec
    ((LiftsOn.id.fst.pair (LiftsOn.id.snd.post face_lifts)).post kill_lifts)

variable [KinToolsTheory]

theorem post_reg (hw : 0 ≤ w) (v) : RegularZ w (post v) Set.univ where
  lifts := ((LiftsOn.const v).pair .id).post post_lifts
  hol n hn _ h s := by
    have a := (face_reg (schwarz_okay hw).facts.reg hw 0).hol n hn h s
    let L : KV 3 →ₗ[K] KV 3 :=
      ⟨⟨cross3 (ksp v), kcross3_add _⟩, fun _ _ => kcross3_smul ..⟩
    exact a.mulVecZ (.ktx (.const _) ((Arc.ktx (.const _)
      (.smul (.const _) h)).ksp.linear L))

theorem post_bound {v : KV 4} {q} (b : Price q v) (k) : BoundS k q (post v) := by
  have i := (schwarz_okay (le_refl 0)).facts
  have lo : BoundS 0 q (post v) := BoundS.of_val (fun n =>
    (zero_add q) ▸ ((face_bound i.reg i.g 0).val n).mulVec (kill_face_price b n))
  simpa using lo.more (post_reg le_rfl v) le_rfl k

end

section
variable [AxK.Theory] [AFTheory] [ToolsTheory] [KinToolsTheory] [RowsTheory] [Kin.CovTheory]
  [GenericTheory] [KGeom] [KAreaRender]

theorem send (hp : Okay P w) {q} (h : Solves P w f u) (b : u.Bound w q) :
    (page w).fee q f := by
  have hw := hp.facts.width
  have r := h.h.toRegAF
  have s := h.b.reg
  have rb := hp.facts.B_ok h.h
  have rg := face_reg rb.toRegAF hw 0
  have ps := post_reg hw u.c
  have kr := hp.kin_reg r s 0
  have kb := hp.kin r s b.h b.b 0
  have e := rows_even hp h.toOK
  have bulk_b := congr0 (hp.facts.App_bound r b.h) h.eq_bulk
  rw [show (0.8:ℝ)+2 = 2.8 by norm_num] at bulk_b
  refine ⟨⟨Good.congr (k := .m) (hp.facts.App_ok h.h) hw h.eq_bulk,
    ⟨_, bulk_b⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    bulk_b, ?_, ?_, ?_, ?_⟩
  · rw [← h.eq_work 0]; exact ⟨kr.2, fun n => (e n).2⟩
  · rw [← h.eq_kin 0]; exact kr.1
  · rw [← h.eq_kin 0]
    exact fun n => symm_clin _
      (hp.good.symm _ (ring_mem n)) (h.h.symm _ (ring_mem n))
  · rw [← h.eq_kin 0]; exact fun _ => cut_clin ..
  · rw [← h.eq_kin 0]; exact fun n => (e n).1
  · rw [← funext h.eq_gauge]; exact rg.sub ps
  · intro n
    rw [← h.eq_gauge, ← h.eq_gauge, ring_parity, rb.even _ (ring_mem n), post_parity]
    simp only [← parityM_mulVec, Matrix.mulVec_sub]
  · rw [← h.eq_kin 0]; exact kb.1
  · rw [← h.eq_work 0]; exact kb.2
  · rw [← funext h.eq_gauge]
    exact (face_bound rb.toRegAF (hp.facts.B_bound r b.h le_rfl) 0).sub (post_bound b.c 1) rg ps
  · rw [← h.eq_test]; exact dial_price r.lifts ((face_bound r b.h 0).val)

theorem sends_ok (hp : Okay P w) (h : Solves P w f u) : f.OK w :=
  let ⟨_, _, b⟩ := board_entry hp.facts.width h.toOK
  (send hp h b).1

theorem diff_send (hp : Okay P w) {P'} (hq : Okay P' w)
    {η} (edge : BoundAF w 2 0 η (P.g - P'.g)) {q}
    (h : Solves P w f u) (k : Solves P' w g u) (m : (board w).fee q u) :
    (page w).fee (q+η) (f-g) := by
  have r := h.h.toRegAF
  have b := m.2
  have c := hp.compare hq edge
  have i := hp.kin_diff hq edge r h.b.reg b.h b.b 0
  refine ⟨(page_rules.sub (send hp h b) (send hq k b)).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (2.8:ℝ) = 0.8+2+0 by norm_num]
    exact congr0 (c.App_diff r b.h) (same_sub h.eq_bulk k.eq_bulk)
  · exact show BoundS _ _ (f.kin - g.kin) from h.eq_kin 0 ▸ k.eq_kin 0 ▸ i.1
  · exact show BoundK _ _ (f.work - g.work) from h.eq_work 0 ▸ k.eq_work 0 ▸ i.2
  · have e : (f-g).gauge = fun n => (B P u.h - B P' u.h) (Kin.face 0 n) := by
      funext n
      change f.gauge n - g.gauge n = _
      rw [← h.eq_gauge, ← k.eq_gauge, sub_sub_sub_cancel_right]; rfl
    rw [e]
    exact face_bound ((hp.facts.B_reg r).sub (hq.facts.B_reg r)) (c.B_diff r b.h le_rfl) 0
  · change Price _ (f.test - g.test)
    rw [← h.eq_test, ← k.eq_test, sub_self]; exact .zero

theorem board_acts [LinearTheory] (hp : Okay P w) :
    Acts (board w) (page w) (Solves P w) (write P) where
  domain h := board_entry hp.facts.width h.toOK
  total h := solves_write hp h.1
  push h b := send hp h b.2
  sub := solves_sub hp
  close h e :=
    ⟨h.toOK, h.eq_bulk.trans (equal_AF hp.facts.width (fun q => (e q).2.bulk)),
      fun T => (h.eq_kin T).trans (equal_S (fun q => (e q).2.kin)),
      fun T => (h.eq_work T).trans (equal_knob (fun q => (e q).2.work)),
      fun n => (h.eq_gauge n).trans (congrFun (equal_S (fun q => (e q).2.gauge)) n),
      h.eq_test.trans (eq_of_price fun q => (e q).2.test)⟩
  lifts {I _ _ s x q} b l := by
    have r i hi := (b i hi).1.h.toRegAF
    have k := hp.kin_lifts (h := fun i => (x i).h) (b := fun i => (x i).b)
      (fun i hi => ⟨r i hi, (b i hi).1.b.reg,
      (b i hi).2.h.order (by decide), knob_order (b i hi).2.b (by decide)⟩)
      l.h l.b (.const 0)
    have v : LiftsOn (fun a => (x a.1).c) (s ×ˢ (Set.univ : Set KS2)) :=
      l.c.comp (.fst .id) (fun _ h => h.1)
    have L := face_in_family (g := fun i => B P (x i).h)
      (hp.linear.B.lifts (h := fun i => (x i).h) r l.h)
    exact ⟨hp.linear.App.lifts (h := fun i => (x i).h) r l.h, k.1, k.2,
      L.sub ((v.pair (.snd .id)).post post_lifts),
      dial_lifts (h := fun i => (x i).h) l.h⟩

end

/-! ## Arcs through solutions

Interpolate point samples of the data simultaneously, weighting the
bulk field for decay. If interpolation error is small on the samples,
the corresponding residual in the solutions has a small data field:
only pointwise estimates on its values are given, but derivative control
with a fixed price loss follows by regularity. This suffices since we
can interpolate to arbitrary accuracy.
-/

def poleKS : KS2 := ⟨Pi.single 2 1, by simp⟩

namespace Point

structure Probe (w : ℝ) where
  x : KV 4
  s : ℝ
  zone : x ∈ extAF w
  rad : ExactPrice (-s) (srad x)
  n : KS2

def testLoad (i : Probe w) :
    Load →ₗ[K] (KMat 4 4 × KMat 4 4 × (K × K × K) × KV 4 × KV 4) where
  toFun f := (mon (-(2.8*i.s)) • f.bulk i.x, f.kin i.n,
    f.work.point i.n, f.gauge i.n, f.test)
  map_add' _ _ := Prod.ext (smul_add ..) rfl
  map_smul' c f := Prod.ext (smul_comm (mon _) c (f.bulk i.x)) rfl

def testShot (x : KV 4) (n : KS2) :
    Shot →ₗ[K] (KMat 4 4 × (K × K × K) × KV 4) where
  toFun u := (u.h x, u.b.point n, u.c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [AFTheory] [KinToolsTheory]

theorem price_load {q} (b : f.Bound w q) (i : Probe w) : Price q (testLoad i f) := by
  refine ⟨?_, b.kin.val i.n, point_bound b.work i.n, b.gauge.val i.n, b.test⟩
  exact ((Price.mon (-(2.8*i.s))).smul (b.bulk.val i.zone i.rad)).mono (by linarith)

theorem of_price (hw : 0 ≤ w) (h : f.OK w) {q}
    (b : ∀ i : Probe w, Price (q+2*w) (testLoad i f)) : (page w).fee q f := by
  have hx := ring_mem (w := w) poleKS
  obtain ⟨_, _, hr⟩ := exists_cost hw hx
  have sph n := (b ⟨_, _, hx, hr, n⟩).2
  have k : BoundS 0 (q+2*w) f.kin := BoundS.of_val fun n => (sph n).1
  have j : BoundS 0 (q+2*w) f.work.1 := BoundS.of_val fun n => (sph n).2.1.1
  have g : BoundS 0 (q+2*w) f.gauge := BoundS.of_val fun n => (sph n).2.2.1
  have a : Price (q+2*w) f.work.2 := (sph poleKS).2.1.2
  have t : Price (q+2*w) f.test := (sph poleKS).2.2.2
  refine ⟨h, .of_val ?_,
    weaken (k.more h.reg_kin hw 2) (by push_cast; linarith),
    ⟨weaken (j.more h.work.reg hw 1) (by push_cast; linarith), a.mono (by linarith)⟩,
    weaken (g.more h.reg_gauge hw 1) (by push_cast; linarith), t.mono (by linarith)⟩
  intro x h s r
  have m : Price (q+2*w) (mon (-(2.8*s)) • f.bulk x) := (b ⟨x, s, h, r, poleKS⟩).1
  have l := (Price.mon (2.8*s)).smul m
  rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul] at l
  exact l.mono (by linarith)

end Point

open Point

/-- Pointwise analytic families. -/
theorem moves [AxK.Theory] [AFTheory] [ToolsTheory] [KinToolsTheory] [RowsTheory]
    [Kin.CovTheory] [GenericTheory] [KGeom] [KAreaRender] [LinearTheory] [ArcTheory]
    (hp : Okay P w) (works : Works (board w) (page w) (Solves P w))
    {F : K → Load} {U : K → Shot}
    (h : ∀ t ∈ delta, Solves P w (F t) (U t)) (m : Load.Moves w F) :
    Shot.Moves w U := by
  have hw := hp.facts.width
  have a (i : Probe w) : Arc (fun t => testLoad i (F t)) :=
    .pair (.smul (.const _) (m.bulk i.x i.zone)) (.pair (m.kin i.n)
      (.pair (m.work i.n) (.pair (m.gauge i.n) m.test)))
  have k x (hx : x ∈ extAF w) n : Arc (fun t => testShot x n (U t)) := by
    apply arc_of_linear a
    · intro t ht
      obtain ⟨q, _, b⟩ := page_entry hw (sends_ok hp (h t ht))
      exact ⟨q, price_load b⟩
    intro p
    refine ⟨p+2*w, ?_⟩
    intro _ t r c t' r' _ b
    have s := solves_residual hp (h _ t') (fun i => h _ (r' i)) c Finset.univ
    have g := (works.estimate s (of_price hw (sends_ok hp s) (fun i => by
      simpa only [map_sub, map_sum, map_smul] using b i))).2
    simp only [← map_smul, ← map_sum, ← map_sub]
    exact ⟨point_price (k := .m) hw (by norm_num) g.h hx, point_bound g.b n, g.c⟩
  have k' := k _ (ring_mem poleKS)
  exact ⟨fun x hx => (k x hx poleKS).fst, fun n => (k' n).snd.fst, (k' poleKS).snd.snd⟩

/-! ## Square inversion by Neumann iteration -/

abbrev Solver (P : Pilot) (w : ℝ) := Works (board w) (page w) (Solves P w)

abbrev ObstructionTest (P : Pilot) (w : ℝ) : Prop :=
  ∀ {f : Load} {u : Shot} {q}, f.OK w → Solves P w f u → f.gauge = 0 →
    BoundAF w 0 2.8 q (D P f.bulk) →
    (∀ v, Price 0 v → Price q (mark P f.bulk v)) →
    Price q u.c ∧ BoundAF w 2 0.8 q (B P u.h) ∧
      BoundAF w 0 1.8 q (A P u.h - f.bulk)

section
variable [AxK.Theory] [AFTheory] [ToolsTheory] [KinToolsTheory] [RowsTheory] [LinearTheory]

theorem unique (hp : Okay P w)
    (est : ∀ {f u q}, Solves P w f u → (page w).fee q f → (board w).fee q u)
    (h : Solves P w f u) (k : Solves P w f v) : u.Same w v :=
  have b p := (est (q := p) (solves_sub hp h k) (by rw [sub_self]; exact page_rules.zero)).2
  ⟨equal_AF hp.facts.width (fun p => (b p).h),
    equal_knob (fun p => (b p).b), eq_of_price (fun p => (b p).c)⟩

theorem square_of_base [Kin.CovTheory] [GenericTheory] [KGeom] [KAreaRender] [ArcTheory]
    [KAreaSym] [AxisTheory]
    (hp : Okay P w) (base : Solver schwarzPilot w) (test : ObstructionTest P w) : Square P w := by
  have hw := hp.facts.width
  have hq := schwarz_okay hw
  obtain ⟨_, l, d⟩ := edge hp
  have works := step_up board_rules page_rules (board_complete hw)
    (board_acts hp) (board_acts hq) l (diff_send hp hq d) base
  have s {y : Load} (h : y.OK w) : Solves P w y (seek P w y) :=
    let ⟨_, b⟩ := page_entry hw h
    Classical.epsilon_spec (works.solve b)
  have a {y : Load} {x} (h : Solves P w y x) : y.OK w ∧ (seek P w y).Same w x :=
    have g := sends_ok hp h
    ⟨g, unique hp works.estimate (s g) h⟩
  exact {
    solves := s
    unique := unique hp works.estimate
    estimate := fun h _ b => (works.estimate h ⟨sends_ok hp h, b⟩).2
    turn := fun z h => a (solves_turn hp (s h) z)
    add := fun h g => a (solves_add hp (s h) (s g))
    smul := fun c h => a (solves_smul hp (s h) c)
    lifts := fun b l => works.lifts b l (fun i hi => s (b i hi).1)
    moves := fun b => moves hp works (fun i hi => s (b i hi).1)
    gauge := test
    local_wide := fun h _ _ hx hb =>
      let ⟨_, b⟩ := h.decay
      AxisTheory.local_wide (k := .m) hp h.h b hx hb h.eq_bulk }

end

/-! ## Elimination on Schwarzschild

Now build the baseline solver. Work (including the mean-curvature
condition) is independent of the knob at Schwarzschild. Remove the
conformal component of the knob by trace-free projection in kinematics;
this leaves the problem of `AxisTheory`. Then restore that component
using the full kinematic equation.
-/

namespace Song

open Kin

/-- One third the trace on tensors supported in tangential slots.
A fixed linear functional (no dependence on the sphere point). -/
def tally : KMat 4 4 →ₗ[K] K where
  toFun H := ((1 - (4:K) • Matrix.vecMulVec dt dt)*H).trace/3
  map_add' _ _ := by rw [mul_add, Matrix.trace_add, add_div]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.trace_smul, smul_div_assoc, RingHom.id_apply]

def reduce (z : K) : K →ₗ[K] K where
  toFun a := a/z
  map_add' _ _ := add_div ..
  map_smul' _ _ := by rw [smul_div_assoc, RingHom.id_apply]

variable {q : ℝ}

theorem price_reduce (z : ℝ) {a} (h : Price q a) : Price q (a/K.real z) := by
  rw [div_eq_mul_inv]
  simpa using h.mul (Price.real z⁻¹)

section
variable [AxK.Theory]

theorem price_tally {H} (h : Price q H) : Price q (tally H) := by
  have d : Price 0 (Matrix.vecMulVec dt dt) := fun i j => by
    simpa only [add_zero, Matrix.vecMulVec_apply] using (price_dt i).mul (price_dt j)
  have m : Price 0 (1 - (4:K) • Matrix.vecMulVec dt dt) :=
    Price.one.sub (by simpa using (Price.ofNat 4).smul d)
  have b : Price q ((1 - (4:K) • Matrix.vecMulVec dt dt)*H) := by simpa using m.mul h
  have t : Price q ((1 - (4:K) • Matrix.vecMulVec dt dt)*H).trace := .sum fun i _ => b i i
  have e := price_reduce 3 t
  rw [map_ofNat] at e
  exact e

theorem tally_eq {n H} (h : cut n H = H) : tally H = tr n H / 3 := by
  have e : block n (-3) 1 = 1 - (4:K) • Matrix.vecMulVec dt dt := by
    rw [block, Rock.tang_eq]; module
  change ((1 - _)*H).trace / 3 = _
  rw [← e, tr_eq, ← trace_cut_blk n (-3) 1, h]

end

theorem bound_S [KGeom] [ArcTheory] {E R : Type} [AddCommGroup E] [Module K E]
    [Prices E] [Arcs E] [Cart E] [Reps E R] {x : KS2 → E} {k}
    (r : RegularZ w x Set.univ) (b : BoundS k q x) (L : E →ₗ[K] K)
    (h : ∀ y, Price q y → Price q (L y)) : BoundS k q (fun n => L (x n)) := by
  intro n j l v p
  rw [(r.hol n trivial).pull_ksph_at.iterZ_linear]
  exact h _ (b n j l v p)

def pageBulk (f : Load) := flip schwarzPilot .m f.bulk

def port (f : Load) := press f.kin f.work f.gauge f.test

def pad (u : Shot) : Pad := (u.b.2.1, u.b.2.2, u.c)

def muted (h : Ten) (a : Pad) : Shot := ⟨h, padKnob a, a.2.2⟩

def gap (f : Load) (h : Ten) (a : Pad) (n : KS2) : K :=
  tally (clin schwarzPilot h (padKnob a) 0 n - f.kin n)

/-- Put back the conformal knob, using the kinematic mismatch. -/
def restore (f : Load) (h : Ten) (a : Pad) : Shot :=
  ⟨h, (gap f h a, a.1, a.2.1), a.2.2⟩

def tap (f : Load) : Knob := (tally ∘ f.kin, 0)

section
variable [AxK.Theory]

theorem port_low (r : f.OK w) :
    (port f).1 = f.kin + clin schwarzPilot 0 (tap f) 0 := by
  funext n
  change tf n (f.kin n) = f.kin n + clin schwarzPilot 0 (tap f) 0 n
  rw [tf, r.cut_kin, clin_eq, Pi.zero_apply, (cut_linear _).map_zero]
  simp [tap, adjust, tally_eq (r.cut_kin n), sub_eq_add_neg]

theorem fair (r : f.OK w) : Fair .m (port f) := by
  refine ⟨?_, fun n => ⟨?_, tf_tf ..⟩, fun n => congrArg (· / _) (r.work.even n), r.even_gauge⟩
  · intro n
    change tf _ _ = _ * tf _ _ * _
    rw [tf, tf, r.cut_kin, r.cut_kin, r.even_kin, tr_neg, gam_neg,
      mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  · change (tf n (f.kin n)).IsSymm
    rw [tf, r.cut_kin, gam_eq]
    exact (r.symm_kin n).sub (Matrix.IsSymm.smul (blk_t ..) _)

variable [ArcTheory] [KGeom]

theorem tap_bound (b : (page w).fee q f) : BoundK 2 q (tap f) :=
  ⟨bound_S b.1.reg_kin b.2.kin tally (fun _ => price_tally), .zero⟩

variable [AFTheory] [ToolsTheory] [KinToolsTheory] [RowsTheory]
  [GenericTheory] [KAreaRender]

theorem valid (hw : 0 ≤ w) (b : (page w).fee q f) :
    Valid w q (pageBulk f) (port f) := by
  have hp := schwarz_okay hw
  have r : RegularZ w (tap f).1 Set.univ := b.1.reg_kin.linear tally
  have lo := (hp.kin_reg (h := 0) .zero (b := tap f) r 0).1
  have lb := (hp.kin (h := 0) (d := 0) .zero r .zero (tap_bound b) 0).1
  refine {
    good := Good.smul (k := .m) (reverse_ok hp b.1.bulk) (-2)
    fair := fair b.1
    low := by rw [port_low b.1]; exact b.1.reg_kin.add lo
    high := b.1.work.reg.linear (reduce (-36))
    gauge := b.1.reg_gauge
    bound := ?_
    bound_low := by rw [port_low b.1]; exact b.2.kin.add lb b.1.reg_kin lo
    bound_high := bound_S b.1.work.reg b.2.work.1 (reduce (-36)) ?_
    bound_gauge := b.2.gauge
    price := ?_ }
  · have d := (hp.facts.reverse_bound b.1.bulk.toRegAF b.2.bulk (by decide)).const_smul
      (Price.ofNat 2).neg (hp.facts.reverse_reg b.1.bulk.toRegAF)
    rw [zero_add] at d
    exact d
  · intro y c
    have e := price_reduce (-36) c
    rw [map_neg, map_ofNat] at e
    exact e
  · have j := sphere_price (b.1.work.reg.lifts.mono subset_kThick) b.2.work.1.val
    have k := price_reduce (-108) (b.2.work.2.1.sub j)
    have l := price_reduce (-108) b.2.work.2.2
    rw [map_neg, map_ofNat] at k l
    exact ⟨k, l, b.2.test⟩

end

section
variable {I R : Type} [Reps I R] {s : Set I} {F : I → Load}

theorem port_high_lifts (l : Load.Lifts w s F) :
    LiftsOn (fun a => (port (F a.1)).2.1 a.2) (s ×ˢ Set.univ) :=
  l.work.fst.linear (reduce (-36))

theorem port_pad_lifts [GenericTheory] [KAreaRender] (l : Load.Lifts w s F) :
    LiftsOn (fun i => (port (F i)).2.2.2) s := by
  have j : LiftsOn (fun i => (F i).work.2) s :=
    l.work.snd.comp (LiftsOn.id.pair (.const poleKS)) (fun _ h => ⟨h, trivial⟩)
  have k : LiftsOn (fun i => ∫ᶻ n, (F i).work.1 n ∂kArea2) s := by
    apply LiftsOn.integralZ_finite
    rw [kArea_set]; exact l.work.fst
  exact ((j.fst.sub k).linear (reduce (-108))).pair
    ((j.snd.linear (reduce (-108))).pair l.test)

theorem page_bulk_lifts [ToolsTheory] [LinearTheory]
    (hw : 0 ≤ w) (r : ∀ i ∈ s, (F i).OK w) (l : Load.Lifts w s F) :
    LiftsOn (fun a => pageBulk (F a.1) a.2) (s ×ˢ extAF w) :=
  (LiftsOn.const (-2:K)).smul
    ((schwarz_okay hw).linear.reverse.lifts (h := fun i => (F i).bulk)
      (fun i h => (r i h).bulk.toRegAF) l.bulk)

theorem port_low_lifts [AxK.Theory] [AFTheory] [ToolsTheory] [RowsTheory] [ArcTheory] [KGeom]
    (hw : 0 ≤ w) (b : ∀ i ∈ s, (page w).fee q (F i)) (l : Load.Lifts w s F) :
    LiftsOn (fun a => (port (F a.1)).1 a.2) (s ×ˢ Set.univ) :=
  have j := ((schwarz_okay hw).kin_lifts
    (h := fun _ => 0) (b := fun i => tap (F i)) (d := 0) (q := q)
    (fun i h => ⟨.zero, (b i h).1.reg_kin.linear tally, .zero,
      knob_order (tap_bound (b i h)) (by decide)⟩)
    (.const _) ((l.kin.linear tally).pair (.const 0)) (.const 0)).1
  (l.kin.add j).congr (fun _ h => congrFun (port_low (b _ h.1).1).symm _)

end

theorem press_inj {r r' a a' y y' z z'}
    (e : press r a y z = press r' a' y' z') :
    (∀ n, tf n (r n) = tf n (r' n)) ∧ a = a' ∧ y = y' ∧ z = z' := by
  simp only [press, Prod.mk.injEq] at e
  obtain ⟨b, c, d, h, i, j⟩ := e
  have k : a.1 = a'.1 :=
    funext fun n => (div_left_inj' (by norm_num)).mp (congrFun c n)
  rw [k] at h
  exact ⟨congrFun b, Prod.ext k (Prod.ext
    (sub_left_injective ((div_left_inj' (by norm_num)).mp h))
    ((div_left_inj' (by norm_num)).mp i)), d, j⟩

section
variable [AxK.Theory]

theorem restored (h : Solves schwarzPilot w f u) : restore f u.h (pad u) = u := by
  suffices gap f u.h (pad u) = u.b.1 by rw [restore, this]; rfl
  funext n
  have e : clin schwarzPilot u.h (padKnob (pad u)) 0 n - f.kin n = u.b.1 n • gam n := by
    rw [← h.eq_kin 0, clin_eq, clin_eq]
    simp [padKnob, pad]
  rw [gap, e, map_smul, tally_eq (cut_gam n), tr_gam]
  norm_num

theorem as_gate [CovTheory] (h : Solves schwarzPilot w f u) :
    Gate w (pageBulk f) (port f) u.h (pad u) where
  good := h.h
  decay := h.decay
  eq := by
    intro x hx
    change (-2:K) • reverse schwarzPilot (App schwarzPilot u.h) x =
      (-2:K) • reverse schwarzPilot f.bulk x
    rw [reverse, h.eq_bulk hx]; rfl
  output := by
    have g := regularity.gentleAF h.h.toRegAF h.h.symm 0
    have k : gauge u.h (pad u) = f.gauge := funext h.eq_gauge
    rw [output, k, h.eq_test, port, ← h.eq_work 0, ← h.eq_kin 0, reply_schwarz g, reply_schwarz g]
    refine Prod.ext (funext fun n => ?_) rfl
    exact (clin_tf u.h (padKnob (pad u)) n).trans (clin_tf u.h u.b n).symm

variable {a : Pad} {η : Ten}

theorem restore_kin (h : ∀ n,
    tf n (clin schwarzPilot η (padKnob a) 0 n) = tf n (f.kin n))
    (r : f.OK w) : clin schwarzPilot η (restore f η a).b 0 = f.kin := by
  funext n
  have e := h n
  rw [tf, tf, cut_clin, r.cut_kin] at e
  have k : clin schwarzPilot η (restore f η a).b 0 n =
      clin schwarzPilot η (padKnob a) 0 n - gap f η a n • gam n := by
    rw [clin_eq, clin_eq]
    simp only [restore, padKnob, Pi.zero_apply]
    module
  rw [k, gap, map_sub, tally_eq (cut_clin ..), tally_eq (r.cut_kin _),
    sub_smul, sub_sub_eq_add_sub, add_sub_right_comm, e, sub_add_cancel]

end

variable {a : Pad} {η : Ten}

theorem muted_ok (r : TenOK w η) (d : ∃ q, BoundAF w 0 0.8 q η) :
    (muted η a).OK w :=
  ⟨r, d, .const _, fun _ => rfl⟩

theorem pad_bound [KinToolsTheory] (b : Price q a) :
    BoundK 2 q (padKnob a) :=
  ⟨sphere_zero, b.1, b.2.1⟩

section
variable [AxK.Theory] [ToolsTheory] [RowsTheory] [CovTheory]

theorem restore_ok (hw : 0 ≤ w) (r : f.OK w) (g : (muted η a).OK w) :
    (restore f η a).OK w := by
  have hp := schwarz_okay hw
  have k := (hp.kin_reg (h := η) (b := padKnob a) g.h.toRegAF g.b.reg 0).1
  refine ⟨g.h, g.decay, (k.sub r.reg_kin).linear tally, fun n => ?_⟩
  have e : clin schwarzPilot η (padKnob a) 0 (-n) =
      parityM * clin schwarzPilot η (padKnob a) 0 n * parityM :=
    (rows_even hp g n).1
  change gap _ _ _ _ = gap _ _ _ _
  simp only [gap, map_sub, tally_eq (cut_clin ..), tally_eq (r.cut_kin _)]
  rw [e, r.even_kin, tr_neg, tr_neg]

theorem of_gate [AFTheory] (hw : 0 ≤ w) (r : f.OK w)
    (h : Gate w (pageBulk f) (port f) η a) :
    Solves schwarzPilot w f (restore f η a) := by
  have hp := schwarz_okay hw
  have ok := restore_ok hw r (muted_ok (a := a) h.good h.decay)
  have g := regularity.gentleAF (h := η) ok.h.toRegAF ok.h.symm 0
  have e := h.output
  rw [output, port] at e
  obtain ⟨k, d, y, z⟩ := press_inj e
  refine ⟨ok, ?_,
    fun T => (rows_zero_time hp ok T).1.trans (restore_kin k r),
    fun T => (rows_zero_time hp ok T).2.trans
      ((reply_schwarz g _).trans ((reply_schwarz g _).symm.trans d)),
    congrFun y, z⟩
  intro x hx
  apply (metric_ok hp hx).rev_injective (by simp)
  exact smul_right_injective _ (show (-2 : K) ≠ 0 by norm_num) (h.eq hx)

end

section
variable [ToolsTheory] [RowsTheory] [KinToolsTheory]

theorem restore_bound [ArcTheory] [AxK.Theory] [KGeom]
    (hw : 0 ≤ w) (b : (page w).fee q f)
    (r : TenOK w η) (d : BoundAF w 2 0.8 q η) (j : Price q a) :
    (restore f η a).Bound w q := by
  have hp := schwarz_okay hw
  have l : RegularZ w (padKnob a).1 Set.univ := .const _
  have k := (hp.kin_reg (b := padKnob a) r.toRegAF l 0).1
  have t := (hp.kin r.toRegAF l d (pad_bound j) 0).1
  exact ⟨d, ⟨bound_S (k.sub b.1.reg_kin) (t.sub b.2.kin k b.1.reg_kin) tally
    (fun _ => price_tally), j.1, j.2.1⟩, j.2.2⟩

theorem restore_lifts [AFTheory]
    (hw : 0 ≤ w) {I R : Type} [Reps I R] {s : Set I} {F : I → Load} {U : I → Shot}
    (h : ∀ i ∈ s, (board w).fee q (U i) ∧ restore (F i) (U i).h (pad (U i)) = U i)
    (l : Load.Lifts w s F)
    (m : LiftsOn (fun a => (U a.1).h a.2) (s ×ˢ extAF w))
    (v : LiftsOn (fun i => pad (U i)) s) : Shot.Lifts w s U := by
  have t : LiftsOn (fun a => pad (U a.1)) (s ×ˢ (Set.univ : Set KS2)) :=
    v.comp (.fst .id) (fun _ hi => hi.1)
  have k := ((schwarz_okay hw).kin_lifts
    (h := fun i => (U i).h) (b := fun i => padKnob (pad (U i))) (q := q)
    (fun i hi =>
      let ⟨r, b⟩ := (h i hi).1
      ⟨r.h.toRegAF, .const _, b.h.order (by decide), sphere_zero, b.b.2⟩)
    m ((LiftsOn.const 0).pair (t.fst.pair t.snd.fst)) (.const 0)).1
  refine ⟨m, (((k.sub l.kin).linear tally).pair (t.fst.pair t.snd.fst)).congr ?_, v.snd.snd⟩
  exact fun x hx => congrArg (fun u => u.b.point x.2) (h _ hx.1).2

end

theorem base [AxK.Theory] [AFTheory] [ToolsTheory] [KinToolsTheory] [RowsTheory]
    [LinearTheory] [Kin.CovTheory] [GenericTheory] [KGeom] [KAreaRender] [ArcTheory]
    [AxisTheory] (hw : 0 ≤ w) : Solver schwarzPilot w := by
  have est {y x q} (h : Solves schwarzPilot w y x) (b : (page w).fee q y) :
      (board w).fee q x :=
    let ⟨d, j⟩ := AxisTheory.estimate hw (valid hw b) (as_gate h)
    ⟨h.toOK, restored h ▸ restore_bound hw b h.h d j⟩
  refine ⟨est, fun b => ?_, ?_⟩
  · obtain ⟨_, _, g⟩ := AxisTheory.solve hw (valid hw b)
    exact ⟨_, of_gate hw b.1 g⟩
  intro I R _ s F U q b l h
  obtain ⟨m, v⟩ := AxisTheory.lifts (u := fun i => (U i).h) (a := fun i => pad (U i))
    hw (fun i hi => valid hw (b i hi))
    (fun i hi _ _ g =>
      have j := unique (schwarz_okay hw) est (h i hi) (of_gate hw (b i hi).1 g)
      ⟨j.h, by rw [pad, j.b, j.c]; rfl⟩)
    (page_bulk_lifts hw (fun i hi => (b i hi).1) l) (port_low_lifts hw b l)
    (port_high_lifts l) l.gauge (port_pad_lifts l)
  exact restore_lifts hw (fun i hi => ⟨est (h i hi) (b i hi), restored (h i hi)⟩) l m v

end Song

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth
