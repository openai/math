module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode.Response

/-!
# Torque and calibration of polar fans

Here we analyze the two leaf columns defining the calibration.
The focus was chosen to impose a component of their Gram rate.
We first calculate the whole rate at launch without choosing
screen coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Dime KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix
open DSL Geod Filter Set ZoomCalc.BigZ
set_option linter.unusedSectionVars false -- uniform contract hypotheses internally

open Ext.Round Geod.Round AxK

variable [Zoom] [GenericTheory] [ArcTheory] [ElemTheory] [KerrK.Theory] [IntegrationTheory] [Geod.Theory]

attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart

section
variable {X : Type} [Pouch X] {x v : X} {g : X → Mat4 K} {dg}
  {a b : X → K4} {da db}

lemma tip_mulVec (m : Tip x v g dg) (u : Tip x v a da) :
    Tip x v (fun y => g y *ᵥ a y) (dg *ᵥ a x + g x *ᵥ da) :=
  m.bilinear u (Matrix.mulVecBilin K K)

lemma tip_bil (m : Tip x v g dg) (u : Tip x v a da) (w : Tip x v b db) :
    Tip x v (fun y => bil (g y) (a y) (b y))
      (bil (g x) da (b x) + (bil dg (a x) (b x) + bil (g x) (a x) db)) :=
  (u.dot (tip_mulVec m w)).set (congrArg (_ + ·) (dotProduct_add ..))

lemma entry {n} {M : X → Matrix (Fin n) (Fin n) K} {D}
    (h : Tip x v M D) (i j : Fin n) :
    Tip x v (fun x => M x i j) (D i j) :=
  (h.atIdx i).atIdx j

end

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K)

def shaft : Shaft :=
  ⟨(fan B g c).guide, (fan B g c).fringe, B.label l, spur, vane B gloss g c l⟩

@[dime_expand] def spurRate :=
  difZ (bolt B gloss g c) l (B.dnorm spur)

@[dime_expand] def vaneRate :=
  difZ (bolt B gloss g c) l (B.dnorm (vane B gloss g c l))

end

/-- A launch column: data we need to differentiate its position
in time and use its Wronskians. -/
structure FiresColumn (g : Background K) (q L : K4)
    (u : K → Phase K) (x v : K4) : Prop where
  init : u 0 = (x, -(difZ g q x *ᵥ L + g q *ᵥ v))
  time : Tip 0 1 (fun s => (u s).1) v
  null : 2 * bil (g q) v L + bil (difZ g q x) L L = 0

lemma drive {d : Guide K} {ℓ : Launch K} (h : HolAt d.ride (ℓ, 0)) (w : Launch K) :
    Tip 0 1 (fun s => (difZ d.ride (ℓ, s) (w, 0)).1)
      (difZ d.heading (ℓ, 0) (w, 0)) := by
  have a : HolAt d.Z (ℓ, 0) := h.fst
  have t := ((Tip.const ℓ).pair (Tip.id 0 1)).through (a.holAt_difZ_const (w, 0))
  refine (t.set (a.difZ_comm ..)).congr ?_
  have e := ((HolAt.const ℓ).pair (x := (0 : K)) HolAt.id).contAtZ
  filter_upwards [e.tendsto.eventually h.eventually] with s k
  exact (Tip.ofHol k _).fst.val

/-! ## Initial strain and the cross entry -/

/-- Twice the pairing of covariant velocity variation with a vector.
This will give the leaf-screen rate with one slot held at
the shared column, by deducting a Wronskian from the central rate. -/
@[dime_expand] def strain (g : Background K) (q L x v y : K4) :=
  2 * bil (g q) v y +
    (bil (difZ g q L) x y + bil (difZ g q x) y L) - bil (difZ g q y) x L

lemma strain_diag (g q L x v) :
    strain g q L x v x = gramRate (g q) (difZ g q L) x v := by
  rw [strain, gramRate]
  ring

namespace FiresColumn
variable {g : Background K} {q L x v : K4}
  {u : K → Phase K} (h : FiresColumn g q L u x v)
include h

lemma strain_null : strain g q L x v L = 0 := by
  rw [strain]
  linear_combination h.null

lemma strain_correct (m : HolAt g q) (y : K4) (a : K) :
    strain g q L x v y = strain g q L x v (y + a • L) := by
  have t := h.strain_null
  rw [strain] at t
  simp only [strain, bil_add_left, bil_smul_left, bil_add_right, bil_smul_right,
    m.difZ_dir_add, m.difZ_dir_smul, bil_add, bil_scale]
  linear_combination -a * t

variable {G : K → Mat4 K}
  (m : Tip 0 1 G (difZ g q L)) (e : G 0 = g q) (s : (g q).IsSymm)

lemma momentum_eq (y : K4) :
    (u 0).2 ⬝ᵥ y = -(bil (difZ g q x) y L + bil (g q) y v) := by
  rw [dotProduct_comm, h.init]
  exact (dotProduct_neg ..).trans (congrArg Neg.neg (dotProduct_add ..))

include m e s

lemma mixed_rate {n : K → Phase K} {y w} (k : FiresColumn g q L n y w) :
    difZ (fun t => bil (G t) (u t).1 (n t).1) 0 1 - wr (u 0) (n 0) = strain g q L x v y := by
  rw [(tip_bil m h.time k.time).val, wr, h.momentum_eq, k.momentum_eq, h.init, k.init, e]
  dsimp only
  rw [bil_symm _ y v s, strain]
  ring

lemma diag_rate :
    difZ (fun t => bil (G t) (u t).1 (u t).1) 0 1 = strain g q L x v x := by
  simpa only [wr, sub_self, sub_zero] using h.mixed_rate m e s h

end FiresColumn

section
variable {k : ℝ} {w : Scale} {o : Shaft} (h : o.Ready k w 0)
include h

lemma gram_cross_symm : difZ o.G 0 1 0 1 = difZ o.G 0 1 1 0 := by
  have a := entry (Tip.ofHol h.frame.hol_gram 1)
  have z : HolAt (fun t => o.d.Z (o.ℓ, t)) 0 :=
    (hol_ride h.guide).fst.comp ((HolAt.const _).pair HolAt.id)
  have d := h.guide.symm 1 (right_mem_Icc.mpr zero_le_one)
  dsimp only at d
  rw [mul_one] at d
  rw [← (a 0 1).val, ← (a 1 0).val]
  refine difZ_congr ?_ _
  filter_upwards [z.contAtZ.tendsto.eventually (eventually_high_nhdsZ k)] with t ht
  exact bil_symm _ _ _ (d _ ht)

lemma gram_cross_change :
    difZ o.G 0 1 0 1 = difZ o.C 0 1 0 1 - wr (o.U 0) (o.N 0) := by
  have law := h.law h.initial.jac_zero
  have p : o.change 0 = 1 := by
    rw [Shaft.change, h.initial.a_zero, h.initial.b_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have t := congrFun law.shaft 0
  rw [h.initial.b_zero, mul_one] at t
  rw [law.gram_rate, p, h.frame.wr_un]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at t
  rw [t, sub_eq_add_neg]

end

/-! ## The scaled Gram rate -/

def pulse (B : Bay K) (o : Shaft) (s : K) := B.e • difZ o.G s 1

@[dime_expand] def pulse₀ : Mat2 K := !![0, 0; 0, 1]

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Cleared l)
include h hl

local notation "F" => fan B g c
local notation "ℓ" => B.label l
local notation "S" => shaft B g c l
local notation "q₀" => B.start gloss l
local notation "L₀" => bolt B gloss g c l

lemma tv : (S).tv = 1 / B.s := h.d_tile _ _

lemma leaf : (S).leafV = vane B gloss g c l := by
  change vane B gloss g c l - (S).tv • 0 = _
  rw [smul_zero, sub_zero]

lemma lo_swap : (S).lo = swap := by rw [Shaft.lo, h.leaf hl]; rfl

lemma shaft_axes : (S).Axes := by
  have k : (S).d.j (S).ℓ = initialJ B g c l := h.key_eq hl
  constructor
  · rw [k]; exact one_ne_zero
  · rw [k]; simp [initialJ, shaft, spur]
  · rw [k]; simp [initialJ, shaft, vane]
  · exact (h.d_tile ℓ spur).trans (zero_div _)
  · intro e
    exact (one_ne_zero (α := K)) (congrFun e 2)
  · rw [h.tv hl]; exact (one_div_ne_zero h.s.ne')

lemma shaft_ready {s} (k : (F).guide.Ready (cost w) unit (ℓ, s)) : (S).Ready (cost w) unit s :=
  ⟨k, h.fringe_ready _, h.shaft_axes hl⟩

lemma ready_launch : (S).Ready (cost w) unit 0 := h.shaft_ready hl (h.ready_zero hl)

lemma initial : (S).Initial := (h.ready_launch hl).initial

lemma through_label (v) :
    Tip l (B.dnorm v) B.label v :=
  ((Tip.id l (B.dnorm v)).label B).set (h.dlabel_dnorm _)

lemma through_zero (v) :
    Tip l (B.dnorm v) (fun x => (B.label x, (0 : K))) (v, 0) :=
  (h.through_label hl v).pair (.const _)

lemma d_tilt (v) :
    difZ (S).f.tilt (S).ℓ v = difZ (tilt B gloss g c) l (B.dnorm v) := by
  have f : HolAt (F).fringe.tilt ℓ := (h.data_fair ℓ).snd.fst.holAt
  exact (((h.through_label hl v).through f).congr
    (hl.germ.mono fun _ hx => h.tilt_eq hx)).val.symm

lemma kappa : (S).kappa = knob B g c l := by
  have t : (S).f.focus (S).ℓ = focus B g c l := h.focus_eq hl
  rw [Shaft.kappa, h.tv hl, h.d_tilt hl, t, focus, keyFocus]
  rw [show (S).v = vane B gloss g c l from rfl]
  field_simp [h.s.ne']
  ring

lemma hol_metric : HolAt g q₀ := (h.cost_metric (h.band hl.wide)).hol

lemma firesColumn (v : Launch K) {x} (u : Tip l (B.dnorm v) (B.start gloss) x) :
    FiresColumn g q₀ L₀
      (fun s => difZ (F).guide.ride (ℓ, s) (v, 0))
      x (difZ (bolt B gloss g c) l (B.dnorm v)) := by
  have r := hol_ride (h.ready_zero hl)
  have m := u.through (h.hol_metric hl)
  have z := Tip.ofHol (h.launch hl.wide).cost.hol (B.dnorm v)
  have i := h.through_zero hl v
  constructor
  · rw [← (i.through r).val]
    exact ((u.pair (tip_mulVec m z).neg).congr
      (hl.germ.mono fun _ hx => (h.ride_zero hx).symm)).val
  · have a : HolAt (F).guide.heading (ℓ, 0) := r.fst.holAt_difZ_const _
    exact (drive r v).set (((i.through a).congr (g := bolt B gloss g c)
      (hl.germ.mono fun _ hx => h.heading_zero hx)).val.symm)
  · have e := ((tip_bil m z z).congr (g := fun _ => 0)
      (hl.germ.mono fun _ hx => h.bolt_null hx.wide)).val
    rw [difZ_const, bil_symm _ L₀ _ (h.symm hl.wide)] at e
    linear_combination -e

lemma u_column : FiresColumn g q₀ L₀ (S).U (meridian B gloss l) (spurRate B g c l) := by
  refine h.firesColumn hl spur ((launch_tip B l h.toPositive _).set ?_)
  simp [spur]

lemma n_column : FiresColumn g q₀ L₀ (S).N (needle B gloss g c l) (vaneRate B g c l) := by
  refine h.firesColumn hl (vane B gloss g c l) ((launch_tip B l h.toPositive _).set ?_)
  simp [vane, needle, sub_eq_neg_add]

lemma g_zero : (S).g 0 = g q₀ := congrArg g (h.position_zero hl)

lemma g_tip : Tip 0 1 (S).g (difZ g q₀ L₀) := by
  have z : HolAt (F).guide.Z (ℓ, 0) := (hol_ride (h.ready_zero hl)).fst
  have k := (((Tip.const ℓ).pair (Tip.id 0 1)).through z).set (h.heading_zero hl)
  refine k.thenTip (g := g) ?_
  rw [h.position_zero hl]
  exact Tip.ofHol (h.hol_metric hl) _

lemma launch_gram : (S).G 0 = baseGram B g c l := by
  rw [(h.initial hl).g_zero, Shaft.C, h.g_zero hl, (h.u_column hl).init, (h.n_column hl).init]
  rfl

lemma rate₀₀ :
    difZ (S).G 0 1 0 0 =
      strain g q₀ L₀ (meridian B gloss l) (spurRate B g c l) (meridian B gloss l) := by
  rw [← (entry (Tip.ofHol (h.ready_launch hl).frame.hol_gram 1) 0 0).val]
  exact (h.u_column hl).diag_rate (h.g_tip hl) (h.g_zero hl) (h.symm hl.wide)

lemma rate₀₁ :
    difZ (S).G 0 1 0 1 =
      strain g q₀ L₀ (meridian B gloss l) (spurRate B g c l) (counter B gloss g c l) := by
  rw [gram_cross_change (h.ready_launch hl),
    ← (entry (Tip.ofHol (h.ready_launch hl).frame.hol_c 1) 0 1).val, counter,
    ← (h.u_column hl).strain_correct (h.hol_metric hl)]
  exact (h.u_column hl).mixed_rate (h.g_tip hl) (h.g_zero hl) (h.symm hl.wide) (h.n_column hl)

lemma rate₁₁ : difZ (S).G 0 1 1 1 = 1 / B.e := by
  have k : difZ (S).C 0 1 1 1 = rate B g c l := by
    rw [← (entry (Tip.ofHol (h.ready_launch hl).frame.hol_c 1) 1 1).val, rate, ← strain_diag]
    exact (h.n_column hl).diag_rate (h.g_tip hl) (h.g_zero hl) (h.symm hl.wide)
  rw [(h.initial hl).rate, k, h.kappa hl, knob, key]
  ring

lemma rates_good :
    |difZ (S).G 0 1 0 0| ≤ f.C ^ 1000 ∧
    |difZ (S).G 0 1 0 1| ≤ f.C ^ 1000 := by
  rw [h.rate₀₀ hl, h.rate₀₁ hl]
  simp only [spurRate, strain, sub_eq_add_neg]
  pay h [h.launch hl.wide, h.cost_metric (h.band hl.wide)]

/-- Rate of the central Gram entry (potentially much larger than
`e⁻¹`). This is where we need more than the crude bound from the
formula we actually used to define focus: we only lose one inverse
spin, because again the last argument can slide. Thus even
`κ / tv` is controlled. -/
lemma rate_bound : |rate B g c l| ≤ 1 / (B.s * B.p ^ 5) := by
  rw [rate, ← vaneRate, ← strain_diag,
    (h.n_column hl).strain_correct (h.hol_metric hl) _ (slip B gloss g c l), ← counter, strain]
  simp only [sub_eq_add_neg]
  pay h [h.launch hl.wide, h.cost_metric (h.band hl.wide), h.vane_cost hl.wide]

lemma twist_price : ExactPrice 0 ((S).twist / (S).tv) := by
  rw [(h.initial hl).twist, mul_div_cancel_right₀ _ (h.shaft_axes hl).tv_ne, h.d_tilt hl]
  exact h.tilt_impact hl.wide

lemma kappa_price : Price 0 ((S).kappa / (S).tv) := by
  have k : |(S).kappa / (S).tv| ≤ 1 / B.p ^ 6 := by
    rw [h.kappa hl, h.tv hl]; pay h [h.rate_bound hl]
  zprice +sign [k, h.grain]

lemma gram_launch : size ((S).G 0 - baseGram₀) ≤ f.C ^ 2000 * B.p ^ 2 := by
  rw [h.launch_gram hl]; exact h.gram_err hl.wide

lemma pulse_launch : size (pulse B (S) 0 - pulse₀) ≤ f.C ^ 1100 * B.e := by
  refine size_matrix_le (by exact le_of_lt (by pay h)) (fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [pulse, pulse₀]
  · pay h [h.rates_good hl]
  · pay h [h.rates_good hl]
  · rw [← gram_cross_symm (h.ready_launch hl)]
    pay h [h.rates_good hl]
  · rw [h.rate₁₁ hl, mul_one_div_cancel h.e.ne', sub_self]
    pay h

end Gate

/-! ## Screen propagation

We know both Gram and its rate at launch. This controls *all*
the launch data of the two leaf columns in screen coordinates,
even though the scalings before screening are singular.
Then the short round time evolution preserves the needed asymptotics.
-/

lemma eye_bound : size (1 : Mat2 K) ≤ 1 := by
  refine size_matrix_le zero_le_one (fun i j => ?_)
  rw [Cart.size_k, Matrix.one_apply]
  split <;> simp

lemma entry_bound {m : Mat2 K} {r} (h : size m ≤ r) (i j) : |m i j| ≤ r := by
  rw [← Cart.size_k]; exact (size_entry_le ..).trans h

lemma coercive {a b : K} (ha : 0.1 ≤ a) (hb : 0.1 ≤ b) {m : Mat2 K}
    (h : size (m - !![a, 0; 0, b]) ≤ 0.01) (v : V2 K) (i) :
    (v i) ^ 2 ≤ 20 * (v ⬝ᵥ (m *ᵥ v)) := by
  have d₀ : |m 0 0 - a| ≤ 0.01 := entry_bound h 0 0
  have d₁ : |m 1 1 - b| ≤ 0.01 := entry_bound h 1 1
  have d : |m 0 1 + m 1 0| ≤ 0.02 := by
    have x : |m 0 1 - 0| ≤ 0.01 := entry_bound h 0 1
    have y : |m 1 0 - 0| ≤ 0.01 := entry_bound h 1 0
    rw [sub_zero] at x y
    exact (abs_add_le ..).trans (by karith [x, y])
  have x : 0.09 ≤ m 0 0 := by karith [(abs_le.mp d₀).1, ha]
  have y : 0.09 ≤ m 1 1 := by karith [(abs_le.mp d₁).1, hb]
  have p := sq_nonneg (v 0)
  have q := sq_nonneg (v 1)
  have u : (v i) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2 := by
    fin_cases i
    · exact le_add_of_nonneg_right q
    · exact le_add_of_nonneg_left p
  simp only [Matrix.mulVec, dot2]
  karith [p, q, u, mul_le_mul_of_nonneg_right x p, mul_le_mul_of_nonneg_right y q,
    mul_le_mul_of_nonneg_right (abs_le.mp d).1 (sq_nonneg (v 0 + v 1)),
    mul_le_mul_of_nonneg_right (abs_le.mp d).2 (sq_nonneg (v 0 - v 1))]

lemma leaf_bound {m X g : Mat2 K} {r}
    (h : size (m - 1) ≤ 0.01)
    (e : mix X m = (1 / 9 : K) • g) (hg : size g ≤ r) :
    size X ≤ 1 + r := by
  rw [show (1 : Mat2 K) = !![1, 0; 0, 1] by ext i j; fin_cases i <;> fin_cases j <;> simp] at h
  have nr := (Cart.size_nonneg g).trans hg
  refine size_matrix_le (by positivity) (fun i j => ?_)
  have x : (X i j) ^ 2 ≤ 20 * ((Xᵀ * (m * X)) j j) :=
    coercive (by norm_num) (by norm_num) h (X.col j) i
  rw [← Matrix.mul_assoc, ← mix, e, Matrix.smul_apply, smul_eq_mul] at x
  rw [Cart.size_k]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  karith [x, (abs_le.mp (entry_bound hg j j)).2, sq_nonneg (r - 1), nr]

lemma resolve_leaf {X A D dX G T : Mat2 K}
    (gram : G = (9 : K) • mix X A)
    (pair : Xᵀ * (A * dX + D * X) = T)
    (det : G.det ≠ 0) :
    dX = (9 : K) • ((X * G⁻¹) * (T - Xᵀ * (D * X))) := by
  have k : ((9 : K) • (X * G⁻¹)) * (Xᵀ * A) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul,
      ← mix, ← gram, Matrix.mul_nonsing_inv _ det.isUnit]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← eq_sub_iff_add_eq] at pair
  rw [← pair, ← Matrix.smul_mul, ← Matrix.mul_assoc, k, one_mul]

attribute [dime_expand] Geod.mix Geod.cols

section
variable (o : Screen) (t : K)

def slopes := cols (difZ o.xu t 1) (difZ o.xv t 1)

@[dime_expand] def correct :=
  o.D t + (2⁻¹ : K) • (difZ o.A t 1 - o.D t - (o.D t)ᵀ)

/-- Rate-driving matrix. -/
@[dime_expand] def driveGram :=
  (o.leaf t)ᵀ * (o.A t * slopes o t + correct o t * o.leaf t)

lemma cols_add (x y z w : V2 K) : cols (x + y) (z + w) = cols x z + cols y w :=
  Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

lemma cols_mul (m : Mat2 K) (x y : V2 K) :
    cols (m *ᵥ x) (m *ᵥ y) = m * cols x y := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [cols, Matrix.mulVec]

lemma cov_eq (x : K → Vec2 K) :
    o.cov x t = o.A t *ᵥ difZ x t 1 + correct o t *ᵥ x t := by
  rw [Screen.cov, Screen.y, correct, Matrix.add_mulVec, Matrix.smul_mulVec, add_assoc]

lemma drive_eq : driveGram o t = (o.leaf t)ᵀ * o.momenta t := by
  rw [Screen.momenta, cov_eq, cov_eq, cols_add, cols_mul, cols_mul]
  rfl

end

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K)

def stage := Round.screen B.s (shaft B g c l) (seed B g c l) (lam B g c l)

end

variable [Geod.ScreenTheory]

@[dime_expand] def dosc (x v : Vec2 K) (t : K) : Vec2 K :=
  ![x 0 * sinh t + v 0 * cosh t, x 1 * (-K.sin t) + v 1 * K.cos t]

lemma osc_zero (x v) : osc x v 0 = x := by
  simp [osc, cosh, sinh]
  exact ext2 rfl rfl

lemma dosc_zero (x v) : dosc x v 0 = v := by
  simp [dosc, cosh, sinh]
  exact ext2 rfl rfl

lemma tip_osc (x v) {t} (h : |t| < 1) :
    Tip t 1 (osc x v) (dosc x v t) := by
  have i := Tip.id t 1
  have r := ((tip_cosh i h).constMul (x 0)).add ((tip_sinh i h).constMul (v 0))
  have a := (i.cos.constMul (x 1)).add (i.sin.constMul (v 1))
  simp only [mul_one] at r a
  exact r.vec2 a

lemma cols_left {x y : V2 K} {p} (h : size (cols x y) ≤ p) : size x ≤ p := by
  refine size_pi_le ((Cart.size_nonneg _).trans h) fun i => ?_
  fin_cases i
  · exact (size_entry_le (cols x y) 0 0).trans h
  · exact (size_entry_le (cols x y) 1 0).trans h

lemma cols_right {x y : V2 K} {p} (h : size (cols x y) ≤ p) : size y ≤ p := by
  refine size_pi_le ((Cart.size_nonneg _).trans h) fun i => ?_
  fin_cases i
  · exact (size_entry_le (cols x y) 0 1).trans h
  · exact (size_entry_le (cols x y) 1 1).trans h

attribute [dime_expand] Round.osc

lemma Purse.osc_close {f : Fee} {B : Bay K} (h : Purse f B)
    {t} (ht : |t| ≤ f.C ^ 11 * B.p)
    {x : K → V2 K} (hol : HolAt x t) (pos : size (x 0) ≤ f.C ^ 20)
    (vel : size (difZ x 0 1) ≤ f.C ^ 100 / B.e)
    (k : follows t (f.U * B.s) x) :
    size (x t - x 0) ≤ f.C ^ 200 * B.e ∧
    size (difZ x t 1 - difZ x 0 1) ≤ f.C ^ 200 * B.e := by
  have sm : |t| < 1 := lt_of_le_of_lt (b := 0.1) (by pay h [ht]) (by norm_num)
  have cs : |cosh t - cosh 0| ≤ t ^ 2 := by
    simpa only [show cosh 0 = 1 by norm_num [cosh]] using cosh_remainder sm
  have sn : |sinh t - sinh 0| ≤ 2 * |t| := by
    simpa only [show sinh 0 = 0 by norm_num [sinh], sub_zero] using sinh_bound sm
  have err :
      size (osc (x 0) (difZ x 0 1) t - x 0) ≤ f.C ^ 150 * B.e ∧
      size (dosc (x 0) (difZ x 0 1) t - difZ x 0 1) ≤ f.C ^ 150 * B.e := by
    refine ⟨size_model _ ?_ (osc_zero _ (difZ x 0 1)), size_model _ ?_ (dosc_zero (x 0) _)⟩
    all_goals pay h [pos, vel, ht, cs, sn, cosh_bound (a := 0) (by simp), sinh_bound (a := 0) (by simp)]
  obtain ⟨u, v⟩ := k
  rw [((Tip.ofHol hol 1).sub (tip_osc _ _ sm)).val] at v
  have m : max (size (x 0)) (size (difZ x 0 1)) ≤ f.C ^ 100 / B.e :=
    max_le (pos.trans (by pay h)) vel
  have w : f.U * B.s * max (size (x 0)) (size (difZ x 0 1)) ≤ B.e :=
    (mul_le_mul_of_nonneg_left m (by exact (show 0 < f.U * B.s from by pay h).le)).trans (by pay h)
  have r : B.e + f.C ^ 150 * B.e ≤ f.C ^ 200 * B.e := by pay h
  constructor
  · rw [← sub_add_sub_cancel (x t) (osc (x 0) (difZ x 0 1) t)]
    exact (Cart.size_add_le ..).trans ((add_le_add (u.trans w) err.1).trans r)
  · rw [← sub_add_sub_cancel (difZ x t 1) (dosc (x 0) (difZ x 0 1) t)]
    exact (Cart.size_add_le ..).trans ((add_le_add (v.trans w) err.2).trans r)

lemma size_two {Y : Type} [Pouch Y] {a b c : Y} {p q r}
    (h : size (a - b) ≤ p) (k : size (b - c) ≤ q) (w : p + q ≤ r) : size (a - c) ≤ r := by
  rw [← sub_add_sub_cancel a b]
  exact (Cart.size_add_le ..).trans ((add_le_add h k).trans w)

/-! ### Propagating the scaled Gram rate -/

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Cleared l)
include h hl
variable {t : K} (ht : Short t)
include ht

local notation "S" => shaft B g c l
local notation "P" => stage B g c l

lemma setup_stage : (P).Ready (cost w) unit ((P).time t) :=
  h.shaft_ready hl (h.ready hl ht)

lemma stage_angle : Angle B.s g (P) (seed B g c l) t (f.U * B.s) := by
  refine (h.service.angle (a := S) (h.seed_run hl.wide) ht.bound rfl (h.lam_ne hl.wide)
    ?_ (h.setup_stage hl ht)).2 (h.polar_run hl.wide ht)
  exact (h.start hl).trans (h.scale hl.wide).symm

lemma placed : (P).Placed t := (h.stage_angle hl ht).carries.1 t right_mem_uIcc

lemma facts : (P).Facts t := (h.placed hl ht).facts (h.setup_stage hl ht)

lemma gram_eq : (S).G (scaled B g c l t) = (9 : K) • mix ((P).leaf t) ((P).A t) := by
  rw [(h.facts hl ht).leaf_gram]
  change _ = _ • (1 / 9 : K) • (S).G (scaled B g c l t)
  rw [smul_smul, mul_one_div_cancel (by norm_num), one_smul]

lemma torque_eq : (1 / (18 * lam B g c l) : K) • difZ (S).G (scaled B g c l t) 1 =
    driveGram (P) t := by
  have tq := (h.placed hl ht).torque (h.setup_stage hl ht)
  have hz : HolAt (S).G (scaled B g c l t) := (h.setup_stage hl ht).frame.hol_gram
  have ts : Tip t 1 (scaled B g c l) (1 / (lam B g c l)) := (Tip.id t 1).divConst _
  have d : difZ (P).weightedGram t 1 =
      (1 / 9 : K) • difZ (S).G (scaled B g c l t) (1 / (lam B g c l)) :=
    ((ts.through hz).constSmul _).val
  rw [tq.dif, ← drive_eq] at d
  rw [show (1 / (lam B g c l)) = (1 / (lam B g c l)) • (1 : K) from (mul_one _).symm,
    hz.difZ_dir_smul, smul_smul] at d
  apply (smul_right_injective _ (by norm_num : (2 : K) ≠ 0))
  beta_reduce
  rw [d, smul_smul]
  congr 1
  ring

lemma pulse_eq :
    pulse B (S) (scaled B g c l t) = (B.e * (18 * lam B g c l)) • driveGram (P) t := by
  rw [pulse, ← h.torque_eq hl ht, smul_smul, mul_assoc,
    mul_one_div_cancel (mul_ne_zero (by norm_num) (h.lam_ne hl.wide)), mul_one]

lemma dif_closeA : size ((P).A t - 1) ≤ f.U * B.s := (h.stage_angle hl ht).metric

lemma correct_bound : size (correct (P) t) ≤ f.C ^ 10 * B.s := by
  have a := h.stage_angle hl ht
  pay h [a.rate, a.cross]

omit ht

lemma leaf_zero : size ((P).leaf 0) ≤ f.C ^ 20 := by
  have a := (h.facts hl Short.zero).leaf_gram
  change _ = (1 / 9 : K) • (S).G (scaled B g c l 0) at a
  rw [scaled, zero_div] at a
  have k : size ((S).G 0) ≤ f.C ^ 10 := by pay h [h.gram_launch hl]
  exact (leaf_bound (by pay h [h.dif_closeA hl Short.zero]) a k).trans (by pay h)

/-- Invert to get a bound for both leaf screen slopes at launch. -/
lemma slopes_zero : size (slopes (P) 0) ≤ f.C ^ 100 / B.e := by
  have k := h.gram_launch hl
  have a : 1 ≤ ((S).G 0).det := by
    apply margin (y := 27) _ (by norm_num)
    rw [← baseGram_det₀]
    pay h [k]
  have m := h.gram_eq hl Short.zero
  have d := h.torque_eq hl Short.zero
  rw [scaled, zero_div] at m d
  have v : difZ (S).G 0 1 = B.e⁻¹ • pulse B (S) 0 := (inv_smul_smul₀ h.e.ne' _).symm
  rw [v, driveGram] at d
  rw [resolve_leaf m d.symm (one_pos.trans_le a).ne', Matrix.inv_def,
    Matrix.adjugate_fin_two, Ring.inverse_eq_inv, ← div_div]
  pay h [a, k, h.leaf_zero hl, h.correct_bound hl Short.zero, h.pulse_launch hl,
    (h.lam_abs hl.wide).1, (h.lam_abs hl.wide).2]

include ht
variable (fast : |t| ≤ f.C ^ 11 * B.p)
include fast

lemma leaf_close :
    size ((P).leaf t - (P).leaf 0) ≤ f.C ^ 210 * B.e ∧
    size (slopes (P) t - slopes (P) 0) ≤ f.C ^ 210 * B.e := by
  have k := h.stage_angle hl ht
  have a := h.facts hl ht
  have x := h.leaf_zero hl
  have d := h.slopes_zero hl
  have u := h.osc_close fast a.u.hol_x (cols_left x) (cols_left d) k.u
  have v := h.osc_close fast a.v.hol_x (cols_right x) (cols_right d) k.v
  unfold Screen.leaf slopes
  pay h [u, v]

lemma a_close : size ((P).A t - (P).A 0) ≤ f.C ^ 5 * B.s := by
  refine size_two (q := f.U * B.s) (h.dif_closeA hl ht) ?_ (by pay h)
  rw [← neg_sub, Cart.size_neg]
  exact h.dif_closeA hl Short.zero

lemma gram_close : size ((S).G (scaled B g c l t) - baseGram₀) ≤ f.C ^ 300 * B.e := by
  refine size_two (p := f.C ^ 290 * B.e) ?_ (h.gram_launch hl) (by pay h)
  have k := h.gram_eq hl Short.zero
  rw [scaled, zero_div] at k
  rw [h.gram_eq hl ht, k]
  pay h [h.a_close hl ht fast, h.dif_closeA hl Short.zero, eye_bound,
    h.leaf_close hl ht fast, h.leaf_zero hl]

lemma pulse_close : size (pulse B (S) (scaled B g c l t) - pulse₀) ≤ f.C ^ 1200 * B.e := by
  refine size_two (p := f.C ^ 500 * B.e) ?_ (h.pulse_launch hl) (by pay h)
  have k := h.pulse_eq hl Short.zero
  rw [scaled, zero_div] at k
  have d : size (correct (P) t - correct (P) 0) ≤ f.C ^ 12 * B.s :=
    (size_sub_le ..).trans ((add_le_add
      (h.correct_bound hl ht) (h.correct_bound hl Short.zero)).trans (by pay h))
  rw [h.pulse_eq hl ht, k]
  pay h [h.a_close hl ht fast, h.dif_closeA hl Short.zero, eye_bound,
    h.leaf_close hl ht fast, h.leaf_zero hl, h.slopes_zero hl, (h.lam_abs hl.wide).2,
    d, h.correct_bound hl Short.zero]

end Gate

/-! ## Receipt and calibration

Here we change over to the lens interface. It remains to check
the consequences of our core estimates on the leaf Gram matrix
and its rate. Among other things, we now obtain volume control,
separation, and the actual chirp bounds.
-/

/-- Sufficient launch and propagation estimates, collected at
the endpoint of a shaft calculation. -/
structure Receipt (f : Fee) (B : Bay K) (S : Shaft) (t : K) (k : ℝ) : Prop
    extends Purse f B where
  ready : S.Ready k unit t
  j0 : S.d.j S.ℓ 0 = 1
  tail_swap : S.lo = swap
  tv : S.tv = 1 / B.s
  twist : ExactPrice 0 (S.twist / S.tv)
  kappa : Price 0 (S.kappa / S.tv)
  det : |(S.g t).det - (-1)| ≤ f.C ^ 20 * B.s
  jac_sq : |(S.jac t).det ^ 2 - 27| ≤ f.C ^ 700 * B.e
  jac : ExactPrice 0 (S.jac t).det
  gram : size (S.G t - baseGram₀) ≤ f.C ^ 300 * B.e
  pulse_err : size (pulse B S t - pulse₀) ≤ f.C ^ 1200 * B.e

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

lemma receipt : Receipt f B (shaft B g c (fireLabel b)) (B.unit gloss * b 3) (cost w) := by
  have elapsed : B.unit gloss * b 3 = scaled B g c (fireLabel b) (duration B g c b) :=
    congrArg Prod.snd (h.param hb)
  refine ⟨h.toPurse, h.shaft_ready hb.clear (h.endpoint_ready hb), rfl,
    h.lo_swap hb.clear, h.tv hb.clear, h.twist_price hb.clear, h.kappa_price hb.clear, ?_,
    h.jac_sq hb, h.jac hb, ?_, ?_⟩
  · change |(g ((fan B g c).guide.Z (B.param gloss b))).det - (-1)| ≤ _
    rw [h.arrival_eq hb, sub_neg_eq_add]
    exact h.det ((h.arrival_band hb).trans (by norm_num))
  · rw [elapsed]; exact h.gram_close hb.clear (h.short hb) (h.clock hb).time.abs
  · rw [elapsed]; exact h.pulse_close hb.clear (h.short hb) (h.clock hb).time.abs

lemma receipts {s} (hs : s ∈ uIcc 0 (B.unit gloss * b 3)) :
    Receipt f B (shaft B g c (fireLabel b)) s (cost w) := by
  obtain ⟨r, kr, rfl⟩ := via.mp hs
  have a : Deck (withLast (fireLabel b) (b 3 * r)) := by
    refine ⟨by rw [fire_withLast]; exact hb.clear, ?_⟩
    rw [last_withLast, abs_mul, abs_of_nonneg kr.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) kr.2).trans_lt hb.length
  simpa only [fire_withLast, last_withLast, ← mul_assoc] using h.receipt a

end Gate

variable [Geod.LensTheory]

lemma det_swap : (swap : Mat2 K).det = -1 := by norm_num [Matrix.det_fin_two, swap]
lemma det_axes : (Pole.axes : Mat2 K).det = 1 := by norm_num [Matrix.det_fin_two, Pole.axes]

lemma det_mix (D g : Mat2 K) : (mix D g).det = D.det ^ 2 * g.det := by
  rw [mix, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

lemma within {a b x y d : K} (h : |x - y| ≤ d) (l : a ≤ y - d) (r : y + d ≤ b) : x ∈ Icc a b :=
  ⟨by karith [l, (abs_le.mp h).1], by karith [r, (abs_le.mp h).2]⟩

namespace Receipt
variable {f : Fee} {B : Bay K} {S : Shaft} {s : K} {k : ℝ} (h : Receipt f B S s k)
include h

lemma gram_det : (S.G s).det ∈ Icc 26 28 := by
  apply within (y := 27) (d := 1) _ (by norm_num) (by norm_num)
  rw [← baseGram_det₀]
  pay h [h.gram]

/-- We do not use closeness to launch values of the central Gram.
We squeeze its determinant using the full Jacobian estimate. -/
lemma central_det : (S.C s).det ∈ Icc 26 28 := by
  have d := h.ready.volume.det
  rw [h.j0, one_pow, one_mul, h.tail_swap, det_swap, neg_one_sq, mul_one] at d
  rw [← neg_eq_iff_eq_neg.mpr d]
  apply within (y := -(-1 * 27)) (d := 1) _ (by norm_num) (by norm_num)
  pay h [h.det, h.jac_sq]

omit h in
lemma gram_first (m x y) : (Geod.gram m x y : Mat2 K) 0 0 = bil m x x := rfl

lemma central_entry : S.C s 0 0 ∈ Icc 8 10 := by
  have t : S.C s 0 0 = S.G s 0 0 :=
    (gram_first _ _ (S.N s).1).trans (gram_first _ _ (S.V s).1).symm
  rw [t]
  apply within (y := 9) (d := 1) _ (by norm_num) (by norm_num)
  exact entry_bound (h.gram.trans (by pay h)) 0 0

lemma gradient : ExactPrice (-2 * f.β) (bil (S.g s)⁻¹ (S.grad s) (S.grad s)) := by
  rw [h.ready.volume.norm h.jac.ne_zero, h.tv]
  zprice +sign [h.cost, h.central_det.1, h.central_det.2, h.central_entry.1, h.central_entry.2]

lemma ratio_sq : (S.b s) ^ 2 ∈ Icc 0.5 2 := by
  have e := congrArg Matrix.det (h.ready.law h.jac.ne_zero).gram
  have d : (S.change s).det = S.b s := by simp [Shaft.change, Matrix.det_fin_two]
  rw [← mix, det_mix, d] at e
  have r : 0 < (S.C s).det := by karith [h.central_det.1]
  constructor
  · apply le_of_mul_le_mul_right _ r
    rw [← e]
    karith [h.gram_det.1, h.central_det.2]
  · apply le_of_mul_le_mul_right _ r
    rw [← e]
    karith [h.gram_det.2, h.central_det.1]

lemma ratio_nonzero : S.b s ≠ 0 := by
  have a := h.ratio_sq.1
  intro e
  rw [e] at a; norm_num at a

lemma ratio_range (path : ∀ u ∈ uIcc 0 s, Receipt f B S u k) : S.b s ∈ Icc 0.1 10 := by
  have lifts : LiftsOn S.b (uIcc 0 s) :=
    (h.ready.solves (fun u hu => (path u hu).jac.ne_zero)).lifts.apply 1
  have nn : 0 ≤ S.b s := by
    by_contra! neg
    have a : 0 ∈ uIcc (S.b 0) (S.b s) := by
      rw [h.ready.initial.b_zero]
      exact ⟨min_le_of_right_le neg.le, le_max_of_le_left zero_le_one⟩
    obtain ⟨u, hu, e⟩ := intermediate_valueZ lifts a
    exact (path u hu).ratio_nonzero e
  exact ⟨le_of_sq_le_sq ((by norm_num : (0.1 : K) ^ 2 ≤ 0.5).trans h.ratio_sq.1) nn,
    le_of_sq_le_sq (h.ratio_sq.2.trans (by norm_num)) (by norm_num)⟩

omit h in
lemma price_inv {m : Mat2 K} (p : Price 0 m) (d : ExactPrice 0 m.det) : Price 0 m⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  zprice [p, d]

lemma gram_price : Price 0 (S.G s) := by
  have p : size (S.G s) ≤ 10 ^ 12 := by pay h [h.gram]
  exact Cart.price_size.mp (Price.of_le (by zprice []) (Cart.size_nonneg _) p)

lemma gram_inv_price : Price 0 (S.G s)⁻¹ :=
  price_inv h.gram_price (by zprice +sign [h.gram_det.1, h.gram_det.2])

lemma gram_inv_bound :
    size ((S.G s)⁻¹ - !![1 / 9, 0; 0, 1 / 3]) ≤ 0.01 := by
  refine size_model baseGram₀⁻¹ ?_ ?_
  · have d : 27 ≤ baseGram₀.det := baseGram_det₀.ge
    rw [Matrix.inv_def, Matrix.inv_def]
    simp only [Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
    pay h [h.gram_det.1, d, h.gram]
  · rw [Matrix.inv_def, Matrix.adjugate_fin_two, baseGram_det₀, Ring.inverse_eq_inv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [baseGram₀]

lemma gap_price :
    ExactPrice 0 (S.gap ⬝ᵥ ((S.G s)⁻¹ *ᵥ S.gap)) := by
  have a : Price 0 S.gap := by rw [Shaft.gap]; zprice [h.twist, h.kappa]
  have d := coercive (by norm_num) (by norm_num) h.gram_inv_bound S.gap 0
  have e : ExactPrice 0 (S.gap 0) := h.twist
  zprice +sign [d, e, a, h.gram_inv_price]

lemma mismatch_price : ExactPrice 0 (bil (S.g s) (S.M s) (S.M s)) := by
  rw [h.ready.separation h.jac.ne_zero h.ratio_nonzero]
  zprice +sign [h.ratio_sq.1, h.ratio_sq.2, h.gap_price]

omit h in
lemma fixed_prices :
    Price 0 (matQ : Mat2 K) ∧ Price 0 (matP : Mat2 K) ∧ Price 0 (swap : Mat2 K)⁻¹ := by
  have a : ExactPrice 0 (swap : Mat2 K).det := by rw [det_swap]; zprice []
  have b : Price 0 (swap : Mat2 K) := by unfold swap; zprice []
  have m : Price 0 (swap * Pole.axes : Mat2 K)⁻¹ := by
    apply price_inv
    · unfold Pole.axes; zprice [b]
    rw [Matrix.det_mul, det_axes]; zprice [a]
  refine ⟨?_, ?_, price_inv b a⟩
  · rw [matQ, Chirp.q, mix]
    zprice [m]
  · rw [matP, Chirp.p, mix]
    zprice [m]

lemma gamma_price : Price 0 (S.gamma s) ∧ Price 0 (S.gamma s)⁻¹ := by
  have p : Price 0 (S.gamma s) := by
    rw [Shaft.gamma, mix, h.tail_swap]
    zprice [fixed_prices, h.gram_price]
  refine ⟨p, price_inv p ?_⟩
  rw [Shaft.gamma, h.tail_swap, det_mix, Matrix.det_nonsing_inv, det_swap, Ring.inverse_eq_inv]
  zprice +sign [h.gram_det.1, h.gram_det.2]

lemma d_price : Price 0 (mix S.lo⁻¹ (difZ S.G s 1)) := by
  have p : size (pulse B S s) ≤ 10 ^ 12 := by pay h [h.pulse_err]
  have k : Price 0 (pulse B S s) :=
    Cart.price_size.mp (Price.of_le (by zprice []) (Cart.size_nonneg _) p)
  have e2 : ExactPrice 0 (B.e ^ 2) := by rw [h.ee]; exact h.grain
  rw [mix, h.tail_swap, show difZ S.G s 1 = B.e⁻¹ • pulse B S s from
    (inv_smul_smul₀ h.e.ne' _).symm]
  zprice [fixed_prices, k, e2]

local notation "H" => (Pole.axes : Mat2 K)
attribute [dime_expand] Pole.axes

lemma fdet : (S.F H s).det ∈ Icc 26 28 := by
  rw [Shaft.F, det_mix, det_axes, one_pow, one_mul]
  exact h.gram_det

omit h in
lemma f₀ : mix H baseGram₀ = !![12, 3; 3, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mix, Matrix.mul_apply, baseGram₀, Pole.axes]

lemma ferr : size (S.F H s - !![12, 3; 3, 3]) ≤ 1 := by
  rw [← f₀, Shaft.F]
  pay h [h.gram]

lemma diag : S.F H s 0 0 ∈ Icc 11 13 :=
  within (y := 12) (entry_bound h.ferr 0 0) (by norm_num) (by norm_num)

lemma tilt_range : S.tilt H 1 s ∈ Icc (-1) 1 := by
  have e : |S.F H s 0 1 - 3| ≤ 1 := entry_bound h.ferr 0 1
  have d := h.diag.1
  have p : 0 < S.F H s 0 0 := by karith [d]
  rw [Shaft.tilt, one_mul, Chirp.shear, mem_Icc, le_div_iff₀ p, div_le_iff₀ p]
  exact ⟨by karith [d, (abs_le.mp e).1], by karith [d, (abs_le.mp e).2]⟩

lemma charge : ExactPrice 0 (S.charge H 1 s) := by
  rw [Shaft.charge]
  zprice +sign [h.diag.1, h.diag.2, h.fdet.1, h.fdet.2]

omit h in
lemma scale_num (g A v : Mat2 K) (a : K) :
    Chirp.numerator g (mix A (a • v)) = a * Chirp.numerator g (mix A v) := by
  rw [mix, Matrix.mul_smul, Matrix.smul_mul, ← mix]
  simp only [Chirp.numerator, Matrix.smul_apply, smul_eq_mul]
  ring

omit h in
lemma rate_ref :
    Chirp.numerator (mix H baseGram₀) (mix H pulse₀) /
      (mix H baseGram₀) 0 0 ^ 2 = 1 / 16 := by
  rw [f₀]
  norm_num [Chirp.numerator, mix, Matrix.mul_apply, Pole.axes, pulse₀]

lemma rate_err : |B.e * S.rate H 1 s - 1 / 16| ≤ 0.01 := by
  rw [← rate_ref, Shaft.rate, one_mul, ← mul_div_assoc, ← scale_num, ← pulse]
  have x := h.diag.1
  rw [Shaft.F] at x ⊢
  have y : 12 ≤ (mix H baseGram₀) 0 0 := by rw [f₀]; exact le_rfl
  unfold Chirp.numerator
  pay h [x, y, h.gram, h.pulse_err]

lemma rate_range : S.rate H 1 s ∈ Icc 1 (1 / B.p) := by
  have a : B.e ≤ 0.01 := by pay h
  have d : 1 ≤ B.e * (1 / B.p) := by pay h
  obtain ⟨x, y⟩ := abs_le.mp h.rate_err
  constructor
  · apply le_of_mul_le_mul_right _ h.e
    karith [a, x]
  · apply le_of_mul_le_mul_right _ h.e
    karith [d, y]

lemma rate : ExactPrice 0 (S.rate H 1 s) := by
  zprice +sign [h.rate_range.1, h.rate_range.2, h.grain]

lemma gain : ExactPrice 0 (S.gain H 1 1 s) := by
  rw [Shaft.gain]
  zprice [h.charge, h.rate]

variable (path : ∀ u ∈ uIcc 0 s, Receipt f B S u k)
  {o : Lens.Shot K} (q : o.q S.ℓ = matQ) (p : o.p S.ℓ = matP)
include q p

lemma focus_setup : S.Setup H 1 1 o s := by
  refine ⟨?_, ?_, one_pos, ?_, ?_⟩
  · rw [h.tail_swap]; exact q
  · rw [h.tail_swap]; exact p
  · exact lt_of_lt_of_le (by norm_num) h.fdet.1
  · exact lt_of_lt_of_le (by norm_num) h.diag.1

include path

lemma focus_label {r : Stave.Gear} {m : ℝ} (v : r.Valid) (nn : 0 ≤ m)
    (port : o.port ≤ 0.0000001) : S.Label H 1 1 m r o s := by
  have mi := neg_nonpos.mpr (le_min v.η_nonneg nn)
  obtain ⟨l, t⟩ := h.ratio_range path
  refine ⟨h.focus_setup q p, h.jac.low.mono nn, ?_, ?_, ?_,
    h.gamma_price.1.mono mi, h.gamma_price.2.mono mi, ?_, ?_, h.charge.low.mono nn,
    h.tilt_range, one_pos.trans_le h.rate_range.1, h.rate.low.mono nn,
    h.gain.price, h.gain.low.mono v.cost_nonneg⟩
  · rw [h.j0]; zprice [nn]
  · karith [l, port]
  · have e : 0 ≤ S.b s := by karith [l]
    karith [t, mul_le_mul_of_nonneg_right port e]
  · rw [q]; exact fixed_prices.1.mono (neg_nonpos.mpr nn)
  · rw [p]; exact fixed_prices.2.1.mono (neg_nonpos.mpr nn)

omit path q p in
lemma separation (t : Token k o S.d S.f (S.ℓ, s)) :
    ExactPrice 0 (o.separation (S.ℓ, s)) := by
  have e : o.chart.pos (S.ℓ, s) = S.d.Z (S.ℓ, s) := by
    obtain ⟨_, j⟩ := t.pos; exact j mem_disc_self
  rw [Lens.Shot.separation, t.facts.mismatch, t.g, e]
  change ExactPrice 0 (bil (S.g s) (S.M s) (S.M s) / 2)
  zprice [h.mismatch_price]

lemma calibrated (t : Token k o S.d S.f (S.ℓ, s)) : Calibrated B.p o (S.ℓ, s) := by
  have m : S.Marked k o s := ⟨t, h.ready.basis⟩
  have j := m.gram
  have d := m.formulas (h.focus_setup q p)
  constructor
  · exact fun v nn port => m.center (h.focus_label path q p v nn port)
  · rw [j.gamma]; exact h.gamma_price.1
  · rw [j.gamma]; exact h.gamma_price.2
  · rw [j.rate]; exact h.d_price
  · rw [t.facts.ratio h.jac.ne_zero]; exact h.ratio_range path
  · rw [d.charge]; exact h.charge
  · rw [d.rate]; exact h.rate
  · rw [d.rate]; exact h.rate_range
  · exact h.separation t

end Receipt

/-! ## Completing the contract -/

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

lemma fires : Fires (fan B g c) f.β w b (B.param gloss b) := by
  have s : (fan B g c).guide.target (B.param gloss b) = initialSocket B g c (fireLabel b) :=
    h.target hb.clear
  refine ⟨h.endpoint_ready hb, h.fringe_ready _, ?_, ?_, ?_, h.jac hb, h.north_final hb,
    (h.z_tip hb).hol, h.orbit_price hb, h.orbit_bound hb, h.line_ok hb, h.direction_ok hb,
    ?_, h.extras_size hb, (h.extras_cost hb).dif, (h.receipt hb).gradient, ?_⟩
  · rw [h.param hb]; exact h.safe hb.clear (h.short hb)
  · rw [s, h.socket_b hb.wide]; zprice []
  · rw [s, h.socket_delta hb.wide]; zprice []
  · rw [h.param hb]; exact h.time hb.clear (h.short hb)
  · exact fun _ t q p => (h.receipt hb).calibrated (fun _ => h.receipts hb) q p t

omit hb in
lemma good : Good (fan B g c) c f.β w :=
  ⟨fun k => h.fires (.of_cabin k), h.tangent⟩

end Gate

end

open Ultra ZoomCalc

/-- Firebox for the kinetic core of polar fans. -/
@[instance_reducible] def makeLode [GenericTheory] [ArcTheory] [ElemTheory] [KerrK.Theory]
    [IntegrationTheory] [TransferTheory] [FilterTheory]
    [Geod.Theory] [Geod.RoundTheory] [Geod.ScreenTheory] [Geod.LensTheory] : Lode :=
  reduce engine fun _ _ a => a.finish Gate.good fun p _ k => p.drift (.of_cabin k)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.Lode.makeLode

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
