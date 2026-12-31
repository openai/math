module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode.Socket

/-!
# Short-time error estimates for polar fans

Here we record the needed cost bounds on the errors of the round
model in our chord parametrization. We will use the version with
unrotated (fixed) angular coordinates. We need not only a first
variation but a mixed derivative (also varying chord length).

* `Slices`, `Mixed`, `Along`: mixed bounds and the change of elapsed time.
* `report` and `report₃`: actual position and velocity in
  scaled coordinates, expressed using fixed-coordinate model errors.
* `report₀`: model approximation, which in turn is well
  approximated by the line in the scaled coordinates.
* `datum` and `payload`: working at phase-space level; trajectory
  sensitivity (including drift).
* `jac_volume`, `jac_sq`: control of the actual Jacobian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Dime KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix
open DSL Geod Filter Set ZoomCalc.BigZ
set_option linter.unusedSectionVars false -- uniform contract hypotheses internally

open Ext.Round Geod.Round AxK

variable [Zoom] [GenericTheory] [ArcTheory] [ElemTheory] [KerrK.Theory] [IntegrationTheory] [Geod.Theory]

attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart

/-! ## Trigonometric remainders -/

section
variable {a : K}

lemma expOK (h : |a| < 1) : ExpOK a :=
  (ExpOK.real 1).of_le (by rw [map_one]; exact (le_abs_self a).trans h.le)

lemma sin_remainder (h : |a| < 1) : |a.sin - a| ≤ a ^ 2 := by
  have t := Reads.rep a
  refine (t.sin.sub t).abs.le (t.pow 2) ((t.abs.ev_lt .one h).mono ?_)
  intro i hi
  have s (x : ℝ) (hx : |x| ≤ 1) : |x.sin - x| ≤ x ^ 2 := by
    have k := Complex.norm_exp_sub_one_sub_id_le (x := (x : ℂ) * Complex.I)
      (by simpa [norm_mul] using hx)
    simpa using (Complex.abs_im_le_norm _).trans k
  exact s _ hi.le

lemma exp_remainder (h : |a| < 1) : |a.exp - 1 - a| ≤ a ^ 2 := by
  have t := Reads.rep a
  exact (((t.exp (expOK h)).sub .one).sub t).abs.le (t.pow 2)
    ((t.abs.ev_lt .one h).mono fun e => Real.abs_exp_sub_one_sub_id_le e.le)

lemma cosh_remainder (h : |a| < 1) : |cosh a - 1| ≤ a ^ 2 := by
  obtain ⟨p, q⟩ := abs_le.mp (exp_remainder h)
  obtain ⟨t, u⟩ := abs_le.mp (exp_remainder (a := -a) (by rwa [abs_neg]))
  rw [cosh, abs_le]
  exact ⟨by karith [p, t], by karith [q, u]⟩

lemma cosh_bound (h : |a| < 1) : |cosh a| ≤ 2 := by
  have k := abs_le.mp (cosh_remainder h)
  have r : a ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg a) h.le 2
  exact abs_le.mpr ⟨by karith [k.1, r], by karith [k.2, r]⟩

lemma sinh_bound (h : |a| < 1) : |sinh a| ≤ 2 * |a| := by
  obtain ⟨p, q⟩ := abs_le.mp (exp_remainder h)
  obtain ⟨t, u⟩ := abs_le.mp (exp_remainder (a := -a) (by rwa [abs_neg]))
  have r : a ^ 2 ≤ |a| := by
    simpa only [← sq, sq_abs] using mul_le_of_le_one_right (abs_nonneg a) h.le
  rw [sinh, abs_le]
  exact ⟨by karith [p, u, r, neg_le_abs a], by karith [q, t, r, le_abs_self a]⟩

lemma cosh_sub {b : K} (d : |a - b| < 1) (k : |b| < 1) :
    cosh a - cosh b = (cosh (a - b) - 1) * cosh b + sinh (a - b) * sinh b := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + b := ⟨a - b, by ring⟩
  rw [add_sub_cancel_right] at d ⊢
  unfold cosh sinh
  rw [K.exp_add (expOK d) (expOK k), neg_add, K.exp_add
    (expOK (by rwa [abs_neg])) (expOK (by rwa [abs_neg]))]
  ring

end

section
variable {X : Type} [Pouch X] {x v : X} {f g : X → K} {a p q : K}

lemma tip_exp (h : Tip x v f a) (k : ExpOK (f x)) :
    Tip x v (fun y => K.exp (f y)) ((f x).exp * a) :=
  h.thenTip (g := K.exp) ⟨⟨_, hol_exp k⟩, hasDifZ_exp k _⟩

lemma tip_cosh (h : Tip x v f a) (k : |f x| < 1) :
    Tip x v (fun y => cosh (f y)) (sinh (f x) * a) := by
  refine (((tip_exp h (expOK k)).add (tip_exp h.neg (expOK (by rwa [abs_neg])))).divConst _).set ?_
  rw [sinh]
  ring

lemma tip_sinh (h : Tip x v f a) (k : |f x| < 1) :
    Tip x v (fun y => sinh (f y)) (cosh (f x) * a) := by
  refine (((tip_exp h (expOK k)).sub (tip_exp h.neg (expOK (by rwa [abs_neg])))).divConst _).set ?_
  rw [cosh]
  ring

namespace Cost

lemma cosh_quad (h : Cost x f p) (k : p < 1) :
    Cost x (fun y => cosh (f y) - 1) (3 * p ^ 2) := by
  have t := h.abs.trans_lt k
  refine ⟨(tip_cosh (Tip.ofHol h.hol 0) t).hol.sub (.const _), fun v hv => ?_⟩
  rw [((tip_cosh (Tip.ofHol h.hol v) t).subConst _).val, Cart.size_k, Cart.size_k, abs_mul]
  have r := h.dif v hv
  rw [Cart.size_k] at r
  have z : (f x) ^ 2 ≤ p ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h.abs 2
  have s : |sinh (f x)| ≤ 2 * p := by karith [sinh_bound t, h.abs]
  karith [cosh_remainder t, z, mul_le_mul s r (abs_nonneg _) ((abs_nonneg _).trans s)]

lemma sinh_lin (h : Cost x f p) (k : p < 1) :
    Cost x (fun y => sinh (f y)) (4 * p) := by
  have t := h.abs.trans_lt k
  refine ⟨(tip_sinh (Tip.ofHol h.hol 0) t).hol, fun v hv => ?_⟩
  rw [(tip_sinh (Tip.ofHol h.hol v) t).val, Cart.size_k, Cart.size_k, abs_mul]
  have r := h.dif v hv
  rw [Cart.size_k] at r
  karith [sinh_bound t, h.abs, mul_le_mul (cosh_bound t) r (abs_nonneg _) (by norm_num)]

lemma cosh_diff (h : Cost x (fun y => f y - g y) p) (d : Cost x g q) (k : p < 1) (l : q < 1) :
    Cost x (fun y => cosh (f y) - cosh (g y))
      (3 * p ^ 2 * (3 * q ^ 2 + 1) + (4 * p) * (4 * q)) := by
  have a := (h.cosh_quad k).mul ((d.cosh_quad l).add
    (.const (show size (1 : K) ≤ 1 by rw [Cart.size_k, abs_one])))
  refine (a.add ((h.sinh_lin k).mul (d.sinh_lin l))).congr ?_
  filter_upwards [Wide.near_lt h.hol (h.abs.trans_lt k), Wide.near_lt d.hol (d.abs.trans_lt l)]
    with y u v
  rw [cosh_sub u v, sub_add_cancel]

lemma sin_sub_id (h : Cost x f p) (k : p < 1) :
    Cost x (fun y => K.sin (f y) - f y) (2 * p ^ 2) := by
  refine ⟨h.sin.hol.sub h.hol, fun v hv => ?_⟩
  have t := Tip.ofHol h.hol v
  rw [(t.sin.sub t).val, Cart.size_k, Cart.size_k, ← sub_one_mul, abs_mul]
  have z : (f x) ^ 2 ≤ p ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h.abs 2
  have r := h.dif v hv
  rw [Cart.size_k] at r
  have s : |K.cos (f x) - 1| ≤ p := le_trans (by simpa using K.abs_cos_sub_cos_le (f x) 0) h.abs
  karith [sin_remainder (h.abs.trans_lt k), z, mul_le_mul s r (abs_nonneg _) h.nonneg]

end Cost
end

/-! ## Slices of families -/

section
variable {X Y : Type} [Pouch X] [Pouch Y] {x : X} {t : K}

/-- Time differentiation. -/
def dtOnly (f : X → K → Y) (x : X) (t : K) : Y := difZ (f x) t 1

/-- Variation in data. -/
def dxOnly (f : X → K → Y) (x v : X) (t : K) : Y :=
  difZ (fun z => f z t) x v

namespace Slices
variable {f : X → K → Y} (h : HolAt (Function.uncurry f) (x, t))
include h

lemma dt_eq :
    dtOnly f x t = difZ (Function.uncurry f) (x, t) (0, 1) :=
  (((Tip.const x).pair (Tip.id t 1)).through h).val

lemma dx_eq (v : X) :
    dxOnly f x v t = difZ (Function.uncurry f) (x, t) (v, 0) :=
  (((Tip.id x v).pair (Tip.const t)).through h).val

lemma dt_germ :
    (fun y => difZ (Function.uncurry f) y (0, 1)) =ᶠ[nhdsZ (x, t)]
    Function.uncurry (dtOnly f) :=
  h.eventually.mono fun _ k => (dt_eq k).symm

lemma dx_germ (v : X) :
    (fun y => difZ (Function.uncurry f) y (v, 0)) =ᶠ[nhdsZ (x, t)]
    Function.uncurry (fun x => dxOnly f x v) :=
  h.eventually.mono fun _ k => (dx_eq k v).symm

lemma hol_dt : HolAt (Function.uncurry (dtOnly f)) (x, t) :=
  (h.holAt_difZ_const _).congr (dt_germ h)

lemma hol_dx (v : X) : HolAt (Function.uncurry (fun x => dxOnly f x v)) (x, t) :=
  (h.holAt_difZ_const _).congr (dx_germ h v)

lemma comm (v : X) :
    dxOnly (dtOnly f) x v t = difZ (dxOnly f x v) t 1 :=
  (dx_eq (hol_dt h) v).trans <| (difZ_congr (dt_germ h).symm _).trans <|
    (h.difZ_comm _ _).trans <| (difZ_congr (dx_germ h v) _).trans <|
      (dt_eq (hol_dx h v)).symm

lemma joint (v : X) (s : K) :
    difZ (Function.uncurry f) (x, t) (v, s) =
      dxOnly f x v t + s • dtOnly f x t := by
  rw [dt_eq h, dx_eq h, ← h.difZ_dir_smul, ← h.difZ_dir_add]
  simp

end Slices
end

/-- Mixed budget for an error, at the seed of an input and with
controlled variations (from that input). -/
structure Mixed {X Y Z : Type} [Pouch X] [Pouch Y] [Pouch Z]
    (x : X) (g : X → Z) (t : K) (u : Z → K → Y) (p q : K) : Prop where
  hol : HolAt (Function.uncurry u) (g x, t)
  c1 : C1 (u (g x)) t p
  sec : size (Round.sec (u (g x)) t) ≤ p
  variation (v : X) : size v ≤ 1 → C1 (dxOnly u (g x) (difZ g x v)) t q

namespace Mixed
variable {X Y Z : Type} [Pouch X] [Pouch Y] [Pouch Z]
  {x : X} {g : X → Z} {p q : K}

private lemma pull_aux {u : Z → K → Y} {T : X → K}
    (hg : HolAt g x) (k : Cost x T 1)
    (h : HolAt (Function.uncurry u) (g x, T x))
    (c : C1 (u (g x)) (T x) p)
    (d : ∀ v, size v ≤ 1 → size (dxOnly u (g x) (difZ g x v) (T x)) ≤ q) :
    Cost x (fun y => u (g y) (T y)) (p + (q + p)) := by
  change Cost x (fun y => Function.uncurry u (g y, T y)) _
  refine ⟨h.comp (f := fun y => (g y, T y)) (hg.pair k.hol), fun v hv => add_le_add c.1 ?_⟩
  have t := (((Tip.ofHol hg v).pair (Tip.ofHol k.hol v)).through h).val
  rw [t, Slices.joint h]
  refine (Cart.size_add_le ..).trans (add_le_add (d v hv) ?_)
  rw [Cart.size_smul, ← Cart.size_k]
  exact (mul_le_of_le_one_left (Cart.size_nonneg _) (k.dif v hv)).trans c.2

lemma pull {u : Z → K → Y} {T : X → K}
    (h : Mixed x g (T x) u p q) (hg : HolAt g x) (k : Cost x T 1) :
    Cost x (fun y => u (g y) (T y)) (p + (q + p)) ∧
    Cost x (fun y => dtOnly u (g y) (T y)) (p + (q + p)) := by
  refine ⟨pull_aux hg k h.hol h.c1 (fun v hv => (h.variation v hv).1),
    pull_aux hg k (Slices.hol_dt h.hol) ⟨h.c1.2, h.sec⟩ (fun v hv => ?_)⟩
  rw [Slices.comm h.hol]
  exact (h.variation v hv).2

end Mixed

def clockError (g : Background K) (z : Phase K) (t : K) := tau g z t - t

lemma sec_shift {f : K → K} {t} (h : HolAt f t) :
    Round.sec (fun u => f u - u) t = Round.sec f t := by
  refine (((Tip.ofHol (h.holAt_difZ_const 1) 1).subConst 1).congr ?_).val
  exact h.eventually.mono fun _ k => ((Tip.ofHol k 1).sub (Tip.id ..)).val.symm

lemma var_shift {g : Background K} {z : Phase K} {t}
    (h : HolAt (Function.uncurry (tau g)) (z, t)) (v : Phase K) :
    var (tau g) z v =ᶠ[nhdsZ t] var (clockError g) z v := by
  have near := ((HolAt.const z).pair (x := t) HolAt.id).contAtZ.tendsto.eventually h.eventually
  filter_upwards [near] with u k
  have a := ((Tip.id z v).pair (Tip.const u)).through k
  exact a.val.trans (a.subConst u).val.symm

lemma c1_congr {Y : Type} [Pouch Y] {f g : K → Y} {t p}
    (h : C1 f t p) (e : f =ᶠ[nhdsZ t] g) : C1 g t p := by
  have eq : f t = g t := by
    obtain ⟨_, a⟩ := e
    exact a mem_disc_self
  rw [C1, ← difZ_congr e, ← eq]
  exact h

lemma via_fst {X Y Z : Type} [Pouch X] [Pouch Y] [Pouch Z] {f : X → Z} {x}
    (h : HolAt f x) (y : Y) : HolAt (fun p => f p.1) (x, y) :=
  h.comp HolAt.id.fst

/-- Joint regularity at the seed and short time. -/
structure ErrorHol (B : Bay K) (g : Background K) (z : Phase K) (t : K) : Prop where
  clock : HolAt (Function.uncurry (tau g)) (z, t)
  radius : HolAt (Function.uncurry (errFixedR B.s g)) (z, t)
  angle : HolAt (Function.uncurry (errFixedN g)) (z, t)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl
variable {t : K} (ht : Short t)
include ht

lemma end_rad_pos : 0 < srad (flown B g c l t).1 := by
  karith [(abs_le.mp (h.end_frame hl ht).band).1]

lemma errors_hol : ErrorHol B g (seed B g c l) t := by
  have a := (h.reading hl ht).wide.fst
  have z := Tip.ofHol (HolAt.id.snd (x := (seed B g c l, t))) 0
  have p := via_fst (h.hol_pitch hl) t
  have p₀ := h.seed_rad_pos hl
  have p₁ := h.end_rad_pos hl ht
  have v := (h.seed_frame hl).hol.2.1
  have sm : |t| < 1 := ht.trans_lt (by norm_num)
  refine ⟨(hol_T a).sub (hol_T HolAt.id.fst.fst), ?_, ?_⟩
  · exact (hol_R a p₁ _).sub
      ((p.add (((via_fst (hol_R HolAt.id.fst p₀ _) t).sub p).mul (tip_cosh z sm).hol)).add
        ((via_fst v t).mul (tip_sinh z sm).hol))
  · unfold Function.uncurry
    simp only [errFixedN, trialN, n_zero]
    exact (hol_dir a p₁).sub ((z.cos.hol.smul (hol_dir HolAt.id.fst.fst p₀)).add
      (z.sin.hol.smul (via_fst (h.hol_front hl) t)))

lemma mixed :
    Mixed l (seed B g c) t (clockError g) (f.U * B.s) (f.U * B.s * f.C ^ 500) ∧
    Mixed l (seed B g c) t (errFixedR B.s g) (f.U * B.s) (f.U * B.s * f.C ^ 500) ∧
    Mixed l (seed B g c) t (errFixedN g) (f.U * B.s) (f.U * B.s * f.C ^ 500) := by
  have r := h.reading hl ht
  have k := h.polar_run hl ht
  obtain ⟨a, u, j⟩ := h.errors_hol hl ht
  have resp {v} (hv : size v ≤ 1) := h.service.respond (h.seed_run hl) ht.bound (h.varies hl hv)
  have size_bound := (h.seed_offset hl).unoffset.2
  obtain ⟨r₀, n₀⟩ := r.fixed k
  obtain ⟨r₂, n₂⟩ := r.fixed2 k
  refine ⟨⟨a.sub HolAt.id.snd, r.tau_err, ?_, fun v hv => ?_⟩,
    ⟨u, r₀, by rwa [Cart.size_k], fun v hv => ((resp hv).fixed k (size_bound v hv)).1⟩,
    ⟨j, n₀, n₂, fun v hv => ((resp hv).fixed k (size_bound v hv)).2⟩⟩
  · unfold clockError
    rw [sec_shift, Cart.size_k]
    · exact (r.polar k).2.2.1
    exact a.comp ((HolAt.const _).pair HolAt.id)
  · exact c1_congr ((resp hv).polar k (size_bound v hv)).1 (var_shift a _)

end Gate

/-! ## Normalized chord parameter -/

@[dime_expand] def last : V4 K := ![0, 0, 0, 1]

lemma fire_last : fireLabel last = 0 := ext3 rfl rfl rfl

lemma size_fire {v : V4 K} (h : size v ≤ 1) : size (fireLabel v) ≤ 1 :=
  size_pi_le zero_le_one fun i => by
    fin_cases i
    · exact (size_apply_le v 0).trans h
    · exact (size_apply_le v 1).trans h
    · exact (size_apply_le v 2).trans h

section
variable {Y Z : Type} [Pouch Y] [Pouch Z] {b : V4 K} {p q : K}

lemma tip_fire_last {f : Launch K → Y} (h : HolAt f (fireLabel b)) :
    Tip b last (fun x => f (fireLabel x)) 0 := by
  refine ((Tip.id b last).fire.through h).set ?_
  rw [fire_last, difZ_dir_zero]

lemma Cost.fire {f : Launch K → Y} (h : Cost (fireLabel b) f p) :
    Cost b (fun x => f (fireLabel x)) p := by
  refine ⟨((Tip.id b 0).fire.through h.hol).hol, fun v hv => ?_⟩
  rw [((Tip.id b v).fire.through h.hol).val]
  exact h.2 _ (size_fire hv)

lemma Mixed.fire {g : Launch K → Z} {t} {u : Z → K → Y}
    (h : Mixed (fireLabel b) g t u p q) (k : HolAt g (fireLabel b)) :
    Mixed b (fun x => g (fireLabel x)) t u p q := by
  refine ⟨h.hol, h.c1, h.sec, fun v hv => ?_⟩
  rw [((Tip.id b v).fire.through k).val]
  exact h.variation _ (size_fire hv)

end

/-- With margin around cabin. -/
structure Deck (b : V4 K) : Prop where
  clear : Cleared (fireLabel b)
  length : |b 3| < 3

namespace Deck
variable {b : V4 K}

lemma of_cabin (h : b ∈ cabin) : Deck b :=
  ⟨.of_field h.1, h.2.trans_lt (by norm_num)⟩

variable (h : Deck b)
include h

lemma germ : ∀ᶠ x in nhdsZ b, Deck x := by
  filter_upwards [(Tip.id b 0).fire.hol.contAtZ.tendsto.eventually h.clear.germ,
    Wide.near_lt (HolAt.id.apply 3) h.length] with _ a k
  exact ⟨a, k⟩

lemma wide : Wide (fireLabel b) := h.clear.wide

lemma box :
    Cost b (fun x => x 1) 2 ∧ Cost b (fun x => x 2) 4 ∧ Cost b (fun x => x 3) 4 :=
  ⟨h.wide.coords.2.1.fire, h.wide.coords.2.2.fire,
    (Cost.coord h.length.le).mono (by norm_num)⟩

end Deck

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (b : V4 K)

/-- Elapsed time in round normalization per unit normalized chord length. -/
def step := lam B g c (fireLabel b) * (B.p * rt)
def duration := step B g c b * b 3
@[dime_expand] def arcLength := B.p * b 3
@[dime_expand] def duration₀ := sign B * arcLength B b

end

structure ClockCosts (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K) (b : V4 K) : Prop where
  length : Cost b (fun x => x 3) 4
  rate : Cost b (step B g c) (f.C ^ 10 * B.p)
  time : Cost b (duration B g c) (f.C ^ 11 * B.p)
  modelTime : Cost b (duration₀ B) (f.C ^ 11 * B.p)
  step_err : Cost b (fun x => step B g c x - sign B * B.p) (f.C ^ 1500 * B.s * B.p)
  time_err : Cost b (fun x => duration B g c x - duration₀ B x) (f.C ^ 1510 * B.s * B.p)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

lemma clock : ClockCosts f B g c b := by
  have e : Cost b (fun x => step B g c x - sign B * B.p) (f.C ^ 1500 * B.s * B.p) := by
    unfold step
    refine Cost.model (fun _ => lam₀ B * (B.p * rt)) ?_ (fun _ => ?_)
    · pay h [(h.lam_err hb.wide).fire, rt_cost]
    rw [lam₀]
    field_simp [rt_pos.ne']
  have t : Cost b (fun x => duration B g c x - duration₀ B x) (f.C ^ 1510 * B.s * B.p) := by
    simp only [duration, duration₀, arcLength, ← mul_assoc, ← sub_mul]
    pay h [e, hb.box]
  refine ⟨hb.box.2.2, ?_, ?_, ?_, e, t⟩
  all_goals pay h [e, t, hb.box]

lemma short : Short (duration B g c b) := by
  unfold Short
  pay h [h.clock hb]

lemma param :
    B.param gloss b =
    (B.label (fireLabel b), scaled B g c (fireLabel b) (duration B g c b)) := by
  change (_, B.p * rt * _) = _
  rw [scaled, duration, step, mul_assoc (lam B g c (fireLabel b)),
    mul_div_cancel_left₀ _ (h.lam_ne hb.wide)]

lemma tip_duration :
    Tip b last (duration B g c) (step B g c b) := by
  have hz := (h.lam_err hb.wide).unoffset.1
  refine (((tip_fire_last hz).mul (Tip.const (B.p * rt))).mul ((Tip.id b last).atIdx 3)).set ?_
  rw [zero_mul, mul_zero, add_zero, zero_mul, zero_add, show last 3 = 1 from rfl, mul_one, step]

end Gate

/-! ### Pulling back the model errors -/

section
variable {Y : Type} [Pouch Y]
variable (B : Bay K) (g : Background K) (c : Conduit K)
  (u : Phase K → K → Y) (b : V4 K)

def along := u (seed B g c (fireLabel b)) (duration B g c b)
def along₃ := step B g c b • dtOnly u (seed B g c (fireLabel b)) (duration B g c b)

end

structure Along {Y : Type} [Pouch Y] (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K)
    (b : V4 K) (u : Phase K → K → Y) : Prop where
  tip : Tip b last (along B g c u) (along₃ B g c u b)
  one : Cost b (along B g c u) (f.C ^ 550 * B.s)
  two : Cost b (along₃ B g c u) (f.C ^ 550 * B.s)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

/-- Pullback of the mixed bounds, now in all four normalized variables.
We can afford all the chain rule terms, including in taking
variations of the time derivative, because of control of two time
derivatives of the errors. -/
lemma along_of {Y : Type} [Pouch Y] {u : Phase K → K → Y}
    (k : Mixed (fireLabel b) (seed B g c) (duration B g c b) u (f.U * B.s) (f.U * B.s * f.C ^ 500)) :
    Along f B g c b u := by
  have z := h.seed_hol hb.wide
  have i := tip_fire_last z
  have t : Cost b (duration B g c) 1 := by pay h [h.clock hb]
  obtain ⟨m, d⟩ := (k.fire z).pull i.hol t
  constructor
  · refine ((i.pair (h.tip_duration hb)).through k.hol).set ?_
    rw [Slices.joint k.hol, dxOnly, difZ_dir_zero, zero_add, along₃]
  · unfold along
    pay h [m]
  · unfold along₃
    pay h [d, h.clock hb]

lemma along_clock : Along f B g c b (clockError g) :=
  h.along_of hb (h.mixed hb.wide (h.short hb)).1

lemma along_rad : Along f B g c b (errFixedR B.s g) :=
  h.along_of hb (h.mixed hb.wide (h.short hb)).2.1

lemma along_ang : Along f B g c b (errFixedN g) :=
  h.along_of hb (h.mixed hb.wide (h.short hb)).2.2

end Gate

/-! ## Fixed-coordinate comparison

We convert the round model formulas into explicit coordinates.
These are the clock and radial *increments* in unscaled time
and in the round variable R, and the angular vector in space.
Subscript 3 for the derivative in the normalized chord length.
The comparison increments (subscript 0) lead to `Bay.orbit`.
-/

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (b : V4 K)

@[dime_expand] def tick :=
  (sign B * K.sqrt 27) * (duration B g c b + along B g c (clockError g) b)
@[dime_expand] def tick₃ :=
  (sign B * K.sqrt 27) * (step B g c b + along₃ B g c (clockError g) b)

@[dime_expand] def tick₀ := (sign B * K.sqrt 27) * duration₀ B b

def liftRad :=
  (B.R (b 1) - Round.pitch 0 g (seed B g c (fireLabel b))) *
      (cosh (duration B g c b) - 1) +
  Round.V B.s g (seed B g c (fireLabel b)) * sinh (duration B g c b) +
  along B g c (errFixedR B.s g) b

@[dime_expand] def liftRad₃ :=
  (B.R (b 1) - Round.pitch 0 g (seed B g c (fireLabel b))) *
      (sinh (duration B g c b) * step B g c b) +
  Round.V B.s g (seed B g c (fireLabel b)) * (cosh (duration B g c b) * step B g c b) +
  along₃ B g c (errFixedR B.s g) b

@[dime_expand] def liftRad₀ :=
  (B.R (b 1) - sine B (fireLabel b)) * (cosh (duration₀ B b) - 1)

def globe :=
  K.cos (duration B g c b) • ksp (D₀ B gloss (fireLabel b)) +
    K.sin (duration B g c b) • front 0 g (seed B g c (fireLabel b)) +
    along B g c (errFixedN g) b

def globe₃ :=
  (-K.sin (duration B g c b) * step B g c b) • ksp (D₀ B gloss (fireLabel b)) +
    (K.cos (duration B g c b) * step B g c b) • front 0 g (seed B g c (fireLabel b)) +
    along₃ B g c (errFixedN g) b

@[dime_expand] def globe₀ :=
  K.cos (duration₀ B b) • ksp (D₀ B gloss (fireLabel b)) +
    K.sin (duration₀ B b) • front₀ B (fireLabel b)

@[dime_expand] def up (v : KV 3) := sign B * v 2
@[dime_expand] def horizontal (v : KV 3) : V2 K := ![v 0, sign B * v 1]

@[dime_expand] def high := up B (globe B g c b)
@[dime_expand] def high₃ := up B (globe₃ B g c b)
@[dime_expand] def high₀ := up B (globe₀ B b)

@[dime_expand] def horizon := horizontal B (globe B g c b)
@[dime_expand] def horizon₃ := horizontal B (globe₃ B g c b)
@[dime_expand] def horizon₀ := horizontal B (globe₀ B b)

@[dime_expand] def angle := B.p⁻¹ • ((high B g c b)⁻¹ • horizon B g c b)
@[dime_expand] def angle₃ :=
  B.p⁻¹ • ((-high₃ B g c b / high B g c b ^ 2) • horizon B g c b +
    (high B g c b)⁻¹ • horizon₃ B g c b)
@[dime_expand] def angle₀ := B.p⁻¹ • ((high₀ B b)⁻¹ • horizon₀ B b)

def report := put (b 0 + tick B g c b) (b 1 + liftRad B g c b / B.h) (angle B g c b)
def report₃ := put (tick₃ B g c b) (liftRad₃ B g c b / B.h) (angle₃ B g c b)
def report₀ := put (b 0 + tick₀ B b) (b 1 + liftRad₀ B b / B.h) (angle₀ B b)

end

/-- Budgets pulled to chord parameters. -/
structure Glide (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K) (b : V4 K) : Prop
    extends ClockCosts f B g c b where
  z : Cost b (fun x => x 1) 2
  j : Cost b (fun x => x 2) 4
  heading : Cost b (fun x => omega gloss (x 1)) (f.C ^ 30)
  sec : Cost b (fun x => secant B gloss (fireLabel x) - 1) (f.C ^ 30 * B.p ^ 2)
  sec_lo : 1 ≤ secant B gloss (fireLabel b)
  D : Cost b (fun x => D₀ B gloss (fireLabel x)) (f.C ^ 100)
  A : Cost b (fun x => A₀ B gloss (fireLabel x)) (f.C ^ 100)
  sine_bound : Cost b (fun x => sine B (fireLabel x)) (f.C ^ 10 * B.p)

  front_err : Cost b (fun x => front 0 g (seed B g c (fireLabel x)) - front₀ B (fireLabel x))
    (f.C ^ 2500 * B.s)
  pitch_err : Cost b (fun x => Round.pitch 0 g (seed B g c (fireLabel x)) - sine B (fireLabel x))
    (f.C ^ 2700 * B.s)
  v : Cost b (fun x => Round.V B.s g (seed B g c (fireLabel x))) B.s
  cosh₀ : Cost b (fun x => cosh (duration₀ B x) - 1) (f.C ^ 30 * B.p ^ 2)
  cosh_err : Cost b (fun x => cosh (duration B g c x) - cosh (duration₀ B x)) (f.C ^ 10 * B.s)
  sinh_bound : Cost b (fun x => sinh (duration B g c x)) (f.C ^ 20 * B.p)
  sin_base : Cost b (fun x => K.sin (duration₀ B x) - duration₀ B x) (f.C ^ 30 * B.p ^ 2)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

lemma glide : Glide f B g c b := by
  have a := h.axes hb.wide
  have s := h.clock hb
  have k : f.C ^ 11 * B.p < 1 := lt_of_le_of_lt (b := 0.1) (by pay h) (by norm_num)
  have d : f.C ^ 1510 * B.s * B.p < 1 := lt_of_le_of_lt (b := 0.1) (by pay h) (by norm_num)
  refine ⟨s, hb.box.1, hb.box.2.1, a.turn.fire, a.sec.fire, a.lo_sec, a.D.fire, a.A.fire, ?_,
    (h.front_err hb.wide).fire, (h.pitch_err hb.wide).fire, (h.v_cost hb.wide).fire,
    (s.modelTime.cosh_quad k).mono (by pay h),
    (s.time_err.cosh_diff s.modelTime d k).mono (by pay h),
    (s.time.sinh_lin k).mono (by pay h), (s.modelTime.sin_sub_id k).mono (by pay h)⟩
  pay h [a.j.fire, a.sec.fire, a.lo_sec]

end Gate

section
variable (B : Bay K)

lemma up_add (x y) : up B (x + y) = up B x + up B y := mul_add ..
lemma up_smul (a : K) (x) : up B (a • x) = a * up B x := mul_left_comm ..

lemma horizontal_add (x y) : horizontal B (x + y) = horizontal B x + horizontal B y :=
  ext2 rfl (mul_add ..)

lemma horizontal_smul (a : K) (x) : horizontal B (a • x) = a • horizontal B x :=
  ext2 rfl (mul_left_comm ..)

lemma up_seat (t z u) : up B (ksp (seat B t z u)) = u := by
  rw [seat_eq]
  change sign B * (sign B * u) = _
  rw [← mul_assoc, ← sq, sign_sq, one_mul]

lemma horizontal_seat (t z u) : horizontal B (ksp (seat B t z u)) = z := by
  rw [seat_eq]
  refine ext2 rfl ?_
  change sign B * (sign B * _) = _
  rw [← mul_assoc, ← sq, sign_sq, one_mul]

variable (b : V4 K)

lemma horizontal_A : horizontal B (ksp (A₀ B gloss (fireLabel b))) = omega gloss (b 1) :=
  horizontal_seat ..

lemma high₀_eq : high₀ B b = K.cos (duration₀ B b) * (1 / secant B gloss (fireLabel b)) := by
  rw [high₀, globe₀, up_add, up_smul, up_smul, front₀, up_smul, A₀, D₀, up_seat, up_seat]
  ring

lemma horizon₀_eq :
    horizon₀ B b = (high₀ B b * B.p) • (b 2 • J (omega gloss (b 1))) +
    (K.sin (duration₀ B b) * sign B) • omega gloss (b 1) := by
  rw [high₀_eq, horizon₀, globe₀, horizontal_add, horizontal_smul, horizontal_smul, front₀]
  rw [horizontal_smul, horizontal_A, D₀, horizontal_seat, impact,
    show fireLabel b 2 = b 2 from rfl, show fireLabel b 1 = b 1 from rfl]
  simp only [smul_smul]
  congr 2; ring

lemma angle₀_eq (p : 0 < B.p) (k : 0 < high₀ B b) :
    angle₀ B b = b 2 • J (omega gloss (b 1)) +
      ((K.sin (duration₀ B b) * sign B) / high₀ B b / B.p) • omega gloss (b 1) := by
  rw [angle₀, horizon₀_eq, smul_add, smul_add]
  simp only [smul_smul]
  congr 2
  · field_simp
  · ring

end

@[dime_expand] def chord (b : V4 K) :=
  b 2 • J (omega gloss (b 1)) + b 3 • omega gloss (b 1)

/-- Estimates for the comparison trajectory. -/
structure ModelCosts (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K) (b : V4 K) : Prop
    extends Glide f B g c b where
  ticking : Cost b (tick₀ B) (f.C ^ 20 * B.p)
  radial : Cost b (liftRad₀ B) (f.C ^ 40 * B.p ^ 2)
  top : Cost b (fun x => high₀ B x - 1) (f.C ^ 50 * B.p)
  lo : 0.9 ≤ high₀ B b
  side : Cost b (horizon₀ B) (f.C ^ 70 * B.p)
  chord_err : Cost b (fun x => angle₀ B x - chord x) (f.C ^ 120 * B.p)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

lemma top₀ :
    Cost b (fun x => high₀ B x - 1) (f.C ^ 50 * B.p) := by
  simp only [high₀_eq]
  refine Cost.model (fun _ => 1 * (1 / 1)) ?_ (by intro; norm_num)
  pay h [h.glide hb, (h.clock hb).modelTime.cos_sub_one]

lemma lo₀ : 0.9 ≤ high₀ B b :=
  margin (y := 1) (by pay h [h.top₀ hb]) (by norm_num)

lemma pos₀ : 0 < high₀ B b := lt_of_lt_of_le (by norm_num) (h.lo₀ hb)

lemma model : ModelCosts f B g c b := by
  have a := h.glide hb
  refine ⟨a, ?_, ?_, h.top₀ hb, h.lo₀ hb, ?_, ?_⟩
  · pay h [a, r27_cost]
  · pay h [a]
  · refine Cost.as_eq _ ?_ (horizon₀_eq B)
    pay h [a, h.top₀ hb]
  · refine Cost.as_germ (fun x =>
      ((K.sin (duration₀ B x) * sign B) / high₀ B x / B.p) • omega gloss (x 1) -
      ((duration₀ B x * sign B) / 1 / B.p) • omega gloss (x 1)) ?_ ?_
    · pay h [a, h.top₀ hb, h.lo₀ hb]
    filter_upwards [hb.germ] with x hx
    rw [angle₀_eq _ x h.p (h.pos₀ hx), chord, add_sub_add_left_eq_sub,
      duration₀, mul_right_comm (sign B), ← sq, sign_sq, one_mul, div_one,
      arcLength, mul_div_cancel_left₀ _ h.p.ne']

lemma tick_err : Cost b (fun x => tick B g c x - tick₀ B x) (f.C ^ 600 * B.s) := by
  unfold tick tick₀
  simp only [← mul_sub, add_sub_right_comm]
  pay h [h.clock hb, (h.along_clock hb).one, r27_cost]

lemma radial_err :
    Cost b (fun x => liftRad B g c x - liftRad₀ B x) (f.C ^ 600 * B.s) := by
  unfold liftRad liftRad₀
  simp only [add_sub_right_comm]
  pay h [h.glide hb, (h.along_rad hb).one]

lemma globe_err :
    Cost b (fun x => globe B g c x - globe₀ B x) (f.C ^ 600 * B.s) := by
  unfold globe globe₀
  simp only [add_sub_right_comm _ (along ..)]
  pay h [h.glide hb, (h.along_ang hb).one]

lemma globe₃_err :
    Cost b (fun x => globe₃ B g c x - B.p • ksp (A₀ B gloss (fireLabel x))) (f.C ^ 200 * B.p ^ 2) := by
  refine Cost.model (fun x => (1 * (sign B * B.p)) • front₀ B (fireLabel x)) ?_ ?_
  · unfold globe₃
    simp only [add_sub_right_comm _ (along₃ ..), add_sub_assoc]
    pay h [h.glide hb, (h.along_ang hb).two, (h.clock hb).time.cos_sub_one]
  intro x
  rw [one_mul, front₀, smul_smul, mul_right_comm, ← sq, sign_sq, one_mul]

lemma top_err : Cost b (fun x => high B g c x - high₀ B x) (f.C ^ 610 * B.s) := by
  unfold high high₀
  pay h [h.glide hb, h.globe_err hb]

lemma lo : 0.8 ≤ high B g c b := by
  refine margin ?_ (show 0.8 ≤ high₀ B b - _ by karith [h.lo₀ hb])
  pay h [h.top_err hb]

lemma high_pos : 0 < high B g c b := lt_of_lt_of_le (by norm_num) (h.lo hb)

lemma horizon_err :
    Cost b (fun x => horizon B g c x - horizon₀ B x) (f.C ^ 620 * B.s) := by
  unfold horizon horizon₀
  pay h [h.glide hb, h.globe_err hb]

lemma angle_err : Cost b (fun x => angle B g c x - angle₀ B x) (f.C ^ 650 * B.s / B.p) := by
  unfold angle angle₀
  pay h [h.model hb, h.top_err hb, h.lo hb, h.horizon_err hb]

lemma angle₃_err :
    Cost b (fun x => angle₃ B g c x - omega gloss (x 1)) (f.C ^ 300 * B.p) := by
  have a := h.model hb
  have top : Cost b (fun x => high B g c x - 1) (f.C ^ 60 * B.p) := by
    have d := (h.top_err hb).add a.top
    simp only [sub_add_sub_cancel] at d
    pay h [d]
  refine Cost.model (fun x =>
    B.p⁻¹ • ((1 : K)⁻¹ • horizontal B (B.p • ksp (A₀ B gloss (fireLabel x))))) ?_ ?_
  · simp only [angle₃, ← smul_sub, add_sub_assoc, horizon₃]
    pay h [a, top, h.lo hb, h.horizon_err hb, h.globe₃_err hb]
  intro x
  rw [inv_one, one_smul, horizontal_smul, horizontal_A, inv_smul_smul₀ h.p.ne']

lemma trajectory_error :
    Cost b (fun x => report B g c x - report₀ B x) (B.s / B.p ^ 2) := by
  simp only [report, report₀]
  have shift (s t a b c d : K) (y z : V2 K) :
      put (s + a) (t + b) y - put (s + c) (t + d) z = put a b y - put c d z :=
    ext4 (add_sub_add_left_eq_sub ..) (add_sub_add_left_eq_sub ..) rfl rfl
  simp_rw [shift]
  pay h [h.model hb, h.tick_err hb, h.radial_err hb, h.angle_err hb]

lemma trajectory_straight :
    Cost b (fun x => report B g c x - line x) (f.C ^ 500 * B.e) := by
  have m : Cost b (fun x => report₀ B x - line x) (f.C ^ 200 * B.e) := by
    refine Cost.as_eq (fun x =>
      put (tick₀ B x) (liftRad₀ B x / B.h) (angle₀ B x - chord x)) ?_ ?_
    · pay h [h.model hb]
    intro x
    exact ext4 (add_sub_cancel_left ..) (add_sub_cancel_left ..) rfl rfl
  have d := (h.trajectory_error hb).add m
  simp only [sub_add_sub_cancel] at d
  pay h [d]

lemma direction_straight :
    Cost b (fun x => report₃ B g c x - pointing x) (f.C ^ 500 * B.e) := by
  refine Cost.as_eq (fun x =>
    put (tick₃ B g c x) (liftRad₃ B g c x / B.h) (angle₃ B g c x - omega gloss (x 1))) ?_ ?_
  · pay h [h.glide hb, (h.along_clock hb).two, (h.along_rad hb).two, h.angle₃_err hb, r27_cost]
  intro
  rw [sub_eq_iff_eq_add, pointing, put_add, sub_add_cancel, add_zero, add_zero, report₃]

/-! ### Kinematics -/

lemma tip_tick : Tip b last (tick B g c) (tick₃ B g c b) :=
  ((h.tip_duration hb).add (h.along_clock hb).tip).constMul _

lemma tip_seed : Tip b last (fun x => seed B g c (fireLabel x)) 0 := tip_fire_last (h.seed_hol hb.wide)

lemma tip_rad : Tip b last (liftRad B g c) (liftRad₃ B g c b) := by
  have base : Tip b last (fun x => B.R (x 1)) 0 :=
    ((((Tip.id b last).atIdx 1).constMul B.h).constAdd _).set (mul_zero _)
  have p₀ := ((h.tip_seed hb).through (h.hol_pitch hb.wide)).set (difZ_dir_zero ..)
  have v₀ := ((h.tip_seed hb).through (h.seed_frame hb.wide).hol.2.1).set (difZ_dir_zero ..)
  have t := h.tip_duration hb
  have sm := (h.short hb).trans_lt (by norm_num : (0.00001 : K) < 1)
  refine ((((base.sub p₀).mul ((tip_cosh t sm).subConst _)).add
    (v₀.mul (tip_sinh t sm))).add (h.along_rad hb).tip).set ?_
  rw [sub_zero, zero_mul, zero_mul, zero_add, zero_add, liftRad₃]

lemma tip_globe : Tip b last (globe B g c) (globe₃ B g c b) := by
  have d := tip_fire_last (hol_sp (h.axes hb.wide).D.hol)
  have f₀ := ((h.tip_seed hb).through (h.hol_front hb.wide)).set (difZ_dir_zero ..)
  have t := h.tip_duration hb
  refine (((t.cos.smul d).add (t.sin.smul f₀)).add (h.along_ang hb).tip).set ?_
  rw [smul_zero, smul_zero, add_zero, add_zero, globe₃]

lemma tip_angle : Tip b last (angle B g c) (angle₃ B g c b) := by
  have t := h.tip_globe hb
  have hi : Tip b last (high B g c) (high₃ B g c b) := (t.atIdx 2).constMul _
  have side : Tip b last (horizon B g c) (horizon₃ B g c b) := (t.atIdx 0).vec2 ((t.atIdx 1).constMul _)
  exact ((hi.inv (h.high_pos hb).ne').smul side).constSmul _

lemma tip_report : Tip b last (report B g c) (report₃ B g c b) := by
  have z := Tip.id b last
  exact (((z.atIdx 0).add (h.tip_tick hb)).set (zero_add _)).build
    (((z.atIdx 1).add ((h.tip_rad hb).divConst _)).set (zero_add _)) (h.tip_angle hb)

end Gate

/-! ## Identification -/

section
variable (B : Bay K)

lemma orient_coords (z : K4) :
    B.orient z = ![sign B * z 0, z 1, sign B * z 2, sign B * z 3] := by
  unfold sign bitSign Bay.orient
  split <;> simp
  exact ext4 rfl rfl rfl rfl

lemma gno_dir {z} (h : 0 < srad z) :
    B.gno z = (up B (sdir z))⁻¹ • horizontal B (sdir z) := by
  simp only [sdir, up_smul, horizontal_smul, smul_smul, mul_inv_rev, inv_inv,
    mul_assoc, mul_inv_cancel₀ h.ne', mul_one, Bay.gno, orient_coords]
  exact ext2 (div_eq_inv_mul ..) (div_eq_inv_mul ..)

lemma time_change (x y : K4) :
    B.orient y 0 = B.orient x 0 + (sign B * K.sqrt 27) * (T y - T x) := by
  rw [orient_coords, orient_coords, T, T, ← sub_div, mul_assoc,
    mul_div_cancel₀ _ (K.sqrt_pos.mpr (by norm_num)).ne', mul_sub]
  exact (add_sub_cancel ..).symm

lemma signed (a : K) :
    K.sin (sign B * a) * sign B = K.sin a ∧ K.cos (sign B * a) = K.cos a ∧
    cosh (sign B * a) = cosh a := by
  unfold sign bitSign
  split
  · rw [neg_one_mul, K.sin_neg, K.cos_neg, cosh, cosh, neg_neg, add_comm]
    simp
  · simp

end

def arrival (B : Bay K) (g : Background K) (c : Conduit K) (b : V4 K) : K4 :=
  (flown B g c (fireLabel b) (duration B g c b)).1

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

local notation "F" => fan B g c

lemma arrival_eq : (F).guide.Z (B.param gloss b) = arrival B g c b := by
  rw [h.param hb]
  exact h.end_position hb.clear (h.short hb)

lemma arrival_north : 1 ≤ B.orient (arrival B g c b) 3 :=
  h.end_north hb.wide (h.short hb)

lemma north_final : 0 < B.orient ((F).guide.Z (B.param gloss b)) 3 := by
  rw [h.arrival_eq hb]
  exact one_pos.trans_le (h.arrival_north hb)

lemma tick_eq : B.orient (arrival B g c b) 0 = b 0 + tick B g c b := by
  rw [time_change _ (seed B g c (fireLabel b)).1 (arrival B g c b),
    tick, along, clockError, tau, arrival, flown, add_sub_cancel]
  congr 1
  change B.orient (B.start gloss (fireLabel b)) 0 = _
  rw [start_seat, seat, B.orient_orient]
  rfl

lemma radius_eq : R B.s (arrival B g c b) = B.R (b 1) + liftRad B g c b := by
  rw [liftRad, along, errFixedR, arrival, flown]
  simp only [fixedR, h.seed_R hb.wide, show fireLabel b 1 = b 1 from rfl]
  ring

lemma globe_eq : sdir (arrival B g c b) = globe B g c b := by
  simp only [globe, along, errFixedN, trialN, n_zero, h.seed_dir hb.wide, add_sub_cancel]
  rfl

lemma report_eq : (F).Z b = report B g c b := by
  change B.cap gloss ((F).guide.Z (B.param gloss b)) = _
  rw [h.arrival_eq hb, Bay.cap, h.tick_eq hb, gno_dir, h.globe_eq hb, report]
  · congr 1
    rw [Bay.xcoord, ← Lode.radius_eq, ← R, h.radius_eq hb, Bay.R,
      add_assoc, add_sub_cancel_left, add_div, mul_div_cancel_left₀ _ h.h_pos.ne']
  · exact h.end_rad_pos hb.wide (h.short hb)

lemma model_angle_eq :
    angle₀ B b = b 2 • J (omega gloss (b 1)) +
      ((secant B gloss (fireLabel b) * K.sin (arcLength B b) / K.cos (arcLength B b)) / B.p) •
        omega gloss (b 1) := by
  rw [angle₀_eq B b h.p (h.pos₀ hb), high₀_eq, duration₀, (signed ..).1, (signed ..).2.1,
    mul_one_div, div_div_eq_mul_div, mul_comm (K.sin _)]

lemma orbit_eq : B.orbit b = report₀ B b := by
  rw [report₀, h.model_angle_eq hb]
  simp only [Bay.orbit]
  change put (b 0 + K.sqrt 27 * arcLength B b)
    ((sine B (fireLabel b) + (B.R (b 1) - sine B (fireLabel b)) * cosh (arcLength B b) - rp) / B.h) _ = _
  congr 1
  · rw [tick₀, duration₀, ← mul_assoc, mul_right_comm (sign B), ← sq, sign_sq, one_mul]
  · rw [liftRad₀, duration₀, (signed ..).2.2, Bay.R]
    field_simp [h.h_pos.ne']
    ring

lemma orbit_bound : size ((F).Z b - B.orbit b) ≤ B.s / B.p ^ 100 := by
  rw [h.report_eq hb, h.orbit_eq hb]
  exact (h.trajectory_error hb).val.trans (by pay h)

lemma orbit_price : Price f.β ((F).Z b - B.orbit b) := by
  apply Cart.price_size.mp
  refine Price.of_le ?_ (Cart.size_nonneg _) (h.orbit_bound hb)
  zprice [h.cost, h.grain]

lemma z_tip : Tip b last (F).Z (report₃ B g c b) :=
  (h.tip_report hb).congr (hb.germ.mono fun _ k => (h.report_eq k).symm)

lemma v_report : (F).V b = report₃ B g c b := (h.z_tip hb).val

end Gate

lemma Cost.to_error {Y : Type} [Pouch Y] {b : V4 K} {f g : V4 K → Y} {p : K}
    (h : Cost b (fun x => f x - g x) p) (k : HolAt f b) : Error f g b p := by
  have d := k.sub h.hol
  simp only [sub_sub_cancel] at d
  refine ⟨h.val, fun v hv => ?_⟩
  rw [← k.difZ_sub d]
  exact h.dif v hv

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

local notation "F" => fan B g c

lemma linearization : Error (F).Z line b (f.C ^ 500 * B.e) :=
  ((h.trajectory_straight hb).congr (hb.germ.mono fun _ k => by rw [h.report_eq k])).to_error
    (h.z_tip hb).hol

lemma line_ok : Error (F).Z line b (1 / 10 ^ 18) :=
  ⟨(h.linearization hb).val.trans (by pay h),
    fun v hv => ((h.linearization hb).dif v hv).trans (by pay h)⟩

lemma direction_ok : Error (F).V pointing b (1 / 10 ^ 18) := by
  refine Cost.to_error ?_ ((h.z_tip hb).hol.holAt_difZ_const last)
  exact ((h.direction_straight hb).mono (by pay h)).congr
    (hb.germ.mono fun _ k => by beta_reduce; rw [h.v_report k])

end Gate

/-! ## Phase-space estimates and launch tangency -/

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (b : V4 K)

def datum : Geod.Data := (seed B g c (fireLabel b), duration B g c b)
def payload : K4 × K4 :=
  let r := Round.record g (datum B g c b)
  (r.1.2, r.2)

end

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

local notation "F" => fan B g c

lemma datum_offset :
    Cost b (fun x => datum B g c x - (((fireLabel b) 0 • (E₀ B), 0), 0)) (f.C ^ 510) := by
  change Cost b (fun x => (seed B g c (fireLabel x) - _, duration B g c x - 0)) _
  simp only [sub_zero]
  exact ((h.seed_offset hb.wide).fire.pair (h.clock hb).time).mono (by pay h)

lemma datum_self :
    size (datum B g c b - (seed B g c (fireLabel b), duration B g c b)) ≤ f.m ^ 2000 := by
  rw [datum, sub_self, Cart.size_zero]
  exact pow_nonneg h.profile.m_pos.le _

lemma halo : Halo f.U f.m g (datum B g c b) :=
  h.service.halo (h.seed_run hb.wide) (h.short hb).bound (h.datum_self hb)

lemma payload_size : size (payload B g c b) ≤ 10 := by
  simp only [payload, size_prod, max_le_iff]
  exact (h.end_frame hb.wide (h.short hb)).bounds

lemma payload_cost : Cost b (payload B g c) (f.C ^ 520) := by
  obtain ⟨hol, diff⟩ := (h.datum_offset hb).unoffset
  have hd := h.halo hb
  have comp := hd.hol.comp hol
  refine ⟨comp.fst.snd.pair comp.snd, fun v hv => ?_⟩
  have t := (Tip.ofHol hol v).through hd.hol
  rw [show difZ (payload B g c) b v = _ from (t.fst.snd.pair t.snd).val]
  pay h [h.payload_size hb, hd.diff (difZ (datum B g c) b v), diff v hv]

lemma extras_eq : (F).extras b = lam B g c (fireLabel b) • (payload B g c b) := by
  change (((F).guide.ride (B.param gloss b)).2, (F).guide.heading (B.param gloss b)) = _
  rw [h.param hb, h.ride_scaled hb.clear (h.short hb), h.heading hb.clear (h.short hb)]
  rfl

lemma extras_cost : Cost b (F).extras (1 / B.p ^ 100) := by
  refine Cost.as_germ (fun x => lam B g c (fireLabel x) • (payload B g c x)) ?_
    (hb.germ.mono fun _ k => (h.extras_eq k).symm)
  pay h [(h.lam_err hb.wide).fire, rt_cost, h.payload_cost hb]

lemma extras_size : size ((F).extras b) ≤ 100 := by
  rw [h.extras_eq hb]
  pay h [(h.lam_abs hb.wide).2, h.payload_size hb]

lemma endpoint_ready : (F).guide.Ready (cost w) unit (B.param gloss b) := by
  rw [h.param hb]; exact h.ready hb.clear (h.short hb)

lemma hol_position : HolAt (F).guide.Z (B.param gloss b) := (hol_ride (h.endpoint_ready hb)).fst

lemma v_eq : (F).V b =
    B.unit gloss • difZ (B.cap gloss) ((F).guide.Z (B.param gloss b))
      ((F).guide.heading (B.param gloss b)) := by
  have e : B.dparam last = B.unit gloss • ((0, 1) : Coord K) := by
    simp [Bay.dparam, fireLabel, Bay.dlabel, last]
  have z := h.hol_position hb
  have d := B.cap_hol _ (h.north_final hb)
  refine ((((Tip.id b last).param B).through z).through d).val.trans ?_
  rw [e, z.difZ_dir_smul, d.difZ_dir_smul]
  rfl

lemma v_cap :
    (F).V b = (B.p * rt) • B.scale (B.pull (arrival B g c b) ((F).extras b).2) := by
  rw [h.v_eq hb, B.dif_cap _ _ (h.north_final hb), h.arrival_eq hb]
  rfl

omit hb in
lemma tangent {l} {m} (hl : l ∈ field) (hm : l ∈ tie m) :
    c.F m (foot gloss l) ⬝ᵥ (F).V (withLast l 0) = 0 := by
  have clear := Cleared.of_field hl
  have deck : Deck (withLast l 0) := ⟨by rwa [fire_withLast], by rw [last_withLast]; norm_num⟩
  rw [h.v_eq deck, Bay.param, fire_withLast, last_withLast, mul_zero, h.position_zero clear,
    h.heading_zero clear, dotProduct_smul, h.bolt_tangent clear.wide hm, smul_zero]

lemma z_cap : (F).Z b = B.cap gloss (arrival B g c b) := by rw [← h.arrival_eq hb]; rfl

lemma arrival_band : |srad (arrival B g c b) - 3| ≤ 0.001 :=
  (h.end_frame hb.wide (h.short hb)).band

end Gate

/-! ## Drift -/

structure Landed (B : Bay K) (x : V4 K) : Prop where
  north : 1 ≤ B.orient x 3
  rad : |gloss.radius x| ≤ 4
  pos : 1 ≤ gloss.radius x
  sq : 1 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  space : SmallSpace x
  axes : SmallSpace (B.orient x)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

lemma landed : Landed B (arrival B g c b) := by
  have a := h.arrival_band hb
  rw [Lode.radius_eq, abs_le] at a
  have lo : 1 ≤ gloss.radius (arrival B g c b) := by karith [a.1]
  have hi : gloss.radius (arrival B g c b) ≤ 4 := by karith [a.2]
  refine ⟨h.arrival_north hb, abs_le.mpr ⟨by karith [lo], hi⟩, lo, ?_, smallSpace hi,
    smallSpace (by rwa [B.radius_orient])⟩
  rw [← Bay.radius_sq]; exact one_le_pow₀ lo

omit hb in
lemma spin_power : B.s ^ 3 ≤ f.m ^ 2000 := calc
  _ ≤ (f.m ^ 999) ^ 3 := pow_le_pow_left₀ h.s.le h.profile.s_hi _
  _ ≤ _ := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one h.profile.m_pos.le
      (h.profile.loss_lo.trans h.profile.loss_hi) (by decide)

end Gate

namespace Pairing
variable {f : Fee} {B : Bay K} {g g' : Background K} {c c' : Conduit K} {w w' : ℝ} {d : K}
  (p : Pairing f B g g' c c' w w' d) {b : V4 K} (hb : Deck b)
include p hb

lemma lam_diff :
    |lam B g c (fireLabel b) - lam B g' c' (fireLabel b)| ≤ B.s ^ 2 * d / B.p ^ 2 := by
  pay p [p.bolt_diff hb.wide, p.right.launch hb.wide, r27_cost]

lemma datum_diff : size (datum B g c b - datum B g' c' b) ≤ B.s ^ 2 * d / B.p ^ 3 := by
  simp only [datum, seed, port, rescale, duration, step]
  pay p [p.bolt_diff hb.wide, p.launch_metric hb.wide, p.right.launch hb.wide,
    p.lam_diff hb, (p.right.lam_abs hb.wide).1, (p.right.lam_abs hb.wide).2,
    (p.left.lam_abs hb.wide).1, hb.length.le]

lemma path_diff :
    size (arrival B g c b - arrival B g' c' b) ≤ B.s ^ 2 * d / B.p ^ 4 ∧
    size (payload B g c b - payload B g' c' b) ≤ B.s ^ 2 * d / B.p ^ 4 := by
  have t := (p.left.service.near p.right.profile (le_trans (by pay p) p.left.spin_power)
    (jet_mono p.metric (by pay p))
    (p.left.seed_run hb.wide) (p.left.short hb).bound (p.left.datum_self hb) (p.datum_diff hb)).1.traj
  change size ((record g (datum B g c b)).1.1 - (record g' (datum B g' c' b)).1.1) ≤ _ ∧ _
  simp only [payload]
  pay p [t]

lemma extras_diff : size ((fan B g c).extras b - (fan B g' c').extras b) ≤ B.s ^ 2 * d / B.p ^ 5 := by
  rw [p.left.extras_eq hb, p.right.extras_eq hb]
  pay p [p.lam_diff hb, p.path_diff hb, p.right.payload_size hb, (p.right.lam_abs hb.wide).2]

lemma radius_diff :
    |gloss.radius (arrival B g c b) - gloss.radius (arrival B g' c' b)| ≤ B.s ^ 2 * d / B.p ^ 5 := by
  simp only [Tools.radius, gloss]
  pay p [p.path_diff hb, p.left.landed hb, p.right.landed hb]

/-- Drift at the chord endpoint: most losses use powers of inverse grain
only. We also pay an inverse spin to express the result in cap coordinates;
we started with a gain of two spins in `Changed`. -/
lemma drift : Drift (fan B g c) (fan B g' c') b d := by
  have left := p.left.landed hb
  have right := p.right.landed hb
  constructor
  · rw [p.left.z_cap hb, p.right.z_cap hb]
    simp only [Bay.cap, Bay.gno, Bay.xcoord]
    pay p [left, right, p.path_diff hb, p.radius_diff hb]
  · rw [p.left.v_cap hb, p.right.v_cap hb]
    simp only [Bay.scale, Bay.pull, Bay.twist, radial, sub_eq_add_neg]
    rw [← sub_eq_add_neg]
    pay p [left, right, p.path_diff hb, p.radius_diff hb, p.extras_diff hb,
      p.right.extras_size hb, rt_cost]
  · exact (p.extras_diff hb).trans (by pay p)

end Pairing

/-! ## Jacobian determinant

Change variables via the scaled chord coordinates.
The normalized trajectory has determinant very close to -1,
and we know the change in volume from these coordinates to both
the physical space and actual ray coordinates.
-/

def basis (i : Fin 4) : V4 K := Pi.single i 1

def packed : Fin 4 → Coord K :=
  ![(Pi.single 0 1, 0), (Pi.single 1 1, 0), (Pi.single 2 1, 0), (0, 1)]

def columns (u : V4 K → V4 K) : Mat4 K :=
  Matrix.of fun i j => u (basis j) i

lemma columns_col (u) (i) : (columns u).col i = u (basis i) := rfl

lemma columns_linear (L : V4 K →ₗ[K] V4 K) (x) : columns L *ᵥ x = L x := by
  suffices columns L = LinearMap.toMatrix' L by rw [this, LinearMap.toMatrix'_mulVec]
  ext i j; rw [LinearMap.toMatrix'_apply]; rfl

lemma basis_size (i) : size (basis i) ≤ 1 := by
  refine size_pi_le zero_le_one (fun j => ?_)
  simp only [basis, Pi.single_apply, Cart.size_k]
  split <;> simp

lemma columns_size {m : Mat4 K} {r} (h : ∀ i, size (m.col i) ≤ r) : size m ≤ r :=
  size_matrix_le ((Cart.size_nonneg _).trans (h 0)) fun i j => (size_apply_le (m.col j) i).trans (h j)

lemma mul_col (m n : Mat4 K) (i) : (m * n).col i = m *ᵥ (n.col i) := rfl

lemma diag_col (m : Mat4 K) (v : V4 K) (i) :
    (m * Matrix.diagonal v).col i = v i • m.col i := by
  ext j; exact (Matrix.mul_diagonal v m j i).trans (mul_comm ..)

lemma jac_col (d : Guide K) (a : Coord K) (i) :
    (d.jac a).col i = difZ d.Z a (packed i) := by fin_cases i <;> rfl

section
variable (B : Bay K)

def launchScales : V4 K := ![1, B.s * B.h, B.p, B.unit gloss]
def capScales : V4 K := ![1, B.s * B.h, B.p, B.p]
def bulk := B.s * B.h * B.p ^ 2

lemma packed_basis (i) : B.dparam (basis i) = launchScales B i • packed i := by
  have a (j) : launchScales B j * basis i j = launchScales B i * basis i j := by
    simp only [basis, Pi.single_apply]
    split <;> simp [*]
  ext j
  · have p (i) : (packed i).1 j = basis i j.castSucc := by fin_cases i <;> fin_cases j <;> rfl
    rw [Prod.smul_fst, Pi.smul_apply, p, smul_eq_mul, ← a]
    fin_cases j
    · exact (one_mul _).symm
    · rfl
    · rfl
  · have p (i) : (packed i).2 = basis i 3 := by fin_cases i <;> rfl
    exact (a 3).trans (congrArg _ (p i).symm)

lemma unscale_diag (v) :
    Matrix.diagonal (capScales B) *ᵥ v = B.unscale v :=
  ext4 ((Matrix.mulVec_diagonal _ _ 0).trans (one_mul _)) (Matrix.mulVec_diagonal _ _ 1)
    (Matrix.mulVec_diagonal _ _ 2) (Matrix.mulVec_diagonal _ _ 3)

lemma launch_det : (Matrix.diagonal (launchScales B)).det = bulk B * rt := by
  rw [Matrix.det_diagonal, Fin.prod_univ_four, bulk]
  change 1 * (B.s * B.h) * B.p * (B.p * rt) = _
  simp only [one_mul, sq, mul_assoc]

lemma cap_det : (Matrix.diagonal (capScales B)).det = bulk B := by
  simp [capScales, bulk, Fin.prod_univ_four, sq, mul_assoc]

end

def lineJac (b) := columns (dline b)

def velJac (B : Bay K) (q) := columns (B.velocity gloss q)

def zJac (F : Fan K) (b) := columns (difZ F.Z b)

lemma line_det (b) : (lineJac b).det = -1 := by
  have e : (lineJac b).det =
      ((lineJac b).submatrix Fin.succ ((0 : Fin 4).succAbove)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    change _ * 1 * _ + _ * 0 * _ + _ * 0 * _ + _ * 0 * _ = _
    simp
  rw [e, Matrix.det_fin_three]
  simp [lineJac, columns, dline, put, basis, J]
  rw [← neg_add', add_comm, ← dot2, omega_dot]

/-- Volume element in physical chart coordinates. -/
lemma vel_det (B : Bay K) (x) :
    (velJac B x).det = sign B * ((gloss.secant (B.p • y x))⁻¹ *
      (B.r (x 1) / gloss.secant (B.p • y x)) ^ 2) := by
  have col (i) : (velJac B x) 0 i = sign B * basis i 0 := by
    change B.velocity gloss _ _ 0 = _
    simp [Bay.velocity, orient_coords]
  have e : (velJac B x).det =
      sign B * ((velJac B x).submatrix Fin.succ ((0 : Fin 4).succAbove)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [col, basis]
  rw [e, Matrix.det_fin_three]
  congr 1
  simp only [velJac, columns, Matrix.submatrix_apply, Matrix.of_apply, Bay.velocity, orient_coords]
  generalize B.p • y x = q
  generalize B.r (x 1) / gloss.secant q = u
  generalize u / gloss.secant q ^ 2 = a
  generalize gloss.secant q = k
  simp [basis, y]
  linear_combination (k⁻¹ * u ^ 2) * sign_sq B

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {b : V4 K}
  (h : Gate f B g c w) (hb : Deck b)
include h hb

local notation "F" => fan B g c

lemma z_cart : B.cart gloss ((F).Z b) = (F).guide.Z (B.param gloss b) :=
  h.cart_cap _ (h.north_final hb)

lemma position_law (v) :
    difZ (F).guide.Z (B.param gloss b) (B.dparam v) =
    B.velocity gloss ((F).Z b) (B.unscale (difZ (F).Z b v)) := by
  have p := ((Tip.id b v).param B).through (h.hol_position hb)
  rw [← p.val]
  exact (((Tip.ofHol (h.z_tip hb).hol v).cart B).congr
    (hb.germ.mono fun _ k => h.z_cart k)).val

lemma jac_law :
    (F).guide.jac (B.param gloss b) * Matrix.diagonal (launchScales B) =
    velJac B ((F).Z b) * (Matrix.diagonal (capScales B) * zJac (F) b) := by
  have ext {m n : Mat4 K} (h : ∀ j, m.col j = n.col j) : m = n :=
    Matrix.ext fun i j => congrFun (h j) i
  apply ext; intro j
  rw [diag_col, jac_col, ← (h.hol_position hb).difZ_dir_smul, ← packed_basis,
    h.position_law hb, mul_col, mul_col, zJac, columns_col, unscale_diag]
  exact (columns_linear (h.velocityLinear ((F).Z b)) _).symm

lemma jac_volume :
    ((F).guide.jac (B.param gloss b)).det =
    (velJac B ((F).Z b)).det * (zJac (F) b).det / rt := by
  rw [eq_div_iff rt_pos.ne']
  apply mul_left_cancel₀ (show bulk B ≠ 0 from (mul_pos (mul_pos h.s h.h_pos) (pow_pos h.p 2)).ne')
  rw [mul_left_comm, ← launch_det, ← Matrix.det_mul, h.jac_law hb,
    Matrix.det_mul, Matrix.det_mul, cap_det, mul_left_comm]

lemma zdet_err : |(zJac (F) b).det - (-1)| ≤ f.C ^ 600 * B.e := by
  have a : size (lineJac b) ≤ f.C ^ 20 := by
    refine columns_size (fun i => ?_)
    rw [lineJac, columns_col]
    simp only [dline]
    pay h [basis_size i, hb.box, omega_size (b 1)]
  have d : size (zJac (F) b - lineJac b) ≤ f.C ^ 500 * B.e := by
    refine columns_size (fun i => ?_)
    change size (difZ (F).Z b _ - dline b _) ≤ _
    rw [← (Tip.id b _).chord.val]
    exact (h.linearization hb).dif _ (basis_size i)
  rw [← line_det b]
  pay h [a, d]

lemma z_bound :
    |(F).Z b 1| ≤ f.C ^ 20 ∧ size (y ((F).Z b)) ≤ f.C ^ 20 := by
  have i := (h.linearization hb).val
  have d : |(F).Z b 1 - b 1| ≤ f.C ^ 500 * B.e := by
    change |((F).Z b - line b) 1| ≤ _
    pay h [i]
  have m : size (y (line b)) ≤ f.C ^ 10 := by
    rw [line, y_put]
    pay h [omega_size (b 1), hb.box]
  have q : size (y ((F).Z b) - y (line b)) ≤ f.C ^ 510 * B.e := by pay h [i]
  pay h [d, hb.box, m, q]

lemma vel_err :
    |(velJac B ((F).Z b)).det - sign B * 9| ≤ f.C ^ 100 * B.p ^ 2 := by
  rw [vel_det]
  set q := B.p • y ((F).Z b)
  have k : |q ⬝ᵥ q| ≤ f.C ^ 50 * B.p ^ 2 := by unfold q; pay h [h.z_bound hb]
  have d : |gloss.secant q - 1| ≤ f.C ^ 50 * B.p ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (secant_ge q))]
    karith [secant_ge q, secant_sq q, sq_nonneg (gloss.secant q - 1), (abs_le.mp k).2]
  have r : |B.r ((F).Z b 1) - 3| ≤ f.C ^ 10 * B.s := by
    rw [Bay.r, add_sub_cancel_left]
    pay h [h.z_bound hb]
  refine abs_model (sign B * (1⁻¹ * (3 / 1) ^ 2)) ?_ (by norm_num)
  pay h [d, secant_ge q, r]

lemma jac_sq :
    |((F).guide.jac (B.param gloss b)).det ^ 2 - 27| ≤ f.C ^ 700 * B.e := by
  rw [h.jac_volume hb]
  refine abs_model ((sign B * 9 * (-1) / rt) ^ 2) ?_ ?_
  · pay h [h.zdet_err hb, h.vel_err hb, rt_cost]
  rw [div_pow, mul_pow, mul_pow, sign_sq, rt_sq]
  norm_num

lemma jac : ExactPrice 0 ((F).guide.jac (B.param gloss b)).det := by
  set j := ((F).guide.jac (B.param gloss b)).det
  obtain ⟨u, v⟩ : -(1 : K) ≤ j ^ 2 - 27 ∧ j ^ 2 - 27 ≤ 1 :=
    abs_le.mp ((h.jac_sq hb).trans (by pay h))
  have lo : 1 ≤ |j| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    karith [u]
  have hi : |j| ≤ 10 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    karith [v]
  zprice +sign [lo, hi]

end Gate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
