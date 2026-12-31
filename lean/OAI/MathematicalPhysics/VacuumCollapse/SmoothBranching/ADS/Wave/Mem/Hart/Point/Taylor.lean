module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Lyre

/-!
# Potential expansions and curvature

A few point identities, including the fourth derivative of the
point-trap ground potential. Used for curvature (primary pair)
and in resonance tests.

Estimates are phrased per-angle before taking averages. We finish
the proof of all the claims in `Point.Apex`.

including ADS locators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KGrow KArith
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped Stage

namespace Flare

variable {p : ℝ} {V W : Orbital}

theorem at_field (h : QField p V) (y) : HolAt V y := ⟨p, h.hol y⟩

def jet (n : ℕ) (V : Orbital) : Orbital :=
  fun y => (n.factorial : K)⁻¹ • iterZ n V 0 (fun _ => y)

theorem jet_zero (V y) : jet 0 V y = V 0 := by simp [jet]

theorem jet_one (V y) : jet 1 V y = difZ V 0 y := by simp [jet, iterZ_one]

theorem jet_two (V y) : jet 2 V y = (2 : K)⁻¹ • difZ (fun x => difZ V x y) 0 y := by
  simp [jet, iterZ_succ]

theorem step (n V) : qTaylor (n+1) V = qTaylor n V + jet n V :=
  funext fun _ => Finset.sum_range_succ ..

theorem t4 (V y) : qTaylor 4 V y = ((V 0 + jet 1 V y) + jet 2 V y) + jet 3 V y := by
  rw [show 4 = 3+1 from rfl, step, step 2, step 1]
  simp [qTaylor]

theorem apart (n V) : jet n V = qTaylor (n+1) V - qTaylor n V := by rw [step]; abel

theorem field_jet [ForceTheory] (h : QField p V) (q n) : QField q (jet n V) := by
  rw [apart]; exact (field_qTaylor h ..).sub (field_qTaylor h ..)

theorem jet_line (n V y) :
    jet n V y = (n.factorial : K)⁻¹ • iterZ n (fun t : K => V (t • y)) 0 (fun _ => 1) := by
  rw [jet, ← iterZ_line]; simp

variable [ArcTheory]

theorem jet_add (h : HolAt V 0) (k : HolAt W 0) (n) :
    jet n (fun y => V y + W y) = jet n V + jet n W :=
  funext fun _ => by rw [jet, h.iterZ_add k, smul_add]; rfl

theorem jet_sub (h : HolAt V 0) (k : HolAt W 0) (n) :
    jet n (fun y => V y - W y) = jet n V - jet n W :=
  funext fun _ => by rw [jet, h.iterZ_sub k, smul_sub]; rfl

theorem jet_smul (h : HolAt V 0) (n) (c : K) :
    jet n (fun y => c • V y) = c • jet n V :=
  funext fun _ => by rw [jet, h.iterZ_const_smul, smul_comm]; rfl

theorem jet_dir (h : HolAt V 0) (n) (c : K) (y) :
    jet n V (c • y) = c ^ n • jet n V y := by
  rw [jet, h.iterZ_dir_const_smul c (fun _ => y), smul_comm]; rfl

theorem jet_odd (h : HolAt V 0) (e : ∀ y, V (-y) = V y) {n : ℕ} (o : Odd n) (y) :
    jet n V y = 0 := by
  have := jet_dir h n (-1) y
  rw [o.neg_one_pow, neg_one_smul, jet_line] at this
  simp only [smul_neg, e, ← jet_line, neg_one_smul] at this
  linear_combination this/2

def Round (V : Orbital) : Prop := ∀ x y, pairZ x x = pairZ y y → V x = V y

omit [ArcTheory] in
theorem unit (i) : pairZ (yAxis i) (yAxis i) = 1 := by
  rw [dot_plane]; fin_cases i <;> simp [yAxis]

omit [ArcTheory] in
theorem Round.jet_eq (r : Round V) (n) : Round (jet n V) := fun x y h => by
  have l (t : K) : V (t • x) = V (t • y) :=
    r _ _ (by simp only [pairZ_smul_left, pairZ_smul_right, h])
  rw [jet_line, jet_line, funext l]

theorem round_jet (h : HolAt V 0) (r : Round V) (n y) :
    jet (2*n) V y = pairZ y y ^ n • jet (2*n) V (yAxis 0) := by
  rw [r.jet_eq _ y (knorm y • yAxis 0)
    (by rw [pairZ_smul_left, pairZ_smul_right, unit, mul_one, ← sq, knorm_sq]),
    jet_dir h, pow_mul, knorm_sq]

def lap (V : Orbital) : Orbital := qGrad 0 (qGrad 0 V) + qGrad 1 (qGrad 1 V)

omit [ArcTheory] in
theorem trace (V) :
    (2 : K)⁻¹ • lap V 0 = jet 2 V (yAxis 0) + jet 2 V (yAxis 1) := by
  rw [jet_two, jet_two, ← smul_add]; rfl

theorem round_two (h : HolAt V 0) (r : Round V) (y) :
    jet 2 V y = (pairZ y y / 4) • lap V 0 := by
  rw [round_jet h r 1]
  have := trace V
  rw [r.jet_eq _ (yAxis 1) (yAxis 0) (by rw [unit, unit])] at this
  linear_combination (norm := module) (-pairZ y y /2) • this

section
variable [ForceTheory]

omit [ForceTheory] in
theorem grad_sub (h : QField p V) (k : QField p W) (i) :
    qGrad i (V-W) = qGrad i V - qGrad i W :=
  funext fun y => (((at_field h y).hasDifZ _).sub ((at_field k y).hasDifZ _)).difZ

theorem grad_jet (h : QField p V) (i n) :
    qGrad i (jet (n+1) V) = jet n (qGrad i V) := by
  rw [apart, grad_sub (field_qTaylor h p _) (field_qTaylor h ..), qGrad_qTaylor h,
    qGrad_qTaylor h, ← apart]

theorem lap_jet (h : QField p V) (n) :
    lap (jet (n+2) V) = jet n (lap V) := by
  simp only [lap, grad_jet h, grad_jet (field_qGrad h _)]
  exact (jet_add (at_field (field_qGrad (field_qGrad h _) _) _)
    (at_field (field_qGrad (field_qGrad h _) _) _) n).symm

end

section
omit [ArcTheory]

def fourth (a : KC) : Orbital := fun y => pairZ y y ^ 2 • a

theorem dif_dot (x i) : HasDifZ (fun y : Y => pairZ y y) x (yAxis i) (2*x i) := by
  simp only [dot_plane]
  have u := (HasDifZ.id (x := x) (v := yAxis i)).apply
  refine (show 2*x i = _ from ?_) ▸ ((u 0).mul (u 0)).add ((u 1).mul (u 1))
  fin_cases i <;> simp [yAxis, two_mul]

theorem fourth_grad (a i) :
    qGrad i (fourth a) = fun y => (4*pairZ y y*y i) • a :=
  funext fun y => (((dif_dot y i).pow 2).smul (.const a)).difZ.trans (by module)

theorem fourth_two (a i y) :
    qGrad i (qGrad i (fourth a)) y = (4*pairZ y y + 8*y i^2) • a := by
  rw [fourth_grad]
  have c := HasDifZ.const (x := y) (v := yAxis i) (4 : K)
  have d := (HasDifZ.id (x := y) (v := yAxis i)).apply i
  refine (((c.mul (dif_dot y i)).mul d).smul (.const a)).difZ.trans ?_
  rw [show yAxis i i = 1 from Pi.single_eq_same ..]
  module

theorem fourth_lap (a y) : lap (fourth a) y = (16*pairZ y y) • a := by
  rw [lap, Pi.add_apply, fourth_two, fourth_two, dot_plane]; module

end

theorem round_four [ForceTheory] (h : QField p V) (r : Round V) (y) :
    jet 4 V y = (pairZ y y ^ 2 / 16) • jet 2 (lap V) (yAxis 0) := by
  have e : jet 4 V = fourth (jet 4 V (yAxis 0)) :=
    funext (round_jet (at_field h _) r 2)
  rw [← lap_jet h 2, e, fourth_lap, unit, fourth]; module

end Flare
namespace Flare
variable {u v w V : Orbital}

theorem Round.even (r : Round V) (y) : V (-y) = V y := r _ _ (by rw [dot_plane, dot_plane]; simp)

theorem Round.orth (r : Round V) {e} (h : KOrth e) : V ∘ e = V :=
  funext fun y => r _ _ (h y y)

theorem round_of_turn (h : ∀ t, V ∘ turn t = V) : Round V := by
  have k (y) : V y = V (arr2 0 (knorm y)) := by
    obtain ⟨t, e⟩ := turn_exists y
    exact (congrArg V e).symm.trans (congrFun (h t) _)
  intro x y e
  rw [k x, k y]
  simp only [knorm, e]

section
variable [Stage]

theorem bulk_rot (s : SoftZ u) (θ) : bulk (qRot θ u) = qRot θ (bulk u) :=
  cf_ext (soft_bulk (soft_qRot s _)) (soft_qRot (soft_bulk s) _) fun p q _ _ => by
    rw [cf_rot (soft_bulk s), Lyre.cf_bulk (soft_qRot s _), Lyre.cf_bulk s, cf_rot s, mul_smul_comm]

theorem lap_zero (s : SoftZ u) : lap u 0 = (-2 : K) • bulk u 0 := by
  rw [bulk_eq s, Pi.add_apply, kNumber, dim_Y, dot_plane]
  have f (g : Cart.Index Y → KC) : (∑ᶠ i, g i) = g ⟨0, ()⟩ + g ⟨1, ()⟩ := by
    change (∑ᶠ i : (_ : Fin 2) × Unit, g i) = _
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    simp [Fin.sum_univ_two]
  have e (i : Fin 2) : Cart.unit (A := Y) (⟨i, ()⟩ : Cart.Index Y) = yAxis i := by
    classical
    apply Cart.coord.injective
    rw [Cart.coord_unit]
    funext ⟨j, _⟩
    change _ = Pi.single (M := fun _ => K) i 1 j
    simp [Pi.single_apply]
    exact if_congr ⟨fun h => congrArg Sigma.fst h, by rintro rfl; rfl⟩ rfl rfl
  rw [f, e, e, lap, Pi.add_apply]
  simp only [qGrad, Pi.zero_apply]
  unfold qGrad
  module

theorem rot_round (s : SoftZ u) (r : Round u) (θ) : Round (qRot θ u) :=
  round_of_turn fun _ => by rw [← qRot_orth s (orth_turn _), r.orth (orth_turn _)]

omit [Stage] in
theorem conj_dif {x y d} (h : HasDifZ u x y d) :
    HasDifZ (fun y => conj (u y)) x y (conj d) :=
  h.linear (starLinearEquiv K).toLinearMap

theorem jet_product (s : SoftZ u) (e : ∀ y, u (-y) = u y) (y) :
    jet 2 (fun z => conj (u z) * u z) y =
    conj (jet 2 u y)*u 0 + conj (u 0)*jet 2 u y := by
  have d (x) := (s.holAt x).hasDifZ y
  have d2 := ((s.difZ y).holAt 0).hasDifZ y
  have a := jet_odd (s.holAt 0) e odd_one y
  rw [jet_one] at a
  rw [jet_two, jet_two]
  simp only [fun x => ((conj_dif (d x)).mul (d x)).difZ]
  rw [(((conj_dif d2).mul (d 0)).add ((conj_dif (d 0)).mul d2)).difZ, a]
  simp [KC.smul_def, map_ofNat]; ring

omit [Stage] in
theorem fleck_eq (u x) :
    fleck u x = K.pi * (conj (qRot (-(x/2)) u 0) * qRot (-(x/2)) (bulk u) 0).re := by
  rw [fleck, raylet, raylet, peak, peak, map_mul, map_inv₀, KC.conj_ofK, mul_mul_mul_comm,
    ← sq, inv_pow, ← KC.ofK_pow, amp_sq, KC.ofK_inv, inv_inv]
  simp

theorem jet_cross (s : SoftZ u) (r : Round u) (x) :
    K.pi • jet 2 (qCross (x/2) u u) (yAxis 0) = -(fleck u x : KC) := by
  have t := soft_qRot s (-(x/2))
  have a := rot_round s r (-(x/2))
  unfold qCross
  rw [jet_product t a.even, round_two (t.holAt _) a, lap_zero t, bulk_rot s, unit, fleck_eq]
  apply KC.ext <;> simp <;> ring

theorem round_g : Round ground := fun _ _ => ground_radial

theorem soft_g : SoftZ ground := (seed_tuned false).soft

end

variable {s t θ : K}

def starPot (θ u v) := qPot 1 1 θ u v

section
variable [ForceTheory] (a : SoftZ u) (b : SoftZ v)
include a b

theorem field (t0 : t ≠ 0) (s θ) : ∃ p, QField p (qPot s t θ u v) := by
  obtain ⟨p, c⟩ := a
  obtain ⟨q, d⟩ := b
  obtain ⟨r, f⟩ := exists_price (s/t)
  have hp := (le_max_left p q).trans (le_max_left _ 0)
  have hq := (le_max_right p q).trans (le_max_left _ 0)
  exact ⟨max (max p q) 0 - r, field_qPot (c.mono hp hp) (d.mono hq hq)
    (le_max_right ..) t0 (by rw [sub_sub_cancel]; exact f) θ⟩

theorem star_at (θ) : HolAt (starPot θ u v) 0 :=
  (field a b one_ne_zero 1 θ).elim fun _ h => at_field h _

theorem star_eq (θ) : starPot θ u v = logPotential (qCross θ u v) :=
  funext fun y => (qPot_eq a b one_ne_zero one_ne_zero θ y).trans (by simp)

variable [Stage]

theorem star_lap (θ) :
    lap (starPot θ u v) = fun y => (2*K.pi) • qCross θ u v y := by
  rw [star_eq a b]
  funext y
  rw [← lap_logPotential (soft_qCross a b _), Fin.sum_univ_two]
  rfl

theorem jet_scale (s0 : s ≠ 0) (t0 : t ≠ 0) (θ y) (n : ℕ) :
    jet (n+1) (qPot s t θ u v) y = (s/t)^(n+1) • jet (n+1) (starPot θ u v) y := by
  let c := K.log t • kip2 v u
  let V := qPot s t θ u v
  have h : HolAt V 0 := (field a b t0 s θ).elim fun _ k => at_field k _
  have J : jet (n+1) (fun y => V y - c) y = jet (n+1) V y := by
    rw [jet_sub h (.const c), Pi.sub_apply]
    simp [jet, iterZ_const_succ]
  refine J.symm.trans ?_
  rw [← jet_dir (star_at a b _), jet_line, jet_line]
  simp only [V, qPot_eq a b s0 t0, c, add_sub_cancel_right, star_eq a b,
    smul_comm (s/t)]

theorem taylor_twin (s0 : s ≠ 0) (t0 : t ≠ 0) (e : QTwin u v) (θ y) :
    qTaylor 4 (qPot s t θ u v) y = qPot s t θ u v 0 + (s/t)^2 • jet 2 (starPot θ u v) y := by
  obtain ⟨p, h⟩ := field a b t0 s θ
  have k := @jet_odd _ _ _ (at_field h 0) (twin_qPot a b s0 t0 e θ)
  rw [t4, k odd_one, k (show Odd 3 by decide), add_zero, add_zero, jet_scale a b s0 t0 _ _ 1]

end

section
variable [Stage] [ForceTheory]

theorem star_round (θ) : Round (starPot θ ground ground) :=
  round_of_turn fun t =>
    (qPot_orth soft_g soft_g one_ne_zero one_ne_zero (orth_turn _) θ).symm.trans
      (by rw [round_g.orth (orth_turn _)]; rfl)

theorem star_ground (θ y) : jet 2 (starPot θ ground ground) y = quad θ y := by
  rw [round_two (star_at soft_g soft_g _) (star_round _), star_lap soft_g soft_g,
    quad, focus]
  simp only [qCross]
  rw [mul_comm (conj _), KC.mul_conj, KC.sq_abs]
  simp [KC.smul_def]; ring

omit [ForceTheory] in
theorem twin_g : QTwin ground ground :=
  ⟨1, one_pow _, fun _ => by rw [round_g.even, one_smul], fun _ => by rw [round_g.even, one_smul]⟩

theorem apex_taylor (s0 : s ≠ 0) (t0 : t ≠ 0) (θ y) :
    qTaylor 4 (qPot s t θ ground ground) y =
      qPot s t θ ground ground 0 + (s/t)^2 • quad θ y := by
  rw [taylor_twin soft_g soft_g s0 t0 twin_g, star_ground]

theorem fourth_ground (x y) :
    jet 4 (starPot (x/2) ground ground) y =
    (-(pairZ y y ^ 2) / 8) • (fleck ground x : KC) := by
  have ⟨_, h⟩ := field soft_g soft_g one_ne_zero 1 (x/2)
  change QField _ (starPot _ _ _) at h
  rw [round_four h (star_round _), star_lap soft_g soft_g,
    jet_smul ((soft_qCross soft_g soft_g _).holAt 0), Pi.smul_apply, mul_smul,
    jet_cross soft_g round_g]
  module

end

/-! ## Jets of a source; pairing estimates -/

def line (n θ v w) := jet n (starPot θ v w)

def tap (θ : K) (V u z : Orbital) := kip2 z (qAct θ V u)

variable {z : Orbital} {p : ℝ}

theorem act_add (θ V W u) : qAct θ (V+W) u = qAct θ V u + qAct θ W u :=
  ((qActLinear θ).flip u).map_add ..

theorem act_sub (θ V W u) : qAct θ (V-W) u = qAct θ V u - qAct θ W u :=
  map_sub ((qActLinear θ).flip u) ..

theorem act_smul (c : K) (θ V u) : qAct θ (c • V) u = c • qAct θ V u :=
  (((qActLinear θ).flip u).restrictScalars K).map_smul ..

theorem tap_add (θ V W u z) : tap θ (V+W) u z = tap θ V u z + tap θ W u z := by
  rw [tap, act_add, kip2_add_right]; rfl

theorem tap_sub (θ V W u z) : tap θ (V-W) u z = tap θ V u z - tap θ W u z := by
  rw [tap, act_sub, kip2_sub_right]; rfl

theorem tap_smul (c : K) (θ V u z) : tap θ (c • V) u z = c • tap θ V u z := by
  rw [tap, act_smul, kip2_real_right]; rfl

theorem tap_diff (θ V u z) : tap θ V u u - tap θ V z z =
    tap θ V u (u-z) + tap θ V (u-z) z := by
  simp only [tap, ← qActLinear_apply, map_sub, kip2_sub_left, kip2_sub_right]
  abel

section
variable [Stage] [ForceTheory]

omit [Stage] in
theorem tap_int (f : QField p V) (a : SoftZ u) (b : SoftZ z) (θ) :
    tap θ V u z = ∫ᶻ y, qCross θ u z y * V y := kip2_qAct f a b _

theorem act_bound (f : QField p V) (a : SoftZ u) (k : ℕ) (B)
    (g : ∀ y, (V y).abs ≲ₖ B * (1 + knorm y)^k) (θ) :
    knorm2 (qAct θ V u) ≲ₖ B * sob k u := by
  have h : QFieldBound 0 k B V := by
    rintro l i x y; obtain rfl := Nat.eq_zero_of_le_zero i; simpa using g x
  simpa [sob_zero (soft_qAct f a _)] using sob_qAct f a h θ

theorem tap_bound (f : QField p V) (a : SoftZ u) (b : SoftZ z) (k : ℕ) (B)
    (g : ∀ y, (V y).abs ≲ₖ B * (1 + knorm y)^k) (θ) :
    (tap θ V u z).abs ≲ₖ (B * sob k u) * knorm2 z :=
  (KBound.of_le (KC.abs_nonneg _) (kip_cs b (soft_qAct f a _))).trans
    (by rw [mul_comm]; kgrow [act_bound f a k B g θ])

end

section
variable [ForceTheory] (a : SoftZ v) (b : SoftZ w)
include a b

theorem line_field (n θ) : QField 0 (line n θ v w) :=
  (field a b one_ne_zero 1 θ).elim fun _ h => field_jet h _ _

theorem line_bound {n} (h : 1 ≤ n) (θ y) :
    (line n θ v w y).abs ≲ₖ (sob (max n 4) v * sob (max n 4) w) * (1+knorm y)^n := by
  have e := iter_qPot a b one_ne_zero one_ne_zero θ n h 0 (fun _ => y)
  simp only [div_one, abs_one, one_pow, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at e
  have k : knorm y ≲ₖ 1+knorm y := .of_le (knorm_nonneg _) (le_add_of_nonneg_left zero_le_one)
  rw [line, jet, starPot, KC.smul_def, KC.abs_mul, KC.abs_ofK]
  kgrow [e, k]

variable [Stage]

theorem tap_line (c : SoftZ u) (d : SoftZ z) {n} (h : 1 ≤ n) (θ) :
    (tap θ (line n θ v w) u z).abs ≲ₖ
      (sob (max n 4) v * sob (max n 4) w) * sob n u * knorm2 z :=
  tap_bound (line_field a b ..) c d _ _ (line_bound a b h _) _

theorem line_diff (n θ) :
    line n θ v v - line n θ w w = line n θ v (v-w) + line n θ (v-w) w := by
  have e : starPot θ v (v-w) = fun y => starPot θ v v y - starPot θ v w y :=
    map_sub (qPotLinear 1 1 θ v) ..
  have f : starPot θ (v-w) w = fun y => starPot θ v w y - starPot θ w w y :=
    map_sub ((qPotLinear 1 1 θ).flip w) ..
  unfold line
  rw [e, f, jet_sub (star_at a a _) (star_at a b _), jet_sub (star_at a b _) (star_at b b _)]
  abel

end

def muff (n s t θ v w) :=
  qPot s t θ v w - qTaylor n (qPot s t θ v w)

section
variable [Stage] [ForceTheory] (v' : SoftZ v) (w' : SoftZ w) (s0 : s ≠ 0) (t0 : t ≠ 0)
include v' w' s0 t0

omit s0 [Stage] in
theorem muff_field (n s θ) : ∃ p, QField p (muff n s t θ v w) :=
  (field v' w' t0 s θ).elim fun _ h => ⟨_, h.sub (field_qTaylor h ..)⟩

theorem muff_act (h : |s/t| ≤ 1) (a : SoftZ u) {n} (k : 1 ≤ n) (θ) :
    knorm2 (qAct θ (muff n s t θ v w) u) ≲ₖ
      (s/t)^n * sob (max n 4) v * sob (max n 4) w * sob n u := by
  obtain ⟨p, f⟩ := muff_field v' w' t0 n s θ
  have e := sob_qAct f a (fieldBound_qPot_tail v' w' s0 t0 h n k θ 0) θ
  rw [sob_zero (soft_qAct f a _), max_eq_right (Nat.zero_le n), zero_add] at e
  kgrow [e]

theorem muff_tap (h : |s/t| ≤ 1) (a : SoftZ u) (b : SoftZ z) {n} (k : 1 ≤ n) (θ) :
    (tap θ (muff n s t θ v w) u z).abs ≲ₖ
      (s/t)^n * sob (max n 4) v * sob (max n 4) w * sob n u * knorm2 z := by
  obtain ⟨_, f⟩ := muff_field v' w' t0 n s θ
  exact (KBound.of_le (KC.abs_nonneg _) (kip_cs b (soft_qAct f a θ))).trans
    (by kgrow [muff_act v' w' s0 t0 h a k θ])

theorem centered (θ) :
    qCPot s t θ v w =
    (s/t) • line 1 θ v w + (s/t)^2 • line 2 θ v w + muff 3 s t θ v w := by
  funext y
  rw [muff, step 2, step 1]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  rw [jet_scale v' w' s0 t0 _ _ 0, jet_scale v' w' s0 t0 _ _ 1]
  simp [qCPot, qTaylor, line]
  abel

theorem centered_four (e : QTwin v w) (θ) :
    qCPot s t θ v w = (s/t)^2 • line 2 θ v w + muff 4 s t θ v w := by
  funext y
  rw [muff, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, taylor_twin v' w' s0 t0 e, qCPot, line]
  abel

theorem muff_four (θ) :
    muff 4 s t θ v w = (s/t)^4 • line 4 θ v w + muff 5 s t θ v w := by
  funext y
  rw [muff, muff, step 4, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, jet_scale v' w' s0 t0 _ _ 3, line]
  abel

end

/-! ## Quadratic coefficients -/

def patch (a : KC) (i j : Fin 2) : Orbital := fun y => (y i*y j) • a

section
variable [ArcTheory]

theorem dif_plane (x y) (h : HolAt V x) :
    difZ V x y = y 0 • difZ V x (yAxis 0) + y 1 • difZ V x (yAxis 1) := by
  rw [← h.difZ_dir_smul, ← h.difZ_dir_smul, ← h.difZ_dir_add]
  congr 1
  ext i; fin_cases i <;> simp [yAxis]

theorem patches [ForceTheory] (f : QField p V) :
    ∃ m, jet 2 V = patch (jet 2 V (yAxis 0)) 0 0 +
      patch (jet 2 V (yAxis 1)) 1 1 + patch m 0 1 := by
  refine ⟨(2 : K)⁻¹ • (difZ (qGrad 1 V) 0 (yAxis 0) + difZ (qGrad 0 V) 0 (yAxis 1)), ?_⟩
  funext y
  have g (i) := at_field (field_qGrad f i) 0
  have e : (fun x => difZ V x y) = fun x => y 0 • qGrad 0 V x + y 1 • qGrad 1 V x :=
    funext fun x => dif_plane _ _ (at_field f _)
  rw [jet_two, e]
  have l (i) := ((HasDifZ.const (y i)).smul ((g i).hasDifZ y))
  rw [((l 0).add (l 1)).difZ, dif_plane 0 y (g 0), dif_plane 0 y (g 1)]
  simp only [Pi.add_apply, patch, jet_two]
  unfold qGrad
  module

end

section
variable [Stage]

theorem kip_plane (a : SoftZ u) (θ) (f : SoftZ (V * qRot (-θ) u)) :
    tap θ V u u = kip2 (qRot (-θ) u) (V * qRot (-θ) u) := by
  rw [← kip2_qRot (soft_qRot a _) f θ, ← qRot_add a, add_neg_cancel, qRot_zero a]
  rfl

theorem tap_patch (a : SoftZ u) (θ b i j) :
    tap θ (patch b i j) u u =
    b * kip2 (yOp i (qRot (-θ) u)) (yOp j (qRot (-θ) u)) := by
  have e : patch b i j * qRot (-θ) u = b • yOp i (yOp j (qRot (-θ) u)) :=
    funext fun y => by simp [patch, yOp, KC.smul_def]; ring
  rw [kip_plane a θ, e, kip2_smul_right, kip2_yOp]
  rw [e]
  exact soft_smul _ (soft_yOp _ (soft_yOp _ (soft_qRot a _)))

variable [ForceTheory] [ElemTheory]

/-- Quadratic correction in the broad harmonic test, via narrow
covariance. -/
def spark (θ v w) := (K.pi * (PreludeQ.ratio θ / 2)) • qCross θ v w 0

theorem tap_squeezed (a : SoftZ v) (b : SoftZ w) (θ) :
    tap θ (line 2 θ v w) squeezed squeezed = spark θ v w := by
  obtain ⟨_, f⟩ := field a b one_ne_zero 1 θ
  change QField _ (starPot θ v w) at f
  obtain ⟨m, e⟩ := patches f
  rw [line, e, tap_add, tap_add]
  simp only [tap_patch PreludeQ.squeezed_regular.soft, PreludeQ.second]
  simp
  rw [← smul_add, ← trace, star_lap a b, spark]
  dsimp only
  module

end

section
variable [Stage] [ForceTheory]

theorem odd_tap (a : SoftZ u) (b : SoftZ v) (c : SoftZ w) (e : QTwin u u) (θ) :
    tap θ (line 1 θ v w) u u = 0 := by
  have neg y : line 1 θ v w (-y) = - line 1 θ v w y := by
    simpa [line] using jet_dir (star_at b c θ) 1 (-1) y
  have f := line_field b c 1 θ
  rw [tap_int f a a]
  have g := (orth_turn K.pi).integralZ_comp
    ((soft_qCross a a θ).integrableZ.mul_right f.lifts)
  simp only [turn_pi, twin_qCross a a e, neg, mul_neg, integralZ_neg] at g
  linear_combination -g/2

theorem tap_near {n} (p : 1 ≤ n)
    (a : Regular v) (b : Regular w)
    (c : Regular u) (d : Regular z) (k : sob n (u-z) ≺ₖ 1) (θ) :
    (tap θ (line n θ v w) u u - tap θ (line n θ v w) z z).abs ≺ₖ 1 := by
  rw [tap_diff]
  have m := soft_sub c.soft d.soft
  have kn := KBound.of_le (b := Ultra.Budget.base) (knorm2_nonneg _) (norm_sob m n)
  kgrow [tap_line a.soft b.soft c.soft m p θ, tap_line a.soft b.soft m d.soft p θ,
    k, kn, c.sob n, d.norm, a.sob (max n 4), b.sob (max n 4)]

theorem tap_stable {n} (p : 1 ≤ n)
    (a : Regular v) (b : Regular w) (c : Regular u)
    (k : sob (max n 4) (v-w) ≺ₖ 1) (θ) :
    (tap θ (line n θ v v) u u - tap θ (line n θ w w) u u).abs ≺ₖ 1 := by
  rw [← tap_sub, line_diff a.soft b.soft, tap_add]
  have m := soft_sub a.soft b.soft
  kgrow [tap_line a.soft m c.soft c.soft p θ, tap_line m b.soft c.soft c.soft p θ,
    k, a.sob (max n 4), b.sob (max n 4), c.sob n, c.norm]

/-- Correction to the cost over the point approximation, seen from
the narrow tester. -/
theorem spark_approx [ElemTheory]
    (a : Regular v) (b : Regular w) (c : Regular u)
    (e : QTwin u u) (k : sob 2 (u - squeezed) ≺ₖ 1)
    (s0 : s ≠ 0) (t0 : t ≠ 0) (r : s/t ≺ₖ 1) (θ) :
    (tap θ (qCPot s t θ v w) u u - (s/t)^2 • spark θ v w).abs ≺ₖ (s/t)^2 := by
  rw [centered a.soft b.soft s0 t0, tap_add, tap_add, tap_smul, tap_smul,
    odd_tap c.soft a.soft b.soft e, smul_zero, zero_add, add_sub_right_comm, ← smul_sub,
    ← tap_squeezed a.soft b.soft]
  have nt : s/t ≠ 0 := div_ne_zero s0 t0
  have h : |s/t| ≤ 1 := by simpa using r.lt.le
  kgrow [tap_near (n := 2) (by decide) a b c PreludeQ.squeezed_regular k θ, r, nt,
    muff_tap a.soft b.soft s0 t0 h c.soft c.soft (show 1 ≤ 3 by decide) θ,
    c.sob 3, c.norm, a.sob (max 3 4), b.sob (max 3 4)]

end

def bar (θ v i) := (line 2 θ v v (yAxis i)).re

def dyad (θ : K) (v : Orbital) : Dyad := fun i => bar θ v i • Lyre.chord θ

section
variable [ForceTheory]

theorem orth_line (a : SoftZ v) {e} (h : KOrth e)
    (l : ∀ (t : K) y, e (t • y) = t • e y) (θ n y) :
    line n θ v v (e y) = line n θ (v ∘ e) (v ∘ e) y := by
  unfold line starPot
  rw [qPot_orth a a one_ne_zero one_ne_zero h, jet_line, jet_line]
  simp only [Function.comp_apply, l]

variable [Stage]

theorem real_line (a : SoftZ v) (n θ y) :
    conj (line n θ v v y) = line n θ v v y := by
  let L : KC →ₗ[K] KC := (starLinearEquiv K).toLinearMap
  have e : (fun x => L (starPot θ v v x)) = starPot θ v v :=
    funext (conj_qPot a a one_ne_zero one_ne_zero θ)
  change L _ = _
  rw [line, jet, map_smul, ← (star_at a a _).iterZ_linear, e]

theorem ofK_bar (a : SoftZ v) (θ i) :
    (bar θ v i : KC) = line 2 θ v v (yAxis i) := by
  have t := congrArg KC.im (real_line a 2 θ (yAxis i))
  rw [KC.conj_im, neg_eq_self] at t
  apply KC.ext <;> simp [bar, t]

theorem horiz_line (a : SoftZ v) (e : v ∘ reflect = v) (θ y) :
    line 2 θ v v y = (bar θ v 0 * y 0 ^ 2 + bar θ v 1 * y 1 ^ 2) • (1 : KC) := by
  obtain ⟨_, f⟩ := field a a one_ne_zero 1 θ
  change QField _ (starPot θ v v) at f
  obtain ⟨m, g⟩ := patches f
  change line 2 θ v v = patch (line _ _ _ _ _) _ _ + patch (line _ _ _ _ _) _ _ + _ at g
  rw [← ofK_bar a, ← ofK_bar a] at g
  have i := orth_line a orth_reflect (by intro t y; apply plane_ext <;> simp [reflect]) θ 2 y
  rw [e, g] at i
  rw [g]
  simp [patch, reflect, KC.smul_def] at i ⊢
  linear_combination -i/2

theorem ring_line (a : SoftZ v) (e : v ∘ reflect = v) (b : SoftZ u) (θ) :
    qAct θ (line 2 θ v v) u = Lyre.sing (dyad θ v) u := by
  rw [funext (horiz_line a e θ)]
  exact (Lyre.chant b _ _).symm

theorem bar_g (θ i) : bar θ ground i = focus θ/2 := by
  rw [bar, line, star_ground, quad, unit, mul_one, KC.smul_def, mul_one, KC.ofK_re]

omit [ForceTheory] [Stage] in
theorem axis_length (i) : knorm (yAxis i) = 1 := by rw [knorm, unit, K.sqrt_one]

theorem fleck_lim (x) : fleck ground x ≲ₖ 1 := by
  have h := line_bound soft_g soft_g (n := 4) (by decide) (x/2) (yAxis 0)
  rw [line, fourth_ground, unit, KC.smul_def, KC.abs_mul, KC.abs_ofK, KC.abs_ofK,
    axis_length, max_self] at h
  kgrow [h, ground_tuned.regular.sob 4]

end

/-! ## Quartic correction -/

def PulseCost (u θ) := knorm2 (Lyre.span (qRot (-θ) u))^2

section
variable [Stage] [ForceTheory]

theorem tap_fourth (s : SoftZ u) (x) :
    tap (x/2) (line 4 (x/2) ground ground) u u =
    ↑((-fleck ground x / 8) * PulseCost u (x/2)) := by
  have f := line_field soft_g soft_g 4 (x/2)
  have a := soft_qRot s (-(x/2))
  have e : line 4 (x/2) ground ground * qRot (-(x/2)) u =
      (-fleck ground x / 8) • Lyre.span (Lyre.span (qRot (-(x/2)) u)) := by
    funext y
    rw [Pi.mul_apply, Pi.smul_apply, line, fourth_ground, Lyre.span_apply, Lyre.span_apply]
    simp [KC.smul_def]
    ring
  rw [kip_plane s _ (f.soft_mul a), e, kip2_real_right, Lyre.adj_span,
    (Lyre.soft_span a).integrableZ.kip2_self, KC.smul_def, KC.ofK_mul, PulseCost]

def ash (x) := (fleck ground x / 8) * PreludeQ.ratio (x/2)^2

theorem tap_pulse (r : Regular v) (k : sob 4 (v-ground) ≺ₖ 1)
    (a : Regular u) {x F} (g : PulseCost u (x/2) - PreludeQ.ratio (x/2)^2*F ≺ₖ 1) :
    (tap (x/2) (line 4 (x/2) v v) u u + ↑(ash x*F)).abs ≺ₖ 1 := by
  have p := tap_stable (n := 4) (by decide) r ground_tuned.regular a k (x/2)
  rw [tap_fourth a.soft] at p
  have e : ash x*F = -((-fleck ground x / 8) * PulseCost u (x/2)) +
      (-fleck ground x / 8) * (PulseCost u (x/2) - PreludeQ.ratio (x/2)^2*F) := by rw [ash]; ring
  rw [e, KC.ofK_add, KC.ofK_neg, ← add_assoc, ← sub_eq_add_neg]
  kgrow [p, g, fleck_lim x]

theorem pulse_first [ElemTheory] (a : Regular u) (k : sob 4 (u-squeezed) ≺ₖ 1)
    (r : Regular v) (h : sob 4 (v-ground) ≺ₖ 1) (x) :
    (tap (x/2) (line 4 (x/2) v v) u u + ↑(ash x * 2)).abs ≺ₖ 1 := by
  have b := PreludeQ.squeezed_regular
  have p := tap_near (n := 4) (by decide) r r a b k (x/2)
  rw [← sub_add_cancel (tap (x/2) (line 4 (x/2) v v) u u)
    (tap (x/2) (line 4 (x/2) v v) squeezed squeezed), add_assoc]
  kgrow [p, tap_pulse r h b (x := x) (F := 2) (PreludeQ.fourth_first _)]

def residue (s t θ v u) :=
  qCenterβ [] s t θ v v u - (s/t)^2 • Lyre.sing (dyad θ v) u

variable (a : Regular u) (b : Regular v) (e : QTwin v v) (l : v ∘ reflect = v)
  (s0 : s ≠ 0) (t0 : t ≠ 0)
include a b e l s0 t0

theorem residue_eq (θ) :
    residue s t θ v u = qAct θ (muff 4 s t θ v v) u := by
  rw [residue, qCenterβ_nil b.soft b.soft a.soft s0 t0,
    centered_four b.soft b.soft s0 t0 e, act_add, act_smul, ring_line b.soft l a.soft]
  abel

theorem residue_bound (h : |s/t| ≤ 1) (θ) :
    knorm2 (residue s t θ v u) ≲ₖ (s/t)^4 := by
  rw [residue_eq a b e l s0 t0]
  have p := muff_act b.soft b.soft s0 t0 h a.soft (show 1 ≤ 4 by decide) θ
  rw [max_self] at p
  kgrow [p, b.sob 4, a.sob 4]

theorem residue_quart (h : s/t ≺ₖ 1) (k : sob 4 (v-ground) ≺ₖ 1)
    {x F} (g : PulseCost u (x/2) - PreludeQ.ratio (x/2)^2*F ≺ₖ 1) :
    (kip2 u (residue s t (x/2) v u) + ↑((s/t)^4 * (ash x*F))).abs ≺ₖ (s/t)^4 := by
  rw [residue_eq a b e l s0 t0, ← tap, muff_four b.soft b.soft s0 t0,
    tap_add, tap_smul, add_right_comm, KC.ofK_mul, ← KC.smul_def, ← smul_add]
  have r : |s/t| ≤ 1 := by simpa using h.lt.le
  have p := muff_tap b.soft b.soft s0 t0 r a.soft a.soft (show 1 ≤ 5 by decide) (x/2)
  rw [max_eq_left (by decide : 4 ≤ 5)] at p
  kgrow [p, h, s0, t0, tap_pulse b k a g, a.sob 5, b.sob 5, a.norm]

end

open PreludeQ

def coal := ∫ᶻ x, (1-K.cos x) * ash x ∂circleZ

def ratioMean := (σ⁻¹ + σ)/2
def tilt := (1-σ^2)/(1+σ^2)

theorem ratioMean_pos : 0 < ratioMean :=
  div_pos (add_pos (inv_pos.mpr σ_pos) σ_pos) (by norm_num)

theorem ratioMean_lim : ratioMean ≐ₖ 1 := by
  rw [ratioMean]
  have a := KBound.of_le (b := Ultra.Budget.base) σ_pos.le
    (le_add_of_nonneg_left (inv_pos.mpr σ_pos).le)
  kgrow [a, σ_lim]

theorem tilt_pos : 0 < tilt := by
  rw [tilt]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ σ_pos.le σ_lt (by decide))) (by positivity)

theorem tilt_lt : tilt < 1 := by
  rw [tilt]
  exact (div_lt_one (by positivity)).mpr (by karith [pow_pos σ_pos 2])

theorem aspect (x) :
    PreludeQ.ratio (x/2) = ratioMean * (1+tilt*K.cos x) := by
  have i := double_cos (x/2)
  rw [show 2*(x/2)=x by ring] at i
  rw [PreludeQ.ratio, ratioMean, tilt, i]
  rw [← show 1-K.cos (x/2)^2 = K.sin (x/2)^2 from by
    karith [K.sin_sq_add_cos_sq (x/2)]]
  field_simp [σ_pos]
  ring

theorem aspect_lifts : Lifts (fun x => PreludeQ.ratio (x/2)) := by
  simp only [aspect]
  exact .mul (.const _) (.add (.const _) (.mul (.const _) (.cos .id)))

theorem coal_eq : coal = (ratioMean ^ 2 / 8) * flash tilt := by
  rw [coal, flash, ← integralZ_const_mul]
  simp only [ash, aspect]
  congr 1
  funext
  ring

section
variable [Stage]

theorem ash_lifts : Lifts ash :=
  have a := raylet_lifts soft_g
  have b := raylet_lifts (soft_bulk soft_g)
  .mul ((a.conj.mul b).re.div (.const _) (fun _ _ => by norm_num)) (aspect_lifts.pow 2)

/-- An average is controlled in modulus by the integrand somewhere,
up to a factor of two. -/
theorem somewhere {f : K → K} (g : LiftsOn f circleZ.set) :
    ∃ x, (∫ᶻ y, f y ∂circleZ) ≲ₖ f x := by
  let h := ∫ᶻ y, f y ∂circleZ
  have m : ∃ x, |h| ≤ 2*|f x| := by
    by_contra! e
    have a := abs_integralZ_le (c := |h|/2) g fun x _ => by karith [e x]
    change |h| ≤ _ at a
    simp at a
    karith [a, e 0, abs_nonneg (f 0)]
  obtain ⟨x, k⟩ := m
  exact ⟨x, by change h ≲ₖ f x; kgrow [k]⟩

theorem coal_pos [FourierTheory] : 0 < coal :=
  coal_eq.symm ▸ mul_pos
    (div_pos (pow_pos ratioMean_pos _) (by norm_num))
    (flash_positive tilt_pos.le tilt_lt.le).1

variable [ForceTheory]

theorem ash_lim (x) : ash x ≲ₖ 1 := by
  rw [ash]
  kgrow [fleck_lim x, PreludeQ.ratio_lim (x/2)]

theorem coal_lim [FourierTheory] : coal ≐ₖ 1 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, g⟩ := somewhere (f := fun x => (1-K.cos x)*ash x)
      (.mul (.sub (.const _) (.cos .id)) (ash_lifts.mono (Set.subset_univ _)))
    exact g.trans (by kgrow [ash_lim x])
  · rw [coal_eq]
    kgrow [ratioMean_lim, (flash_positive tilt_pos.le tilt_lt.le).2]

end

/-! ## Cartesian anisotropy -/

section
open Fork
variable [Stage]

theorem axis_gap {r : K} (p : r ≠ 0) (θ) :
    r^2 / 2 * spotTotal θ ≤ (1+r^2)^2 *
      (pot θ (r • yAxis 0) - pot θ (r • yAxis 1)) := by
  let y := r • yAxis 1
  let x := slant y
  have g := punch_gain θ x
  have xx : xy x = r^2/2 := by
    simp [xy, x, y, slant, yAxis, ← sq, mul_pow, Trace.r_sq]; ring
  have sw : swap y = r • yAxis 0 := by apply plane_ext <;> simp [swap, y, yAxis]
  have rad : pad x = 1+r^2 := by
    unfold pad x y
    rw [orth_slant _ _, pairZ_smul_left, pairZ_smul_right, unit]; ring
  have ink : pot θ (r • yAxis 0) - pot θ (r • yAxis 1) = -(2*punch θ x) := by
    rw [← balance, ← spread, show slant x = y from slant_twice _, sw, neg_sub]
  rw [ink]
  rw [xx, rad] at g
  apply le_of_mul_le_mul_left _ (show 0 < r^2/2 by positivity)
  karith [g]

theorem twin_cart : QTwin cart cart :=
  ⟨sign true, by simp [sign_true], (seed_mirror true).reverse.apply,
    (seed_mirror true).reverse.apply⟩

variable [ForceTheory]

theorem axis_bar {r : K} (p : r ≠ 0) (l : |r| ≤ 1) (θ i) :
    pot θ (r • yAxis i) - pot θ 0 - r^2 * bar θ cart i ≲ₖ r^4 := by
  have a := cart_tuned.soft
  have g := fieldBound_qPot_tail a a p (show (1 : K) ≠ 0 from one_ne_zero) (by rwa [div_one])
    4 (by decide) θ 0 0 le_rfl (yAxis i) 0
  rw [iterZ_zero, Pi.sub_apply, taylor_twin a a p one_ne_zero twin_cart,
    ← line, ← ofK_bar a, q_cart p one_ne_zero, q_cart p one_ne_zero, smul_zero,
    K.log_one, add_zero, add_zero, div_one, KC.smul_def, ← KC.ofK_mul,
    ← KC.ofK_add, ← KC.ofK_sub, KC.abs_ofK, axis_length] at g
  simp only [zero_le, max_eq_right, Finset.univ_eq_empty, Finset.prod_empty] at g
  rw [max_self] at g
  rw [sub_sub]
  kgrow [g, cart_tuned.regular.sob 4]

theorem cart_bar (θ) :
    0 < bar θ cart 0 - bar θ cart 1 ∧ 1 ≲ₖ bar θ cart 0 - bar θ cart 1 := by
  let r := mon 1
  have p : r ≠ 0 := (mon_pos _).ne'
  have k : r ≺ₖ 1 := by unfold r; kgrow []
  let c := spotTotal θ / 2 / (1+r^2)^2
  have q : 0 < (1+r^2)^2 := by positivity
  have cp : 0 < c := div_pos (half_pos (spot_pos θ)) q
  have u : 1 ≲ₖ c := by unfold c; kgrow [k, q, spot_bound θ]
  have lo : r^2 * c ≤ pot θ (r • yAxis 0) - pot θ (r • yAxis 1) := by
    unfold c
    rw [← mul_div_assoc, div_le_iff₀ q]
    karith [axis_gap p θ]
  have h : c/2 ≤ bar θ cart 0 - bar θ cart 1 := by
    have a (i) : |pot θ (r • yAxis i) - pot θ 0 - r^2 * bar θ cart i| ≤ r^2*c/4 := by
      have d := axis_bar p (by simpa using k.lt.le) θ i
      rw [← abs_of_pos (show 0 < r^2*c/4 by positivity)]
      apply le_of_lt
      apply KStrict.lt (b := Ultra.Budget.base)
      kgrow [u, k, p, d]
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero p)
    karith [lo, abs_le.mp (a 0), abs_le.mp (a 1)]
  have j := KBound.of_le (b := Ultra.Budget.base) (half_pos cp).le h
  exact ⟨(half_pos cp).trans_le h, by kgrow [j, u]⟩

end

/-! ## Spark average and radial gap -/

def hue (v) := ∫ᶻ x, beam v x * (PreludeQ.ratio (x/2)/2) ∂circleZ

theorem spark_diag (v) :
    (∫ᶻ x, (1-K.cos x) • spark (x/2) v v ∂circleZ) = ↑(hue v) := by
  rw [hue, coe_integralZ]
  congr 1
  funext x
  rw [spark, qCross, mul_comm (conj _), KC.mul_conj, beam, ← glow_origin, KC.sq_abs]
  simp [KC.smul_def]; ring

theorem hue_formula (v) :
    hue v = (ratioMean/2) * ((∫ᶻ x, beam v x ∂circleZ) +
      tilt * ∫ᶻ x, beam v x * K.cos x ∂circleZ) := by
  rw [hue, ← integralZ_const_mul, ← integralZ_add, ← integralZ_const_mul]
  congr 1
  funext x
  rw [aspect]; ring

variable [Stage]

theorem dark {a : Spoke} (n : a.m ≠ 0) (θ) :
    qRot θ a.state 0 = 0 := by
  have s := a.toPoem.soft
  have p := (a.toPoem.spin.rot s θ).turn (soft_qRot s θ) (K.pi/a.m) 0
  rw [turn_zero, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n), KC.phase_pi, neg_one_mul] at p
  have z : qRot θ a.wave 0 = 0 := by linear_combination p/2
  rw [Spoke.state, ite_eq_right n, duo]
  rw [qRot_smulK, qRot_add_state, qRot_smulK, show M a.wave = a.wave ∘ mirror from rfl,
    qRot_orth s orth_mirror]
  have m : mirror 0 = 0 := by apply plane_ext <;> simp [mirror]
  simp [m, z]

theorem hue_dark {a : Spoke} (n : a.m ≠ 0) : hue a.state = 0 := by
  simp [hue, beam, ← glow_origin, dark n]

theorem tilt_gap :
    K.real edge = -(1-K.real edge) * (1-tilt) := by
  have g := rate_eq
  unfold low high at g
  rw [tilt]
  field_simp
  karith [g]

def lightest := (ratioMean/2) * (1-tilt)

omit [Stage] in
theorem lightest_pos : 0 < lightest :=
  mul_pos (half_pos ratioMean_pos) (sub_pos.mpr tilt_lt)

omit [Stage] in
theorem lightest_lim : lightest ≐ₖ 1 := by
  have g : 1-tilt = (2*σ^2)/(1+σ^2) := by rw [tilt]; field_simp; ring
  rw [lightest, g]
  kgrow [ratioMean_lim, σ_lim, show (1 : K) ≤ 1+σ^2 by karith [sq_nonneg σ]]

theorem hue_min {a : Spoke} (n : a.m = 0) :
    lightest ≤ hue a.state := by
  rw [hue_formula, a.beam_total n, a.beam_cos n]
  exact mul_le_mul_of_nonneg_left (by karith [a.echo_nonpos n]) (half_pos ratioMean_pos).le

theorem hue_ground : hue ground = lightest * (2-K.real edge) := by
  rw [hue_formula, beam_mass, beam_cos, lightest, mul_assoc]
  congr 1
  karith [tilt_gap]

/-- Through any harmonic index at least three, the broad cost shift
cannot match the carrier's. -/
theorem hue_gap (a : Spoke) {p : K} (h : 3 ≤ p) :
    1 ≲ₖ p * hue a.state - hue ground := by
  rw [hue_ground]
  by_cases n : a.m = 0
  · have e : -(1/2 : K) ≤ K.real edge := by
      simpa [map_ofNat] using K.real_strictMono.monotone
        (show -(1/2 : ℝ) ≤ edge from le_trans (by norm_num) edge_lower)
    have g : lightest/2 ≤ p*hue a.state-lightest*(2-K.real edge) := by
      karith [mul_le_mul h (hue_min n) lightest_pos.le (by karith [h]),
        mul_le_mul_of_nonneg_left e lightest_pos.le]
    kgrow [lightest_lim, g, lightest_pos]
  · rw [hue_dark n, mul_zero, zero_sub]
    have e := K.real_strictMono edge_neg
    rw [map_zero] at e
    kgrow [lightest_lim, show (1 : K) ≤ 2-K.real edge by karith [e]]

end Flare

/-!
# Curvature and conclusion of the point analysis

Primary pair. With states fixed, in width ratio r, the curvature for
the broad member comes from the logarithm, whilst the curvature
for the narrow member comes from order four of the narrow test.
Finishes also the point obligations of `Point.Apex`.
-/

namespace Bend
open Flare

open Filter

section
variable [Stage]

theorem iter_integral {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Local] [μ.Exhaust]
    {f : K → α → KC}
    (h : ∀ x ∈ μ.set, Arc fun t => f t x)
    (g : ∀ t ∈ delta, IntegrableZ (f t) μ)
    (n : ℕ) (v : Fin n → K) :
    ∀ t ∈ delta, IntegrableZ (fun x => iterZ n (fun s => f s x) t v) μ ∧
      iterZ n (fun s => ∫ᶻ x, f s x ∂μ) t v =
        ∫ᶻ x, iterZ n (fun s => f s x) t v ∂μ := by
  induction n with
  | zero => simpa using g
  | succ n ih =>
    intro t ht
    let w i := v (Fin.succ i)
    have a x hx : Arc (fun t => iterZ n (fun s => f s x) t w) :=
      ((h x hx).hol.hol_iterZ_const .delta n w) .id (fun _ h => h)
    simp only [iterZ_succ]
    refine ⟨integrableZ_difZ_arc (f := fun t x => iterZ n (fun s => f s x) t w)
      _ a (fun s hs => (ih w s hs).1) ht, ?_⟩
    have b := hasDifZ_integralZ_arc (f := fun t x => iterZ n (fun s => f s x) t w)
      (v 0) a (fun s hs => (ih w s hs).1) ht
    have hd : delta ∈ nhdsZ t := mem_nhdsZ.mpr (WideZ.delta.near ht)
    exact (b.congr (eventually_of_mem hd fun s hs => (ih w s hs).2.symm)).difZ

end

def ratio (broad : Bool) (f : K) :=
  if broad then K.sqrt f else (K.sqrt f)⁻¹

def power (broad : Bool) : K :=
  if broad then 1/2 else -(1/2)

theorem ratio_one (b) : ratio b 1 = 1 := by simp [ratio]

theorem ratio_pos {f} (p : 0 < f) (b) : 0 < ratio b f := by
  cases b <;> simp [ratio, p, K.sqrt_pos]

theorem dif_ratio [ElemTheory] {f} (p : 0 < f) (b) :
    HasDifZ (ratio b) f 1 (power b * ratio b f / f) := by
  have d := (HasDifZ.id (v := 1) (x := f)).sqrt p
  have sp := K.sqrt_pos.mpr p
  cases b
  · rw [show power false * ratio false f / f = -(1 / (2*K.sqrt f)) / K.sqrt f ^ 2 by
      simp only [ratio, power, Bool.false_eq_true, ↓reduceIte]
      field_simp; rw [K.sq_sqrt p.le]]
    exact d.inv sp.ne'
  · rw [show power true * ratio true f / f = 1/(2*K.sqrt f) by
      simp only [ratio, power, ↓reduceIte]
      field_simp; rw [K.sq_sqrt p.le]]
    exact d

theorem near_pos {f : K} (h : High 0 (f-1)) : 0 < f := by
  have k : f-1 ≺ₖ 1 := by kgrow [h]
  karith [abs_lt.mp k.lt, abs_one (α := K)]

theorem ratio_near {f} (h : High 0 (f-1)) (b) : ratio b f - 1 ∈ delta := by
  have p := near_pos h
  have s := K.sqrt_pos.mpr p
  have e : (f.sqrt-1)*(f.sqrt+1) = f-1 := by karith [K.sq_sqrt p.le]
  have a : High 0 (f.sqrt-1) := by kgrow [h, e, show 1 ≤ f.sqrt+1 by karith [s]]
  cases b
  · change High 0 (f.sqrt⁻¹-1)
    rw [show f.sqrt⁻¹-1=-(f.sqrt-1)/f.sqrt by field_simp; ring]
    kgrow [a]
  · exact a

section
variable [Stage] [ElemTheory] {D : K → K}

def slope (D : K → K) (y) := difZ D y 1

theorem slide (h : Arc D) (b) {f} (k : High 0 (f-1)) :
    HasDifZ (fun f => D (ratio b f-1)) f 1
      ((power b * ratio b f / f) * slope D (ratio b f-1)) := by
  obtain ⟨q, e⟩ := WideZ.delta.near (ratio_near k b)
  have a : HolAt D (ratio b f-1) := ⟨_, h.hol.mono e⟩
  have d := ((dif_ratio (near_pos k) b).sub (.const 1)).comp a
  rw [slope, ← smul_eq_mul, ← a.difZ_dir_smul, smul_eq_mul, mul_one]
  simpa only [sub_zero] using d

theorem price_second (h : Arc D) (b : Bool) (m : K) {P : K → K}
    (e : ∀ f, High 0 (f-1) → P f = -f * (D (ratio b f-1) - K.log (ratio b f)*m)) :
    slope (slope P) 1 = power b *
      (m - (1+power b)* slope D 0 - power b * slope (slope D) 0) := by
  let r := ratio b
  let p := power b
  let L := fun f => -(D (r f-1) - K.log (r f)*m) - p * (r f * slope D (r f-1)-m)
  have k : L =ᶠ[nhdsZ 1] slope P := by
    have g := WideZ.disc (A := K) 0 1
    refine eventually_of_mem (mem_nhdsZ.mpr (g.near mem_disc_self)) fun f a => ?_
    have fp := near_pos a
    have rp := ratio_pos fp b
    have d := (dif_ratio fp b).log rp.ne'
    have q := (HasDifZ.id (v := 1) (x := f)).neg.mul ((slide h b a).sub (d.mul (.const m)))
    have q := q.congr (g := P) (eventually_of_mem (mem_nhdsZ.mpr (g.near a))
      fun f z => (e f z).symm)
    rw [slope, q.difZ]
    dsimp only [L, p, r]
    rw [mul_zero, add_zero, neg_one_mul, neg_mul, ← sub_eq_add_neg, sub_right_inj,
      mul_sub, mul_sub, ← mul_assoc, ← mul_assoc f,
      ← mul_assoc f (_ / _ / _), ← mul_div_assoc f (_ / _),
      mul_div_cancel₀ _ fp.ne', mul_div_cancel_right₀ _ rp.ne']
  have gh : Arc (slope D) := h.hol.arc_difZ .delta .id (.const 1) (fun _ h => h)
  have a : High 0 ((1 : K)-1) := by rw [sub_self]; exact .zero
  have d := dif_ratio zero_lt_one b
  have f := ((slide h b a).sub ((d.log (ratio_pos zero_lt_one b).ne').mul (.const m))).neg
  have g := f.sub ((HasDifZ.const (x := (1 : K)) (v := 1) (power b)).mul
    ((d.mul (slide gh b a)).sub (.const m)))
  rw [slope, (g.congr k).difZ, ratio_one, sub_self]
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, div_one, sub_zero]
  karith

end

/-! ## Euler derivatives of the field -/

def Euler (n : ℕ) (V : Orbital) : Orbital :=
  fun y => iterZ n V y (fun _ => y)

variable {V W : Orbital} {p : ℝ}

theorem Euler_line (n V y) :
    Euler n V y = iterZ n (fun t : K => V ((1+t) • y)) 0 (fun _ => 1) := by
  simp only [Euler, add_smul, one_smul, iterZ_line]

section
variable [Stage]

theorem Euler_add (f : QField p V) (g : QField p W) (n) :
    Euler n (V+W) = Euler n V + Euler n W :=
  funext fun y => (at_field f y).iterZ_add (at_field g y) n _

omit [Stage] in
theorem Euler_hom (V : Orbital) (m : ℕ)
    (h : ∀ (c : K) y, V (c • y) = c ^ m • V y) :
    Euler 1 V = (m : K) • V ∧ Euler 2 V = ((m : K) * ↑(m-1 : ℕ)) • V := by
  have d (n : ℕ) (x : K) := ((HasDifZ.const 1).add (HasDifZ.id (x := x) (v := 1))).pow n
  simp only [zero_add, mul_one] at d
  constructor
  · funext y
    simp only [Euler_line, h, iterZ_one]
    rw [((d m 0).smul (.const (V y))).difZ]
    simp
  · funext y
    rw [Euler_line]
    simp only [h, iterZ_succ, iterZ_zero, fun x => ((d m x).smul (.const (V y))).difZ,
      smul_zero, add_zero]
    rw [((((HasDifZ.const (m : K)).mul (d (m-1) 0)).smul (.const (V y)))).difZ]
    simp

theorem Euler_field [TransferTheory] [FilterTheory] (f : QField p V) (n) :
    QField p (Euler n V) where
  lifts := by
    exact LiftsOn.iterZ_family (f := fun _ : Y => V)
      ((LiftsOn.id.snd).post f.lifts) (fun y _ => f.hol y) .id (.pi (fun _ => .id))
  hol y := ((f.hol y).hol_iterZ (.disc ..) n).comp
    (f := fun y => (y, fun _ => y)) (.pair .id (fun _ h _ _ => h))
    (fun _ k => ⟨k, trivial⟩)
end

/-! ## Carrying the price along a width curve -/

structure Crew (r : K) (u v : Orbital) : Prop where
  ne : r ≠ 0
  low : r ≺ₖ 1
  thin : Regular u
  wide : Regular v
  k : sob 4 (u-squeezed) ≺ₖ 1
  h : sob 4 (v-ground) ≺ₖ 1
  symm : QTwin v v

def rain (r : K) (u v : Orbital) (t θ : K) : Orbital :=
  fun y => qCross θ u u y * qPot (r*(1+t)) 1 θ v v y

def wind (r u v t x) := (1-K.cos x) • ∫ᶻ y, rain r u v t (x/2) y

def swell (r u v t) := (∫ᶻ x, wind r u v t x ∂circleZ).re

def crosswind (r v n θ) := Euler n (qPot r 1 θ v v)

def salute (r u v n x) := (1-K.cos x) * (tap (x/2) (crosswind r v n (x/2)) u u).re

theorem arc_zero [Stage] {f : K → KC} (h : Arc f) : HolAt f 0 :=
  ⟨0, delta_eq_disc ▸ h.hol⟩

namespace Crew
open scoped OClear

variable [Stage] [ForceTheory] {r : K} {u v : Orbital} (s : Crew r u v)
include s

theorem field (θ) : QField 0 (qPot r 1 θ v v) :=
  field_qPot s.wide.band s.wide.band le_rfl one_ne_zero (by kgrow [s.low]) _

theorem rain_int (t θ) : IntegrableZ (rain r u v t θ) volumeZ := by
  obtain ⟨_, f⟩ := Flare.field s.wide.soft s.wide.soft one_ne_zero (r*(1+t)) θ
  exact (soft_qCross s.thin.soft s.thin.soft _).integrableZ.mul_right f.lifts

omit [ForceTheory] in
theorem footprint (θ y) (g : qCross θ u u y ≠ 0) : Price 0 y :=
  by simpa using (band_qRot s.thin.band le_rfl (-θ)).support _ (right_ne_zero_of_mul g)

theorem rain_path (θ y) : Arc (fun t => rain r u v t θ y) ∧
    ∀ n, iterZ n (fun t => rain r u v t θ y) 0 (fun _ => 1) =
      qCross θ u u y * crosswind r v n θ y := by
  unfold rain
  by_cases z : qCross θ u u y = 0
  · simp only [z, zero_mul, iterZ_const_zero]
    exact ⟨.const _, fun _ => trivial⟩
  have e (t) : qPot (r*(1+t)) 1 θ v v y = qPot r 1 θ v v ((1+t) • y) := by
    rw [qPot, qPot, mul_smul]
  have h : Arc (fun t => qPot r 1 θ v v ((1+t) • y)) :=
    (s.field _).hol y (.smul (.add (.const _) .id) (.const _)) (fun t (g : High 0 _) => by
      change High 0 ((1+t) • y - y)
      rw [add_smul, one_smul, add_sub_cancel_left]
      simpa using g.smul_price (s.footprint θ y z))
  simp only [e]
  refine ⟨.mul (.const _) h, fun n => ?_⟩
  rw [crosswind, Euler_line]
  exact (arc_zero h).iterZ_linear (LinearMap.mul K KC (qCross θ u u y)) ..

theorem wind_int (t) : IntegrableZ (wind r u v t) circleZ := by
  apply LiftsOn.integrableZ
  refine .smul (.sub (.const 1) (.cos .id)) ?_
  refine LiftsOn.integralZ (f := fun x => rain r u v t (x/2)) ?_ ?_
  · rw [volumeZ_set]
    have l : LiftsOn (fun x => x/2) circleZ.set :=
      .div .id (.const _) (fun _ _ => by norm_num)
    have a := liftsOn_qRot (u := fun _ => u) l.neg
      (LiftsOn.id.snd.post s.thin.band.lifts) (fun _ _ => s.thin.band)
    have b := liftsOn_qPot (s := fun _ => r*(1+t)) (t := fun _ => 1)
      (w := fun _ => v) (v := fun _ => v)
      (LiftsOn.id.snd.post s.wide.band.lifts) (LiftsOn.id.snd.post s.wide.band.lifts)
      (fun _ _ => s.wide.band) (fun _ _ => s.wide.band) (.const _) (.const _) l
      (fun _ _ => one_ne_zero)
    exact (a.conj.mul a).mul b
  · rw [volumeZ_set]
    obtain ⟨c, h, k, f⟩ := supportFamilyZ_of_phaseBand (x := fun x => qRot (-(x/2)) u)
      (fun x (_ : x ∈ circleZ.set) => band_qRot s.thin.band le_rfl _)
    exact ⟨c, h, k, fun x hx y hy g => f x hx y hy (right_ne_zero_of_mul (left_ne_zero_of_mul g))⟩

theorem gust (θ) : Arc (fun t => ∫ᶻ y, rain r u v t θ y) :=
  arc_integralZ (fun _ _ => (s.rain_path ..).1) (fun _ _ => s.rain_int ..)

theorem wind_arc (x) : Arc (fun t => wind r u v t x) :=
  .smul (.const _) (s.gust _)

theorem due : Arc (fun t => ∫ᶻ x, wind r u v t x ∂circleZ) :=
  arc_integralZ (fun x _ => s.wind_arc x) (fun t _ => s.wind_int t)

theorem path : Arc (swell r u v) := s.due.re

section
variable [TransferTheory] [FilterTheory]

theorem gust_path (x n) :
    (iterZ n (fun t => wind r u v t x) 0 (fun _ => 1)).re =
      salute r u v n x := by
  let θ := x/2
  have q := (iter_integral (f := fun t y => rain r u v t θ y)
    (fun _ _ => (s.rain_path ..).1) (fun _ _ => s.rain_int ..)
    n (fun _ => 1) 0 zero_mem_delta).2
  simp only [fun y => (s.rain_path θ y).2 n] at q
  have f : QField 0 (crosswind r v n θ) := Euler_field (s.field _) n
  unfold wind
  rw [(arc_zero (s.gust θ)).iterZ_const_smul, q, ← tap_int f s.thin.soft s.thin.soft,
    KC.smul_re]
  rfl

theorem curves (n) :
    LiftsOn (salute r u v n) circleZ.set ∧
    iterZ n (swell r u v) 0 (fun _ => 1) = ∫ᶻ x, salute r u v n x ∂circleZ := by
  obtain ⟨a, g⟩ := iter_integral (f := wind r u v)
    (fun x _ => s.wind_arc x) (fun _ _ => s.wind_int _) n (fun _ => 1) 0 zero_mem_delta
  rw [← funext (fun x => s.gust_path x n)]
  refine ⟨a.1.re, ?_⟩
  rw [← re_integralZ, ← g]
  exact (arc_zero s.due).iterZ_linear ⟨⟨KC.re, KC.add_re⟩, fun c x => KC.smul_re x c⟩ n _

end

omit s [ForceTheory] in
theorem mass_one : (∫ᶻ x, 1-K.cos x ∂circleZ) = 1 := by
  have e := circleZ_translate K.pi PeriodicAngle.cos (by oclear)
  simp only [K.cos_add, K.cos_pi, K.sin_pi, mul_zero, sub_zero, mul_neg_one, integralZ_neg] at e
  rw [integralZ_sub, circleZ_const]
  karith [e]

def mass (u v : Orbital) := (kip2 v v * kip2 u u).re

omit [ForceTheory] in
theorem thin_price {d : K} (p : d ≠ 0) :
    LinkedPair.cost (r*d) 1 u v = swell r u v (d-1) := by
  unfold LinkedPair.cost LinkedPair.L swell wind rain
  have a := s.thin.soft
  have b := s.wide.soft
  simp only [zero_mul, KC.phase_zero, one_mul,
    kip2_logTrap b b a (mul_ne_zero s.ne p) one_ne_zero a, show 1+(d-1) = d by ring]

omit [ForceTheory] in
theorem wide_price {d : K} (p : d ≠ 0) :
    LinkedPair.cost (1/d) r v u =
      swell r u v (d-1) - K.log d * mass u v := by
  have a := s.thin.soft
  have b := s.wide.soft
  have i := div_ne_zero one_ne_zero p
  have g (θ) : kip2 u (logTrap (r*d) 1 θ v v u) =
      kip2 v (logTrap (1/d) r θ u u v) + K.log d • (kip2 v v * kip2 u u) := by
    have k := logTrap_mul b b a s.ne i p θ
    rw [mul_comm d r, show d*(1/d)=1 by field_simp] at k
    rw [k, kip2_add_right, kip2_real_right, kip2_smul_right]
    congr 1
    exact kip2_logTrapβ_swap b b a s.ne i a [] θ
  rw [← s.thin_price p]
  simp only [LinkedPair.cost, LinkedPair.L, zero_mul, KC.phase_zero, one_mul, g, smul_add,
    integralZ_add, integralZ_smul_const, mass_one, one_smul, KC.add_re, KC.smul_re, mass]
  abel

def arcOne (r u v) := slope (swell r u v) 0
def arcTwo (r u v) := slope (slope (swell r u v)) 0

theorem thin_bend [ElemTheory] :
    LinkedPair.curvature r 1 u v = (arcOne r u v - arcTwo r u v)/4 := by
  unfold LinkedPair.curvature
  change slope (slope _) 1 = _
  rw [price_second s.path false 0]
  · unfold power arcOne arcTwo; simp; ring
  · intro f h
    rw [mul_zero, sub_zero, ← s.thin_price (ratio_pos (near_pos h) false).ne']
    simp only [ratio, Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv]

theorem wide_bend [ElemTheory] :
    LinkedPair.curvature 1 r v u = mass u v / 2 - (3*arcOne r u v + arcTwo r u v)/4 := by
  unfold LinkedPair.curvature
  change slope (slope _) 1 = _
  rw [price_second s.path true (mass u v)]
  · unfold power arcOne arcTwo; simp; ring
  · intro f h
    rw [← s.wide_price (ratio_pos (near_pos h) true).ne']
    rfl

/-! ## Estimating the curvature -/

-- Use only n = 1 or 2 here; weight = 4 or 12 respectively.

def weight (n : ℕ) : K := if n=1 then 4 else 12

theorem tail_field (θ) : QField 0 (muff 5 r 1 θ v v) :=
  (s.field _).sub (field_qTaylor (s.field _) ..)

theorem draft {n : ℕ} (h : n = 1 ∨ n = 2) (θ) :
    crosswind r v n θ =
      ((2*r^2) • Flare.line 2 θ v v + (weight n * r^4) • Flare.line 4 θ v v) +
      Euler n (muff 5 r 1 θ v v) := by
  have a := s.wide.soft
  let l (m : ℕ) := r^m • Flare.line m θ v v
  let C : Orbital := fun _ => qPot r 1 θ v v 0
  have c : QField 0 C := .const _
  have e : qPot r 1 θ v v = (C + (l 2 + l 4)) + muff 5 r 1 θ v v := by
    funext y
    have g := centered_four a a s.ne one_ne_zero s.symm θ
    rw [muff_four a a s.ne one_ne_zero, div_one, ← add_assoc] at g
    rw [Pi.add_apply, Pi.add_apply, add_assoc, ← Pi.add_apply]
    exact sub_eq_iff_eq_add'.mp (congrFun g y)
  have j m : QField 0 (l m) := (line_field a a ..).smul _
  have k : Euler n C = 0 := funext fun _ => by
    rcases h with rfl|rfl <;> exact iterZ_const_succ ..
  have d m := Euler_hom (l m) m (fun c y => by
    simp only [l, Flare.line, Pi.smul_apply, jet_dir (star_at a a _)]
    exact smul_comm ..)
  rw [crosswind, e, Euler_add (c.add ((j _).add (j _))) (s.tail_field _),
    Euler_add c ((j _).add (j _)), k, zero_add, Euler_add (j _) (j _)]
  rcases h with rfl|rfl
  · rw [(d _).1, (d _).1]
    simp [l, smul_smul, weight]
  · rw [(d _).2, (d _).2]
    norm_num [l, smul_smul, weight]

variable [TransferTheory] [FilterTheory]

theorem tail_tap (θ n) :
    (tap θ (Euler n (muff 5 r 1 θ v v)) u u).abs ≺ₖ r^4 := by
  have a := s.thin.soft
  have b := s.wide.soft
  have w : |r/1| ≤ 1 := by simpa using s.low.lt.le
  have l (y) : (Euler n (muff 5 r 1 θ v v) y).abs ≲ₖ
      r^5 * (1 + knorm y)^(5+n) := by
    have g := fieldBound_qPot_tail b b s.ne one_ne_zero w 5 (by decide) θ
      n n le_rfl y (fun _ => y)
    rw [div_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at g
    have m := KBound.of_le (b := Ultra.Budget.base) (knorm_nonneg y)
      (le_add_of_nonneg_left zero_le_one)
    rw [pow_add, ← mul_assoc]
    refine g.trans (.mul (.mul ?_ (by rfl)) (m.pow _))
    kgrow [s.wide.sob (max (max n 5) 4)]
  kgrow [tap_bound (Euler_field (s.tail_field θ) n) a a _ _ l θ, s.thin.norm,
    s.thin.sob (5+n), s.ne, s.low]

variable [ElemTheory]

theorem salute_diff (x) :
    salute r u v 1 x - salute r u v 2 x - (16*r^4)*((1-K.cos x)*ash x) ≺ₖ r^4 := by
  rw [salute, salute, s.draft (.inl rfl), s.draft (.inr rfl)]
  simp only [weight, ↓reduceIte, OfNat.ofNat_ne_one, tap_add, tap_smul, KC.add_re, KC.smul_re]
  let t := tap (x/2) (Flare.line 4 (x/2) v v) u u
  have h : t.re + ash x * 2 ≺ₖ 1 := by
    rw [← KC.ofK_re (ash x * 2), ← KC.add_re]
    unfold t
    kgrow [pulse_first s.thin s.k s.wide s.h x]
  let c := 1-K.cos x
  let f n := tap (x/2) (Euler n (muff 5 r 1 (x/2) v v)) u u
  have e (n) : (f n).abs ≺ₖ r^4 := s.tail_tap _ _
  suffices c * (-8*r^4 * (t.re + ash x * 2) + (f 1).re - (f 2).re) ≺ₖ r^4 by
    unfold t c f at this
    convert this using 1
    ring
  have l : c ≲ₖ 1 := by unfold c; kgrow []
  kgrow [h, l, s.ne, e 1, e 2]

omit [ElemTheory] in
theorem salute_low (n) (h : n=1 ∨ n=2) (x) : salute r u v n x ≺ₖ 1 := by
  rw [salute, s.draft h]
  simp only [tap_add, tap_smul, KC.add_re, KC.smul_re]
  have k (m) (p : 1 ≤ m) : (tap (x/2) (Flare.line m (x/2) v v) u u).abs ≲ₖ 1 := by
    have g := tap_line s.wide.soft s.wide.soft s.thin.soft s.thin.soft p (x/2)
    kgrow [g, s.wide.sob (max m 4), s.thin.sob m, s.thin.norm]
  have l : weight n ≲ₖ 1 := by rw [weight]; split <;> kgrow []
  kgrow [k 2 (by decide), k 4 (by decide), s.tail_tap (x/2) n, s.low, l]

omit [ElemTheory] in
theorem arc_low : arcOne r u v ≺ₖ 1 ∧ arcTwo r u v ≺ₖ 1 := by
  have g (n) (h : n=1 ∨ n=2) : iterZ n (swell r u v) 0 (fun _ => 1) ≺ₖ 1 := by
    obtain ⟨x, f⟩ := somewhere (s.curves n).1
    rw [(s.curves n).2]
    exact f.trans_strict (s.salute_low n h _)
  unfold arcOne arcTwo slope
  constructor
  · simpa only [iterZ_one] using g 1 (.inl rfl)
  · simpa only [iterZ_succ, iterZ_zero] using g 2 (.inr rfl)

theorem arc_high : arcOne r u v - arcTwo r u v - (16*r^4)*coal ≺ₖ r^4 := by
  obtain ⟨a, d⟩ := s.curves 1
  obtain ⟨b, e⟩ := s.curves 2
  simp only [iterZ_succ, iterZ_zero] at d e
  unfold arcOne arcTwo slope
  rw [d, e, coal, ← integralZ_const_mul, ← integralZ_sub, ← integralZ_sub]
  obtain ⟨x, f⟩ := somewhere ((a.sub b).sub
    ((LiftsOn.const (16*r^4)).mul ((LiftsOn.sub (.const 1) (.cos .id)).mul
      (ash_lifts.mono (Set.subset_univ _)))))
  exact f.trans_strict (s.salute_diff x)

end Crew

theorem strict_positive {x y w : K} (p : 0 < y) (e : y ≐ₖ w)
    (h : x-y ≺ₖ w) : 0 < x ∧ x ≐ₖ w := by
  have j : x-y ≺ₖ y := by kgrow [h, e]
  have l := j.lt
  rw [abs_of_pos p] at l
  refine ⟨by karith [abs_lt.mp l], ?_⟩
  kgrow [h, e]

variable [Stage]

theorem near_norm {u v : Orbital} (a : Regular u) (b : Regular v)
    (n : knorm2 v = 1) (k : sob 4 (u-v) ≺ₖ 1) : knorm2 u ≐ₖ 1 := by
  have e := (Lyre.norm_diff a.soft b.soft).trans (norm_sob (soft_sub a.soft b.soft) 4)
  rw [n] at e
  kgrow [e, k]

namespace Crew
open LinkedPair

variable [ElemTheory] {r : K} {u v : Orbital} (s : Crew r u v)
include s

theorem mass_eq : 0 < mass u v ∧ mass u v ≐ₖ 1 := by
  have a := near_norm s.thin PreludeQ.squeezed_regular PreludeQ.norm s.k
  have b := near_norm s.wide ground_tuned.regular ground_tuned.norm s.h
  rw [mass, s.thin.soft.integrableZ.kip2_self, s.wide.soft.integrableZ.kip2_self,
    ← KC.ofK_mul, KC.ofK_re]
  have p : knorm2 u ≠ 0 := by kgrow [a]
  have q : knorm2 v ≠ 0 := by kgrow [b]
  exact ⟨by positivity, by kgrow [a, b]⟩

variable [ForceTheory] [TransferTheory] [FilterTheory]

theorem wide_result : 0 < curvature 1 r v u ∧ curvature 1 r v u ≐ₖ 1 := by
  obtain ⟨p, q⟩ := s.mass_eq
  refine strict_positive (half_pos p) (by kgrow [q]) ?_
  rw [s.wide_bend, sub_right_comm, sub_self]
  kgrow [s.arc_low.1, s.arc_low.2]

theorem thin_result [FourierTheory] :
    0 < curvature r 1 u v ∧ curvature r 1 u v ≐ₖ r^4 := by
  have p : 0 < (16*r^4)*coal :=
    mul_pos (by have := s.ne; positivity) coal_pos
  refine strict_positive (div_pos p (show (0 : K)<4 by norm_num)) (by kgrow [coal_lim]) ?_
  rw [s.thin_bend, ← sub_div]
  kgrow [s.arc_high]

end Crew
end Bend

theorem near_regular [Stage] {u v : Orbital} {δ : K}
    (p : δ ≺ₖ 1) (h : SchwartzCap Ultra.Budget.base δ (u-v)) (a : Regular v) :
    Regular u ∧ sob 4 (u-v) ≺ₖ 1 := by
  rw [schwartzCap_iff_sob] at h
  have b : Regular (u-v) := ⟨h.1.softZ, fun j => by kgrow [p, h.2 j]⟩
  exact ⟨sub_add_cancel u v ▸ b.add a, (h.2 4).trans_strict p⟩

/-! ## Conclusion -/

open PreludeQ

omit [Zoom] in
theorem apex [Stage] [ForceTheory] [TransferTheory] [FilterTheory]
    [ElemTheory] [FourierTheory] : Apex where
  peak := {
    tight := tight
    ellipse := ellipse_H
    tame := fun o => regular_iff.mp (seed_tuned o).regular
    unit := fun o => (seed_tuned o).unit
    mirror := seed_mirror
    eigen := fun o => (seed_tuned o).eigenH
    bound := fun o => (seed_tuned o).bound
    horiz_tame := regular_iff.mp horiz_tuned.regular
    horiz_unit := horiz_tuned.unit
    horiz_orth := cart_tuned.orth horiz_tuned c_twin
    horiz_eigen := by
      rw [horiz_tuned.eigenH, horiz_tuned.energy_eq, cart_tuned.energy_eq]; rfl
    vertical := cart_gap
    cart_off := cart_off
    split_pos := fun a b _ => Fork.split_pos a.ne' b.ne'
    split_bound := Fork.split_bound
    mix := Fork.mix
    W_tame := fun o => regular_iff.mp (W_regular o)
    T_tame := fun o => regular_iff.mp (T_regular o)
    W_mirror := fun o => (response o false).mirror
    T_mirror := fun o => (response o true).mirror
    W_solve := W_solve
    T_solve := T_solve
    chi_pos := chi_pos
    chi_neg := chi_neg
    chi_bound := chi_bound
    origin := origin_size
    taylor := Flare.apex_taylor
    squeeze_tame := regular_iff.mp squeezed_regular
    squeeze_unit := PreludeQ.unit
    squeeze_mirror := PreludeQ.mirror
    squeeze_y := y_kip
    squeeze_p := p_formula
    squeeze_eigen := by rw [gap_eq, eigen]
    gap_pos := by rw [gap_eq]; exact gamma_pos
    gap_bound := by rw [gap_eq]; exact gamma_lim
    gap_Q := gap_Q
    direct_le := direct_le
    relax := relax
    bend := by
      intro r δ u v p l d h g e
      obtain ⟨a, k⟩ := near_regular d h squeezed_regular
      obtain ⟨b, m⟩ := near_regular d g ground_tuned.regular
      have z y : v (-y) = (1 : K) • v y := by rw [e, one_smul]
      have s : Bend.Crew r u v := ⟨p.ne', l, a, b, k, m, 1, one_pow _, z, z⟩
      exact ⟨s.thin_result.1, s.thin_result.2, s.wide_result⟩
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Point.apex

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
