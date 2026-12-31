module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Trench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Brace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Polar coordinates: basic tools

The chart and basis, their inversions and differentials.
Also some calculus tools for explicit expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZRead
open Ultra ZoomCalc Set
open scoped Matrix

variable [Zoom]
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

section Tip
open Filter

theorem near_pos [ArcTheory] {f : X → K} {x : X} (h : HolAt f x) (e : 0 < f x) :
    ∀ᶠ y in nhdsZ x, 0 < f y := by
  obtain ⟨p, hp⟩ := exists_low e.ne'
  filter_upwards [h.contAtZ.tendsto.eventually (eventually_high_nhdsZ p)] with y hy
  have t := hy.abs_lt hp
  rw [abs_of_pos e, abs_lt] at t
  exact (neg_add_cancel _).symm.trans_lt (lt_sub_iff_add_lt.mp t.1)

variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Convenient pair of facts for computing with differentials on zooms. -/
structure Tip [Cart X] [Cart A] (x v : X) (f : X → A) (a : A) : Prop where
  hol : HolAt f x
  dif : HasDifZ f x v a

variable {x v : X}
open Filter

namespace Tip

section
variable {f g : X → A} {a b : A}

theorem val (h : Tip x v f a) : difZ f x v = a := h.dif.difZ

theorem ofHol [ArcTheory] (h : HolAt f x) (v : X) : Tip x v f (difZ f x v) :=
  ⟨h, h.hasDifZ _⟩

theorem set (h : Tip x v f a) (e : a = b) : Tip x v f b := e ▸ h

theorem congr (h : Tip x v f a) (e : f =ᶠ[nhdsZ x] g) : Tip x v g a :=
  ⟨h.hol.congr e, h.dif.congr e⟩

theorem id (x v : X) : Tip x v (fun x => x) v := ⟨.id, .id⟩

theorem const (c : A) : Tip x v (fun _ => c) 0 := ⟨.const _, .const _⟩

theorem through [ArcTheory] {g : A → B} (h : Tip x v f a) (hg : HolAt g (f x)) :
    Tip x v (fun x => g (f x)) (difZ g (f x) a) :=
  ⟨hg.comp h.hol, h.dif.comp hg⟩

theorem holSplitDif [ArcTheory] {g : X → A} {F : A → B}
    (hf : HolAt f x) (hg : HolAt g x) (h : HolAt F (f x)) :
    HolAt (fun x => difZ F (f x) (g x)) x :=
  HolAt.comp (f := fun x => (f x, g x)) (g := fun y => difZ F y.1 y.2)
    (h.holAt_difZ _) (hf.pair hg)

theorem thenTip [ArcTheory] {g : A → B} {b : B} (h : Tip x v f a) (hg : Tip (f x) a g b) :
    Tip x v (fun x => g (f x)) b := (h.through hg.hol).set hg.val

theorem neg (h : Tip x v f a) : Tip x v (fun x => -f x) (-a) :=
  ⟨h.hol.neg, h.dif.neg⟩

theorem add (h : Tip x v f a) (k : Tip x v g b) :
    Tip x v (fun x => f x + g x) (a + b) :=
  ⟨h.hol.add k.hol, h.dif.add k.dif⟩

theorem sub (h : Tip x v f a) (k : Tip x v g b) :
    Tip x v (fun x => f x - g x) (a - b) :=
  ⟨h.hol.sub k.hol, h.dif.sub k.dif⟩

theorem constAdd (h : Tip x v f a) (c : A) : Tip x v (fun x => c + f x) a :=
  ((const c).add h).set (zero_add _)

theorem subConst (h : Tip x v f a) (c : A) : Tip x v (fun x => f x - c) a :=
  (h.sub (const c)).set (sub_zero _)

theorem smul {f : X → K} {a : K} (h : Tip x v f a) (k : Tip x v g b) :
    Tip x v (fun x => f x • g x) (a • g x + f x • b) :=
  ⟨h.hol.smul k.hol, h.dif.smul k.dif⟩

theorem constSmul (h : Tip x v f a) (c : K) :
    Tip x v (fun x => c • f x) (c • a) :=
  ⟨.smul (.const _) h.hol, h.dif.const_smul _⟩

theorem pair {g : X → B} {b : B} (h : Tip x v f a) (k : Tip x v g b) :
    Tip x v (fun x => (f x, g x)) (a, b) :=
  ⟨h.hol.pair k.hol, h.dif.pair k.dif⟩

theorem bilinear {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {g : X → B} {b : B} (h : Tip x v f a) (k : Tip x v g b) (L : A →ₗ[K] B →ₗ[K] C) :
    Tip x v (fun x => L (f x) (g x)) (L a (g x) + L (f x) b) :=
  ⟨h.hol.bilinear k.hol L, h.dif.bilinear k.dif L⟩

end

theorem fst {f : X → A × B} {a} (h : Tip x v f a) :
    Tip x v (fun x => (f x).1) a.1 :=
  ⟨h.hol.fst, h.dif.fst⟩

theorem snd {f : X → A × B} {a} (h : Tip x v f a) :
    Tip x v (fun x => (f x).2) a.2 :=
  ⟨h.hol.snd, h.dif.snd⟩

theorem atIdx {ι : Type} [Finite ι] {f : X → ι → A} {a} (h : Tip x v f a) (i : ι) :
    Tip x v (fun x => f x i) (a i) :=
  ⟨h.hol.apply i, h.dif.apply i⟩

theorem array {ι : Type} [Finite ι] {f : X → ι → A} {a}
    (h : ∀ i, Tip x v (fun x => f x i) (a i)) : Tip x v f a :=
  ⟨holAt_pi_iff.mpr (fun i => (h i).hol), hasDifZ_pi_iff.mpr (fun i => (h i).dif)⟩

theorem dot {ι : Type} [Fintype ι] {f g : X → ι → K} {a b}
    (h : Tip x v f a) (k : Tip x v g b) :
    Tip x v (fun x => f x ⬝ᵥ g x) (a ⬝ᵥ g x + f x ⬝ᵥ b) :=
  h.bilinear k (dotProductBilin K K)

theorem vec2 {f g : X → A} {a b} (h : Tip x v f a) (k : Tip x v g b) :
    Tip x v (fun x => ![f x, g x]) ![a, b] :=
  array (by intro i; fin_cases i; exact h; exact k)

theorem vec4 {f g r s : X → A} {a b c d}
    (h : Tip x v f a) (k : Tip x v g b) (j : Tip x v r c) (m : Tip x v s d) :
    Tip x v (fun x => ![f x, g x, r x, s x]) ![a, b, c, d] :=
  array (by intro i; fin_cases i; exact h; exact k; exact j; exact m)

variable {f g : X → K} {a b : K}

theorem mul (h : Tip x v f a) (k : Tip x v g b) :
    Tip x v (fun x => f x * g x) (a * g x + f x * b) := h.smul k

theorem constMul (h : Tip x v f a) (c : K) :
    Tip x v (fun x => c * f x) (c * a) := h.constSmul c

theorem divConst (h : Tip x v f a) (c : K) :
    Tip x v (fun x => f x / c) (a / c) := by
  simp only [div_eq_inv_mul]
  exact h.constMul _

theorem pow (h : Tip x v f a) (n : ℕ) :
    Tip x v (fun x => f x ^ n) (n * f x ^ (n-1) * a) :=
  ⟨h.hol.pow n, h.dif.pow n⟩

theorem sq (h : Tip x v f a) :
    Tip x v (fun x => f x ^ 2) (2 * f x * a) :=
  (h.pow 2).set (by simp)

variable [ArcTheory]

theorem div (h : Tip x v f a) (k : Tip x v g b) (e : g x ≠ 0) :
    Tip x v (fun x => f x / g x) ((a * g x - f x * b) / g x ^ 2) :=
  ⟨h.hol.div k.hol e, h.dif.div k.dif e⟩

theorem inv (h : Tip x v f a) (e : f x ≠ 0) :
    Tip x v (fun x => (f x)⁻¹) (-a / f x ^ 2) :=
  ⟨h.hol.inv e, h.dif.inv e⟩

theorem sqrt [ElemTheory] (h : Tip x v f a) (e : 0 < f x) :
    Tip x v (fun x => K.sqrt (f x)) (a / (2 * K.sqrt (f x))) := by
  obtain ⟨p, hp⟩ := exists_low e.ne'
  exact ⟨((hol_sqrt hp).at_disc mem_disc_self).comp h.hol, h.dif.sqrt e⟩

end Tip
end Tip

/-! ## The transverse plane -/

section Plane

variable (u v : V2 K)

theorem ext2 {u v : V2 K} (a : u 0 = v 0) (b : u 1 = v 1) : u = v := by
  funext i
  fin_cases i
  exact a
  exact b

theorem dot2 : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 := Fin.sum_univ_two _

theorem J_dot : J u ⬝ᵥ v = -(u ⬝ᵥ J v) := by
  simp only [dot2, J, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

@[simp] theorem J_J : J (J u) = -u := ext2 rfl rfl

@[simp] theorem J_dot_J : J u ⬝ᵥ J v = u ⬝ᵥ v := by
  rw [J_dot, J_J, dotProduct_neg, neg_neg]

@[simp] theorem J_dot_self : J u ⬝ᵥ u = 0 := by
  have h := J_dot u u
  rw [dotProduct_comm u] at h
  exact eq_zero_of_neg_eq h.symm

@[simp] theorem dot_self_J : u ⬝ᵥ J u = 0 := by rw [dotProduct_comm, J_dot_self]

theorem J_add : J (u+v) = J u + J v := ext2 (neg_add ..) rfl

theorem J_smul (c : K) : J (c • u) = c • J u := ext2 (mul_neg c _).symm rfl

theorem resolve : (u ⬝ᵥ v) • u + (J u ⬝ᵥ v) • J u = (u ⬝ᵥ u) • v := by
  apply ext2 <;>
    simp only [dot2, Pi.smul_apply, Pi.add_apply, smul_eq_mul, J, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

theorem pythagoras : (u ⬝ᵥ v)^2 + (J u ⬝ᵥ v)^2 = (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  have h := congrArg (fun x => x ⬝ᵥ v) (resolve u v)
  simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul, ← sq] using h

theorem norm_nn : 0 ≤ gloss.norm u := K.sqrt_nonneg _

theorem norm_sq : gloss.norm u ^ 2 = u ⬝ᵥ u :=
  K.sq_sqrt (by rw [dot2]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem norm_coord (i : Fin 2) : |u i| ≤ gloss.norm u := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nn _), sq_abs, norm_sq, dot2, sq]
  fin_cases i
  · exact le_add_of_nonneg_right (mul_self_nonneg _)
  · exact le_add_of_nonneg_left (mul_self_nonneg _)

theorem secant_sq : gloss.secant u ^ 2 = 1 + u ⬝ᵥ u :=
  K.sq_sqrt (by rw [← norm_sq]; positivity)

theorem secant_ge : 1 ≤ gloss.secant u := by
  rw [← sq_le_sq₀ zero_le_one (show 0 ≤ gloss.secant u from K.sqrt_nonneg _),
      secant_sq, ← norm_sq, one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem secant_pos : 0 < gloss.secant u := one_pos.trans_le (secant_ge _)

theorem dot_bound : |u ⬝ᵥ v| ≤ gloss.norm u * gloss.norm v := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nn u) (norm_nn v)),
      mul_pow, sq_abs, norm_sq, norm_sq, ← pythagoras]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {x w : X} {f : X → V2 K} {df : V2 K}

theorem Tip.turn (h : Tip x w f df) :
    Tip x w (fun x => J (f x)) (J df) :=
  (h.atIdx 1).neg.vec2 (h.atIdx 0)

variable [ArcTheory] [ElemTheory]

theorem Tip.norm (h : Tip x w f df) (p : 0 < gloss.norm (f x)) :
    Tip x w (fun x => gloss.norm (f x)) ((f x ⬝ᵥ df) / gloss.norm (f x)) := by
  apply ((h.dot h).sqrt (by rw [← norm_sq]; exact pow_pos p _)).set
  rw [dotProduct_comm df, ← two_mul]
  exact mul_div_mul_left _ _ (by norm_num : (2 : K) ≠ 0)

theorem Tip.secant (h : Tip x w f df) :
    Tip x w (fun x => gloss.secant (f x)) ((f x ⬝ᵥ df) / gloss.secant (f x)) := by
  apply (((h.dot h).constAdd 1).sqrt (by rw [← norm_sq]; positivity)).set
  rw [dotProduct_comm df, ← two_mul]
  exact mul_div_mul_left _ _ (by norm_num : (2 : K) ≠ 0)

end Plane

section Four

theorem ext4 {u v : V4 K} (a : u 0 = v 0) (b : u 1 = v 1)
    (c : u 2 = v 2) (d : u 3 = v 3) : u = v := by
  funext i; fin_cases i
  exact a
  exact b
  exact c
  exact d

theorem ext4' {u v : V4 K} (a : u 0 = v 0) (b : u 1 = v 1) (c : y u = y v) : u = v :=
  ext4 a b (congrFun c 0) (congrFun c 1)

theorem dot4 (v w : V4 K) :
    v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 :=
  Fin.sum_univ_four _

@[simp] theorem y_put (t b : K) (q : V2 K) : y (put t b q) = q := ext2 rfl rfl

@[simp] theorem put_time (t b : K) (q : V2 K) : put t b q 0 = t := rfl

@[simp] theorem put_one (t b : K) (q : V2 K) : put t b q 1 = b := rfl

@[simp] theorem put_split (v : V4 K) : put (v 0) (v 1) (y v) = v :=
  ext4 rfl rfl rfl rfl

theorem y_add (b c : V4 K) : y (b+c) = y b + y c := ext2 rfl rfl

theorem y_sub (b c : V4 K) : y (b-c) = y b - y c := ext2 rfl rfl

theorem y_smul (a : K) (b : V4 K) : y (a • b) = a • y b := ext2 rfl rfl

variable {x v : X}

theorem Tip.tailY {b : X → V4 K} {db} (h : Tip x v b db) :
    Tip x v (fun x => y (b x)) (y db) :=
  (h.atIdx 2).vec2 (h.atIdx 3)

theorem Tip.build {t b : X → K} {q : X → V2 K} {dt db dq}
    (ht : Tip x v t dt) (hb : Tip x v b db) (hq : Tip x v q dq) :
    Tip x v (fun x => put (t x) (b x) (q x)) (put dt db dq) :=
  ht.vec4 hb (hq.atIdx 0) (hq.atIdx 1)

end Four

/-! ## Cap chart mechanics -/

namespace Bay
variable (B : Bay K)

@[simp] theorem orient_orient (b : V4 K) : B.orient (B.orient b) = b := by
  unfold orient
  split
  · exact ext4 (neg_neg _) rfl (neg_neg _) (neg_neg _)
  · rfl

theorem orient_add (b c : V4 K) : B.orient (b+c) = B.orient b + B.orient c := by
  unfold orient
  split
  · exact ext4 (neg_add ..) rfl (neg_add ..) (neg_add ..)
  · rfl

theorem orient_smul (c : K) (b : V4 K) : B.orient (c • b) = c • B.orient b := by
  unfold orient
  split
  · exact ext4 (mul_neg ..).symm rfl (mul_neg ..).symm (mul_neg ..).symm
  · rfl

theorem radius_orient (b : V4 K) : gloss.radius (B.orient b) = gloss.radius b := by
  unfold orient
  split
  · exact congrArg gloss.rt (show b 1 ^ 2 + (-b 2)^2 + (-b 3)^2 = _ by rw [neg_sq, neg_sq])
  · rfl

theorem radius_sq (z : V4 K) :
    gloss.radius z ^ 2 = z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 :=
  K.sq_sqrt (by positivity)

theorem radius_nn (z : V4 K) : 0 ≤ gloss.radius z := K.sqrt_nonneg _

theorem radius_ge (z : V4 K) : B.orient z 3 ≤ gloss.radius z := by
  rw [← radius_orient B]
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (radius_nn _)).mp ?_)
  rw [sq_abs, radius_sq]
  exact le_add_of_nonneg_left (by positivity)

theorem radius_cartesian (t r : K) (q : V2 K) (hr : 0 ≤ r) :
    gloss.radius (B.cartesian gloss t r q) = r := by
  let u := r / gloss.secant q
  rw [cartesian, radius_orient, ← sq_eq_sq₀ (radius_nn _) hr, radius_sq]
  change (u * q 0)^2 + (u * q 1)^2 + u^2 = _
  calc
    _ = u^2 * gloss.secant q ^ 2 := by rw [secant_sq, dot2]; ring
    _ = r^2 := by rw [← mul_pow, div_mul_cancel₀ r (secant_pos _).ne']

theorem gno_cartesian (t r : K) (q : V2 K) (hr : r ≠ 0) :
    B.gno (B.cartesian gloss t r q) = q := by
  have e := div_ne_zero hr (secant_pos q).ne'
  rw [gno, cartesian, orient_orient]
  exact ext2 (mul_div_cancel_left₀ _ e) (mul_div_cancel_left₀ _ e)

theorem from_gno (z : V4 K) (hz : 0 < B.orient z 3) :
    B.cartesian gloss (B.orient z 0) (gloss.radius z) (B.gno z) = z := by
  let w := B.orient z
  let q := B.gno z
  have d1 : w 3 * q 0 = w 1 := mul_div_cancel₀ _ hz.ne'
  have d2 : w 3 * q 1 = w 2 := mul_div_cancel₀ _ hz.ne'
  have u : gloss.radius z / gloss.secant (B.gno z) = w 3 := by
    rw [div_eq_iff (secant_pos _).ne',
        ← sq_eq_sq₀ (radius_nn _) (mul_nonneg hz.le (secant_pos _).le)]
    calc
      _ = w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by rw [← radius_orient B, radius_sq]
      _ = (w 3 * gloss.secant q)^2 := by
        rw [← d1, ← d2, mul_pow (w 3) (gloss.secant q), secant_sq, dot2]
        ring
  rw [cartesian, u]
  refine Eq.trans ?_ (B.orient_orient z)
  exact congrArg B.orient (ext4 rfl d1 d2 rfl)

theorem orient_cart_third (b : V4 K) :
    B.orient (B.cart gloss b) 3 = B.r (b 1) / gloss.secant (B.p • y b) := by
  rw [cart, cartesian, orient_orient]
  rfl

theorem radius_cart (b : V4 K) (h : 0 ≤ B.r (b 1)) :
    gloss.radius (B.cart gloss b) = B.r (b 1) :=
  radius_cartesian _ _ _ _ h

structure Positive : Prop where
  s : 0 < B.s
  p : 0 < B.p
  e : 0 < B.e

variable {B} (h : Positive B)
include h

namespace Positive

theorem h_pos : 0 < B.h := mul_pos h.e h.p

theorem sh_pos : 0 < B.s * B.h := mul_pos h.s h.h_pos

theorem scale_unscale (v : V4 K) : B.scale (B.unscale v) = v := by
  simp only [scale, unscale, put_time, put_one, y_put,
    inv_smul_smul₀ h.p.ne', mul_div_cancel_left₀ _ h.sh_pos.ne', put_split]

theorem unscale_scale (v : V4 K) : B.unscale (B.scale v) = v := by
  simp only [scale, unscale, put_time, put_one, y_put,
    smul_inv_smul₀ h.p.ne', mul_div_cancel₀ _ h.sh_pos.ne', put_split]

theorem r_cap (z : V4 K) : B.r (B.cap gloss z 1) = gloss.radius z := by
  rw [cap, put_one, r, R, xcoord, mul_div_cancel₀ _ h.h_pos.ne',
      add_sub_cancel, mul_div_cancel₀ _ h.s.ne', add_sub_cancel]

theorem cart_cap (z : V4 K) (hz : 0 < B.orient z 3) :
    B.cart gloss (B.cap gloss z) = z := by
  rw [cart, h.r_cap, cap, put_time, y_put, smul_inv_smul₀ h.p.ne', B.from_gno z hz]

theorem cap_cart (b : V4 K) (hb : 0 < B.r (b 1)) :
    B.cap gloss (B.cart gloss b) = b := by
  rw [cap, xcoord, radius_cart _ _ hb.le, cart,
      gno_cartesian _ _ _ _ hb.ne', inv_smul_smul₀ h.p.ne',
      cartesian, orient_orient, r, add_sub_cancel_left, mul_div_cancel_left₀ _ h.s.ne',
      R, add_sub_cancel_left, mul_div_cancel_left₀ _ h.h_pos.ne']
  exact put_split b

end Positive
end Bay

/-! ## Differentials -/

namespace Tip
variable {x v : X} {b : X → V4 K} {db : V4 K}

theorem orient (h : Tip x v b db) (B : Bay K) :
    Tip x v (fun x => B.orient (b x)) (B.orient db) := by
  unfold Bay.orient
  split
  · exact (h.atIdx 0).neg.vec4 (h.atIdx 1) (h.atIdx 2).neg (h.atIdx 3).neg
  · exact h

theorem r {f : X → K} {df} (h : Tip x v f df) (B : Bay K) :
    Tip x v (fun x => B.r (f x)) (B.s * B.h * df) :=
  ((((h.constMul B.h).constAdd rp).constMul B.s).constAdd 3).set (mul_assoc ..).symm

theorem unscale (h : Tip x v b db) (B : Bay K) :
    Tip x v (fun x => B.unscale (b x)) (B.unscale db) :=
  (h.atIdx 0).build ((h.atIdx 1).constMul _) (h.tailY.constSmul _)

theorem scale (h : Tip x v b db) (B : Bay K) :
    Tip x v (fun x => B.scale (b x)) (B.scale db) :=
  (h.atIdx 0).build ((h.atIdx 1).divConst _) (h.tailY.constSmul _)

variable [ArcTheory] [ElemTheory]

theorem height {r : X → K} {q : X → V2 K} {dr dq}
    (hr : Tip x v r dr) (hq : Tip x v q dq) :
    Tip x v (fun x => r x / gloss.secant (q x))
      (dr / gloss.secant (q x) -
        (r x / gloss.secant (q x) / gloss.secant (q x)^2) * (q x ⬝ᵥ dq)) := by
  have p := secant_pos (q x)
  apply (hr.div hq.secant p.ne').set
  field_simp

theorem cart (h : Tip x v b db) (B : Bay K) :
    Tip x v (fun x => B.cart gloss (b x)) (B.velocity gloss (b x) (B.unscale db)) := by
  have q := h.tailY.constSmul B.p
  have u := ((h.atIdx 1).r B).height q
  simp only [Bay.velocity, Bay.unscale, put_time, put_one, y_put]
  exact ((h.atIdx 0).vec4 (u.mul (q.atIdx 0)) (u.mul (q.atIdx 1)) u).orient B

end Tip

/-- Radial derivative in Cartesian coordinates. -/
def radial (z v : V4 K) :=
  (z 1 * v 1 + z 2 * v 2 + z 3 * v 3) / gloss.radius z

namespace Bay

/-- Gnomonic derivative in Cartesian coordinates. -/
def twist (B : Bay K) (z v : V4 K) : V2 K :=
  let w := B.orient z
  let u := B.orient v
  ![(u 1 * w 3 - w 1 * u 3) / w 3 ^ 2, (u 2 * w 3 - w 2 * u 3) / w 3 ^ 2]

/-- From Cartesian velocity to components in the unscaled basis. -/
def pull (B : Bay K) (z v : V4 K) : V4 K :=
  put (B.orient v 0) (radial z v) (B.twist z v)

end Bay

namespace Tip
variable {x v : X} {b : X → V4 K} {db : V4 K} [ArcTheory]

theorem gno (h : Tip x v b db) (B : Bay K) (e : B.orient (b x) 3 ≠ 0) :
    Tip x v (fun x => B.gno (b x)) (B.twist (b x) db) :=
  let k := h.orient B
  ((k.atIdx 1).div (k.atIdx 3) e).vec2 ((k.atIdx 2).div (k.atIdx 3) e)

variable [ElemTheory]

theorem radius (h : Tip x v b db) (p : 0 < gloss.radius (b x)) :
    Tip x v (fun x => gloss.radius (b x)) (radial (b x) db) := by
  apply ((((h.atIdx 1).sq.add (h.atIdx 2).sq).add (h.atIdx 3).sq).sqrt
    (by rw [← Bay.radius_sq]; exact pow_pos p _)).set
  rw [mul_assoc, mul_assoc 2, ← mul_add, mul_assoc 2, ← mul_add]
  exact mul_div_mul_left _ _ (by norm_num : (2 : K) ≠ 0)

theorem cap (h : Tip x v b db) (B : Bay K) (e : 0 < B.orient (b x) 3) :
    Tip x v (fun x => B.cap gloss (b x)) (B.scale (B.pull (b x) db)) := by
  have k := h.radius (e.trans_le (B.radius_ge _))
  rw [Bay.scale, Bay.pull, put_time, put_one, y_put, ← div_div]
  exact ((h.orient B).atIdx 0).build
    ((((k.subConst 3).divConst B.s).subConst rp).divConst _)
    ((h.gno B e.ne').constSmul _)

end Tip

namespace Bay
variable [ArcTheory] [ElemTheory] (B : Bay K)

theorem cart_hol (b : V4 K) : HolAt (B.cart gloss) b :=
  ((Tip.id b 0).cart B).hol

theorem dif_cart (b v : V4 K) :
    difZ (B.cart gloss) b v = B.velocity gloss b (B.unscale v) :=
  ((Tip.id b v).cart B).val

theorem cap_hol (z : V4 K) (e : 0 < B.orient z 3) : HolAt (B.cap gloss) z :=
  ((Tip.id z 0).cap B e).hol

theorem dif_cap (z v : V4 K) (e : 0 < B.orient z 3) :
    difZ (B.cap gloss) z v = B.scale (B.pull z v) :=
  ((Tip.id z v).cap B e).val

namespace Positive
variable {B} (h : Positive B)
include h

theorem dif_cart_scale (b v : V4 K) :
    difZ (B.cart gloss) b (B.scale v) = B.velocity gloss b v := by
  rw [dif_cart, h.unscale_scale]

theorem pull_velocity (b v : V4 K) (hb : 0 < B.r (b 1)) :
    B.pull (B.cart gloss b) (B.velocity gloss b v) = v := by
  have e : 0 < B.orient (B.cart gloss b) 3 := by
    rw [orient_cart_third]
    exact div_pos hb (secant_pos _)
  have k := (((Tip.id b (B.scale v)).cart B).cap B e)
  rw [h.unscale_scale] at k
  have p := near_pos (((Tip.id b 0).atIdx 1).r B).hol hb
  have d := (k.congr (g := fun x => x) (p.mono (fun z hz => h.cap_cart z hz))).val
  rw [(Tip.id ..).val] at d
  simpa only [h.unscale_scale] using congrArg B.unscale d.symm

theorem velocity_pull (z v : V4 K) (hz : 0 < B.orient z 3) :
    B.velocity gloss (B.cap gloss z) (B.pull z v) = v := by
  have k := (((Tip.id z v).cap B hz).cart B)
  rw [h.unscale_scale] at k
  have p := near_pos (((Tip.id z 0).orient B).atIdx 3).hol hz
  have d := (k.congr (g := fun x => x) (p.mono (fun b hb => h.cart_cap b hb))).val
  exact d.symm.trans (Tip.id ..).val

theorem radial_velocity (b v : V4 K) (hb : 0 < B.r (b 1)) :
    radial (B.cart gloss b) (B.velocity gloss b v) = v 1 :=
  congrFun (h.pull_velocity b v hb) 1

theorem twist_velocity (b v : V4 K) (hb : 0 < B.r (b 1)) :
    B.twist (B.cart gloss b) (B.velocity gloss b v) = y v := by
  simpa only [pull, y_put] using congrArg y (h.pull_velocity b v hb)

end Positive
end Bay

/-! ## Linear maps -/

namespace Bay

variable (B : Bay K)

def scaleLinear : V4 K →ₗ[K] V4 K where
  toFun := B.scale
  map_add' _ _ := ext4 rfl (add_div ..) (mul_add ..) (mul_add ..)
  map_smul' _ _ := ext4 rfl (mul_div_assoc ..) (mul_left_comm ..) (mul_left_comm ..)

def unscaleLinear : V4 K →ₗ[K] V4 K where
  toFun := B.unscale
  map_add' _ _ := ext4 rfl (mul_add ..) (mul_add ..) (mul_add ..)
  map_smul' _ _ := ext4 rfl (mul_left_comm ..) (mul_left_comm ..) (mul_left_comm ..)

theorem scale_add (x y : V4 K) : B.scale (x+y) = B.scale x + B.scale y :=
  B.scaleLinear.map_add ..

theorem scale_smul (a : K) (x : V4 K) : B.scale (a • x) = a • B.scale x :=
  B.scaleLinear.map_smul ..

variable [ArcTheory] [ElemTheory] {B}

namespace Positive
variable (h : Positive B)

include h in
theorem velocity_add (b v w : V4 K) :
    B.velocity gloss b (v+w) = B.velocity gloss b v + B.velocity gloss b w := by
  simp only [← h.dif_cart_scale, scale_add, (B.cart_hol b).difZ_dir_add]

include h in
theorem velocity_smul (b : V4 K) (a : K) (v : V4 K) :
    B.velocity gloss b (a • v) = a • B.velocity gloss b v := by
  simp only [← h.dif_cart_scale, scale_smul, (B.cart_hol b).difZ_dir_smul]

def velocityLinear (b : V4 K) : V4 K →ₗ[K] V4 K where
  toFun := B.velocity gloss b
  map_add' := h.velocity_add b
  map_smul' := h.velocity_smul b

theorem velocity_hol (h : Positive B) (b v : V4 K) :
    HolAt (fun x : V4 K × V4 K => B.velocity gloss x.1 x.2) (b,v) := by
  simp only [← h.dif_cart_scale]
  let k := Tip.id (b,v) 0
  exact Tip.holSplitDif (F := B.cart gloss) k.fst.hol (k.snd.scale B).hol (B.cart_hol _)

include h in
theorem pull_hol (z v : V4 K) (hz : 0 < B.orient z 3) :
    HolAt (fun x : V4 K × V4 K => B.pull x.1 x.2) (z,v) := by
  apply (((B.cap_hol _ hz).holAt_difZ v).linear B.unscaleLinear).congr
  have p := near_pos ((((Tip.id (z,v) 0).fst.orient B).atIdx 3)).hol hz
  exact p.mono fun x hx => (congrArg B.unscale (B.dif_cap _ _ hx)).trans (h.unscale_scale _)

end Positive
end Bay

/-! ## Readings -/

/-- A jointly modeled packet of scales. -/
structure Bay.Link (B : Bay K) (r : Hy (Bay ℝ)) : Prop where
  s : Reads B.s r.s
  e : Reads B.e r.e
  p : Reads B.p r.p
  south : Reads B.south r.south

theorem read_dot {ι : Type} [Fintype ι] {a b : ι → K} {x y : Hy (ι → ℝ)}
    (h : Reads a x) (k : Reads b y) : Reads (a ⬝ᵥ b) (x ⬝ᵥ y) := by
  unfold dotProduct
  zread [h, k]

theorem model_put :
    Models (fun z : K × K × V2 K => put z.1 z.2.1 z.2.2)
      (fun z => put z.1 z.2.1 z.2.2) := by
  unfold put
  zread

theorem model_y : Models (y (A := K)) y := by unfold y; zread

theorem model_J : Models (J (A := K)) J := by unfold J; zread

theorem model_norm : Models gloss.norm plain.norm := by
  unfold Tools.norm gloss plain
  zread [@read_dot]

theorem model_secant : Models gloss.secant plain.secant := by
  unfold Tools.secant gloss plain
  zread [@read_dot]

theorem model_radius : Models gloss.radius plain.radius := by
  unfold Tools.radius gloss plain
  zread

open OfScientific in
theorem read_sci (m : ℕ) (b : Bool) (n : ℕ) :
    Reads (ofScientific m b n : K) (ofScientific m b n) := by
  have h : K.real (ofScientific m b n) = ofScientific m b n :=
    map_nnratCast K.real (ofScientific m b n)
  rw [← h]
  exact .real _

namespace Bay.Link
variable {B : Bay K} {r : Hy (Bay ℝ)} (l : B.Link r)
include l

theorem h : Reads B.h r.h := l.e.mul l.p

theorem R : Models B.R r.R := by
  unfold Bay.R rp
  zread [l.h, @read_sci]

theorem rad : Models B.r r.r := by
  unfold Bay.r
  zread [l.s, l.R]

theorem orient : Models B.orient r.orient := by
  have southEq : Ev (r.south = B.south) := l.south
  intro b hb y hy
  have p : Reads (B.orient b) (if B.south then ![-y 0, y 1, -y 2, -y 3] else y) := by
    unfold Bay.orient
    zread [hy]
  exact p.congr (southEq.mono (by intro _ e; unfold Bay.orient; rw [← e]))

theorem cart : Models (B.cart gloss) (r.cart plain) := by
  unfold Bay.cart Bay.cartesian
  zread [l.orient, l.rad, l.p, model_secant, model_y]
  exact fun _ _ => (secant_pos _).ne'

theorem velocity :
    Models (fun x : V4 K × V4 K => B.velocity gloss x.1 x.2)
      (fun x => r.velocity plain x.1 x.2) := by
  unfold Bay.velocity
  zread [l.orient, l.rad, l.p, model_secant, model_y, @read_dot]
  all_goals
    intro _ _
    first | exact (secant_pos _).ne' | exact pow_ne_zero _ (secant_pos _).ne'

theorem cap (hB : Positive B) :
    ModelsOn (B.cap gloss) (r.cap plain) {z | B.orient z 3 ≠ 0} := by
  unfold Bay.cap Bay.xcoord Bay.gno rp
  zread [l.orient, l.h, l.s, l.p, model_put, model_radius, @read_sci]
  · exact hB.s.ne'
  · exact hB.h_pos.ne'
  · exact hB.p.ne'
  · exact fun _ h => h
  · exact fun _ h => h

end Bay.Link

theorem Bay.exists_link (B : Bay K) : ∃ r : Hy (Bay ℝ), B.Link r :=
  ⟨⟨rep B.s, rep B.p, rep B.e, B.south⟩, .rep _, .rep _, .rep _, .bool _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
