module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.VBrace

/-!
# Polar label mechanics

The launch and chord coordinates, their inversions and derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VBrace ZoomCalc.ZRead
open Ultra ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

theorem ext3 {x y : Launch K}
    (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) : x = y := by
  funext i
  fin_cases i
  exact a
  exact b
  exact c

@[simp] theorem fire_withLast (l : Launch K) (t : K) :
    fireLabel (withLast l t) = l := ext3 rfl rfl rfl

@[simp] theorem last_withLast (l : Launch K) (t : K) : withLast l t 3 = t := rfl

@[simp] theorem withLast_fire (b : V4 K) :
    withLast (fireLabel b) (b 3) = b := ext4 rfl rfl rfl rfl

namespace Bay.Positive
variable {B : Bay K} (h : B.Positive)
include h

theorem unit : 0 < B.unit gloss := mul_pos h.p (K.sqrt_pos.mpr (by norm_num))

theorem tile_label (l : Launch K) :
    B.tile (B.label l) = B.R (l 1) := mul_div_cancel_left₀ _ h.s.ne'

theorem normLabel_label (l : Launch K) : B.normLabel (B.label l) = l := by
  rw [normLabel, h.tile_label, R, add_sub_cancel_left, mul_div_cancel_left₀ _ h.h_pos.ne']
  exact ext3 rfl rfl (mul_div_cancel_left₀ _ h.p.ne')

theorem R_normLabel (l : Launch K) : B.R (B.normLabel l 1) = B.tile l := by
  change rp + B.h * ((B.tile l - rp) / B.h) = _
  rw [mul_div_cancel₀ _ h.h_pos.ne', add_sub_cancel]

theorem label_normLabel (l : Launch K) : B.label (B.normLabel l) = l := by
  rw [Bay.label, h.R_normLabel]
  exact ext3 rfl (mul_div_cancel₀ _ h.s.ne') (mul_div_cancel₀ _ h.p.ne')

theorem normCoord_param (b : V4 K) : B.normCoord gloss (B.param gloss b) = b := by
  simp only [normCoord, param, h.normLabel_label, mul_div_cancel_left₀ _ h.unit.ne', withLast_fire]

theorem param_normCoord (c : Coord K) : B.param gloss (B.normCoord gloss c) = c := by
  simp only [param, normCoord, fire_withLast, last_withLast, h.label_normLabel,
    mul_div_cancel₀ _ h.unit.ne']

end Bay.Positive

/-! ## Heading -/

theorem wind_pos : (0 : K) < wind := by unfold wind; positivity

@[simp] theorem omega_dot (z : K) : omega gloss z ⬝ᵥ omega gloss z = 1 := by
  rw [dot2, add_comm, ← sq, ← sq]
  exact K.sin_sq_add_cos_sq _

@[simp] theorem omega_norm (z : K) : gloss.norm (omega gloss z) = 1 := by
  rw [Tools.norm, omega_dot]
  exact K.sqrt_one

theorem omega_size (z : K) : size (omega gloss z) ≤ 1 := by
  vbrace [omega_norm z]

theorem omega_lip (z w : K) :
    size (omega gloss z - omega gloss w) ≤ wind * |z - w| := by
  rw [Sizes.two, ← abs_of_pos wind_pos, ← abs_mul, mul_sub]
  exact max_le (K.abs_cos_sub_cos_le _ _) (K.abs_sin_sub_sin_le _ _)

@[simp] theorem a_foot (l : Launch K) : a (foot gloss l) = |l 2| := by
  rw [a, ← sq_eq_sq₀ (norm_nn _) (abs_nonneg _), norm_sq, foot, y_put,
    smul_dotProduct, dotProduct_smul, J_dot_J, omega_dot, smul_eq_mul, smul_eq_mul,
    sq_abs, mul_one, sq]

theorem trench_foot {l : Launch K} (h : |l 1| ≤ 1) {m} (g : l ∈ due m) :
    foot gloss l ∈ trench := by
  refine ⟨h, ?_⟩
  rw [a_foot]
  exact Set.Icc_subset_Icc (by norm_num : (0.15 : K) ≤ 0.221) (by norm_num : (0.29 : K) ≤ 0.72) g.2

@[simp] theorem line_zero (l : Launch K) : line (withLast l 0) = foot gloss l := by
  rw [line, last_withLast, zero_smul, add_zero]
  rfl

theorem a_line (b : V4 K) : a (line b)^2 = b 2 ^ 2 + b 3 ^ 2 := by
  rw [a, norm_sq, line, y_put, add_dotProduct]
  simp only [dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, J_dot_J,
    dot_self_J, J_dot_self, omega_dot, mul_zero, mul_one, add_zero, zero_add, sq]

/-! ## Tangent coordinates -/

namespace Bay
variable (B : Bay K)

def dlabel (v : Launch K) : Launch K :=
  ![v 0, B.s * B.h * v 1, B.p * v 2]

def dnorm (v : Launch K) : Launch K :=
  ![v 0, v 1 / (B.s * B.h), v 2 / B.p]

def dparam (v : V4 K) : Coord K :=
  (B.dlabel (fireLabel v), B.unit gloss * v 3)

def dcoord (v : Coord K) : V4 K :=
  withLast (B.dnorm v.1) (v.2 / B.unit gloss)

namespace Positive
variable {B} (h : B.Positive)
include h

theorem dnorm_dlabel (v : Launch K) : B.dnorm (B.dlabel v) = v :=
  ext3 rfl (mul_div_cancel_left₀ _ h.sh_pos.ne') (mul_div_cancel_left₀ _ h.p.ne')

theorem dlabel_dnorm (v : Launch K) : B.dlabel (B.dnorm v) = v :=
  ext3 rfl (mul_div_cancel₀ _ h.sh_pos.ne') (mul_div_cancel₀ _ h.p.ne')

theorem dcoord_dparam (v : V4 K) : B.dcoord (B.dparam v) = v := by
  simp only [dcoord, dparam, h.dnorm_dlabel, mul_div_cancel_left₀ _ h.unit.ne', withLast_fire]

theorem dparam_dcoord (v : Coord K) : B.dparam (B.dcoord v) = v := by
  simp only [dparam, dcoord, fire_withLast, h.dlabel_dnorm,
    last_withLast, mul_div_cancel₀ _ h.unit.ne']

end Positive

theorem label_sub (u v : Launch K) : B.label u - B.label v = B.dlabel (u-v) :=
  ext3 rfl (by change B.s * (rp+B.h*u 1)-B.s*(rp+B.h*v 1) = B.s*B.h*(u 1-v 1); ring)
    (mul_sub ..).symm

theorem param_sub (u v : V4 K) : B.param gloss u - B.param gloss v = B.dparam (u-v) := by
  have H : fireLabel (u-v) = fireLabel u - fireLabel v := ext3 rfl rfl rfl
  rw [dparam, H]
  exact Prod.ext (B.label_sub ..) (mul_sub ..).symm

namespace Positive
variable {B} (h : B.Positive)
include h

theorem normLabel_sub (u v : Launch K) :
    B.normLabel u - B.normLabel v = B.dnorm (u-v) := by
  rw [← h.dnorm_dlabel (B.normLabel u - _), ← label_sub, h.label_normLabel, h.label_normLabel]

theorem normCoord_sub (u v : Coord K) :
    B.normCoord gloss u - B.normCoord gloss v = B.dcoord (u-v) := by
  rw [← h.dcoord_dparam (B.normCoord gloss u - _), ← param_sub,
    h.param_normCoord, h.param_normCoord]

end Positive
end Bay

/-! ## Differentials -/

def dfoot (l v : Launch K) : V4 K :=
  let w := omega gloss (l 1)
  put (v 0) (v 1) (v 2 • J w - (l 2 * (wind * v 1)) • w)

def dline (b v : V4 K) : V4 K :=
  let w := omega gloss (b 1)
  put (v 0) (v 1)
    ((v 2 + b 3 * (wind * v 1)) • J w + (v 3 - b 2 * (wind * v 1)) • w)

namespace Tip
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {x v : X}

theorem vec3 {f g r : X → K} {a b c} (h : Tip x v f a) (k : Tip x v g b)
    (j : Tip x v r c) :
    Tip x v (fun x => ![f x, g x, r x]) ![a, b, c] :=
  array (by intro i; fin_cases i; exact h; exact k; exact j)

variable {f : X → K} {df : K} {l : X → Launch K} {dl : Launch K}
  {b : X → V4 K} {db : V4 K}

theorem fire (h : Tip x v b db) :
    Tip x v (fun x => fireLabel (b x)) (fireLabel db) :=
  (h.atIdx 0).vec3 (h.atIdx 1) (h.atIdx 2)

theorem last (h : Tip x v l dl) (k : Tip x v f df) :
    Tip x v (fun x => withLast (l x) (f x)) (withLast dl df) :=
  (h.atIdx 0).vec4 (h.atIdx 1) (h.atIdx 2) k

theorem label (h : Tip x v l dl) (B : Bay K) :
    Tip x v (fun x => B.label (l x)) (B.dlabel dl) := by
  rw [Bay.dlabel, mul_assoc]
  exact (h.atIdx 0).vec3 ((((h.atIdx 1).constMul _).constAdd _).constMul _)
    ((h.atIdx 2).constMul _)

theorem tile (h : Tip x v l dl) (B : Bay K) :
    Tip x v (fun x => B.tile (l x)) (B.tile dl) :=
  (h.atIdx 1).divConst _

theorem normLabel (h : Tip x v l dl) (B : Bay K) :
    Tip x v (fun x => B.normLabel (l x)) (B.dnorm dl) := by
  rw [Bay.dnorm, ← div_div]
  exact (h.atIdx 0).vec3 (((h.tile B).subConst _).divConst _) ((h.atIdx 2).divConst _)

theorem param (h : Tip x v b db) (B : Bay K) :
    Tip x v (fun x => B.param gloss (b x)) (B.dparam db) :=
  (h.fire.label B).pair ((h.atIdx 3).constMul _)

theorem coord {c : X → Coord K} {dc} (h : Tip x v c dc) (B : Bay K) :
    Tip x v (fun x => B.normCoord gloss (c x)) (B.dcoord dc) :=
  (h.fst.normLabel B).last (h.snd.divConst _)

variable [ArcTheory] [ElemTheory]

theorem cos (h : Tip x v f df) :
    Tip x v (fun x => K.cos (f x)) (-K.sin (f x) * df) :=
  ⟨((hol_cos _).at_disc mem_disc_self).comp h.hol, h.dif.cos⟩

theorem sin (h : Tip x v f df) :
    Tip x v (fun x => K.sin (f x)) (K.cos (f x) * df) :=
  ⟨((hol_sin _).at_disc mem_disc_self).comp h.hol, h.dif.sin⟩

theorem head (h : Tip x v f df) :
    Tip x v (fun x => omega gloss (f x)) ((wind * df) • J (omega gloss (f x))) :=
  let k := h.constMul wind
  (k.cos.vec2 k.sin).set (ext2 (mul_comm ..) (mul_comm ..))

theorem footAt (h : Tip x v l dl) :
    Tip x v (fun x => foot gloss (l x)) (dfoot (l x) dl) := by
  apply ((h.atIdx 0).build (h.atIdx 1) ((h.atIdx 2).smul (h.atIdx 1).head.turn)).set
  rw [J_smul, J_J, ← mul_smul, smul_neg]
  rw [dfoot, sub_eq_add_neg]

theorem start (h : Tip x v l dl) (B : Bay K) :
    Tip x v (fun x => B.start gloss (l x))
      (B.velocity gloss (foot gloss (l x)) (B.unscale (dfoot (l x) dl))) :=
  h.footAt.cart B

theorem point (h : Tip x v b db) :
    Tip x v (fun x => pointing (b x))
      (put 0 0 ((wind * db 1) • J (omega gloss (b x 1)))) :=
  (const 0).build (const 0) (h.atIdx 1).head

theorem chord (h : Tip x v b db) :
    Tip x v (fun x => line (b x)) (dline (b x) db) := by
  have k := (h.atIdx 1).head
  apply ((h.atIdx 0).build (h.atIdx 1)
    (((h.atIdx 2).smul k.turn).add ((h.atIdx 3).smul k))).set
  rw [J_smul, J_J, ← mul_smul, smul_neg, ← mul_smul, dline]
  congr 1
  rw [add_smul, sub_smul]
  abel

end Tip

/-! ## Raw readings -/

theorem model_fire : Models (fireLabel (A := K)) fireLabel := by unfold fireLabel; zread

theorem model_last :
    Models (fun z : Coord K => withLast z.1 z.2) (fun z => withLast z.1 z.2) := by
  unfold withLast; zread

theorem model_omega : Models (omega gloss) (omega plain) := by
  unfold omega wind gloss plain
  zread

theorem model_foot : Models (foot gloss) (foot plain) := by
  unfold foot
  zread [model_put, model_omega, model_J]

namespace Bay.Link
variable {B : Bay K} {r : Hy (Bay ℝ)} (k : B.Link r)
include k

theorem start : Models (B.start gloss) (r.start plain) := by
  unfold Bay.start
  zread [k.cart, model_foot]

theorem unit : Reads (B.unit gloss) (r.unit plain) :=
  k.p.mul ((Reads.ofNat 3).sqrt)

theorem label : Models B.label r.label := by
  unfold Bay.label
  zread [k.s, k.R, k.p]

theorem tile (s : B.s ≠ 0) : Models B.tile r.tile := by
  unfold Bay.tile
  zread [k.s]
  exact s

theorem param : Models (B.param gloss) (r.param plain) := by
  unfold Bay.param
  zread [k.label, k.unit, model_fire]

theorem normLabel (p : B.Positive) : Models B.normLabel r.normLabel := by
  unfold Bay.normLabel rp
  zread [k.tile p.s.ne', k.h, k.p, @read_sci]
  · exact p.h_pos.ne'
  · exact p.p.ne'

theorem normCoord (p : B.Positive) :
    Models (B.normCoord gloss) (r.normCoord plain) := by
  unfold Bay.normCoord
  zread [k.normLabel p, k.unit, model_last]
  exact p.unit.ne'

end Bay.Link

/-! ## Arc behavior of affine changes -/

section
open scoped ZoomCalc.ZMove

theorem hol_fire (S) : Hol fireLabel (S : Set (V4 K)) := by unfold fireLabel; zmove

namespace Bay
variable (B : Bay K)

theorem hol_tile (S) : Hol B.tile S := by unfold tile; zmove

theorem hol_label (S) : Hol B.label S := by unfold label R; zmove

theorem hol_normLabel (S) : Hol B.normLabel S := by unfold normLabel tile; zmove

theorem hol_param (S) : Hol (B.param gloss) S := by
  unfold param label R fireLabel
  zmove

theorem hol_normCoord (S) : Hol (B.normCoord gloss) S := by
  unfold normCoord normLabel tile withLast
  zmove

end Bay
end

/-! ## Width through label changes -/

theorem wind_price : ExactPrice 0 (wind : K) := by unfold wind; zprice []

namespace Lode.Temper

variable {B : Bay K} {β : ℝ} (h : Temper B β)
include h

theorem small_e : Brace.Initial 100 B.e := ⟨h.e, h.tiny.trans (one_div _).le⟩

theorem small_s : Brace.Below 200 B.e B.s :=
  ⟨h.s, h.small.trans (by rw [← h.ee, ← pow_mul])⟩

theorem coin_e : ExactPrice 0 B.e := by zprice [h.ee, h.grain]

theorem coin_h : ExactPrice 0 B.h := by unfold Bay.h; zprice [h.coin_e, h.grain]

theorem coin_sh : ExactPrice β (B.s * B.h) := (add_zero β) ▸ h.cost.mul h.coin_h

theorem coin_unit : ExactPrice 0 (B.unit gloss) := by
  change ExactPrice 0 (B.p * K.sqrt 3)
  zprice +sign [h.grain]

variable {p : ℝ}

theorem high_dlabel {u : Launch K} (a : High p u) : High p (B.dlabel u) := by
  unfold Bay.dlabel
  zprice [a, h.coin_sh, h.beta, h.grain]

theorem high_dnorm {u : Launch K} (a : High (p+β) u) : High p (B.dnorm u) := by
  unfold Bay.dnorm
  zprice [a, h.coin_sh, h.beta, h.grain]

theorem high_dparam {u : V4 K} (a : High p u) : High p (B.dparam u) := by
  refine (h.high_dlabel ?_).pair ?_
  · unfold fireLabel; zprice [a]
  · zprice [a, h.coin_unit]

theorem high_dcoord {u : Coord K} (a : High (p+β) u) : High p (B.dcoord u) := by
  unfold Bay.dcoord withLast
  zprice [h.high_dnorm a.fst, a.snd, h.coin_unit, h.beta]

theorem label {u v : Launch K} (a : High p (u-v)) :
    High p (B.label u - B.label v) := by
  rw [Bay.label_sub]; exact h.high_dlabel a

theorem normLabel {u v : Launch K} (a : High (p+β) (u-v)) :
    High p (B.normLabel u - B.normLabel v) := by
  rw [h.normLabel_sub]; exact h.high_dnorm a

theorem param {u v : V4 K} (a : High p (u-v)) :
    High p (B.param gloss u - B.param gloss v) := by
  rw [Bay.param_sub]; exact h.high_dparam a

theorem normCoord {u v : Coord K} (a : High (p+β) (u-v)) :
    High p (B.normCoord gloss u - B.normCoord gloss v) := by
  rw [h.normCoord_sub]; exact h.high_dcoord a

end Lode.Temper

/-! ## Transmitting prices

Useful to track width and holomorphicity together, also on anisotropic
neighborhoods. We specialize to the situation of negligible-motion
estimates at Price 0 for values.
-/

/-- A domain on which to check motions. We don't require the reference
point to be in the domain; in particular one can use a singleton
for two-point estimates. -/
structure Span (X : Type) where
  x : X
  s : Set X

section

def around {X : Type} [Prices X] [Sub X] (u : ℝ) (x : X) : Span X := ⟨x, disc u x⟩

variable {X : Type} [Arcs X]
variable {A : Type}

/-- Arc-holomorphic field moving within a width `u`. -/
structure Swirl [Prices A] [Arcs A] [Sub A] (S : Span X) (u : ℝ) (f : X → A) : Prop where
  hol : Hol f S.s
  moves {z} : z ∈ S.s → High u (f z - f S.x)

/-- Also values of price 0; for nonnegative width. -/
structure Quiet [Prices A] [Arcs A] [Sub A] (S : Span X) (u : ℝ) (f : X → A) : Prop
    extends Swirl S u f where
  nonneg : 0 ≤ u
  price : Price 0 (f S.x)

variable {B : Type}
  [AddCommGroup A] [Prices A] [Arcs A]
  [AddCommGroup B] [Prices B] [Arcs B]
  {S : Span X} {u v : ℝ} {f g : X → A} {ι : Type} [Finite ι]

namespace Swirl

theorem id (u : ℝ) (a : A) : Swirl (around u a) u (fun a => a) :=
  ⟨.id, fun h => h⟩

theorem mono (h : Swirl S u f) (e : v ≤ u) : Swirl S v f :=
  ⟨h.hol, fun k => (h.moves k).mono e⟩

theorem quiet (h : Swirl S u f) (e : 0 ≤ u) (p : Price 0 (f S.x)) :
    Quiet S u f := ⟨h,e,p⟩

theorem congr (h : Swirl S u f) (e : f S.x = g S.x) (k : Set.EqOn f g S.s) :
    Swirl S u g :=
  ⟨h.hol.congr k, fun hz => by rw [← k hz, ← e]; exact h.moves hz⟩

omit [AddCommGroup B] [Prices B] in
theorem thenHol (h : Swirl S u f) {g : A → B} (k : Hol g (disc u (f S.x))) :
    Hol (fun x => g (f x)) S.s :=
  k.comp h.hol (fun _ z => h.moves z)

theorem thenSwirl (h : Swirl S u f) {g : A → B} (k : Swirl (around u (f S.x)) v g) :
    Swirl S v (fun x => g (f x)) := ⟨h.thenHol k.hol, fun z => k.moves (h.moves z)⟩

theorem thenQuiet (h : Swirl S u f) {g : A → B} (k : Quiet (around u (f S.x)) v g) :
    Quiet S v (fun x => g (f x)) := ⟨h.thenSwirl k.toSwirl, k.nonneg, k.price⟩

theorem fst {f : X → A × B} (h : Swirl S u f) : Swirl S u (fun x => (f x).1) :=
  ⟨h.hol.fst, fun z => (h.moves z).fst⟩

theorem snd {f : X → A × B} (h : Swirl S u f) : Swirl S u (fun x => (f x).2) :=
  ⟨h.hol.snd, fun z => (h.moves z).snd⟩

theorem pair {g : X → B} (h : Swirl S u f) (k : Swirl S u g) :
    Swirl S u (fun x => (f x, g x)) :=
  ⟨h.hol.pair k.hol, fun z => (h.moves z).pair (k.moves z)⟩

omit [Finite ι] in
theorem atIdx {f : X → ι → A} (h : Swirl S u f) (i : ι) :
    Swirl S u (fun x => f x i) :=
  ⟨h.hol.apply i, fun z => (h.moves z).apply i⟩

theorem array {f : X → ι → A} (h : ∀ i, Swirl S u (fun x => f x i)) :
    Swirl S u f :=
  ⟨hol_pi_iff.mpr fun i => (h i).hol, fun z => high_pi_iff.mpr fun i => (h i).moves z⟩

theorem vec2 (h : Swirl S u f) (k : Swirl S u g) :
    Swirl S u (fun x => ![f x, g x]) :=
  array (by intro i; fin_cases i; exact h; exact k)

theorem vec4 {p q : X → A} (h : Swirl S u f) (k : Swirl S u g)
    (l : Swirl S u p) (m : Swirl S u q) :
    Swirl S u (fun x => ![f x, g x, p x, q x]) :=
  array (by intro i; fin_cases i; exact h; exact k; exact l; exact m)

variable [Module K A] [Cart A]

theorem const (a : A) : Swirl S u (fun _ => a) :=
  ⟨.const _, by intros; rw [sub_self]; exact .zero⟩

theorem neg (h : Swirl S u f) : Swirl S u (fun x => -f x) :=
  ⟨h.hol.neg, fun z => by rw [neg_sub_neg, ← neg_sub]; exact (h.moves z).neg⟩

theorem add (h : Swirl S u f) (k : Swirl S u g) : Swirl S u (fun x => f x + g x) :=
  ⟨h.hol.add k.hol, fun z => by rw [add_sub_add_comm]; exact (h.moves z).add (k.moves z)⟩

theorem sub (h : Swirl S u f) (k : Swirl S u g) : Swirl S u (fun x => f x - g x) :=
  ⟨h.hol.sub k.hol, fun z => by rw [sub_sub_sub_comm]; exact (h.moves z).sub (k.moves z)⟩

end Swirl

namespace Quiet

omit [Finite ι] in
theorem atIdx {f : X → ι → A} (h : Quiet S u f) (i : ι) :
    Quiet S u (fun x => f x i) := ⟨h.toSwirl.atIdx i, h.nonneg, h.price.apply i⟩

theorem array [Nonempty ι] {f : X → ι → A} (h : ∀ i, Quiet S u (fun x => f x i)) :
    Quiet S u f :=
  ⟨.array (fun i => (h i).toSwirl), (h (Classical.arbitrary _)).nonneg,
    price_pi_iff.mpr fun i => (h i).price⟩

theorem vec2 (h : Quiet S u f) (k : Quiet S u g) :
    Quiet S u (fun x => ![f x, g x]) :=
  array (by intro i; fin_cases i; exact h; exact k)

variable [Module K A] [Cart A]

theorem const {a : A} (hu : 0 ≤ u) (ha : Price 0 a) : Quiet S u (fun _ => a) :=
  ⟨.const _, hu, ha⟩

theorem neg (h : Quiet S u f) : Quiet S u (fun x => -f x) :=
  ⟨h.toSwirl.neg, h.nonneg, h.price.neg⟩

theorem add (h : Quiet S u f) (k : Quiet S u g) : Quiet S u (fun x => f x + g x) :=
  ⟨h.toSwirl.add k.toSwirl, h.nonneg, h.price.add k.price⟩

theorem sub (h : Quiet S u f) (k : Quiet S u g) : Quiet S u (fun x => f x - g x) :=
  ⟨h.toSwirl.sub k.toSwirl, h.nonneg, h.price.sub k.price⟩

theorem bound (h : Quiet S u f) {z} (hz : z ∈ S.s) : Price 0 (f z) := by
  simpa only [sub_add_cancel] using ((h.moves hz).price.mono h.nonneg).add h.price

theorem smul {f : X → K} (h : Quiet S u f) (k : Quiet S u g) :
    Quiet S u (fun x => f x • g x) := by
  refine ⟨⟨h.hol.smul k.hol, ?_⟩, h.nonneg, ?_⟩
  · intro z hz
    rw [← sub_add_sub_cancel (f z • g z) (f S.x • g z) (f S.x • g S.x), ← sub_smul, ← smul_sub]
    exact High.add (add_zero u ▸ (h.moves hz).smul_price (k.bound hz))
      (zero_add u ▸ h.price.smul_high (k.moves hz))
  · simpa only [add_zero] using h.price.smul k.price

end Quiet

theorem Swirl.thenFair [ArcTheory] [Module K A] [Cart A] [Module K B] [Cart B]
    (h : Swirl S u f) (e : 0 ≤ u) {g : A → B} (k : FairZ 0 (f S.x) g) :
    Quiet S u (fun x => g (f x)) := by
  refine ⟨⟨(h.mono e).thenHol k.hol, fun hz => ?_⟩, e, neg_zero (G := ℝ) ▸ k.price⟩
  simpa only [mul_zero, sub_zero] using k.high_sub ((h.moves hz).mono e) (h.moves hz)

end

namespace Quiet
variable {X : Type} [Arcs X] {S : Span X} {u : ℝ} {f g : X → K}

theorem mul (h : Quiet S u f) (k : Quiet S u g) : Quiet S u (fun x => f x * g x) :=
  h.smul k

theorem sq (h : Quiet S u f) : Quiet S u (fun x => f x ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem fair (h : Quiet S u f) : FairZ 0 (f S.x) (fun y => y) :=
  .id le_rfl (by simpa using h.price)

variable [ArcTheory]

theorem inv (h : Quiet S u f) (l : Low 0 (f S.x)) : Quiet S u (fun x => (f x)⁻¹) :=
  h.thenFair h.nonneg (g := Inv.inv) (by simpa using h.fair.inv l)

theorem div (h : Quiet S u f) (k : Quiet S u g) (l : Low 0 (g S.x)) :
    Quiet S u (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv l)

variable [ElemTheory]

theorem sqrt (h : Quiet S u f) (l : Low 0 (f S.x)) : Quiet S u (fun x => K.sqrt (f x)) :=
  h.thenFair h.nonneg (g := K.sqrt) (by simpa using h.fair.sqrt l)

theorem sin (h : Quiet S u f) : Quiet S u (fun x => K.sin (f x)) :=
  h.thenFair h.nonneg (g := K.sin) (by simpa using h.fair.sin)

theorem cos (h : Quiet S u f) : Quiet S u (fun x => K.cos (f x)) :=
  h.thenFair h.nonneg (g := K.cos) (by simpa using h.fair.cos)

theorem rise (h : Quiet S u f) : Quiet S u (fun x => K.smoothTransition (f x)) :=
  h.thenFair h.nonneg (g := K.smoothTransition) (by simpa using h.fair.smoothTransition)

theorem head (h : Quiet S u f) : Quiet S u (fun x => omega gloss (f x)) :=
  let k := (const h.nonneg wind_price.price).mul h
  k.cos.vec2 k.sin

end Quiet

section
variable {X : Type} [Arcs X] {S : Span X} {u : ℝ}
  {v : X → V2 K} {l : X → Launch K} {b : X → V4 K}

theorem Quiet.turn (h : Quiet S u v) : Quiet S u (fun x => J (v x)) :=
  (h.atIdx 1).neg.vec2 (h.atIdx 0)

theorem Swirl.put {t b : X → K} (h : Swirl S u t) (k : Swirl S u b) (g : Swirl S u v) :
    Swirl S u (fun x => put (t x) (b x) (v x)) :=
  h.vec4 k (g.atIdx 0) (g.atIdx 1)

theorem Swirl.yTail (h : Swirl S u b) : Swirl S u (fun x => y (b x)) :=
  (h.atIdx 2).vec2 (h.atIdx 3)

theorem Swirl.orient (h : Swirl S u b) (B : Bay K) :
    Swirl S u (fun x => B.orient (b x)) := by
  unfold Bay.orient
  split
  · exact (h.atIdx 0).neg.vec4 (h.atIdx 1) (h.atIdx 2).neg (h.atIdx 3).neg
  · exact h

/-- All coordinates moving; all bounded except possibly time. -/
structure Held (S : Span X) (u : ℝ) (b : X → V4 K) : Prop where
  zero : Swirl S u (fun x => b x 0)
  one : Quiet S u (fun x => b x 1)
  two : Quiet S u (fun x => b x 2)
  three : Quiet S u (fun x => b x 3)

theorem Held.swirl (h : Held S u b) : Swirl S u b :=
  .array (by
    intro i; fin_cases i
    exact h.zero
    exact h.one.toSwirl
    exact h.two.toSwirl
    exact h.three.toSwirl)

theorem Held.orient (h : Held S u b) (B : Bay K) :
    Held S u (fun x => B.orient (b x)) := by
  unfold Bay.orient
  split
  · exact ⟨h.zero.neg, h.one, h.two.neg, h.three.neg⟩
  · exact h

theorem Held.tail (h : Held S u b) : Quiet S u (fun x => y (b x)) :=
  h.two.vec2 h.three

theorem Held.put {t b : X → K} (h : Swirl S u t) (k : Quiet S u b) (g : Quiet S u v) :
    Held S u (fun x => put (t x) (b x) (v x)) := ⟨h,k,g.atIdx 0,g.atIdx 1⟩

theorem low_of_one {a : K} (e : 1 ≤ a) : Low 0 a :=
  (show Low 0 (1:K) by zprice []).of_abs_le (by rw [abs_one]; exact e.trans (le_abs_self _))

theorem secant_low (a : V2 K) : Low 0 (gloss.secant a) :=
  low_of_one (secant_ge a)

theorem Quiet.dot2 {w : X → V2 K} (h : Quiet S u v) (k : Quiet S u w) :
    Quiet S u (fun x => v x ⬝ᵥ w x) := by
  simp only [Pole.dot2]
  exact ((h.atIdx 0).mul (k.atIdx 0)).add ((h.atIdx 1).mul (k.atIdx 1))

variable [ArcTheory] [ElemTheory]

theorem Quiet.secant (h : Quiet S u v) : Quiet S u (fun x => gloss.secant (v x)) :=
  ((const h.nonneg .one).add (h.dot2 h)).sqrt <|
    low_of_one (le_add_of_nonneg_right (by rw [← norm_sq]; positivity))

theorem Held.cartesian {t r : X → K}
    (h : Swirl S u t) (k : Quiet S u r) (g : Quiet S u v) (B : Bay K) :
    Held S u (fun x => B.cartesian gloss (t x) (r x) (v x)) :=
  let q := k.div g.secant (secant_low _)
  .orient ⟨h, q.mul (g.atIdx 0), q.mul (g.atIdx 1), q⟩ B

theorem Held.foot (h : Swirl S u l) (e : 0 ≤ u)
    (z : Price 0 (l S.x 1)) (j : Price 0 (l S.x 2)) :
    Held S u (fun x => foot gloss (l x)) :=
  let hz := (h.atIdx 1).quiet e z
  .put (h.atIdx 0) hz (((h.atIdx 2).quiet e j).smul hz.head.turn)

end

section
variable {X : Type} [Arcs X] {S : Span X} {u : ℝ}
variable {B : Bay K} {β : ℝ} {f : X → K}

theorem rp_price : Price 0 (rp : K) := by unfold rp; zprice []

theorem Quiet.R (h : Quiet S u f) (p : Lode.Temper B β) :
    Quiet S u (fun x => B.R (f x)) :=
  (const h.nonneg rp_price).add ((const h.nonneg p.coin_h.price).mul h)

theorem Quiet.r (h : Quiet S u f) (p : Lode.Temper B β) :
    Quiet S u (fun x => B.r (f x)) :=
  (const h.nonneg (.ofNat 3)).add ((const h.nonneg (p.cost.price.mono p.beta)).mul (h.R p))

variable {b d : X → V4 K}

theorem Quiet.vec4 {g h j : X → K} (a : Quiet S u f) (b : Quiet S u g)
    (c : Quiet S u h) (d : Quiet S u j) :
    Quiet S u (fun x => ![f x, g x, h x, j x]) :=
  array (by intro i; fin_cases i; exact a; exact b; exact c; exact d)

theorem Quiet.orient (h : Quiet S u b) (B : Bay K) :
    Quiet S u (fun x => B.orient (b x)) := by
  unfold Bay.orient
  split
  · exact (h.atIdx 0).neg.vec4 (h.atIdx 1) (h.atIdx 2).neg (h.atIdx 3).neg
  · exact h

theorem Quiet.yTail (h : Quiet S u b) : Quiet S u (fun x => y (b x)) :=
  (h.atIdx 2).vec2 (h.atIdx 3)

variable [ArcTheory] [ElemTheory]

theorem Held.cart (h : Held S u b) (p : Lode.Temper B β) :
    Held S u (fun x => B.cart gloss (b x)) :=
  .cartesian h.zero (h.one.r p) ((Quiet.const h.one.nonneg p.grain.price).smul h.tail) B

theorem Held.velocity (h : Held S u b) (p : Lode.Temper B β) (k : Quiet S u d) :
    Quiet S u (fun x => B.velocity gloss (b x) (d x)) := by
  have q := (Quiet.const h.one.nonneg p.grain.price).smul h.tail
  have r := q.secant
  have g := (h.one.r p).div r (secant_low _)
  have dg := ((k.atIdx 1).div r (secant_low _)).sub
    ((g.div r.sq (low_of_one (one_le_pow₀ (secant_ge _)))).mul (q.dot2 k.yTail))
  exact Quiet.orient ((k.atIdx 0).vec4
    ((dg.mul (q.atIdx 0)).add (g.mul (k.atIdx 2)))
    ((dg.mul (q.atIdx 1)).add (g.mul (k.atIdx 3))) dg) B

theorem Held.start {l : X → Launch K} (h : Swirl S u l) (e : 0 ≤ u)
    (z : Price 0 (l S.x 1)) (j : Price 0 (l S.x 2)) (p : Lode.Temper B β) :
    Held S u (fun x => B.start gloss (l x)) :=
  (foot h e z j).cart p

end

section
variable {X : Type} [Arcs X] {S : Span X} {u : ℝ} {b : X → V4 K}

theorem Held.gno [ArcTheory] (h : Held S u b) (B : Bay K)
    (k : Low 0 (B.orient (b S.x) 3)) :
    Quiet S u (fun x => B.gno (b x)) :=
  let v := h.orient B
  (v.one.div v.three k).vec2 (v.two.div v.three k)

theorem Held.radius [ArcTheory] [ElemTheory] (h : Held S u b)
    (k : 1 ≤ gloss.radius (b S.x)) :
    Quiet S u (fun x => gloss.radius (b x)) :=
  ((h.one.sq.add h.two.sq).add h.three.sq).sqrt <|
    low_of_one (by rw [← Bay.radius_sq]; exact one_le_pow₀ k)

variable {B : Bay K} {β : ℝ} {p : X → K}

theorem Held.cap [ArcTheory] (h : Held S u b) (t : Lode.Temper B β)
    (k : Low 0 (B.orient (b S.x) 3)) (x : Quiet S u (fun z => B.xcoord gloss (b z))) :
    Held S u (fun z => B.cap gloss (b z)) :=
  let hi : Price 0 B.p⁻¹ := by zprice [t.grain]
  .put (h.orient B).zero x ((Quiet.const h.one.nonneg hi).smul (h.gno B k))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
