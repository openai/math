module

public import OAI.MathematicalPhysics.NewtonianGravity.Close
public import OAI.MathematicalPhysics.NewtonianGravity.Focus

import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UMonad

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul
open scoped Gauge Pair

variable [World]

/-- Calibration with size parameter K positive infinite. -/
structure Clock where
  K : Ul ℝ
  pos : 0 < K
  inf : 1 ≺⟦⊥⟧ K

namespace Clock

variable (c : Clock)

/-- Exponential scale `[q]`. -/
def s : Gauge.Scale (Ul ℝ) := Gauge.Scale.ofHeight c.K

/-- Scale at height √K, still faster than all powers of K. -/
def sp := Gauge.Scale.ofHeight (sqrt c.K)

/-- Scale on which K itself has size measure −1. -/
def sl := Gauge.Scale.ofHeight (log c.K)

/-- Main gauge at height K: absorb subexponential factors. -/
abbrev g := c.s.gauge

/-- Gauge at height √K: absorbs e.g. polynomial factors. -/
abbrev p := c.sp.gauge

/-- Gauge at height log K: absorb subpower factors. -/
abbrev l := c.sl.gauge

end Clock

/-! ## Pairs and area forms -/

@[ultra] def ucols (u v : Ul Pair) : Ul Pair.End :=
  uclm (std Pair.cols) (pair u v)

@[ultra] def uadj (A : Ul Pair.End) : Ul Pair.End := uclm (std Pair.adj) A

@[ultra] def udet (A : Ul Pair.End) : Ul ℝ :=
  std (ContinuousLinearMap.det : Pair.End → ℝ) A

@[ultra] def uarea (x y : Ul Pair) : Ul ℝ := uclm (uclm (std Pair.area) x) y

@[ultra] def ucenter (x y : Ul (Center 3)) : Ul ℝ :=
  uclm (uclm (std (centerForm 3)) x) y

@[ultra] def uport (x y : Ul Dock) : Ul ℝ :=
  uclm (uclm (std (portForm 3)) x) y

@[ultra] def UMesh (η : Ul Pair) : Prop := std Wind.IsMesh η

/-! ## Leg data -/

/-- Crossed map with parameters, and fee giving passage time/yaw. -/
structure Leg (P : Type*) where
  f : Ul (P × Dock) → Ul Dock
  fee : Ul (P × Dock) → Ul Pair

namespace Leg

variable {P : Type*} (L : Leg P)

/-- East plane output. -/
def center (x : Ul (P × Dock)) : Ul Pair := (L.f x).fst.fst

def src (x : Ul (P × Dock)) : Ul Dock :=
  pair x.snd.fst (pair x.snd.snd.fst (L.f x).snd.fst)

def dst (x : Ul (P × Dock)) : Ul Dock :=
  pair (L.f x).fst (pair x.snd.snd.snd (L.f x).snd.snd)

/-- Canonical argument: parameter `p`, planar center `x`, zero bindings. -/
@[ultra] def atZero (p : Ul P) (x : Ul Pair) : Ul (P × Dock) :=
  pair p (pair (pair x 0) (0 : Ul Pair))

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

def east (x : Ul (P × Dock)) : Ul Pair.End :=
  let col v := (ud L.f x (atZero 0 v)).fst.fst
  ucols (col (std Pair.e₁)) (col (std Pair.e₂))

def north (x : Ul (P × Dock)) : Ul Pair.End :=
  let col v := (ud L.f x (pair 0 (pair (pair 0 v) 0))).fst.snd
  ucols (col (std Pair.e₁)) (col (std Pair.e₂))

/-- Transmission coefficient. -/
def q (x : Ul (P × Dock)) : Ul ℝ :=
  (ud L.f x (pair 0 (pair 0 (pair 0 1)))).snd.fst

structure Valid (g : Gauge (Ul ℝ)) (x : Ul (P × Dock)) : Prop where
  bound : un x ≼⟦g⟧ 1
  good : Good g ⊤ L.f x 1
  planar {y} : un (y - x) ≺⟦g⟧ 1 → y.snd.fst.snd = 0 → (L.f y).fst.snd = 0
  symp {y} : un (y - x) ≺⟦g⟧ 1 → ∀ v w,
    uport (ud L.dst y (pair 0 v)) (ud L.dst y (pair 0 w)) =
      uport (ud L.src y (pair 0 v)) (ud L.src y (pair 0 w))

structure Wet (T : Setup) (u : Ul ℝ) (x : Ul (P × Dock)) : Prop where
  wet : Sails T u .past .future (L.src x) (L.dst x) (L.fee x)
  cont : Cts L.fee x

end Leg

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-!
## Calibration scales

Basic facts about the three scales of a `Clock`. We have
`⊥ ≤ l ≤ p ≤ g`. K itself is large on the l scale but unit
on p. Likewise exponentials at height √K are unit on g.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Clock

open Ul
open scoped Gauge

variable [World] (c : Clock)

lemma s_small : c.s.Small := Gauge.Scale.ofHeight_small c.pos c.inf

lemma one_lt : 1 < c.K := by trop [c.pos, c.inf]

lemma sqrt_pos : 0 < sqrt c.K := by
  transfer [c.pos]
  exact fun h => Real.sqrt_pos.2 h

lemma sqrt_inf : 1 ≺⟦⊥⟧ sqrt c.K := by trop [c.pos, c.inf]

lemma sp_small : c.sp.Small := Gauge.Scale.ofHeight_small c.sqrt_pos c.sqrt_inf

lemma log_pos : 0 < log c.K := by
  transfer [c.one_lt]
  exact Real.log_pos

lemma log_inf : 1 ≺⟦⊥⟧ log c.K := by
  intro h
  obtain ⟨n, hn⟩ := Gauge.bot_le_iff.mp h
  have hlt : std (Real.exp (n : ℝ)) < c.K := by trop [c.pos, c.inf]
  transfer [hn, hlt]
  intro hle hlt
  rw [abs_one, mul_one] at hle
  exact ((Real.lt_log_iff_exp_lt (Real.exp_pos _ |>.trans hlt)).mpr hlt).not_ge
    ((le_abs_self _).trans hle)

lemma sl_small : c.sl.Small := Gauge.Scale.ofHeight_small c.log_pos c.log_inf

lemma tiny : c.s 1 ≺⟦c.g⟧ 1 := c.s_small.tiny

lemma tiny_p : c.sp 1 ≺⟦c.p⟧ 1 := c.sp_small.tiny

lemma tiny_l : c.sl 1 ≺⟦c.l⟧ 1 := c.sl_small.tiny

lemma small_g : SmallGauge c.g := ⟨_, (c.s.pos _).ne', c.tiny⟩

lemma small_p : SmallGauge c.p := ⟨_, (c.sp.pos _).ne', c.tiny_p⟩

lemma small_l : SmallGauge c.l := ⟨_, (c.sl.pos _).ne', c.tiny_l⟩

include c in
lemma small_bot : SmallGauge (⊥ : Gauge (Ul ℝ)) :=
  ⟨_, (c.s.pos _).ne', c.tiny.mono bot_le⟩

lemma sl_neg_one : c.sl (-1) = c.K := by
  rw [sl, Gauge.Scale.ofHeight_apply]
  transfer [c.pos]
  intro h
  rw [Rat.cast_neg, Rat.cast_one, neg_mul_neg, mul_one, Real.exp_log h]

lemma sq_p : sqrt c.K ≍⟦c.p⟧ 1 := Gauge.Scale.height_unit c.sqrt_pos c.sqrt_inf

lemma K_l : 1 ≺⟦c.l⟧ c.K := by trop [c.sl_neg_one, c.tiny_l]

lemma K_p : c.K ≍⟦c.p⟧ 1 := by trop [c.sq_p, c.pos]

lemma K_g : c.K ≍⟦c.g⟧ 1 := Gauge.Scale.height_unit c.pos c.inf

lemma sp_unit (q : ℚ) : c.sp q ≍⟦c.g⟧ 1 :=
  Gauge.Scale.exp_tiny c.pos c.inf
    (show -sqrt c.K * std (q : ℝ) ≺⟦⊥⟧ c.K from by trop [c.pos, c.inf])

lemma lp : c.l ≤ c.p := by trop [c.K_l, c.K_p]

lemma pg : c.p ≤ c.g := by trop [c.tiny_p, c.sp_unit 1]

lemma lg : c.l ≤ c.g := c.lp.trans c.pg

lemma log_tiny : log c.K ≺⟦⊥⟧ sqrt c.K := by
  have h : log c.K ≍⟦c.l⟧ 1 := Gauge.Scale.height_unit c.log_pos c.log_inf
  trop [h, c.K_l, c.pos]

lemma sl_unit (q : ℚ) : c.sl q ≍⟦c.p⟧ 1 :=
  Gauge.Scale.exp_tiny c.sqrt_pos c.sqrt_inf
    (show -log c.K * std (q : ℝ) ≺⟦⊥⟧ sqrt c.K from by trop [c.log_tiny])

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Clock

/-! ### Finding points on the winding mesh -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul
open scoped Gauge

variable [World]

/-- A mesh point rounding the parameter `(t²,t³)`. -/
lemma round_mesh {t : Ul ℝ} (ht : 0 < t) : ∃ η, UMesh η ∧
    |η.fst - t ^ (2 : ℕ)| ≤ t ^ (5 : ℕ) ∧ |η.snd - t ^ (3 : ℕ)| ≤ t ^ (6 : ℕ) := by
  transfer [ht]
  intro ht
  generalize Ul.rep t _ = t' at *
  have h (n : ℕ) : (t' ^ 2) ^ ((n : ℝ) / 2) = t' ^ n := by
    rw [← Real.rpow_natCast_mul ht.le, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.rpow_natCast]
  have h₅ := h 5
  have h₃ := h 3
  rw [Nat.cast_ofNat] at h₃ h₅
  have h₂ := sq_pos_of_pos ht
  refine ⟨_, Wind.rounded_mesh h₂, ?_⟩
  simpa only [h₃, h₅, ←pow_mul] using Wind.rounded_est h₂

lemma mesh_at {s : Gauge.Scale (Ul ℝ)} (hs : s.Small) {q : ℚ} (hq : 0 < q) :
    ∃ η, UMesh η ∧ un η ≼⟦s.gauge⟧ s q ∧ η.fst ≍⟦s.gauge⟧ s q ∧
      η.snd ≍⟦s.gauge⟧ s (1.5 * q) := by
  let t := s (q/2)
  have ht : t ≺⟦s.gauge⟧ 1 := hs.lt_one (half_pos hq)
  have hp : 0 < t := s.pos _
  have ha : t ^ (2 : ℕ) = s q := by
    dsimp only [t]
    rw [sq, ← s.add, add_halves]
  have hb : t ^ (3 : ℕ) = s (1.5 * q) := by
    rw [pow_succ, ha]
    dsimp only [t]
    rw [← s.add, show q + q/2 = 1.5 * q by ring]
  obtain ⟨η, hm, h₁, h₂⟩ := round_mesh hp
  refine ⟨η, hm, ?_⟩
  trop [h₁, h₂, ha, hb, ht, hp, un_prod η]

lemma Clock.mesh (c : Clock) {q : ℚ} (hq : 0 < q) :
    ∃ η, UMesh η ∧ un η ≼⟦c.g⟧ c.s q ∧ η.fst ≍⟦c.g⟧ c.s q ∧
      η.snd ≍⟦c.g⟧ c.s (1.5 * q) := mesh_at c.s_small hq

lemma Clock.coarse_mesh (c : Clock) :
    ∃ η, UMesh η ∧ un η ≺⟦c.p⟧ 1 ∧ η.fst ≍⟦c.g⟧ 1 ∧ η.snd ≍⟦c.g⟧ 1 := by
  obtain ⟨η, h, hn, h₁, h₂⟩ := mesh_at c.sp_small (q := 1) (by decide)
  exact ⟨η, h, hn.trans_lt c.tiny_p, (h₁.mono c.pg).trans (c.sp_unit _),
    (h₂.mono c.pg).trans (c.sp_unit _)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-!
## Plane algebra at scale

Transfers of identities for the pair plane, and a few related formulas.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul Pair
variable [World]

section
variable (A B : Ul Pair.End) (x y : Ul Pair)

lemma uarea_apply : uarea x y = x.fst * y.snd - y.fst * x.snd := by
  transfer
  exact area_apply ..

lemma uarea_self : uarea x x = 0 := by rw [uarea_apply, sub_self]

lemma uarea_comm : uarea x y = -uarea y x := by rw [uarea_apply, uarea_apply, neg_sub]

lemma uarea_zero_left : uarea 0 x = 0 := by
  rw [uarea_apply]
  transfer
  rw [Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, sub_self]

lemma uarea_zero_right : uarea x 0 = 0 := by rw [uarea_comm, uarea_zero_left, neg_zero]

lemma uarea_map : uarea (uclm A x) (uclm A y) = udet A * uarea x y := by
  transfer
  exact area_map ..

lemma ucols_e₁ : uclm (ucols x y) (std e₁) = x := by transfer; exact cols_e₁ _

lemma ucols_e₂ : uclm (ucols x y) (std e₂) = y := by transfer; exact cols_e₂ _

lemma ucols_apply (v : Ul Pair) :
    uclm (ucols x y) v = v.fst • x + v.snd • y := by
  transfer
  exact cols_apply ..

lemma ucols_recover : ucols (uclm A (std e₁)) (uclm A (std e₂)) = A := by
  transfer
  exact cols_recover _

lemma umul_apply : uclm (A * B) x = uclm A (uclm B x) := by transfer; rfl

lemma uone_apply : uclm (1 : Ul Pair.End) x = x := by transfer; rfl

lemma udet_cols : udet (ucols x y) = uarea x y := by transfer; exact det_cols _

lemma udet_area : udet A = uarea (uclm A (std e₁)) (uclm A (std e₂)) := by
  rw [← udet_cols, ucols_recover]

lemma udet_mul : udet (A * B) = udet A * udet B := by transfer; exact det_mul ..

lemma udet_one : udet 1 = 1 := by transfer; exact det_one

lemma udet_adj : udet (uadj A) = udet A := by transfer; exact det_adj _

lemma udet_rot (θ : Ul ℝ) : udet (std Pair.rot θ) = 1 := by transfer; exact det_rot _

lemma uadj_mul : uadj (A * B) = uadj B * uadj A := by transfer; exact adj_mul ..

lemma uadj_one : uadj 1 = 1 := by transfer; exact adj_one

lemma uadj_adj : uadj (uadj A) = A := by transfer; exact adj_adj ..

variable {A} (h : udet A = 1)
include h

lemma uadj_mul_cancel : uadj A * A = 1 := by transfer [h]; exact adj_mul_cancel

lemma umul_adj_cancel : A * uadj A = 1 := by transfer [h]; exact mul_adj_cancel

lemma uadj_apply_apply (x : Ul Pair) : uclm (uadj A) (uclm A x) = x := by
  rw [← umul_apply, uadj_mul_cancel h, uone_apply]

lemma uapply_adj_apply (x : Ul Pair) : uclm A (uclm (uadj A) x) = x := by
  rw [← umul_apply, umul_adj_cancel h, uone_apply]

end

lemma uarea_basis : uarea (std e₁) (std e₂) = 1 := by
  rw [uarea_apply]
  transfer
  simp

lemma uarea_ext {x y : Ul Pair} (h : ∀ z, uarea x z = uarea y z) : x = y := by
  transfer [h]
  exact area_ext

lemma uarea_zero {x : Ul Pair} (h : ∀ z, uarea x z = 0) : x = 0 := by
  exact uarea_ext fun z => by rw [h, uarea_zero_left]

lemma ucenter_apply (x y : Ul (Center 3)) :
    ucenter x y = uarea x.fst y.fst + uarea x.snd y.snd := by
  transfer
  rfl

lemma uport_apply (x y : Ul Dock) :
    uport x y = ucenter x.fst y.fst + uarea x.snd y.snd := by
  transfer
  rfl

/-- Equal area across a wind: center and binding increments match;
binding increment is proportional to the increment of the phase
gap for both vectors. -/
lemma uport_link {x y x' y' : Ul Dock} (c : Ul ℝ)
    (hx : x.fst = x'.fst) (hy : y.fst = y'.fst)
    (hb : x.snd.fst = x'.snd.fst) (hd : y.snd.fst = y'.snd.fst)
    (hv : x.snd.fst = c * (x'.snd.snd - x.snd.snd))
    (hw : y.snd.fst = c * (y'.snd.snd - y.snd.snd)) :
    uport x y = uport x' y' := by
  rw [uport_apply, uport_apply, hx, hy, uarea_apply, uarea_apply, ← hb, ← hd, hv, hw]
  congr 1
  ring

/-! ### Plane derivatives -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Gauge (Ul ℝ)} {x : Ul E} {w z : Ul ℝ} {k : ℕ∞}

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Good.oneCont {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    {f : Ul E → Ul V} (hf : Good g ⊤ f x w) : UCont 1 f x := hf.ucont.of_le le_top

section Linear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Ul E → Ul V}

lemma ud_fixed_mul (L : Ul (V →L[ℝ] W)) (hf : UCont 1 f x) (v : Ul E) :
    ud (fun y => uclm L (f y)) x v = uclm L (ud f x v) := by
  rw [ud_uclm (UCont.const L) hf, ud_const]
  exact (show uclm (0 : Ul (V →L[ℝ] W)) (f x) = 0 from by
    generalize f x = u
    transfer
    rfl) ▸ zero_add _

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Good.fixed_mul (hf : Good g k f x w) (L :
    V →L[ℝ] W) :
    Good g k (fun y => uclm (std L) (f y)) x w :=
  ((Good.const (std L)).uclm hf).mono (by trop)

end Linear

variable {f h : Ul E → Ul Pair}

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Good.area (hf : Good g k f x w) (hh :
    Good g k h x z) :
    Good g k (fun y => uarea (f y) (h y)) x (w * z) :=
  (hf.fixed_mul _).uclm hh

lemma ud_area (hf : UCont 1 f x) (hh : UCont 1 h x) (v : Ul E) :
    ud (fun y => uarea (f y) (h y)) x v =
      uarea (ud f x v) (h x) + uarea (f x) (ud h x v) := by
  unfold uarea
  rw [ud_uclm ((UCont.const _).uclm hf) hh, ud_fixed_mul _ hf]

variable {A B : Ul E → Ul Pair.End}

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Good.adj (hA : Good g k A x w) :
    Good g k (fun y => uadj (A y)) x w :=
  hA.fixed_mul _

lemma ud_adj (hA : UCont 1 A x) (v : Ul E) :
    ud (fun y => uadj (A y)) x v = uadj (ud A x v) :=
  ud_fixed_mul _ hA _

private lemma mul_clm (a b : Ul Pair.End) :
    a * b = uclm (uclm (std (ContinuousLinearMap.mul ℝ Pair.End)) a) b := by
  transfer
  rfl

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Good.end_mul (hA : Good g k A x w) (hB :
    Good g k B x z) :
    Good g k (fun y => A y * B y) x (w * z) := by
  simp only [mul_clm]
  exact (hA.fixed_mul _).uclm hB

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.UCont.end_mul (hA : UCont k A x) (hB :
    UCont k B x) :
    UCont k (fun y => A y * B y) x := by
  simp only [mul_clm]
  exact ((UCont.const _).uclm hA).uclm hB

lemma ud_end_mul (hA : UCont 1 A x) (hB : UCont 1 B x) (v : Ul E) :
    ud (fun y => A y * B y) x v =
      ud A x v * B x + A x * ud B x v := by
  simp only [mul_clm]
  rw [ud_uclm ((UCont.const _).uclm hA) hB, ud_fixed_mul _ hA]

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-!
## Differential calculus of legs

On the planar locus:

* East and north matrices have determinant one.
* The north output responds only to north input to first order.
* At fixed bindings and parameters the two center planes decouple to first order.

`Leg.Valid.variation` reads the phase variation with final binding fixed, in terms
of transmission and final center.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

open Ul Pair
open scoped Gauge FastNormed

variable [World] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {g g' : Gauge (Ul ℝ)} {L : Leg P} {x y : Ul (P × Dock)}

namespace Valid

variable (h : L.Valid g x)
include h

lemma gauge (hg : g ≤ g') : L.Valid g' x :=
  ⟨h.bound.mono hg, h.good.gauge hg,
    fun hy => h.planar (hy.mono hg), fun hy => h.symp (hy.mono hg)⟩

lemma shift (hy : un (y - x) ≺⟦g⟧ 1) : L.Valid g y :=
  ⟨hy.nbound h.bound, h.good.shift hy,
    fun hz => h.planar (hz.ntrans hy), fun hz => h.symp (hz.ntrans hy)⟩

lemma center_good : Good g ⊤ L.center x 1 := h.good.fst.fst

lemma east_good : Good g ⊤ L.east x 1 := by
  unfold east ucols atZero
  ujet! [h.good] <;> trop

lemma north_good : Good g ⊤ L.north x 1 := by
  unfold north ucols
  ujet! [h.good] <;> trop

lemma src_good : Good g ⊤ L.src x 1 := by
  unfold src
  ujet! [h.good]
  exact h.bound

lemma dst_good : Good g ⊤ L.dst x 1 := by
  unfold dst
  ujet! [h.good]
  exact h.bound

lemma ud_src (v : Ul (P × Dock)) :
    ud L.src x v = pair v.snd.fst (pair v.snd.snd.fst (ud L.f x v).snd.fst) := by
  unfold src
  udiff [h.good]
  rfl

lemma ud_dst (v : Ul (P × Dock)) :
    ud L.dst x v = pair (ud L.f x v).fst (pair v.snd.snd.snd (ud L.f x v).snd.snd) := by
  unfold dst
  udiff [h.good]
  rfl

lemma ud_center (v : Ul (P × Dock)) :
    ud L.center x v = (ud L.f x v).fst.fst := by
  unfold center
  udiff [h.good]
  rfl

end Valid

variable (L x)

/-- East column formula, as an action on arbitrary vectors. -/
lemma east_apply (v : Ul Pair) :
    (ud L.f x (atZero 0 v)).fst.fst = uclm (L.east x) v := by
  unfold east
  rw [ucols_apply]
  unfold ud
  generalize ufderiv L.f x = A
  transfer
  generalize v.rep _ = w
  rw [show ((0, (w, 0), 0) : P × Dock) =
      w.1 • (0, (e₁, 0), 0) + w.2 • (0, (e₂, 0), 0) by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
        rw [← Pair.expand]]
  rw [map_add, map_smul, map_smul]
  rfl

lemma north_apply (v : Ul Pair) :
    (ud L.f x (pair 0 (pair (pair 0 v) 0))).fst.snd = uclm (L.north x) v := by
  unfold north
  rw [ucols_apply]
  unfold ud
  generalize ufderiv L.f x = A
  transfer
  generalize v.rep _ = w
  rw [show ((0, (0, w), 0) : P × Dock) =
      w.1 • (0, (0, e₁), 0) + w.2 • (0, (0, e₂), 0) by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
        rw [← Pair.expand]]
  rw [map_add, map_smul, map_smul]
  rfl

namespace Valid
variable {L x} (h : L.Valid g x)
include h

lemma east_apply (v : Ul Pair) :
    ud L.center x (atZero 0 v) = uclm (L.east x) v := by
  rw [h.ud_center, L.east_apply]

lemma symp_at (v w : Ul Dock) :
    uport (ud L.dst x (pair 0 v)) (ud L.dst x (pair 0 w)) =
    uport (ud L.src x (pair 0 v)) (ud L.src x (pair 0 w)) :=
  h.symp (by rw [sub_self]; trop) _ _

lemma area (v w : Ul (Center 3)) :
    ucenter (ud L.f x (pair 0 (pair v 0))).fst (ud L.f x (pair 0 (pair w 0))).fst =
      ucenter v w := by
  have hw := h.symp_at (pair v 0) (pair w 0)
  simpa only [h.ud_dst, h.ud_src, uport_apply, uarea_apply, fst_pair, snd_pair, ufst_zero,
    usnd_zero, zero_mul, sub_self, add_zero] using hw

/-- Outlet phase variation, with outlet binding fixed. -/
lemma variation (v : Ul Dock) (hv : v.snd.snd = 0) :
    (ud L.f x (pair 0 v)).snd.snd = -v.snd.fst * L.q x -
      ucenter (ud L.f x (pair 0 (pair 0 (pair 0 1)))).fst (ud L.f x (pair 0 v)).fst := by
  have hw := h.symp_at (pair 0 (pair 0 1)) v
  have hz (w : Ul (Center 3)) : ucenter 0 w = 0 := by
    rw [ucenter_apply, ufst_zero, usnd_zero, uarea_zero_left, uarea_zero_left, add_zero]
  simp only [h.ud_dst, h.ud_src, uport_apply, uarea_apply, fst_pair, snd_pair, hv, zero_mul,
    one_mul, zero_sub, hz, sub_zero, zero_add] at hw
  unfold Leg.q
  rw [neg_mul]
  exact eq_sub_of_add_eq' hw

variable (hg : SmallGauge g) (hx : x.snd.fst.snd = 0)
include hg hx

lemma ud_planar (v : Ul (P × Dock)) (hv : v.snd.fst.snd = 0) :
    (ud L.f x v).fst.snd = 0 := by
  let p (y : Ul (P × Dock)) : Ul (P × Dock) :=
    pair y.fst (pair (pair y.snd.fst.fst 0) y.snd.snd)
  have hp : Good g ⊤ p x 1 := by
    unfold p
    ujet!
    exact h.bound
  have hp' (z) (hz : z.snd.fst.snd = 0) : p z = z := by
    unfold p
    rw [← hz, pair_fst_snd, pair_fst_snd, pair_fst_snd]
  have hz : Good g ⊤ (fun y => (L.f (p y)).fst.snd) x 1 :=
    ((hp.post ((hp' x hx).symm ▸ h.good) le_top).fst).snd
  have hs : ud (fun y => (L.f (p y)).fst.snd) x v = ud (fun _ => 0) x v := by
    refine ud_eq_of_monad hg hz.internal (by transfer; trivial) (fun y hy => ?_) v
    exact h.planar (by simpa only [hp' x hx] using hp.close le_top one_ne_zero hy) (by simp [p])
  unfold p at hs
  have hf : Good g ⊤ L.f (p x) 1 := (hp' x hx).symm ▸ h.good
  udiff [hf] at hs
  change (ud L.f (p x) (p v)).fst.snd = 0 at hs
  rwa [hp' x hx, hp' v hv] at hs

lemma ud_north (v : Ul (P × Dock)) :
    (ud L.f x v).fst.snd = uclm (L.north x) v.snd.fst.snd := by
  rw [← L.north_apply]
  apply sub_eq_zero.mp
  rw [← usnd_sub, ← ufst_sub, ← ud_sub_input]
  apply h.ud_planar hg hx
  rw [usnd_sub, ufst_sub, usnd_sub, snd_pair, fst_pair, snd_pair, sub_self]

private lemma east_column (v : Ul Pair) :
    (ud L.f x (atZero 0 v)).fst = pair (uclm (L.east x) v) 0 := by
  apply upair_ext
  · rw [fst_pair, L.east_apply]
  · rw [snd_pair]
    exact h.ud_planar hg hx _ (by simp only [atZero, fst_pair, snd_pair])

lemma east_area (v w : Ul Pair) :
    uarea (uclm (L.east x) v) (uclm (L.east x) w) = uarea v w := by
  have e : ucenter (ud L.f x (atZero 0 v)).fst (ud L.f x (atZero 0 w)).fst = _ :=
    h.area (pair v 0) (pair w 0)
  rw [h.east_column hg hx, h.east_column hg hx] at e
  simpa only [ucenter_apply, fst_pair, snd_pair, add_left_inj] using e

lemma det_east : udet (L.east x) = 1 := by
  rw [udet_area, h.east_area hg hx, uarea_basis]

private lemma north_column (v : Ul Pair) :
    (ud L.f x (pair 0 (pair (pair 0 v) 0))).fst = pair 0 (uclm (L.north x) v) := by
  apply upair_ext
  · rw [fst_pair]
    refine uarea_zero fun z => ?_
    let w := uclm (uadj (L.east x)) z
    have hw : (ud L.f x (atZero 0 w)).fst = pair z 0 := by
      unfold w
      rw [h.east_column hg hx, uapply_adj_apply (h.det_east hg hx)]
    have e : ucenter (ud L.f x (pair 0 (pair (pair 0 v) 0))).fst
        (ud L.f x (atZero 0 w)).fst = _ := h.area _ _
    rw [hw] at e
    simpa only [ucenter_apply, fst_pair, snd_pair, uarea_zero_left, uarea_zero_right, add_zero]
      using e
  · rw [snd_pair, L.north_apply]

lemma north_area (v w : Ul Pair) :
    uarea (uclm (L.north x) v) (uclm (L.north x) w) = uarea v w := by
  have e := h.area (pair 0 v) (pair 0 w)
  rw [h.north_column hg hx, h.north_column hg hx] at e
  simpa only [ucenter_apply, fst_pair, snd_pair, add_right_inj] using e

lemma det_north : udet (L.north x) = 1 := by
  rw [udet_area, h.north_area hg hx, uarea_basis]

lemma ud_axes (v w : Ul Pair) :
    (ud L.f x (pair 0 (pair (pair v w) 0))).fst =
      pair (uclm (L.east x) v) (uclm (L.north x) w) := by
  have e : (pair 0 (pair (pair v w) 0) : Ul (P × Dock)) =
      atZero 0 v + pair 0 (pair (pair 0 w) 0) := by
    unfold atZero
    rw [← upair_add, ← upair_add, ← upair_add, zero_add, add_zero, zero_add, zero_add]
  rw [e, ud_add_input, ufst_add, h.east_column hg hx, h.north_column hg hx,
    ← upair_add, add_zero, zero_add]

lemma ud_east (v : Ul (Center 3)) :
    (ud L.f x (pair 0 (pair v 0))).fst.fst = uclm (L.east x) v.fst := by
  rw [← pair_fst_snd v, h.ud_axes hg hx, fst_pair, fst_pair]

end Valid

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

/-! ### Reparametrization -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

open Ul Pair
open scoped Gauge FastNormed

variable [World] {P Q : Type*}

def pull (L : Leg Q) (p : Ul P → Ul Q) : Leg P where
  f x := L.f (pair (p x.fst) x.snd)
  fee x := L.fee (pair (p x.fst) x.snd)

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Reparametrization properties used on a monad.
If `p` just changes parameters, pulling back preserves the leg's
meaning, matrices and transmission at corresponding arguments. -/
structure Pulled (g : Gauge (Ul ℝ)) (x : Ul (P × Dock)) (p : Ul P → Ul Q)
    (L : Leg Q) (J : Leg P) : Prop where
  valid : J.Valid g x
  near {y} : un (y - x) ≺⟦g⟧ 1 →
    un (pair (p y.fst) y.snd - pair (p x.fst) x.snd) ≺⟦g⟧ 1
  f {y} : un (y - x) ≺⟦g⟧ 1 → J.f y = L.f (pair (p y.fst) y.snd)
  center {y} : un (y - x) ≺⟦g⟧ 1 → J.center y = L.center (pair (p y.fst) y.snd)
  east {y} : un (y - x) ≺⟦g⟧ 1 → J.east y = L.east (pair (p y.fst) y.snd)
  north {y} : un (y - x) ≺⟦g⟧ 1 → J.north y = L.north (pair (p y.fst) y.snd)
  q {y} : un (y - x) ≺⟦g⟧ 1 → J.q y = L.q (pair (p y.fst) y.snd)
  wet {y T u} : un (y - x) ≺⟦g⟧ 1 →
    L.Wet T u (pair (p y.fst) y.snd) → J.Wet T u y

variable {L : Leg Q} {p : Ul P → Ul Q} {g : Gauge (Ul ℝ)}

lemma Valid.pull (x : Ul (P × Dock)) (h : L.Valid g (pair (p x.fst) x.snd))
    (hp : Good g ⊤ p x.fst 1) (hx : un x ≼⟦g⟧ 1) :
    Pulled g x p L (L.pull p) := by
  let m (y : Ul (P × Dock)) := pair (p y.fst) y.snd
  have hm : Good g ⊤ m x 1 := by
    unfold m; ujet! [hp]; exact hx
  have near {y} (hy : un (y - x) ≺⟦g⟧ 1) : un (m y - m x) ≺⟦g⟧ 1 :=
    hm.close le_top one_ne_zero hy
  have src : (L.pull p).src = fun y => L.src (m y) := by
    unfold Leg.src m; simp only [snd_pair]; rfl
  have dst : (L.pull p).dst = fun y => L.dst (m y) := by
    unfold Leg.dst m; simp only [snd_pair]; rfl
  have dm {y} (hy : un (y - x) ≺⟦g⟧ 1) (v) :
      ud m y (pair 0 v) = pair 0 v := by
    unfold m
    udiff [hp.shift hy.nfst]
    rw [fst_pair, snd_pair, ud_zero_input]
  have d {y} (hy : un (y - x) ≺⟦g⟧ 1)
      {f : Ul (Q × Dock) → Ul Dock} (hf : Good g ⊤ f (m x) 1) (v) :
      ud (fun z => f (m z)) y (pair 0 v) = ud f (m y) (pair 0 v) := by
    udiff [hf.shift (near hy), hm.shift hy]
    rw [dm hy]
  have df {y} (hy : un (y - x) ≺⟦g⟧ 1) (v) :
      ud (L.pull p).f y (pair 0 v) = ud L.f (m y) (pair 0 v) := d hy h.good v
  refine ⟨⟨hx, hm.post h.good le_top, ?_, ?_⟩, near,
    fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · exact fun hy e => h.planar (near hy) (by simpa only [m, snd_pair] using e)
  · intro y hy v w
    rw [dst, src, d hy h.dst_good, d hy h.dst_good, d hy h.src_good, d hy h.src_good]
    exact h.symp (near hy) _ _
  · intro y hy
    simp only [east, atZero, df hy]; rfl
  · intro y hy
    simp only [north, df hy]; rfl
  · intro y hy
    unfold q; rw [df hy]
  · intro y T u hy hw
    have hc : Cts L.fee (m y) := hw.cont
    refine ⟨?_, hc.comp (hm.shift hy).cts⟩
    rw [src, dst]
    exact hw.wet

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg
