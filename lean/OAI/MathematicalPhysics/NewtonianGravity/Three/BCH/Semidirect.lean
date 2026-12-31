module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Group
import Mathlib.Algebra.Lie.SemiDirect

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

noncomputable section

open LieAlgebra Filter Finset

/-- A locally nilpotent derivation. -/
@[ext] public structure LNDer (L : Type*) [LieRing L] [LieAlgebra ℚ L] where
  op : Module.End ℚ L
  deriv : ∀ x y, op ⁅x, y⁆ = ⁅op x, y⁆ + ⁅x, op y⁆
  nil : ∀ x : L, ∃ n : ℕ, (op ^ n) x = 0

namespace LNDer

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] (D : LNDer L)

/-! ## The semidirect Lie algebra -/

local instance : LieRing ℚ := LieRing.ofAssociativeRing
local instance : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra

theorem rat_bracket (s t : ℚ) : ⁅s, t⁆ = 0 := sub_eq_zero.mpr (mul_comm s t)

local instance : LieModule.IsTrivial ℚ ℚ := ⟨rat_bracket⟩

def derivation : LieDerivation ℚ L L := ⟨D.op, fun x y => by
  rw [D.deriv, sub_eq_add_neg, lie_skew, add_comm]⟩

def ψ : ℚ →ₗ⁅ℚ⁆ LieDerivation ℚ L L where
  toFun t := t • D.derivation
  map_add' s t := add_smul s t _
  map_smul' s t := mul_smul s t _
  map_lie' := by
    intro s t
    rw [rat_bracket, zero_smul, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

abbrev Ext := L ⋊⁅D.ψ⁆ ℚ

def i : L →ₗ⁅ℚ⁆ D.Ext := SemiDirectSum.inl D.ψ
def proj : D.Ext →ₗ⁅ℚ⁆ ℚ := SemiDirectSum.projr D.ψ

theorem i_injective : Function.Injective D.i := SemiDirectSum.inl_injective _

theorem bracket_eq (u v : D.Ext) :
    ⁅u, v⁆ = ⟨⁅u.left, v.left⁆ + u.right • D.op v.left - v.right • D.op u.left, 0⟩ := by
  rw [SemiDirectSum.lie_eq_mk, rat_bracket]
  rfl

theorem lie_i (u : D.Ext) (x : L) :
    ⁅u, D.i x⁆ = D.i (⁅u.left, x⁆ + u.right • D.op x) := by
  rw [bracket_eq]
  change (⟨_ - (0 : ℚ) • _, 0⟩ : D.Ext) = _
  rw [zero_smul, sub_zero]
  rfl

/-! ## Local nilpotence

We show every element has finite depth relative to any finite alphabet. After one bracket we
are horizontal (an element x of L). Each further bracket step gives two terms: bracket in L
(raises lower central degree), and D applied (decreases D-height). To make this a nested
induction, say x has strong degree ≥ k+1 if all D^i x belong to LCS k.
-/

theorem step {S : Set L} (hS : S.Finite) {x : L}
    (h : ∀ a ∈ S, ∀ᶠ k in atTop, ⁅a, x⁆ ∈ depth S k) :
    ∀ᶠ k in atTop, x ∈ depth S k := by
  have e : ∀ᶠ k in atTop, ∀ a ∈ S, ⁅a, x⁆ ∈ depth S k := hS.eventually_all.mpr h
  obtain ⟨k, hk⟩ := e.exists
  exact (eventually_ge_atTop (k + 1)).mono fun _ hl => depth_mono _ hl (mem_depth_succ.mpr hk)

section
open LieModule

def Strong (k : ℕ) (x : L) : Prop :=
  ∀ n : ℕ, (D.op ^ n) x ∈ lowerCentralSeries ℚ L L k

variable {D} {k : ℕ} {x : L}

theorem Strong.self (hx : D.Strong k x) : x ∈ lowerCentralSeries ℚ L L k :=
  hx 0

theorem Strong.op (hx : D.Strong k x) : D.Strong k (D.op x) := by
  intro n
  have h := hx (n + 1)
  rw [pow_succ] at h
  exact h

theorem Strong.lie (hx : D.Strong k x) (y : L) : D.Strong (k + 1) ⁅y, x⁆ := by
  intro n
  induction n generalizing x y with
  | zero =>
    rw [lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial hx.self
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, D.deriv, map_add]
    exact add_mem (ih hx _) (ih hx.op _)

end

variable [LieRing.IsNilpotent L]

theorem horizontal {S : Set D.Ext} (hS : S.Finite) {k : ℕ} (hk : k ≤ bound L)
    (x : L) (hx : D.Strong k x) : ∀ᶠ n in atTop, D.i x ∈ depth S n := by
  induction hk using Nat.decreasingInduction generalizing x with
  | self =>
    have he := hx.self
    rw [classLE_bound, LieSubmodule.mem_bot] at he
    rw [he, map_zero]
    exact Eventually.of_forall fun _ => zero_mem _
  | of_succ k _ ih =>
    obtain ⟨m, hm⟩ := D.nil x
    induction m generalizing x with
    | zero =>
      change x = 0 at hm
      rw [hm, map_zero]
      exact Eventually.of_forall fun _ => zero_mem _
    | succ m jm =>
      rw [pow_succ, Module.End.mul_apply] at hm
      refine step hS (fun a _ => ?_)
      filter_upwards [ih _ (hx.lie a.left), jm _ hx.op hm] with _ h₁ h₂
      rw [lie_i, map_add, map_smul]
      exact add_mem h₁ ((depth _ _).smul_mem _ h₂)

local instance : LocNil D.Ext where
  exists_bound S hS := by
    have h (x : D.Ext) : ∀ᶠ n in atTop, x ∈ depth S n := by
      refine step hS fun a _ => ?_
      rw [bracket_eq]
      exact D.horizontal hS (Nat.zero_le _) _ (fun _ => trivial)
    have b : ∀ᶠ k in atTop, Bound S k :=
      hS.eventually_all.mpr fun x _ => h x
    exact b.exists

/-! ## Exponential action -/

omit [LieRing.IsNilpotent L] in
def A (t : ℚ) (x : L) : L := cut (D.nil x).choose (t • D.op) x

omit [LieRing.IsNilpotent L] in
theorem A_fin (t : ℚ) : FinExp (t • D.op) (D.A t) :=
  fun x => ⟨_, pow_zero_scaled t (D.nil x).choose_spec, rfl⟩

def v (t : ℚ) : G D.Ext := exp ⟨0, t⟩

theorem v_zero : D.v 0 = 1 := by
  apply log_injective
  rw [log_one]
  rfl

theorem v_add (s t : ℚ) : D.v (s + t) = D.v s * D.v t := by
  change map (SemiDirectSum.inr D.ψ) (exp (s + t)) = _
  rw [exp_add_of_comm (rat_bracket _ _), map_mul]
  rfl

theorem i_A (t : ℚ) (x : L) :
    D.i (D.A t x) = Ad (D.v t) (D.i x) := by
  refine (D.A_fin t).map (finExp_ad (D.v t)) D.i.toLinearMap (fun y => ?_) x
  change D.i (t • D.op y) = ⁅(D.v t).log, D.i y⁆
  rw [lie_i, v, log_exp, zero_lie, zero_add]

theorem A_zero (x : L) : D.A 0 x = x := D.i_injective (by rw [i_A, v_zero, Ad_one])

theorem A_add (s t : ℚ) (x : L) : D.A (s + t) x = D.A s (D.A t x) :=
  D.i_injective (by rw [i_A, i_A, i_A, v_add, Ad_mul])

/-- Exponential of a locally nilpotent derivation as Lie automorphism. -/
public def act (t : ℚ) : L ≃ₗ⁅ℚ⁆ L where
  __ := (D.A_fin t).linear
  invFun := D.A (-t)
  left_inv x := by change D.A (-t) (D.A t x) = _; rw [← A_add, neg_add_cancel, A_zero]
  right_inv x := by change D.A t (D.A (-t) x) = _; rw [← A_add, add_neg_cancel, A_zero]
  map_lie' := fun {x y} => D.i_injective (by
    change D.i (D.A t ⁅x, y⁆) = D.i ⁅D.A t x, D.A t y⁆
    rw [i_A, LieHom.map_lie, LieEquiv.map_lie, LieHom.map_lie, i_A, i_A])

theorem i_act (t : ℚ) (x : L) :
    D.i (D.act t x) = Ad (D.v t) (D.i x) := D.i_A t x

public theorem act_add (s t : ℚ) (x : L) : D.act (s + t) x = D.act s (D.act t x) :=
  D.A_add s t x

@[simp] public theorem act_zero (x : L) : D.act 0 x = x := D.A_zero x

public theorem act_neg (t : ℚ) : D.act (-t) = (D.act t).symm :=
  LieEquiv.ext fun _ => rfl

public theorem fin (t : ℚ) : FinExp (t • D.op) (D.act t) := D.A_fin t

public theorem fin_one : FinExp D.op (D.act 1) := one_smul ℚ D.op ▸ D.fin 1

public theorem map_act {L' : Type*} [LieRing L'] [LieAlgebra ℚ L'] [LieRing.IsNilpotent L']
    (D' : LNDer L') (f : L →ₗ[ℚ] L') (c : ℚ) (hf : ∀ x, f (D.op x) = c • D'.op (f x))
    (t : ℚ) (x : L) :
    f (D.act t x) = D'.act (t * c) (f x) := by
  have h (y) : f ((t • D.op) y) = ((t * c) • D'.op) (f y) := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf, smul_smul]
  exact (D.fin t).map (D'.fin _) f h x

/-! ## Residual coordinates -/

theorem right_mul (g h : G D.Ext) : (g * h).log.right = g.log.right + h.log.right := by
  change D.proj (g * h).log = D.proj g.log + D.proj h.log
  rw [← log_map, map_mul, log_mul_of_comm (rat_bracket _ _)]
  rfl

def shear (t : ℚ) (x : L) : G D.Ext := exp ⟨x, t⟩

def residual (t : ℚ) (x : L) : G L := exp (D.shear t x * (D.v t)⁻¹).log.left

theorem factor_aux (t : ℚ) (x : L) :
    map D.i (D.residual t x) * D.v t = D.shear t x := by
  apply (eq_mul_inv_iff_mul_eq).mp
  refine log_injective (SemiDirectSum.ext rfl ?_)
  rw [right_mul, log_inv]
  exact (add_neg_cancel t).symm

/-- Bijection from Lie horizontal coordinate to group horizontal coordinate, characterized
by exp(x + tD) = residual · exp(tD). -/
public def res (t : ℚ) : L ≃ G L where
  toFun := D.residual t
  invFun r := (map D.i r * D.v t).log.left
  left_inv x := by beta_reduce; rw [factor_aux]; rfl
  right_inv r := by
    apply map_injective D.i_injective
    apply mul_right_cancel (b := D.v t)
    rw [factor_aux]
    refine log_injective (SemiDirectSum.ext rfl ?_)
    rw [right_mul]
    exact (zero_add t).symm

theorem factor (t : ℚ) (x : L) :
    map D.i (D.res t x) * D.v t = D.shear t x := D.factor_aux t x

theorem res_unique {t : ℚ} {x : L} {r : G L}
    (h : map D.i r * D.v t = D.shear t x) : D.res t x = r :=
  map_injective D.i_injective (mul_right_cancel ((D.factor _ _).trans h.symm))

@[simp] public theorem res_zero (x : L) : D.res 0 x = exp x :=
  D.res_unique (by rw [v_zero, mul_one]; rfl)

@[simp] public theorem res_apply_zero (t : ℚ) : D.res t 0 = 1 :=
  D.res_unique (by rw [map_one, one_mul]; rfl)

theorem shear_add (a b t : ℚ) (x : L) :
    D.shear ((a + b) * t) ((a + b) • x) =
      D.shear (a * t) (a • x) * D.shear (b * t) (b • x) := by
  let y : D.Ext := ⟨x, t⟩
  change exp ((a + b) • y) = exp (a • y) * exp (b • y)
  rw [add_smul, exp_add_of_comm]
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

theorem v_conj (t : ℚ) (r : G L) :
    map D.i (map (D.act t).toLieHom r) * D.v t = D.v t * map D.i r := by
  apply eq_mul_inv_iff_mul_eq.mp
  exact log_injective ((D.i_act t r.log).trans (Ad_apply _ _))

public theorem res_add (a b t : ℚ) (x : L) :
    D.res ((a + b) * t) ((a + b) • x) =
      D.res (a * t) (a • x) * map (D.act (a * t)).toLieHom (D.res (b * t) (b • x)) := by
  apply D.res_unique
  rw [shear_add, map_mul, add_mul, v_add]
  rw [mul_assoc, ← mul_assoc _ (D.v _), v_conj, mul_assoc, factor, ← mul_assoc, factor]

/-! ## Naturality -/

section

variable {L' : Type*} [LieRing L'] [LieAlgebra ℚ L'] (D' : LNDer L')
  (f : L →ₗ⁅ℚ⁆ L') (c : ℚ) (hf : ∀ x, f (D.op x) = c • D'.op (f x))
include hf

omit [LieRing.IsNilpotent L] in
def extend : D.Ext →ₗ⁅ℚ⁆ D'.Ext where
  toFun u := ⟨f u.left, u.right * c⟩
  map_add' u v := SemiDirectSum.ext (map_add f _ _) (add_mul _ _ c)
  map_smul' t u := SemiDirectSum.ext (map_smul f _ _) (mul_assoc _ _ c)
  map_lie' := by
    intro u v
    rw [D.bracket_eq, D'.bracket_eq]
    apply SemiDirectSum.ext _ (zero_mul _)
    change f (⁅_, _⁆ + _ - _) = _
    rw [map_sub, map_add, f.map_lie, map_smul, map_smul, hf, hf, smul_smul, smul_smul]

variable [LieRing.IsNilpotent L']

public theorem map_res (t : ℚ) (x : L) :
    map f (D.res t x) = D'.res (t * c) (f x) := by
  symm
  apply D'.res_unique
  let F := map (D.extend D' f c hf)
  have hi (r : G L) : F (map D.i r) = map D'.i (map f r) :=
    log_injective (SemiDirectSum.ext rfl (zero_mul c))
  have hv : F (D.v t) = D'.v (t * c) :=
    log_injective (SemiDirectSum.ext (map_zero f) rfl)
  rw [← hi, ← hv, ← map_mul, factor]
  rfl

public theorem map_res_symm (t : ℚ) (r : G L) :
    f ((D.res t).symm r) = (D'.res (t * c)).symm (map f r) := by
  apply (D'.res _).injective
  rw [Equiv.apply_symm_apply, ← D.map_res D' f c hf, Equiv.apply_symm_apply]

end

/-! ## Adding inner derivations -/

def tilted (t : ℚ) (x : L) : Module.End ℚ L := ad ℚ L x + t • D.op

omit [LieRing.IsNilpotent L] in
theorem i_tilted (t : ℚ) (x y : L) :
    D.i (D.tilted t x y) = ⁅(D.shear t x).log, D.i y⁆ :=
  (D.lie_i (D.shear t x).log y).symm

/-- A multiple of the derivation plus an inner derivation, again locally nilpotent. -/
public def tilt (t : ℚ) (x : L) : LNDer L where
  op := D.tilted t x
  deriv y z := by
    apply D.i_injective
    rw [i_tilted, D.i.map_lie, leibniz_lie, map_add, D.i.map_lie, D.i.map_lie, i_tilted, i_tilted]
  nil y := by
    obtain ⟨n, hn⟩ := (eventually_ad_pow (D.shear t x).log (D.i y)).exists
    refine ⟨n, D.i_injective ((intertwine_pow (Q := ad ℚ D.Ext (D.shear t x).log)
      D.i.toLinearMap (D.i_tilted t x) n y).trans ?_)⟩
    rw [map_zero]
    exact hn

public theorem tilt_op (t : ℚ) (x : L) :
    (D.tilt t x).op = t • D.op + ad ℚ L x := add_comm _ _

public theorem tilt_act (t : ℚ) (x y : L) :
    (D.tilt t x).act 1 y = Ad (D.res t x) (D.act t y) := by
  apply D.i_injective
  have h : D.i _ = Ad (D.shear t x) (D.i y) :=
    (D.tilt t x).fin_one.map (finExp_ad _) D.i.toLinearMap (D.i_tilted t x) y
  rw [h, ← D.factor, Ad_mul, lieHom_Ad, i_act]

public theorem res_coset (t : ℚ) (x x' : L) (K : LieSubalgebra ℚ L)
    (h : ∀ y ∈ K, (D.tilt t x).op y ∈ K) :
    (D.res t x' * (D.res t x)⁻¹).log ∈ K ↔ x' - x ∈ K := by
  let J := K.map D.i
  have mem (y) : y ∈ K ↔ D.i y ∈ J := by
    rw [show J = K.map D.i from rfl, LieSubalgebra.mem_map]
    constructor
    · exact fun hy => ⟨y, hy, rfl⟩
    · rintro ⟨z, hz, he⟩
      exact D.i_injective he ▸ hz
  have hn : (D.shear t x).log ∈ J.normalizer := by
    rw [J.mem_normalizer_iff]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hz
    rw [← i_tilted, ← mem]
    exact h y hy
  have hr :
      map D.i (D.res t x' * (D.res t x)⁻¹) = D.shear t x' * (D.shear t x)⁻¹ := by
    rw [map_mul, map_inv, ← D.factor, ← D.factor, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_right]
  have hl : (D.shear t x').log - (D.shear t x).log = D.i (x' - x) :=
    SemiDirectSum.ext rfl (sub_self t)
  rw [mem, ← log_map, hr, log_coset J hn, hl, ← mem]

end LNDer
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH
