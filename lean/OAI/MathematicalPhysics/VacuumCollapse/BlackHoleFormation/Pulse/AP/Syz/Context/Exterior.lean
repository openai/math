module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemCalc
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # The exterior algebra for subsidiary estimates -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

/-! ## Quotient for terms of lower order in the subsidiary system

We compute syzygies modulo errors estimated on a set `P` of points.
The errors can be bounded by some continuous coefficient times a
given function. Thus in the ring of continuous functions, they form
an ideal, and we perform all the algebra in the quotient. This has
the advantages both that we need not write out large aggregate
lower-order terms, and that we get the exact implication from
curvature vanishing to full equations from the same computation,
using a different ideal. -/

open scoped ContDiff

public structure Context where
  e : ℝ
  l : Pt → ℝ
  s : Pt → State
  P : Pt → Prop
  err : Pt → ℝ
  hs {p} : P p → ContDiffAt ℝ 2 s p
  hl {p} : P p → ContDiffAt ℝ 2 l p
  he {p} : P p → EquivAt s p
  hi {p} : P p → InvAt l p
  hg {p} : P p → (s p).Good p.w (l p)

namespace Context

variable (o : Context)

@[expose] public section
open scoped AP.Reg

def Small (f : Pt → ℂ) : Prop :=
  ∃ C : Pt → ℝ, ∀ p, o.P p → ContinuousAt C p ∧ ‖f p‖ ≤ C p * o.err p

def Reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : WithTop ℕ∞) (f : Pt → E) : Prop :=
  ∀ ⦃p⦄, o.P p → ContDiffAt ℝ m f p

scoped macro "sy_reg" : tactic => `(tactic|
  (unfold Reg at *
   intro p hp
   ap_reg [Context.hs, Context.hl] <;>
     first
     | exact hp
     | exact Context.hg _ hp
     | exact (Context.hg _ hp).2.ne'
     | decide))

theorem reg_const (z : ℂ) {m} : o.Reg m (fun _ => z) := by sy_reg

variable {o} {f g : Pt → ℂ}

theorem Reg.low {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m} {h : Pt → E} (hh : o.Reg m h) : o.Reg 0 h :=
  fun _ hp => (hh hp).of_le (by simp)

theorem small_of_zero (h : ∀ p, o.P p → f p = 0) : o.Small f :=
  ⟨fun _ => 0, fun p hp => ⟨continuousAt_const, by simp [h p hp]⟩⟩

theorem Small.add (hf : o.Small f) (hg : o.Small g) : o.Small (fun p => f p + g p) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨fun p => C p + D p, fun p hp => ?_⟩
  obtain ⟨hc, h⟩ := hC p hp
  obtain ⟨hd, k⟩ := hD p hp
  rw [add_mul]
  exact ⟨hc.add hd, (norm_add_le ..).trans (add_le_add h k)⟩

theorem Small.mul_left (hg : o.Small g) (hf : o.Reg 0 f) : o.Small (fun p => f p * g p) := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨fun p => ‖f p‖ * C p, fun p hp => ?_⟩
  obtain ⟨hc, h⟩ := hC p hp
  rw [norm_mul, mul_assoc]
  exact ⟨(hf hp).continuousAt.norm.mul hc, mul_le_mul_of_nonneg_left h (norm_nonneg _)⟩

end

def ring : Subring (Pt → ℂ) where
  carrier := Set.ofPred (o.Reg 0)
  zero_mem' := o.reg_const 0
  one_mem' := o.reg_const 1
  add_mem' hf hg _ hp := (hf hp).add (hg hp)
  neg_mem' hf _ hp := (hf hp).neg
  mul_mem' hf hg _ hp := (hf hp).mul (hg hp)

def ideal : Ideal o.ring where
  carrier := { f | o.Small f.val }
  zero_mem' := small_of_zero (fun _ _ => rfl)
  add_mem' := Small.add
  smul_mem' f _ hg := Small.mul_left hg f.property

def Base := o.ring ⧸ o.ideal

local instance : CommRing o.Base := show CommRing (o.ring ⧸ o.ideal) from inferInstance

def mod : o.ring →+* o.Base := Ideal.Quotient.mk _

def constants : ℂ →+* o.Base := o.mod.comp {
  toFun z := ⟨_, o.reg_const z⟩
  map_zero' := rfl, map_one' := rfl
  map_add' _ _ := rfl, map_mul' _ _ := rfl }

local instance : Super o.Base where
  σ := id
  σ_one := rfl
  σ_add _ _ := rfl
  σ_mul _ _ := rfl
  σσ _ := rfl
  even_comm _ _ _ := mul_comm ..
  odd_comm _ _ _ := mul_comm ..
  odd_sq x h := by
    let a := o.constants (2⁻¹)
    have h1 : a + a = 1 := by
      rw [← map_one o.constants]
      unfold a
      rw [← map_add]
      norm_num
    have h0 : x + x = 0 := add_eq_zero_iff_eq_neg.mpr h
    have hx : x = 0 := by rw [← one_mul x, ← h1, add_mul, ← mul_add, h0, mul_zero]
    rw [hx, zero_mul]

local instance (x : o.Base) : Parity x false := ⟨rfl⟩

theorem mod_zero (x : o.ring) : o.mod x = 0 ↔ o.Small x.val :=
  Ideal.Quotient.eq_zero_iff_mem

def cc : o.ring →+* o.ring where
  toFun f := ⟨fun p => conj (f.val p), by
    have hf : o.Reg 0 f.val := f.property
    show o.Reg 0 (fun p => conj (f.val p))
    sy_reg⟩
  map_one' := Subtype.ext (funext (fun _ => map_one _))
  map_zero' := Subtype.ext (funext (fun _ => map_zero _))
  map_add' _ _ := Subtype.ext (funext (fun _ => map_add ..))
  map_mul' _ _ := Subtype.ext (funext (fun _ => map_mul ..))

def bc : o.Base →+* o.Base :=
  Ideal.Quotient.lift _ (o.mod.comp o.cc) (fun f hf => by
    apply (o.mod_zero (o.cc f)).mpr
    change o.Small f.val at hf
    obtain ⟨C, hC⟩ := hf
    refine ⟨C, fun p hp => ?_⟩
    change _ ∧ ‖conj (f.val p)‖ ≤ _
    rw [Complex.norm_conj]
    exact hC p hp)

theorem bc_mod (f) : o.bc (o.mod f) = o.mod (o.cc f) := rfl

def baseReal : RealForm o.Base where
  bar := o.bc
  bar_bar x := by
    obtain ⟨f, rfl⟩ : ∃ f, o.mod f = x := Ideal.Quotient.mk_surjective x
    rw [bc_mod, bc_mod]
    exact congrArg o.mod (Subtype.ext (funext fun _ => starRingEnd_self_apply _))
  bar_σ _ := rfl

/-! ## Exterior algebra in the quotient -/

open Adj

public section

/-- Exterior algebra on four odd generators. We hide the implementation
(in particular the iterated-adjunction ring structure) behind the module
boundary, to avoid any expansion costs when computing symbolically. -/
def G := Adj (Adj (Adj (Adj o.Base)))

@[no_expose] instance : Super o.G := Adj.instSuper

def real : RealForm o.G := o.baseReal.adj.pair.adj

private def includeBase : o.Base →+* o.G :=
  (inc _).comp ((inc _).comp ((inc _).comp (inc _)))

def ξ : Fin 4 → o.G :=
  quad eps (inc _ eps) (inc _ (inc _ eps)) (inc _ (inc _ (inc _ eps)))

private theorem bar_includeBase (x : o.Base) :
    o.real.bar (o.includeBase x) = o.includeBase (o.baseReal.bar x) := by
  unfold real includeBase instSuperG G
  simp

theorem bar_ξ (i) : o.real.bar (o.ξ i) = o.ξ (flip i) := by
  unfold real ξ instSuperG G
  cases i using quadCases <;> simp [flip]

private local instance (x : o.Base) : Parity (o.includeBase x) false := by
  unfold includeBase instSuperG G
  simp only [RingHom.comp_apply]
  infer_instance

instance (i) : Parity (o.ξ i) true := by
  unfold ξ instSuperG G
  cases i using quadCases
  · rw [quad_0]; infer_instance
  · rw [quad_1]; infer_instance
  · rw [quad_2]; infer_instance
  · rw [quad_3]; infer_instance

@[expose] def vol := o.ξ 0 * (o.ξ 1 * (o.ξ 2 * o.ξ 3))

private theorem strip {S} [Super S] (x : S) :
    (eps * inc S x).d = x := by simp [eps]

private theorem vol_cancel (x : o.Base) (h : o.vol * o.includeBase x = 0) : x = 0 := by
  unfold vol ξ includeBase instSuperG G at h
  apply_fun fun v => v.d.d.d.d at h
  simpa only [quad_0, quad_1, quad_2, quad_3, RingHom.comp_apply,
    mul_assoc, ← map_mul, strip, d_zero] using h

def const : ℂ →+* o.G := o.includeBase.comp o.constants

open Classical in
/-- Raw scalar coefficients in our exterior algebra; junk unless C⁰. -/
def val (f : Pt → ℂ) : o.G :=
  if h : o.Reg 0 f then o.includeBase (o.mod ⟨f, h⟩) else 0

instance (f) : Parity (o.val f) false := by unfold val; split <;> infer_instance

instance (z) : Parity (o.const z) false :=
  show Parity (o.includeBase (o.constants z)) false from inferInstance

variable {f g : Pt → ℂ}

private theorem val_eq (hf : o.Reg 0 f) : o.val f = o.includeBase (o.mod ⟨f, hf⟩) := dite_eq_left hf

theorem val_const (z) : o.val (fun _ => z) = o.const z :=
  o.val_eq (o.reg_const _)

theorem val_small (hf : o.Small f) : o.val f = 0 := by
  unfold val
  split
  · next h => rw [(o.mod_zero ⟨_, h⟩).mpr hf, map_zero]
  · rfl

theorem small_of_vol (hf : o.Reg 0 f) (h : o.vol * o.val f = 0) : o.Small f := by
  rw [o.val_eq hf] at h
  exact (o.mod_zero _).mp (o.vol_cancel _ h)

private def valHom : o.ring →+* o.G :=
  (o.includeBase.comp o.mod).copy (fun f => o.val f.val)
    (funext (fun f => o.val_eq f.property))

theorem val_add (hf : o.Reg 0 f) (hg : o.Reg 0 g) :
    o.val (fun p => f p + g p) = o.val f + o.val g :=
  map_add o.valHom ⟨f, hf⟩ ⟨g, hg⟩

theorem val_mul (hf : o.Reg 0 f) (hg : o.Reg 0 g) :
    o.val (fun p => f p * g p) = o.val f * o.val g :=
  map_mul o.valHom ⟨f, hf⟩ ⟨g, hg⟩

theorem val_neg (hf : o.Reg 0 f) : o.val (fun p => -f p) = -o.val f :=
  map_neg o.valHom ⟨f, hf⟩

theorem val_sub (hf : o.Reg 0 f) (hg : o.Reg 0 g) :
    o.val (fun p => f p - g p) = o.val f - o.val g :=
  map_sub o.valHom ⟨f, hf⟩ ⟨g, hg⟩

theorem val_conj (hf : o.Reg 0 f) :
    o.val (fun p => conj (f p)) = o.real.bar (o.val f) := by
  rw [o.val_eq hf, bar_includeBase]
  exact o.val_eq (o.cc ⟨f, hf⟩).property

theorem bar_const (z) : o.real.bar (o.const z) = o.const (conj z) := by
  rw [← val_const, ← val_conj _ (o.reg_const _), val_const]

theorem val_congr (hf : o.Reg 0 f) (hg : o.Reg 0 g) (h : ∀ p, o.P p → f p = g p) :
    o.val f = o.val g := by
  rw [← sub_eq_zero, ← o.val_sub hf hg]
  exact o.val_small (small_of_zero (fun p hp => sub_eq_zero.mpr (h p hp)))

theorem val_cancel (hf : o.Reg 0 f) (hne : ∀ p, o.P p → f p ≠ 0) {x}
    (h : o.val f * x = 0) : x = 0 := by
  let g p := (f p)⁻¹
  have hg : o.Reg 0 g := fun p hp => (hf hp).inv (hne p hp)
  have hm : o.val g * o.val f = 1 := by
    rw [← o.val_mul hg hf, ← map_one o.const, ← val_const]
    exact o.val_congr (by sy_reg) (o.reg_const _) (fun p hp => inv_mul_cancel₀ (hne p hp))
  rw [← one_mul x, ← hm, mul_assoc, h, mul_zero]

end
end Context

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz
