module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIAlg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane.Canonical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane.Formula
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing.WaveWBaseActionBlock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Working with three plane waves

For the direct metric route to the ADS four-wave tree comparison.

A differential algebra to compute with three plane-wave perturbations.
Triple dual numbers, one nilpotent variable per perturbation, to
extract their mixed third order term. Furthermore we factor out
the plane-wave modes at each of the eight slots; the remaining
coefficients are smooth functions of just the radial coordinate.
In particular the tangential partial derivatives act simply as
multipliers.

* `J` the algebra with `D` the formal partials, and `actual`
  the evaluation into complex triple dual numbers.
* `extract`: given a formal metric, the mixed variations of
  compact Ricci on its spacetime interpretation agree with the
  slots of the formal computation.
* `Stage`: the metric in radial gauge. Its compact Ricci slots
  are given by linear terms plus sources from splitting a slot
  into two nonempty subslots. This uses the choice of auxiliary
  fields in `Stage.frame` (connection etc.).
* Thus the spacetime computation really reduces to the algebra
  already set up in Formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane.Mode

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix KArith KArith.Vector TensorLinear

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section

open Ext WAction
open scoped DualNumber
open TrivSqZeroExt
open Ext.EE (duo)
open Complex (I)

attribute [local instance] Raw.dualRing Raw.dualAlg

inductive Idx
| a | b | c
deriving DecidableEq

def left : Idx → Idx
| .a => .b
| .b => .a
| .c => .a

def right : Idx → Idx
| .a => .c
| .b => .c
| .c => .b

/-- Name a pair by the missing index. -/
inductive Slot
| base
| one (i : Idx)
| two (i : Idx)
| all
deriving DecidableEq

open Mode.Slot WAction.Slot

def proper : Slot → Finset (Slot × Slot)
| .base | .one _ => ∅
| .two i => {(one (left i), one (right i))}
| .all => {(two .c, one .c), (two .a, one .a), (two .b, one .b)}

def splits (s : Slot) : Finset (Slot × Slot) :=
  insert (base, s) (insert (s, base) (proper s ∪ (proper s).image Prod.swap))

theorem splits_base : splits base = {(base, base)} := by decide

theorem sum_splits {s : Slot} (hs : s ≠ base) {V : Type} [AddCommMonoid V]
    (f : Slot × Slot → V) :
    ∑ p ∈ splits s, f p = f (base, s) + f (s, base) +
      ∑ p ∈ proper s, (f p + f p.swap) := by
  rw [splits, Finset.sum_insert, Finset.sum_insert, Finset.sum_union, Finset.sum_image,
    Finset.sum_add_distrib, ← add_assoc]
  · exact Prod.swap_injective.injOn
  all_goals
    cases s with
    | base => contradiction
    | one i | two i => cases i <;> decide
    | all => decide

def total {V : Type} [AddCommMonoid V] (f : Idx → V) : Slot → V
| .base => 0
| .one i => f i
| .two i => f (left i) + f (right i)
| .all => f .a + f .b + f .c

theorem total_split {V : Type} [AddCommMonoid V] (f : Idx → V)
    {s : Slot} {p : Slot × Slot} (hp : p ∈ splits s) :
    total f s = total f p.1 + total f p.2 := by
  have hm : ∀ q ∈ proper s, total f s = total f q.1 + total f q.2 := by
    cases s <;> simp [proper, total, left, right]
    exact ⟨by ac_rfl, by ac_rfl⟩
  simp only [splits, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hp
  rcases hp with rfl | rfl | h | ⟨q, h, rfl⟩
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · exact hm _ h
  · exact (hm q h).trans (add_comm ..)

local macro "slots " s:ident : tactic =>
  `(tactic| cases $s:ident <;> try cases ‹Idx›)

def Triple (R : Type) := R[ε][ε][ε]

section

variable {R : Type}

def dual (x : Triple R) : R[ε][ε][ε] := x

def assemble (f : Slot → R) : Triple R :=
  duo (duo (duo (f base) (f (one .a))) (duo (f (one .b)) (f (two .c))))
      (duo (duo (f (one .c)) (f (two .b))) (duo (f (two .a)) (f .all)))

def project (s : Slot) (x : Triple R) : R :=
  let x := dual x
  match s with
  | .base => x.fst.fst.fst
  | .one .a => x.fst.fst.snd
  | .one .b => x.fst.snd.fst
  | .one .c => x.snd.fst.fst
  | .two .a => x.snd.snd.fst
  | .two .b => x.snd.fst.snd
  | .two .c => x.fst.snd.snd
  | .all => x.snd.snd.snd

theorem triple_ext {x y : Triple R} (h : ∀ s, project s x = project s y) : x = y :=
  congrArg assemble (funext h)

@[simp] theorem project_assemble (s : Slot) (f : Slot → R) :
    project s (assemble f) = f s := by
  slots s <;> rfl

variable [CommRing R]

instance : CommRing (Triple R) := inferInstanceAs (CommRing R[ε][ε][ε])
instance [Algebra ℚ R] : Algebra ℚ (Triple R) := inferInstanceAs (Algebra ℚ R[ε][ε][ε])

private theorem dual_mul (x y : Triple R) : dual (x * y) = dual x * dual y := rfl

theorem project_zero (s : Slot) : project s (0 : Triple R) = 0 := by
  slots s <;> rfl

theorem project_add (s : Slot) (x y : Triple R) :
    project s (x + y) = project s x + project s y := by
  slots s <;> rfl

theorem project_one (s : Slot) : project s (1 : Triple R) = if s = base then 1 else 0 := by
  slots s <;> rfl

theorem project_mul (s : Slot) (x y : Triple R) :
    project s (x * y) = ∑ p ∈ splits s, project p.1 x * project p.2 y := by
  by_cases h : s = base
  · rw [h, splits_base, Finset.sum_singleton]; rfl
  rw [sum_splits h]
  slots s
  · contradiction
  all_goals simp [proper, left, right, project, dual_mul, snd_mul]
  all_goals abel

end

/-! ## Radial ring -/

def radial : Subalgebra ℚ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) := ha.mul hb
  add_mem' {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) := ha.add hb
  algebraMap_mem' q := show ContDiff ℝ ∞ (fun _ : ℝ => algebraMap ℚ ℂ q) from contDiff_const

abbrev J := Triple radial

/-- The scalar in a slot at a radius. -/
def read (s : Slot) (t : ℝ) : J →+ ℂ where
  toFun x := (project s x).val t
  map_zero' := by rw [project_zero]; rfl
  map_add' x y := by rw [project_add]; rfl

theorem read_ext {x y : J} (h : ∀ s t, read s t x = read s t y) : x = y :=
  triple_ext fun s => Subtype.ext (funext (h s))

theorem smooth_read (s : Slot) (x : J) : ContDiff ℝ ∞ (fun t ↦ read s t x) :=
  (project s x).property

theorem read_one (s : Slot) (t : ℝ) : read s t 1 = if s = base then 1 else 0 := by
  change (project _ (_ : J)).val t = _
  rw [project_one, apply_ite (fun x : radial => x.val t)]
  rfl

theorem read_mul (s : Slot) (t : ℝ) (x y : J) :
    read s t (x * y) = ∑ p ∈ splits s, read p.1 t x * read p.2 t y := by
  let f : radial →+* ℂ := (Pi.evalRingHom _ t).comp radial.val.toRingHom
  change f (project _ _) = _
  rw [project_mul, map_sum]
  rfl

def load (f : Slot → ℝ → ℂ) (h : ∀ s, ContDiff ℝ ∞ (f s)) : J :=
  assemble (fun s ↦ ⟨f s, h s⟩)

theorem read_load (s : Slot) (t : ℝ) (f : Slot → ℝ → ℂ) (h) :
    read s t (load f h) = f s t := by
  change (project s (assemble _ : J)).val t = _
  rw [project_assemble]

/-! ## Derivations -/

private theorem d_read (s : Slot) (t : ℝ) (x : J) :
    HasDerivAt (fun u ↦ read s u x) (deriv (fun u ↦ read s u x) t) t :=
  ((smooth_read s x).differentiable (by simp) t).hasDerivAt

section

variable (c : ℂ) (w : Slot → ℂ)

def twist (x : J) : J :=
  load (fun s t ↦ c * deriv (fun u ↦ read s u x) t + w s * read s t x)
    fun s ↦ (contDiff_const.mul
      ((contDiff_succ_iff_deriv (n := ∞)).mp (by simpa using smooth_read s x)).2.2).add
      (contDiff_const.mul (smooth_read s x))

private theorem read_twist (s : Slot) (t : ℝ) (x : J) :
    read s t (twist c w x) = c * deriv (fun u ↦ read s u x) t + w s * read s t x :=
  read_load ..

def twistAdd : J →+ J where
  toFun := twist c w
  map_zero' := read_ext fun s t ↦ by simp [read_twist]
  map_add' x y := read_ext fun s t ↦ by
    simp only [map_add, read_twist, ((d_read s t x).fun_add (d_read s t y)).deriv]
    ring

def twistDer (hw : ∀ s, ∀ p ∈ splits s, w s = w p.1 + w p.2) : Derivation ℚ J J :=
  Derivation.mk' {twistAdd c w with map_smul' := map_rat_smul (twistAdd c w)}
    (fun x y ↦ by
      change twist c w (x * y) = x * twist c w y + y * twist c w x
      rw [mul_comm y]
      refine read_ext fun s t ↦ ?_
      simp only [map_add, read_mul, read_twist]
      rw [(HasDerivAt.fun_sum (u := splits s) (fun p _ ↦
        (d_read p.1 t x).fun_mul (d_read p.2 t y))).deriv]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [hw s p hp]; ring)

theorem twistDer_apply (hw) (x : J) : twistDer c w hw x = twist c w x := rfl

private theorem twist_comm (z : Slot → ℂ) (x : J) :
    twist c w (twist 0 z x) = twist 0 z (twist c w x) := by
  refine read_ext fun s t ↦ ?_
  simp only [read_twist, zero_mul, zero_add]
  rw [((d_read s t x).const_mul (z s)).deriv]
  ring

end

abbrev Bundle := Idx → Leg

variable (l : Bundle)

def k := total (fun i ↦ (l i).k)
def v (s : Slot) := vec (k l s)
def b := total (fun i ↦ (l i).b)

def radialDer : Derivation ℚ J J :=
  twistDer 1 (fun s ↦ I * b l s) (fun s p hp ↦ by rw [b, total_split _ hp, mul_add])

def tangDer (i : Fin 3) : Derivation ℚ J J :=
  twistDer 0 (fun s ↦ I * v l s i) (fun s p hp ↦ by
    unfold v k vec
    rw [total_split _ hp, Pi.add_apply, Complex.ofReal_add, mul_add])

def D : EE.CoordD (Fin 4) J where
  der := Fin.cases (radialDer l) (tangDer l)
  commute i j x := by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cases_zero, Fin.cases_succ, radialDer, tangDer, twistDer_apply]
    · exact twist_comm ..
    · exact (twist_comm ..).symm
    · exact twist_comm ..

theorem read_r (s : Slot) (t : ℝ) (x : J) :
    read s t (D l 0 x) =
      deriv (fun u ↦ read s u x) t + I * b l s * read s t x := by
  simp only [D, Fin.cases_zero, radialDer, twistDer_apply, read_twist, one_mul]

theorem read_i (s : Slot) (t : ℝ) (i : Fin 3) (x : J) :
    read s t (D l i.succ x) = I * v l s i * read s t x := by
  simp only [D, Fin.cases_succ, tangDer, twistDer_apply, read_twist, zero_mul, zero_add]

/-! ## From slots to spacetime -/

def phase (s : Slot) := mode (k l s) (b l s)

theorem phase_split {s : Slot} {p} (hp : p ∈ splits s) (X) :
    phase l s X = phase l p.1 X * phase l p.2 X := by
  unfold phase mode k b
  rw [total_split _ hp, total_split _ hp, add_dotProduct, Complex.ofReal_add,
    ← Complex.exp_add]
  congr 1
  ring

theorem phase_base (X) : phase l base X = 1 := by simp [phase, mode, k, b, total]

def actual (X : V 4) : J →+* Triple ℂ where
  toFun x := assemble fun s ↦ phase l s X * read s (r X) x
  map_zero' := triple_ext fun s ↦ by rw [project_zero, project_assemble, map_zero, mul_zero]
  map_add' x y := triple_ext fun s ↦ by rw [project_add]; simp [mul_add]
  map_one' := triple_ext fun s ↦ by by_cases h : s = base <;>
    simp [project_one, read_one, h, phase_base]
  map_mul' x y := triple_ext fun s ↦ by
    rw [project_assemble, project_mul, read_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [phase_split _ hp, project_assemble, project_assemble, mul_mul_mul_comm]

theorem project_actual (s : Slot) (X : V 4) (x : J) :
    project s (actual l X x) = phase l s X * read s (r X) x := project_assemble ..

def value (s : Slot) (X : V 4) : J →+ ℂ where
  toFun x := phase l s X * read s (r X) x
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

private theorem valueD (s : Slot) (X : V 4) (i : Fin 4) (x : J) :
    value l s X (D l i x) = Cal.D i (fun Y => value l s Y x) X := by
  let g (X : V 4) := I * (k l s ⬝ᵥ y X : ℝ) + b l s * Plane.s X
  have coe : Lin Complex.ofReal := ⟨Complex.ofReal_add, Complex.ofReal_mul⟩
  have linMul (z : ℂ) : Lin (fun w => z * w) := ⟨mul_add z, fun _ _ => mul_smul_comm ..⟩
  have hg : Lin g := ((linMul I).comp
    (coe.comp ((bil_dot.right _).comp lin_y))).add ((linMul _).comp lin_s)
  have hd := hg.clm.hasFDerivAt.cexp.mul
    ((d_read s (r X) x).hasFDerivAt.comp X lin_r.clm.hasFDerivAt)
  change HasFDerivAt (fun Y => value l s Y x) _ X at hd
  rw [Cal.D_real, hd.fderiv]
  change phase l s X * _ =
    phase l s X * (r (Pi.single i (1 : ℝ)) • deriv _ _) +
      read s (r X) x * (phase l s X * g (Pi.single i 1))
  cases i using Fin.cases with
  | zero =>
    have hy : y (Pi.single 0 1) = 0 := by ext; simp [y]
    rw [read_r]
    simp [g, Plane.s, r, hy]
    ring
  | succ i =>
    have hy : y (Pi.single i.succ 1) = Pi.single i 1 := by ext; simp [y, Pi.single_apply]
    rw [read_i]
    simp [g, Plane.s, r, hy, Ne.symm (Fin.succ_ne_zero i), v, vec]
    ring

/-! ## Scalars with only a base slot -/

/-- Scaling on all slots at a radius. -/
def Scale (t : ℝ) (x : J) (c : ℂ) :=
  ∀ s y, read s t (x * y) = c * read s t y

theorem Scale.mul {t x y c d} (hx : Scale t x c) (hy : Scale t y d) : Scale t (x * y) (c * d) :=
  fun s u => by rw [mul_assoc, hx, hy, mul_assoc]

theorem scale_rat (t : ℝ) (q : ℚ) : Scale t (algebraMap ℚ J q) (q : ℂ) := fun s u => by
  rw [← Algebra.smul_def, map_rat_smul (read s t), Rat.smul_def]

theorem scale_half (t) : Scale t EE.half (1 / 2) := by
  simpa [EE.half] using scale_rat t (1 / 2)

theorem scale_two (t) : Scale t 2 2 := by simpa [map_ofNat] using scale_rat t 2

theorem Scale.sq {t x c} (h : Scale t x c) : Scale t (x ^ 2) (c ^ 2) := by
  rw [pow_two, pow_two]; exact h.mul h

theorem splits_base_left (s r) : (base, r) ∈ splits s ↔ s = r := by
  slots s <;> slots r <;> decide

theorem scale_of_base {t x c}
    (h : ∀ s, read s t x = if s = base then c else 0) : Scale t x c := by
  intro s y
  rw [read_mul, Finset.sum_eq_single_of_mem (base, s) ((splits_base_left ..).mpr rfl)]
  · simp [h]
  rintro ⟨a, b⟩ hp hn
  have : a ≠ base := by
    rintro rfl
    exact hn (by rw [(splits_base_left ..).mp hp])
  simp [h, this]

private theorem value_mul (s : Slot) (X : V 4) {x c} (h : Scale (r X) x c) (y : J) :
    value l s X (x * y) = c * value l s X y := by
  change phase l s X * read s (r X) (x * y) = c * (_ * _)
  rw [h, mul_left_comm]

def z : J :=
  load (fun s t ↦ if s = base then (t : ℂ) else 0) fun s => by
    by_cases h : s = base <;> simp only [h, ↓reduceIte]
    · exact Complex.ofRealCLM.contDiff
    · exact contDiff_const

theorem read_z (s : Slot) (t : ℝ) : read s t z = if s = base then (t : ℂ) else 0 :=
  read_load ..

theorem scale_z (t : ℝ) : Scale t z t := scale_of_base (read_z · t)

theorem radial_z : OnRing.Block.RadialCoord (D l) z := by
  funext i
  change D l i z = _
  cases i using Fin.cases with
  | zero =>
    rw [Pi.single_eq_same]
    refine read_ext fun s t => ?_
    rw [read_r, read_one]
    by_cases h : s = base <;> simp [read_z, h, b, total]
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.deriv
  | succ i =>
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    refine read_ext fun s t => ?_
    rw [read_i, read_z]
    by_cases h : s = base <;> simp [h, v, k, total, vec]

private theorem dz_r (X : V 4) (i) : dz ℂ r X i = (if i = 0 then 1 else 0) := by
  calc
    _ = (r (Pi.single i (1 : ℝ)) : ℂ) := congrArg (fun f : V 4 →L[ℝ] ℂ => f (Pi.single i 1))
      ((Complex.ofRealCLM.comp lin_r.clm).fderiv (x := X))
    _ = _ := by simp [r, Pi.single_apply, eq_comm]; split <;> simp

private theorem scale_dz (X : V 4) (i) : Scale (r X) ((D l).ds z i) (dz ℂ r X i) := by
  rw [radial_z, dz_r, Pi.single_apply]
  split <;> intro s x <;> simp

private theorem scale_ddz (X : V 4) (i j) :
    Scale (r X) ((D l).dds z i j) (ddz ℂ r X i j) := by
  simp only [ddz, of_apply, dz_r, Cal.D_real, EE.CoordD.dds, EE.CoordD.dv]
  rw [radial_z, Pi.single_apply]
  split <;> intro s x <;> simp

def field (g : Collar.M4 J) (s : Slot) : Field4 :=
  fun X => g.map (value l s X)

private theorem wjet_value (g : Collar.M4 J) (s : Slot) (X : V 4) :
    Raw.mapJet (value l s X) (OnRing.wjet (D l) z g) = wjet r (field l g s) X := by
  have hz := scale_z (r X)
  have h := scale_dz l X
  have h2 := scale_two (r X)
  have h6 : Scale (r X) 6 6 := by simpa [map_ofNat] using scale_rat (r X) 6
  refine Prod.ext rfl (Prod.ext (funext fun i => Matrix.ext fun a b => ?_)
    (funext fun i => funext fun j => Matrix.ext fun a b => ?_))
  all_goals simp only [Raw.mapJet, OnRing.wjet, OnRing.jet, wjet, Raw.weight, map_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub]
  · rw [value_mul _ _ _ hz, value_mul _ _ _ (h2.mul (h i))]
    rw [EE.CoordD.dm, map_apply, valueD]
    rfl
  · rw [value_mul _ _ _ hz.sq, value_mul _ _ _ (h2.mul hz),
      value_mul _ _ _ ((h6.mul (h i)).mul (h j)), map_add, map_add,
      value_mul _ _ _ (scale_ddz l X i j), value_mul _ _ _ (h j), value_mul _ _ _ (h i)]
    simp only [EE.CoordD.ddm, EE.CoordD.dm, map_apply, valueD]
    rfl

/-! ## Coefficient extraction -/

/-- Mixed equations on a family of spacetime fields indexed by slots. -/
def mixed (f : Slot → Field4) : Slot → Field4
| .base => N r (f base)
| .one i => dN r (f base) (f (one i))
| .two i => p2N r (f base) (f (one (left i))) (f (one (right i))) (f (two i))
| .all => fun X =>
  p3N r (f base) (f (one .a)) (f (one .b)) (f (one .c))
    (f (two .a)) (f (two .b)) (f (two .c)) X + dN r (f base) (f .all) X

section

private def third (f : Slot → Field4) (X : V 4) : Raw.State (Fin 4) (Triple ℂ) :=
  let j s := wjet r (f s) X
  Raw.tangent (Raw.tangent (Raw.tangent (data r 0 (f base) X) (j (one .a)))
    (Raw.duoJ (j (one .b)) (j (two .c))))
    (Raw.duoJ (Raw.duoJ (j (one .c)) (j (two .b))) (Raw.duoJ (j (two .a)) (j .all)))

private theorem sound_third {f : Slot → Field4} {X}
    (hg : EE.IsMetric (f base X)) (hs : ∀ s, (f s X).IsSymm) :
    Raw.Sound (third f X) :=
  (((sound_data r 0 hg).dual (hs _)).dual (EE.duoM_isSymm (hs _) (hs _))).dual
    (EE.duoM_isSymm (EE.duoM_isSymm (hs _) (hs _)) (EE.duoM_isSymm (hs _) (hs _)))

private theorem mixed_pack (f : Slot → Field4) (X) :
    Raw.N (third f X) = of fun i j => assemble fun s => mixed f s X i j :=
  let w s := wjet r (f s) X
  Raw.T_third .ric (data r 0 (f base) X)
    (w (one .a)) (w (one .b)) (w (one .c))
    (w (two .a)) (w (two .b)) (w (two .c)) (w .all)

private def group (j : Slot → Raw.MJ (Fin 4) ℂ) : Raw.MJ (Fin 4) (Triple ℂ) :=
  Raw.duoJ
    (Raw.duoJ (Raw.duoJ (j base) (j (one .a))) (Raw.duoJ (j (one .b)) (j (two .c))))
    (Raw.duoJ (Raw.duoJ (j (one .c)) (j (two .b))) (Raw.duoJ (j (two .a)) (j .all)))

variable (g : Collar.M4 J) (X : V 4)

private theorem group_value (j : Raw.MJ (Fin 4) J) :
    group (fun s => Raw.mapJet (value l s X) j) = Raw.mapJet (actual l X) j := rfl

private theorem jet_third :
    (third (field l g) X).1 = Raw.mapJet (actual l X) (OnRing.wjet (D l) z g) :=
  (congrArg group (funext fun s => (wjet_value l g s X).symm)).trans (group_value ..)

private theorem raw_congr {u v : Raw.State (Fin 4) (Triple ℂ)}
    (h : u.1 = v.1) (k : u.2.1 = v.2.1) : Raw.N u = Raw.N v := by
  simp only [Raw.N, Raw.T, h, k]

variable {g}

private theorem n_pack (hg : EE.IsMetric g)
    (hb : EE.IsMetric (field l g base X)) :
    (OnRing.N (D l) z g).map (actual l X) =
      (of fun i j => assemble fun s => mixed (field l g) s X i j) := by
  refine (Raw.map_T (actual l X) .ric (OnRing.data (D l) z 0 g)).trans
    ((raw_congr (jet_third l g X).symm ?_).trans (mixed_pack ..))
  rw [(sound_third hb (fun _ => hg.isSymm.map _)).inv, jet_third]
  exact (Matrix.inv_eq_right_inv (show
    (actual l X).mapMatrix g * (actual l X).mapMatrix g⁻¹ = 1 from by
      rw [← map_mul, g.mul_nonsing_inv hg.isUnit_det, map_one])).symm

/-- Thus we can compute the mixed Ricci equations in this formal differential algebra. -/
theorem extract (hg : EE.IsMetric g) {f : Slot → Field4}
    (hf : field l g = f) (hb : EE.IsMetric (f base X)) (s : Slot) :
    mixed f s X = phase l s X • (OnRing.N (D l) z g).map (read s (r X)) := by
  subst f
  ext i j : 1
  have h := congrArg (fun A => project s (A i j)) (n_pack l X hg hb)
  rw [map_apply, of_apply, project_actual, project_assemble] at h
  exact h.symm

end

/-! ## Reading matrix slots and splitting products -/

section

variable {n : ℕ} (s : Slot) (t : ℝ)

def readM : Matrix (Fin n) (Fin n) J →+ CM n where
  toFun A := A.map (read s t)
  map_zero' := Matrix.ext fun _ _ => map_zero (read s t)
  map_add' _ _ := Matrix.ext fun _ _ => map_add (read s t) _ _

theorem readM_apply (A : Matrix (Fin n) (Fin n) J) (i j) :
    readM s t A i j = read s t (A i j) := rfl

theorem readM_scale {x c} (h : Scale t x c) (A : Matrix (Fin n) (Fin n) J) :
    readM s t (x • A) = c • readM s t A := Matrix.ext fun _ _ => h ..

theorem readM_smul (x : J) (A : Matrix (Fin n) (Fin n) J) :
    readM s t (x • A) = ∑ p ∈ splits s, read p.1 t x • readM p.2 t A := by
  ext i j
  rw [readM_apply, Matrix.smul_apply, smul_eq_mul, read_mul, Matrix.sum_apply]
  rfl

theorem readM_mul (A B : Matrix (Fin n) (Fin n) J) :
    readM s t (A * B) = ∑ p ∈ splits s, readM p.1 t A * readM p.2 t B := by
  ext i j
  simp only [Matrix.sum_apply, mul_apply, readM_apply, map_sum, read_mul]
  exact Finset.sum_comm

theorem read_trace (A : Matrix (Fin n) (Fin n) J) :
    read s t A.trace = (readM s t A).trace := map_sum (read s t) _ _

theorem sum_anchor {V : Type} [AddCommMonoid V]
    (f : Slot × Slot → V) (h : f (base, s) = 0) :
    ∑ p ∈ splits s, f p = f (s, base) + ∑ p ∈ proper s, (f p + f p.swap) := by
  by_cases hs : s = base
  · simp [hs, splits_base, proper]
  · rw [sum_splits hs, h, zero_add]

theorem sum_cross {V : Type} [AddCommMonoid V]
    (f : Slot × Slot → V) (h : f (base, s) = 0) (h' : f (s, base) = 0) :
    ∑ p ∈ splits s, f p = ∑ p ∈ proper s, (f p + f p.swap) := by
  rw [sum_anchor s f h, h', zero_add]

end

/-! ## Ricci blocks

`Stage`: radial-gauge data around the flat metric.
Use the quadratic form of the equations (see `OnRing.Block`).
We derive a linear term plus splits for each equation, in terms of
the auxiliary data in `frame` (including tangential Christoffels).
-/

open Collar Formula
open WAction.OnRing.Block

structure Stage where
  legs : Bundle
  γ : M3 J
  h : M3 J
  metric : EE.IsMetric γ
  bg (t) : readM base t γ = ceta3
  h₀ (t) : readM base t h = 0
  rate : prime (D legs) γ = z • h

namespace Stage

variable (a : Stage)

def d := a.γ⁻¹ * a.h
def trace (s : Mode.Slot) (t : ℝ) := read s t a.d.trace

def connection := (subD (D a.legs)).christ a.γ

variable (s : Mode.Slot) (t : ℝ)

def row (i : Fin 3) : M3 J := of fun j k => a.connection k j i

/-- Coefficients at a radius and slot, including auxiliary fields.
Second fundamental form data L lowered with *flat* metric; ch is
Christoffel (last index lowered with *flat* metric) divided by i. -/
def frame : Formula.Slot where
  G := readM s t a.γ
  H := readM s t a.h
  L := ceta3 * readM s t a.d
  T := a.trace s t / 2
  ch i := (-I) • (readM s t (a.row i) * ceta3)

theorem row_read (i) :
    readM s t (a.row i) = I • ((a.frame s t).ch i * ceta3) := by
  simp only [frame, smul_mul_assoc, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    Matrix.mul_assoc, ceta3_mul_self, mul_one]

theorem read_connection (i j k) :
    read s t (a.connection k j i) = I * ((a.frame s t).ch i * ceta3) j k :=
  congrFun₂ (a.row_read s t i) j k

theorem d_read : readM s t a.d = ceta3 * (a.frame s t).L := by
  simp only [frame, ← Matrix.mul_assoc, ceta3_mul_self, one_mul]

theorem tr_L : tr (a.frame s t).L = 2 * (a.frame s t).T := by
  rw [tr, ← d_read, ← read_trace]
  simp only [frame, trace]
  ring

private theorem L_split :
    (a.frame s t).H = ∑ p ∈ splits s, mm (a.frame p.1 t).G (a.frame p.2 t).L := by
  have : a.γ * a.d = a.h := by
    rw [d, ← Matrix.mul_assoc, a.γ.mul_nonsing_inv a.metric.isUnit_det, one_mul]
  change readM s t a.h = _
  rw [← this, readM_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [mm, Matrix.mul_assoc, d_read]; rfl

theorem G_base : (a.frame base t).G = ceta3 := a.bg t

theorem H_base : (a.frame base t).H = 0 := a.h₀ t

theorem L_base : (a.frame base t).L = 0 := by
  have e := a.L_split base t
  rw [splits_base, Finset.sum_singleton, G_base, mm, ceta3_mul_self,
    one_mul, H_base] at e
  exact e.symm

theorem T_base : (a.frame base t).T = 0 := by
  have e := a.tr_L base t
  rw [L_base, tr_zero, eq_comm, mul_eq_zero] at e
  exact e.resolve_left (by norm_num)

theorem L_rec :
    (a.frame s t).L = (a.frame s t).H - ∑ p ∈ proper s,
      (mm (a.frame p.1 t).G (a.frame p.2 t).L + mm (a.frame p.2 t).G (a.frame p.1 t).L) := by
  by_cases hs : s = base
  · simp [hs, proper, L_base, H_base]
  rw [L_split, sum_splits hs, L_base, bi_mm.zero, add_zero, G_base, mm,
    ceta3_mul_self, one_mul]
  simp only [Prod.fst_swap, Prod.snd_swap, add_sub_cancel_right]

private theorem conn_symm (i j k) : a.connection i j k = a.connection i k j :=
  by
    unfold connection EE.CoordD.christ
    exact EE.christ_symm _ (dg := (subD (D a.legs)).dm a.γ) (fun _ => a.metric.isSymm.map _) ..

private theorem lower_eq (i j k) :
    (a.row i * a.γ) j k =
    EE.christLow ((subD (D a.legs)).dm a.γ) k i j := by
  let w : M3 J := of fun j k => EE.christLow ((subD (D a.legs)).dm a.γ) k i j
  have e : a.row i = w * a.γ⁻¹ := by
    ext j k : 1
    rw [row, of_apply, conn_symm, connection, EE.CoordD.christ, EE.christ_eq, mul_apply]
    exact Finset.sum_congr rfl fun b _ => by
      rw [a.metric.inv_isSymm.apply b k]
      exact mul_comm ..
  rw [e, Matrix.mul_assoc, a.γ.nonsing_inv_mul a.metric.isUnit_det, mul_one]; rfl

private theorem lower_read (i) :
    readM s t (a.row i * a.γ) = I • (conn (v a.legs s) (a.frame s t).G i) := by
  ext j k
  rw [readM_apply, lower_eq, EE.christLow, scale_half t]
  simp only [map_sub, map_add, EE.CoordD.dm, map_apply, subD, read_i,
    Matrix.smul_apply, conn, of_apply, frame, readM_apply, smul_eq_mul]
  karith

private theorem ch_split :
    conn (v a.legs s) (a.frame s t).G =
      ∑ p ∈ splits s, cross (a.frame p.1 t).ch (a.frame p.2 t).G := by
  funext i
  apply smul_right_injective _ Complex.I_ne_zero
  dsimp only
  rw [← lower_read, readM_mul, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [row_read, smul_mul_assoc]; rfl

private theorem cross_eta (C : Con) : cross C ceta3 = C := by
  funext i
  rw [cross, mm, Matrix.mul_assoc, ceta3_mul_self, mul_one]

theorem v_base : v a.legs base = 0 := lin_vec.map_zero

theorem ch_base : (a.frame base t).ch = 0 := by
  have e := a.ch_split base t
  simp only [splits_base, Finset.sum_singleton, G_base, cross_eta, v_base, bi_conn.zero_left] at e
  exact e.symm

theorem ch_rec :
    (a.frame s t).ch =
      conn (v a.legs s) (a.frame s t).G - ∑ p ∈ proper s,
        (cross (a.frame p.1 t).ch (a.frame p.2 t).G +
          cross (a.frame p.2 t).ch (a.frame p.1 t).G) := by
  rw [ch_split, sum_anchor, G_base, cross_eta]
  · simp only [Prod.fst_swap, Prod.snd_swap, add_sub_cancel_right]
  · rw [ch_base, bi_cross.zero_left]

/-! ### Tangential Ricci -/

def ric := (subD (D a.legs)).ricci a.γ

local macro "tensor3" " [" ts:SmoothBranching.TensorLinear.triggerRule,* "]" : tactic =>
  `(tactic| tensor_linear unfolding [ap, tr, dot, Matrix.trace, Matrix.diag,
    Formula.div, quad, flux] [$ts,*])

private theorem div_identity (w : CV 3) (c : Con) (i j) :
    ∑ k,
      (I * w k * (I * (c i * ceta3) j k) - I * w j * (I * (c i * ceta3) k k)) =
    Formula.div w c i j := by
  tensor3 [Complex.I_mul_I]

private theorem quad_identity (c d : Con) (i j) :
    ∑ k, ∑ l,
      (I * (c l * ceta3) k k * (I * (d i * ceta3) j l) -
        I * (c j * ceta3) l k * (I * (d i * ceta3) k l)) =
    quad c d i j := by
  tensor3 [Complex.I_mul_I]

private theorem ric_read :
    readM s t a.ric = Formula.div (v a.legs s) (a.frame s t).ch +
      ∑ p ∈ splits s, quad (a.frame p.1 t).ch (a.frame p.2 t).ch := by
  ext i j
  rw [readM_apply, ric, OnRing.ricci_eq _ a.metric.isUnit_det,
    OnRing.ricciConn, of_apply, ← connection]
  simp only [map_sum, map_add, map_sub, subD, read_i,
    Finset.sum_add_distrib, Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · simp only [read_connection, div_identity]
  · simp only [read_mul, ← Finset.sum_sub_distrib]
    simp_rw [← quad_identity]
    rw [Finset.sum_comm (s := splits s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm (s := splits s)]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
    rw [conn_symm _ k j m]
    simp only [read_connection]

private theorem div_sum (w : CV 3) {α : Type} (u : Finset α) (f : α → Con) :
    Formula.div w (∑ p ∈ u, f p) = ∑ p ∈ u, Formula.div w (f p) :=
  map_sum (bi_div.linear w) f u

theorem ric_step :
    readM s t a.ric = Formula.div (v a.legs s) (conn (v a.legs s) (a.frame s t).G) +
      ∑ p ∈ proper s, step (v a.legs s)
        (a.frame p.1 t).G (a.frame p.1 t).ch (a.frame p.2 t).G (a.frame p.2 t).ch := by
  rw [ric_read, sum_cross, a.ch_rec s, bi_div.sub, div_sum]
  · simp only [step, Finset.sum_sub_distrib, Prod.fst_swap, Prod.snd_swap]
    rw [sub_add_eq_add_sub, add_sub_assoc]
  · rw [ch_base, bi_quad.zero_left]
  · rw [ch_base, bi_quad.zero]

/-! ### Mixed equation -/

private theorem flux_identity (c : Con) (A : CM 3) (i) :
    ∑ k, ∑ l,
      (I * (c l * ceta3) k k * (ceta3 * A) l i -
        I * (c i * ceta3) l k * (ceta3 * A) l k) =
    I * flux c A i := by
  tensor3 [ceta3_transpose]

private theorem ap_identity (w : CV 3) (A : CM 3) (i) :
    ∑ k, I * w k * (ceta3 * A) k i = I * ap Aᵀ w i := by
  tensor3 [ceta3_transpose]

private theorem divMix_read (i) :
    read s t (OnRing.divMix (subD (D a.legs)) a.connection a.d i) =
      I * ap (a.frame s t).Lᵀ (v a.legs s) i +
        ∑ p ∈ splits s, I * flux (a.frame p.1 t).ch (a.frame p.2 t).L i := by
  have rd (s : Mode.Slot) (i j) : read s t (a.d i j) = (ceta3 * (a.frame s t).L) i j :=
    congrFun₂ (a.d_read s t) i j
  simp only [OnRing.divMix, map_sum, map_add, map_sub, subD, read_i, Finset.sum_add_distrib]
  congr 1
  · simp only [rd, ap_identity]
  · simp only [read_mul, ← Finset.sum_sub_distrib]
    simp_rw [← flux_identity]
    rw [Finset.sum_comm (s := splits s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm (s := splits s)]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
    rw [conn_symm _ k i m]
    simp only [read_connection, rd]

theorem flux_zero_left (A) : flux 0 A = 0 := by tensor3 []

theorem flux_zero (c) : flux c 0 = 0 := by tensor3 []

/-! ### Compact Ricci -/

def residual : CM 4 :=
  readM s t (OnRing.N (D a.legs) z (border a.γ))

/-- Shape data mixed constraint on this slot (div minus grad-trace). -/
def impulse : CV 3 :=
  moment (v a.legs s) (a.frame s t) +
    ∑ p ∈ proper s,
      (flux (a.frame p.1 t).ch (a.frame p.2 t).L +
        flux (a.frame p.2 t).ch (a.frame p.1 t).L)

theorem trace_read :
    read s t a.d.trace = 2 * (a.frame s t).T := by
  simp only [frame, trace]
  ring

theorem mixed_eq [EE.Theory] (i : Fin 3) :
    a.residual s t 0 i.succ =
      (t : ℂ) ^ 2 * (1 / 2 * (t : ℂ) * (I * a.impulse s t i)) := by
  rw [residual, readM_apply, quad_yi _ a.metric (radial_z _) a.rate (show _ = a.d from rfl),
    (scale_z t).sq, (scale_half t).mul (scale_z t), map_sub, ← connection, divMix_read, read_i,
    trace_read, sum_cross]
  · simp only [impulse, moment, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Prod.fst_swap, Prod.snd_swap,
      ← mul_add, ← Finset.mul_sum]
    karith
  · rw [ch_base, flux_zero_left, Pi.zero_apply, mul_zero]
  · rw [L_base, flux_zero, Pi.zero_apply, mul_zero]

def w (t : ℝ) : ℂ := I * t

theorem w_sq (t : ℝ) : w t ^ 2 = -(t : ℂ) ^ 2 := by
  rw [w, mul_pow, Complex.I_sq, neg_one_mul]

def drift : ℂ :=
  -(1 / 2 * (t : ℂ)) * read s t (D a.legs 0 a.d.trace)

def normalEq : ℂ :=
  a.drift s t + w t ^ 2 / 4 * ∑ p ∈ proper s,
    (dot (a.frame p.1 t).L (a.frame p.2 t).L + dot (a.frame p.2 t).L (a.frame p.1 t).L)

theorem normal_eq [EE.Theory] : a.residual s t 0 0 = (t : ℂ) ^ 2 * a.normalEq s t := by
  have hs := (scale_half t).mul (scale_z t)
  have dd : read s t (a.d * a.d).trace =
      ∑ p ∈ splits s, dot (a.frame p.1 t).L (a.frame p.2 t).L := by
    rw [read_trace, readM_mul, Matrix.trace_sum]
    simp only [d_read, dot, tr, Matrix.mul_assoc]
  rw [residual, readM_apply, quad_yy _ a.metric (radial_z _) a.rate (show _ = a.d from rfl),
    (scale_z t).sq, map_sub, neg_mul (EE.half * z), map_neg, hs, hs.sq, dd, sum_cross]
  · simp only [Prod.fst_swap, Prod.snd_swap, normalEq, drift, w_sq]
    karith
  · rw [L_base, bi_dot.zero_left]
  · rw [L_base, bi_dot.zero]

/-- Part H - r H'. -/
def bend : CM 3 :=
  readM s t (a.h - z • prime (D a.legs) a.h)

/-- Tangential equation at a slot via the frames. -/
def tangent : CM 3 :=
  principalPart (v a.legs s) (a.frame s t) (a.bend s t) +
    ∑ p ∈ proper s, source (w t) (v a.legs s) (a.frame p.1 t) (a.frame p.2 t)

private def tilt (t : ℝ) (f g : Formula.Slot) :=
  (2 * (1 / 2 * (t : ℂ)) ^ 2) • mm f.H g.L +
    (2 * f.T) • ((1 / 2 : ℂ) • g.G - (1 / 2 * (t : ℂ)) ^ 2 • g.H)

private theorem join (x : CV 3) (f g : Formula.Slot) :
    step x f.G f.ch g.G g.ch + (tilt t f g + tilt t g f) = source (w t) x f g := by
  rw [tilt, tilt, source, w_sq]
  kmodule ℂ

private theorem tilt_read :
    readM s t ((2 * (EE.half * z) ^ 2) • (a.h * a.d) +
        a.d.trace • ((EE.half : J) • a.γ - (EE.half * z) ^ 2 • a.h)) =
      (a.frame s t).T • ceta3 +
      ∑ p ∈ proper s, (tilt t (a.frame p.1 t) (a.frame p.2 t) +
        tilt t (a.frame p.2 t) (a.frame p.1 t)) := by
  have h := ((scale_half t).mul (scale_z t)).sq
  refine Eq.trans (b := ∑ p ∈ splits s, tilt t (a.frame p.1 t) (a.frame p.2 t)) ?_ ?_
  · rw [map_add, readM_scale s t ((scale_two t).mul h), readM_mul, readM_smul,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [d_read, trace_read, map_sub, readM_scale _ _ (scale_half t), readM_scale _ _ h,
      ← Matrix.mul_assoc]
    rfl
  · rw [sum_anchor]
    · congr 1
      rw [tilt, G_base, H_base, L_base, bi_mm.zero]
      kmodule ℂ
    · rw [tilt, H_base, T_base, bi_mm.zero_left, smul_zero, zero_add, mul_zero, zero_smul]

theorem tangent_eq [EE.Theory] :
    (a.residual s t).submatrix Fin.succ Fin.succ = (t : ℂ) ^ 2 • a.tangent s t := by
  change readM s t ((OnRing.N _ _ _).submatrix _ _) = _
  rw [quad_ij _ a.metric (radial_z _) a.rate (show _ = a.d from rfl),
    readM_scale s t (scale_z t).sq, ← ric, add_assoc _ (_ • (a.h * a.d)) _,
    map_add, tilt_read, map_add, ric_step, readM_scale _ _ (scale_half t), ← bend,
    tangent, principalPart]
  simp_rw [← join, Finset.sum_add_distrib]
  congr 1
  abel

variable [EE.Theory]

private theorem residual_symm : (a.residual s t).IsSymm := by
  have hm := border_metric a.metric
  have hr : ((D a.legs).ricci (border a.γ)).IsSymm :=
    (OnRing.metricJet (D a.legs) _ hm).toIsSymmJet.ricci_isSymm hm.inv_isSymm
  refine Matrix.IsSymm.map ?_ (read s t)
  rw [OnRing.Block.N_eq _ a.metric (radial_z _)]
  refine ((hr.smul _).add (Matrix.IsSymm.smul ?_ _)).add (hm.isSymm.smul _)
  rw [Matrix.IsSymm, block_transpose, (K_symm _ a.metric).eq]

theorem residual_zero (hn : a.normalEq s t = 0) (hi : a.impulse s t = 0)
    (ht : a.tangent s t = 0) :
    a.residual s t = 0 := by
  have h (j : Fin 3) : a.residual s t 0 j.succ = 0 := by rw [mixed_eq, hi]; simp
  have he := a.tangent_eq s t
  rw [ht, smul_zero] at he
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [normal_eq, hn, mul_zero]; rfl
  · exact h _
  · exact ((a.residual_symm s t).apply _ _).trans (h _)
  · exact congrFun₂ he _ _

end Stage

/-! ## Loading profiles -/

private theorem nil_head {x : J} (hx : ∀ t, read base t x = 0) :
    (x * x) * (x * x) = 0 := by
  refine read_ext fun s t => ?_
  have h (i) : read (one i) t (x * x) = 0 := by
    rw [read_mul, sum_splits (by simp)]
    simp [proper, hx]
  have h' : read base t (x * x) = 0 := by simp [read_mul, splits_base, hx]
  rw [read_mul, map_zero, sum_cross]
  · cases s <;> simp [proper, h]
  · simp [h']
  · simp [h']

private theorem unit_head {x : J} (hx : ∀ t, read base t x = 1) : IsUnit x := by
  have h : ∀ t, read base t (1 - x) = 0 := by simp [read_one, hx]
  apply isUnit_of_mul_isUnit_left (y := (1 + (1 - x)) * (1 + (1 - x) ^ 2))
  have e : x * ((1 + (1 - x)) * (1 + (1 - x) ^ 2)) = 1 := by
    linear_combination - nil_head h
  rw [e]; exact isUnit_one

def baseHom (t : ℝ) : J →+* ℂ where
  toFun := read base t
  map_add' := map_add _
  map_zero' := map_zero ..
  map_mul' x y := by simpa only [splits_base, Finset.sum_singleton] using read_mul base t x y
  map_one' := by simpa using read_one base t

theorem metric_of_base {γ : M3 J} (hs : ∀ s t, (readM s t γ).IsSymm)
    (hb : ∀ t, readM base t γ = ceta3) : EE.IsMetric γ where
  isSymm := Matrix.IsSymm.ext fun i j => read_ext fun s t => (hs s t).apply ..
  isUnit_det := by
    apply isUnit_of_mul_isUnit_left (y := γ.det)
    apply unit_head
    intro t
    have hh : (baseHom t).mapMatrix γ = ceta3 := hb t
    change baseHom t (γ.det * γ.det) = 1
    rw [map_mul, RingHom.map_det, hh, ← Matrix.det_mul, ceta3_mul_self, det_one]

def entry (i j : Fin 3) : CM 3 →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

def loadM (f : Mode.Slot → ℝ → CM 3) (hs : ∀ s, ContDiff ℝ ∞ (f s)) : M3 J :=
  of fun i j => load (fun s t => f s t i j) fun s => (entry i j).contDiff.comp (hs s)

theorem readM_load (f : Mode.Slot → ℝ → CM 3) (hs) (s t) :
    readM s t (loadM f hs) = f s t := by
  ext i j
  erw [readM_apply, loadM, of_apply, read_load]

theorem readM_ext {γ₁ γ₂ : M3 J}
    (h : ∀ s t, readM s t γ₁ = readM s t γ₂) : γ₁ = γ₂ :=
  Matrix.ext fun i j => read_ext fun s t => congrFun₂ (h s t) i j

theorem readM_prime {s : Mode.Slot} {t : ℝ} {γ : M3 J} {B : CM 3}
    (h : HasDerivAt (fun u => readM s u γ) B t) :
    readM s t (prime (D l) γ) = B + (I * b l s) • readM s t γ := by
  ext i j
  have hd : HasDerivAt (fun u => read s u (γ i j)) (B i j) t :=
    (entry i j).hasFDerivAt.comp_hasDerivAt t h
  rw [readM_apply, prime, map_apply, read_r, hd.deriv]
  rfl

/-! ## Reading spacetime fields -/

theorem border_eta : border ceta3 = eta := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem eta_metric : EE.IsMetric eta :=
  border_eta ▸ border_metric (γ := ceta3)
    ⟨ceta3_transpose, isUnit_det_of_right_inverse ceta3_mul_self⟩

namespace Stage

variable (a : Stage)

theorem read_border (s t) :
    readM s t (border a.γ) =
      block (if s = base then 1 else 0) 0 0 (a.frame s t).G := by
  ext i j
  rw [readM_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, block_succ, put_succ, read_one]
  rfl

theorem field_border (s X) :
    field a.legs (border a.γ) s X =
      if s = base then eta else
      phase a.legs s X • embed (a.frame s (r X)).G := by
  change phase a.legs s X • readM s (r X) (border a.γ) = _
  rw [a.read_border]
  split
  · subst s
    rw [phase_base, G_base, one_smul]
    exact border_eta
  · congr 1
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [embed, block_succ, put_succ]

theorem mixed_border {f : Mode.Slot → Field4}
    (hf : field a.legs (border a.γ) = f) (s X) :
    mixed f s X = phase a.legs s X • a.residual s (r X) :=
  extract a.legs X (border_metric a.metric) hf
    (by rw [← hf, field_border, ite_eq_left rfl]; exact eta_metric) s

/-! ## Residual on the base slot -/

variable (s : Mode.Slot) (t : ℝ)

theorem drift_zero (h : ∀ t, (a.frame s t).T = 0) : a.drift s t = 0 := by
  simp [drift, read_r, trace_read, h]

theorem bend_eq {B : CM 3}
    (h : HasDerivAt (fun u => (a.frame s u).H) B t) :
    a.bend s t =
      (a.frame s t).H - (t : ℂ) • (B + (I * b a.legs s) • (a.frame s t).H) := by
  rw [bend, map_sub, readM_scale _ _ (scale_z t),
    readM_prime _ (γ := a.h) h]
  rfl

theorem bend_zero (h : ∀ t, (a.frame s t).H = 0) : a.bend s t = 0 := by
  rw [bend_eq (B := 0)]
  · simp [h]
  · simp only [h]; exact hasDerivAt_const ..

theorem residual_base [EE.Theory] : a.residual base t = 0 := by
  apply residual_zero
  · simp [normalEq, proper, a.drift_zero base t a.T_base]
  · simp [impulse, proper, moment, T_base, v_base, bi_ap.zero]
  · simp [tangent, proper, principalPart, a.bend_zero base t a.H_base, T_base,
      v_base, bi_div.zero_left]

end Stage

end

/-!
# Verification of the metric tree formulas

For the ADS tree calculation, direct metric route.
Here we assemble the solutions of the pair equations and the density
calculation, yielding the algebra results `AlgAPI`.

* Build a formal metric with the three tangential waves and their pair
  profiles in the triple-dual algebra of Mode.
* Check the radial identities. The Einstein equations in slots of
  degrees 1 and 2 reduce to Formula. For the cubic source we only need
  the tangential block, modulo pure trace (against TT test).
* Convert Ricci slots back to spacetime, compact density formulation.
  This uses lower slots vanishing.
-/

open Ext WAction Collar Formula
open WAction.OnRing.Block
open Complex (I)
open Mode.Slot Formula.Slot WAction.Slot
open Stage (w)

abbrev Valid (l : Bundle) := ∀ i, GoodLeg (l i)

abbrev Fits (l : Bundle) (i : Idx) := Compatible (l (left i)) (l (right i))

section

variable (l : Bundle)

def G (s : Slot) (t : ℝ) : CM 3 :=
  match s with
  | .base => ceta3
  | .one i => Gsingle (l i) (w t)
  | .two i => Gpair (l (left i)) (l (right i)) (w t)
  | .all => 0

def H (s : Slot) (t : ℝ) : CM 3 :=
  match s with
  | .one i => Hsingle (l i)
  | .two i => Hpair (l (left i)) (l (right i)) (w t)
  | _ => 0

private theorem smooth_w : ContDiff ℝ ∞ w :=
  contDiff_const.mul Complex.ofRealCLM.contDiff

private theorem smooth_f (v : ℂ) : ContDiff ℝ ∞ (fun t => f v (w t)) :=
  contDiff_const.sub (contDiff_const.mul smooth_w)

theorem smooth_G (s : Slot) : ContDiff ℝ ∞ (G l s) := by
  cases s with
  | base | all => exact contDiff_const
  | one i => exact (smooth_f _).smul contDiff_const
  | two i =>
    exact ((smooth_f _).smul contDiff_const).add ((smooth_w.pow 2).smul contDiff_const)

theorem smooth_H (s : Slot) : ContDiff ℝ ∞ (H l s) := by
  cases s with
  | two i => exact contDiff_const.add (smooth_w.smul contDiff_const)
  | _ => exact contDiff_const

private theorem deriv_w (t) : HasDerivAt w I t := by
  simpa using! ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul I)

private theorem deriv_f (v t) : HasDerivAt (fun t => f v (w t)) (-(v * I)) t :=
  ((deriv_w t).const_mul v).const_sub 1

theorem b_one (i) : b l (one i) = (l i).b := rfl

theorem b_two (i) : b l (two i) = Formula.b (l (left i)) (l (right i)) := rfl

theorem v_one (i) : v l (one i) = Formula.k (l i) := rfl

theorem v_two (i) : v l (two i) = p (l (left i)) (l (right i)) :=
  (p_vec ..).symm

private theorem t_of_w (t : ℝ) : (t : ℂ) = -(I * w t) := by
  rw [w, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

theorem deriv_G (s : Slot) (t : ℝ) :
    HasDerivAt (G l s) ((t : ℂ) • H l s t - (I * b l s) • G l s t) t := by
  cases s with
  | base =>
    simpa [G, H, b, total] using! hasDerivAt_const t ceta3
  | all =>
    simpa [G, H] using! hasDerivAt_const t (0 : CM 3)
  | one i =>
    refine ((deriv_f (l i).b t).smul_const (l i).A).congr_deriv ?_
    rw [G, H, b_one, Gsingle, Hsingle, f, t_of_w]
    kmodule ℂ
  | two i =>
    let a := l (left i)
    let d := l (right i)
    refine (((deriv_f (Formula.b a d) t).smul_const (U a d)).add
      (((deriv_w t).fun_pow 2).smul_const (W a d))).congr_deriv ?_
    dsimp only [a, d]
    rw [G, H, b_two, Gpair, Hpair, f, H₀, H₁, t_of_w]
    norm_num
    kmodule ℂ

def fields : Slot → Field4
| .base => bg
| .one i => wave (l i)
| .two i => channel couple (l (left i)) (l (right i))
| .all => 0

end

section

variable {l : Bundle} (hl : Valid l)

include hl in
theorem symm_G (s t) : (G l s t).IsSymm := by
  cases s with
  | base => exact ceta3_transpose
  | one i => exact ((hl i).tt.symm).smul _
  | two i =>
    exact ((symm_U (hl (left i)) (hl (right i))).smul _).add
      ((symm_W (hl (left i)) (hl (right i))).smul _)
  | all => exact Matrix.isSymm_zero

def stage (hl : Valid l) : Stage where
  legs := l
  γ := loadM (G l) (smooth_G l)
  h := loadM (H l) (smooth_H l)
  metric := metric_of_base
    (fun _ _ => by rw [readM_load]; exact symm_G hl ..)
    (fun _ => readM_load ..)
  bg _ := readM_load ..
  h₀ _ := readM_load ..
  rate := by
    refine readM_ext fun s t => ?_
    rw [readM_prime, readM_scale _ _ (scale_z t), readM_load, readM_load]
    · exact sub_add_cancel ..
    · simp_rw [readM_load]
      exact deriv_G ..

theorem stage_legs : (stage hl).legs = l := rfl

theorem frame_G (s t) : ((stage hl).frame s t).G = G l s t :=
  readM_load _ (smooth_G l) ..

theorem frame_H (s t) : ((stage hl).frame s t).H = H l s t :=
  readM_load _ (smooth_H l) ..

theorem field_stage :
    field (stage hl).legs (border (stage hl).γ) = fields l := by
  funext s X
  rw [(stage hl).field_border, frame_G]
  cases s <;> simp only [fields, G, ↓reduceIte, reduceCtorEq]
  · rfl
  · rw [Gsingle, embed_smul, smul_smul]
    rfl
  · rfl
  · rw [lin_embed.map_zero, smul_zero]; rfl

include hl in
theorem field_symm (s X) : (fields l s X).IsSymm := by
  rw [← field_stage hl]
  exact (border_metric (stage hl).metric).isSymm.map _

theorem extract_slot (s X) :
    mixed (fields l) s X = phase l s X • (stage hl).residual s (r X) :=
  (stage hl).mixed_border (field_stage hl) s X

/-! ## Single -/

theorem frame_one (i : Idx) (t) :
    (stage hl).frame (one i) t = single (l i) (w t) := by
  have hL : ((stage hl).frame (one i) t).L = Hsingle (l i) := by
    rw [Stage.L_rec, proper, Finset.sum_empty, sub_zero, frame_H]
    rfl
  refine Formula.Slot.ext (frame_G ..) (frame_H ..) hL ?_ ?_
  · have e := (stage hl).tr_L (one i) t
    rw [hL, tr_single (hl i)] at e
    simp only [Formula.single]; karith [e]
  · rw [Stage.ch_rec, stage_legs, v_one, proper, Finset.sum_empty, sub_zero, frame_G]
    exact conn_single ..

theorem bend_one (i : Idx) (t) : (stage hl).bend (one i) t = Jsingle (l i) (w t) := by
  rw [Stage.bend_eq (B := 0), zero_add, frame_H, stage_legs, b_one,
    H, Hsingle, Jsingle, Gsingle, f, w]
  · kmodule ℂ
  · simp_rw [frame_H, H]
    exact hasDerivAt_const ..

include hl in
theorem mixed_one [EE.Theory] (i : Idx) (X) : mixed (fields l) (one i) X = 0 := by
  rw [extract_slot hl, Stage.residual_zero]
  · exact smul_zero _
  · rw [Stage.normalEq, proper, Finset.sum_empty, mul_zero, add_zero]
    exact (stage hl).drift_zero _ _ fun t => by rw [frame_one]; rfl
  · rw [Stage.impulse, proper, Finset.sum_empty, add_zero, frame_one]
    exact moment_single (hl i) _
  · rw [Stage.tangent, proper, Finset.sum_empty, add_zero, frame_one, bend_one]
    exact tangential_single (hl i) _

/-! ## Pair -/

theorem bend_two (i : Idx) (t) :
    (stage hl).bend (two i) t = Jpair (l (left i)) (l (right i)) (w t) := by
  rw [Stage.bend_eq (B := I • H₁ (l (left i)) (l (right i))), frame_H,
    stage_legs, b_two, H, Jpair, Gpair, Hpair, H₀, H₁, f, w]
  · kmodule ℂ
  · simp_rw [frame_H, H, Hpair]
    exact ((deriv_w t).smul_const _).const_add _

variable {i : Idx} (hi : Fits l i)
include hi

theorem frame_two (t) :
    (stage hl).frame (two i) t = Formula.pair (l (left i)) (l (right i)) (w t) := by
  have hL : ((stage hl).frame (two i) t).L =
      Lpair (l (left i)) (l (right i)) (w t) := by
    rw [Stage.L_rec, proper, Finset.sum_singleton, frame_H, frame_one, frame_one,
      Lpair, ← sub_sub]
    rfl
  refine Formula.Slot.ext (frame_G ..) (frame_H ..) hL ?_ ?_
  · have e := (stage hl).tr_L (two i) t
    rw [hL, tr_pair (hl (left i)) (hl (right i)) hi] at e
    simp only [Formula.pair]
    karith [e]
  · rw [Stage.ch_rec, proper, Finset.sum_singleton, stage_legs, v_two,
      frame_G, frame_one, frame_one, ← sub_sub]
    rfl

theorem drift_two (t) :
    (stage hl).drift (two i) t =
      w t ^ 2 * Formula.b (l (left i)) (l (right i)) ^ 2 *
        tau (l (left i)) (l (right i)) := by
  simp only [Stage.drift, read_r, Stage.trace_read, frame_two hl hi,
    Formula.pair, Tpair, stage_legs, b_two]
  rw [(((deriv_f _ _).const_mul _).const_mul _).deriv, f, w]
  karith

include hl in
theorem mixed_two [EE.Theory] (X) : mixed (fields l) (two i) X = 0 := by
  rw [extract_slot hl, Stage.residual_zero]
  · exact smul_zero _
  · rw [Stage.normalEq, proper, Finset.sum_singleton, drift_two hl hi, frame_one, frame_one]
    exact radial_pair hi _
  · rw [Stage.impulse, proper, Finset.sum_singleton, frame_one, frame_one,
      frame_two hl hi, stage_legs, v_two, ← add_assoc]
    exact moment_pair (hl _) (hl _) hi _
  · rw [Stage.tangent, proper, Finset.sum_singleton, frame_two hl hi,
      stage_legs, v_two, bend_two, frame_one, frame_one]
    exact tangential_pair hi _

omit hi

/-! ## Third -/

variable (hc : ∀ i, Fits l i)
include hc

theorem tangent_all (t) :
    (stage hl).tangent .all t =
      ((stage hl).frame .all t).T • ceta3 +
        totalSource (l .a) (l .b) (l .c) (w t) := by
  have hv : v l .all = p (l .a) (l .b) + Formula.k (l .c) := by
    rw [p_vec]; exact lin_vec.map_add ..
  rw [Stage.tangent, principalPart, Stage.bend_zero, frame_G, G,
    bi_conn.zero, bi_div.zero, smul_zero, zero_add, zero_add,
    proper, stage_legs, hv, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, totalSource]
  · simp only [frame_two hl (hc _), frame_one, left, right, add_assoc]
  · intro u; rw [frame_H]; rfl

end

/-! ## Back to density form

In degree three we test against a tangential trace-free wave.
Thus only the tangential block modulo pure trace is needed on the
Ricci side.
-/

def block3 (A : CM 4) := A.submatrix Fin.succ Fin.succ

private theorem raise3 (A : CM 4) :
    block3 (EE.raise eta A) = EE.raise ceta3 (block3 A) := by
  ext i j
  rw [← border_eta]
  simp [block3, EE.raise, mul_apply, Fin.sum_univ_succ (n := 3), border, block_succ, put_succ]

private theorem dot_raise {A : CM 3} (ha : A.IsSymm) (B : CM 4) :
    EE.pair (embed A) (EE.raise eta B) = dot A (block3 B) := by
  have e (C : CM 4) : EE.pair (embed A) C = EE.pair A (block3 C) := by
    simp [EE.pair, Fin.sum_univ_succ (n := 3), embed, block3]
  rw [e, raise3]
  tensor_linear unfolding [EE.pair, EE.raise, dot, tr, Matrix.trace, Matrix.diag] [ha.eq]

private theorem pair_smul (z w : ℂ) (A B : CM 4) :
    EE.pair (z • A) (w • B) = (z * w) * EE.pair A B := by
  tensor_linear unfolding [EE.pair] []

private theorem dot_eta (A) : dot A ceta3 = tr A := by
  rw [dot, Matrix.mul_assoc, ceta3_mul_self, mul_one]

private theorem eta_inv : eta⁻¹ = eta := by
  apply Matrix.inv_eq_right_inv
  rw [← border_eta, border_mul, ceta3_mul_self, border_one]

private theorem block3_eta : block3 eta = ceta3 := by
  rw [← border_eta]
  ext i j
  simp [block3, border, block_succ, put_succ]

private theorem block3_sub (A B : CM 4) : block3 (A - B) = block3 A - block3 B := rfl

private theorem block3_smul (z : ℂ) (A : CM 4) : block3 (z • A) = z • block3 A := rfl

private theorem wave_mode (n : Leg) (X) :
    wave n X = mode n.k n.b X • embed (Gsingle n (s X)) := by
  rw [Gsingle, embed_smul, smul_smul]
  rfl

private theorem pair_convert {n : Leg} (hn : GoodLeg n) (X) (A : CM 4) :
    EE.pair (wave n X) (Raw.convertOut .den (data r 1 bg X) A) =
      mode n.k n.b X * 2 * dot (Gsingle n (s X)) (block3 A) := by
  rw [wave_mode]
  change EE.pair _ ((2 * (1 : ℂ)) • EE.raise eta⁻¹ (EE.rev eta eta⁻¹ A)) = _
  have hs : (Gsingle n (s X)).IsSymm := hn.tt.symm.smul _
  rw [mul_one, pair_smul, eta_inv, dot_raise hs, EE.rev, block3_sub,
    block3_smul, block3_eta,
    dot_sub, dot_smul, dot_eta, Gsingle, tr_smul, hn.tt.tf, mul_zero, mul_zero, sub_zero]

private theorem cubic_eq (h k m n a b c : Field4) (X) :
    cubicDensity h k m n c b a X =
      EE.pair (n X) (p3S r 1 bg h k m a b c X) := by
  have rotate (D : CM 4) {a a' b b' c c' : CM 4}
      (ea : a = a') (eb : b = b') (ec : c = c') :
      D + c + b + a = D + a' + b' + c' := by rw [ea, eb, ec]; ac_rfl
  have swap (u v : Field4) := congrFun (d2T_comm .den r 1 bg u v) X
  exact congrArg (EE.pair (n X)) (rotate (d3S r 1 bg h k m X) (swap a h) (swap b k) (swap c m))

section

variable [EE.Theory] {l : Bundle} (hl : Valid l)
include hl

private theorem base_zero (X) : mixed (fields l) base X = 0 := by
  rw [extract_slot hl, Stage.residual_base, smul_zero]

theorem single_slot (i : Idx) (X) :
    dS r 1 bg (wave (l i)) X = 0 :=
  (convert_dT .den r 1 (g := fields l base) (Fintype.card_fin _)
    eta_metric (field_symm hl (one i) X) (base_zero hl X)).trans
      ((congrArg (Raw.convertOut .den (data r 1 (fields l base) X)) (mixed_one hl i X)).trans (Raw.convertOut_zero ..))

theorem pair_slot {i} (hi : Fits l i) (X) :
    p2S r 1 bg (wave (l (left i))) (wave (l (right i)))
      (channel couple (l (left i)) (l (right i))) X = 0 :=
  let symm s := field_symm hl s X
  (convert_p2T .den r 1 (g := fields l base) (Fintype.card_fin _) eta_metric
    (symm (one (left i))) (symm (one (right i))) (symm (two i))
    (base_zero hl X) (mixed_one hl (left i) X) (mixed_one hl (right i) X)).trans
      ((congrArg (Raw.convertOut .den (data r 1 (fields l base) X)) (mixed_two hl hi X)).trans
        (Raw.convertOut_zero ..))

variable (hc : ∀ i, Fits l i)
include hc

private theorem third_slot (X) :
    p3S r 1 bg (fields l (one .a)) (fields l (one .b)) (fields l (one .c))
      (fields l (two .a)) (fields l (two .b)) (fields l (two .c)) X =
    Raw.convertOut .den (data r 1 bg X) (mixed (fields l) .all X) := by
  have ss s := field_symm hl s X
  have e i := mixed_one hl i X
  have u i := mixed_two hl (hc i) X
  refine (convert_p3T .den r 1 (g := fields l base) (Fintype.card_fin _) eta_metric
    (ss (one .a)) (ss (one .b)) (ss (one .c)) (ss (two .a)) (ss (two .b)) (ss (two .c))
    (base_zero hl X) (e .a) (e .b) (e .c) (u .c) (u .b) (u .a)).trans ?_
  have z : dN r (fields l base) (fields l .all) X = 0 := (dN_slot r _ X).zero
  simp only [mixed, z, add_zero]
  rfl

theorem cubic_slot {n : Leg} (hn : GoodLeg n) (X) :
    cubicDensity (fields l (one .a)) (fields l (one .b)) (fields l (one .c)) (wave n)
      (fields l (two .c)) (fields l (two .b)) (fields l (two .a)) X =
      (-2 * (r X : ℂ) ^ 2) * (phase l .all X * mode n.k n.b X) *
        (∑ j ∈ Finset.range 5, s X ^ j * weight (l .a) (l .b) (l .c) n j) := by
  rw [cubic_eq, third_slot hl hc, pair_convert hn, extract_slot hl,
    block3_smul, block3, Stage.tangent_eq, tangent_all hl hc,
    dot_smul, dot_smul, dot_add, dot_smul, dot_eta, sum_weight]
  have nt : tr (Gsingle n (s X)) = 0 := by rw [Gsingle, tr_smul, hn.tt.tf, mul_zero]
  rw [nt, show w (r X) = s X from rfl]
  karith

end

def trio (a b c : Leg) : Bundle
| .a => a
| .b => b
| .c => c

theorem valid_trio {a b c} (ha : GoodLeg a) (hb : GoodLeg b) (hc : GoodLeg c) :
    Valid (trio a b c)
| .a => ha
| .b => hb
| .c => hc

def rows (e : Branch) (a : Quad) := trio (row₁ e a) (row₂ e a) (row₃ e a)

theorem phase_rows (e : Branch) (a : Quad) (X) :
    mode (balance a) (Tree.radial a) X =
      phase (rows e a) .all X * mode (row₄ e a).k (row₄ e a).b X := by
  simp only [mode, phase, k, b, total, rows, row₁, row₂, row₃, row₄, trio, plane_k,
    plane_b, balance, Tree.total, Tree.radial, depth, negate_false, negate_true,
    add_dotProduct, sub_dotProduct, neg_dotProduct, ← Complex.exp_add]
  congr 1
  push_cast
  karith

theorem tree_rows [EE.Theory] {a : Quad} (h : Good a) (e : Branch) (X) :
    treeDensity couple e a X =
      (-2 * (r X : ℂ) ^ 2) * mode (balance a) (Tree.radial a) X *
        (∑ j ∈ Finset.range 5, s X ^ j * weights j e a) := by
  have hl : Valid (rows e a) := valid_trio (goodLeg_plane ..) (goodLeg_plane ..) (goodLeg_plane ..)
  have hn : GoodLeg (row₄ e a) := goodLeg_plane ..
  have hc : ∀ i, Fits (rows e a) i := by
    have r := regular_good e h
    rintro (_|_|_)
    · exact r.mn
    · exact r.ln
    · exact r.lm
  rw [phase_rows e]
  exact cubic_slot hl hc hn X

@[instance_reducible] public def algAPI [EE.Theory] : AlgAPI where
  wave_eq h X := single_slot (valid_trio h h h) .a X
  solve := couple
  channel_eq h k hm X :=
    (add_comm ..).trans (pair_slot (valid_trio h k k) (i := .c) hm X)
  solve_rev := couple_rev
  solve_symm h k := ⟨symm_U h k, symm_W h k⟩
  solve_smooth h := smooth_couple h
  solve_smul := U_scale
  wallMatrix_null := Wall.main
  coeff := weights
  density := tree_rows
  coeff_one := weights_one
  parity := Formula.parity
  domain := Formula.domain
  isOpen := isOpen_domain
  good_sub := Formula.good_sub
  canonical_mem := Formula.canonical_mem
  fractional := Formula.fractional
  values := Formula.values

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.Plane.Mode.algAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane.Mode
