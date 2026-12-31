module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub.SobRKernel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPeriodicPhys
import Mathlib.Geometry.Manifold.PartitionOfUnity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Linear part of the constraints on the torus

[V] Q1. Internal.

We work with bundled fields (`Fld`), indexing levels relative to the
lowest one we need (two derivatives). A `Repair` is a right-inverse
candidate, consistent across levels. Its norm at one lower level
will be small, allowing us to contract.

This file includes the potential-type construction, reducing
the problem to a scalar double divergence. We solve this by directional
cone primitives, patched over the cut. See `exists_repair`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Correction

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Torus Set Filter Topology

variable {n m : ℕ}

@[expose] public section

abbrev Idx := Fin 3
abbrev M := Mat 3

/-- Regularity index. -/
def w (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)

theorem gt_embed_add {k n : ℕ} (h : k ≤ n) : (3:ℕ) / 2 + k < w n := by
  unfold w
  push_cast
  linarith only [show (k:ℝ) ≤ n by exact_mod_cast h]

theorem gt_embed (n : ℕ) : (3:ℕ) / 2 < w n := by
  simpa using gt_embed_add (Nat.zero_le n)

instance (n : ℕ) : Fact ((3:ℕ) / 2 < w n) := ⟨gt_embed n⟩

/-- Periodic `E`-valued fields in Sobolev space at exponent `n+2`. -/
abbrev Fk (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fld 3 (w n) E

abbrev Sc (n : ℕ) := Fk n ℝ

/-- Space of constraint sources. -/
abbrev Src (n : ℕ) := Fk n HK.Y

/-- Data pair at level n (n+3 derivatives on the first, n+2 on the second). -/
abbrev Pair (n : ℕ) := Fk (n+1) M × Fk n M

variable
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def lower (h : m ≤ n) : Fk n E →L[ℝ] Fk m E :=
  Fld.lower <| by unfold w; exact_mod_cast Nat.add_le_add_right h 2

@[simp] theorem val_lower (h : m ≤ n) (u : Fk n E) : (lower h u).val = u.val := rfl

def down (h : m ≤ n) : Pair n →L[ℝ] Pair m :=
  (lower (Nat.succ_le_succ h)).prodMap (lower h)

@[simp] theorem down_fst (h : m ≤ n) (u : Pair n) : (down h u).1.val = u.1.val := rfl
@[simp] theorem down_snd (h : m ≤ n) (u : Pair n) : (down h u).2.val = u.2.val := rfl

/-- Raw fields, for use with HK. -/
def raw (u : Pair n) : CData (X 3) := (u.1.val, u.2.val)

@[simp] theorem raw_down (h : m ≤ n) (u : Pair n) : raw (down h u) = raw u := rfl

theorem raw_injective : Function.Injective (raw (n := n)) :=
  fun _ _ h => Prod.ext (Fld.val_injective (congrArg Prod.fst h))
    (Fld.val_injective (congrArg Prod.snd h))

def observe (x : X 3) : Fk n E →L[ℝ] E := Fld.eval (gt_embed n) x

def atX (x : X 3) : Pair n →L[ℝ] M × M :=
  (observe x).prodMap (observe x)

theorem atX_eq (x : X 3) (u : Pair n) : atX x u = (u.1 x, u.2 x) := rfl

@[simp] theorem atX_down (x : X 3) (h : m ≤ n) (u : Pair n) : atX x (down h u) = atX x u := rfl

theorem ext_atX {u v : Pair n} (h : ∀ x, atX x u = atX x v) : u = v :=
  Prod.ext (Fld.ext fun x => congrArg Prod.fst (h x))
    (Fld.ext fun x => congrArg Prod.snd (h x))

/-- Subspace of symmetric pairs. -/
def symmetric (n : ℕ) : Submodule ℝ (Pair n) where
  carrier := {v | ∀ x, (v.1 x).Symm ∧ (v.2 x).Symm}
  zero_mem' := fun _ => ⟨.zero, .zero⟩
  add_mem' hu hv x := ⟨(hu x).1.add (hv x).1, (hu x).2.add (hv x).2⟩
  smul_mem' c _ hu x := ⟨(hu x).1.smul c, (hu x).2.smul c⟩

theorem mem_symmetric (u : Pair n) :
    u ∈ symmetric n ↔ ∀ x, (u.1 x).Symm ∧ (u.2 x).Symm := Iff.rfl

theorem closed_symmetric (n : ℕ) : IsClosed (symmetric n : Set (Pair n)) := by
  have hs : IsClosed {A : M | A.Symm} := Mat.isClosed_symm
  change IsClosed {v : Pair n | ∀ x, (v.1 x).Symm ∧ (v.2 x).Symm}
  rw [ofPred_forall]
  exact isClosed_iInter fun x =>
    (hs.prod hs).preimage (atX (n := n) x).continuous

section Derivatives

variable [FiniteDimensional ℝ E]

theorem reg {k : ℕ} (u : Fk n E) (h : k ≤ n) : ContDiff ℝ k u :=
  u.contDiff (gt_embed_add h)

theorem reg_one (u : Fk (n+1) E) : ContDiff ℝ 1 u := by
  simpa only [Nat.cast_one] using reg u (k := 1) (by omega)

theorem reg_two (u : Fk (n+2) E) : ContDiff ℝ 2 u := by
  simpa only [Nat.cast_ofNat] using reg u (k := 2) (by omega)

def d (i : Idx) : Fk (n+1) E →L[ℝ] Fk n E :=
  Fld.partialOp (by unfold w; push_cast; linarith)
    (by unfold w; push_cast; linarith) i

theorem val_d (i : Idx) (u : Fk (n+1) E) : (d i u).val = pd i u := rfl

theorem dd (i j : Idx) (u : Fk (n+2) E) : d i (d j u) = d j (d i u) :=
  Fld.ext fun _ => pd_comm i j (reg_two u).contDiffAt

theorem d_congr {u v : Fk (n+1) E} {x : X 3} (i : Idx)
    (h : u.val =ᶠ[𝓝 x] v.val) : d i u x = d i v x :=
  pd_congr i h

theorem d_zero {u : Fk (n+1) E} {x : X 3} (i : Idx)
    (h : ∀ᶠ y in 𝓝 x, u y = 0) : d i u x = 0 := by
  rw [d_congr (v := 0) i h, map_zero]
  rfl

end Derivatives

def stack (a : Idx → E →L[ℝ] Fk n F) : E →L[ℝ] Fk n (Idx → F) :=
  Fld.pi ∘L ContinuousLinearMap.pi a

end

section Linear

def entry (i j : Idx) : M →L[ℝ] ℝ :=
  (.proj j : X 3 →L[ℝ] ℝ) ∘L (.proj i : M →L[ℝ] X 3)

/-- The (i,j) entry. -/
def slot (i j : Idx) : Fk n M →L[ℝ] Sc n :=
  Fld.map (entry i j)

theorem slot_eq (i j : Idx) (u : Fk n M) (x : X 3) : slot i j u x = u x i j := rfl

theorem d_slot (i j k : Idx) (u : Fk (n+1) M) :
    d k (slot i j u) = slot i j (d k u) :=
  Fld.ext fun x => pd_clm k (entry i j)
    ((reg_one u).differentiable one_ne_zero x)

def topSrc : Src n →L[ℝ] Sc n :=
  Fld.map (.fst ℝ _ _)

def vec (i : Idx) : Src n →L[ℝ] Sc n :=
  Fld.map ((.proj i : X 3 →L[ℝ] ℝ) ∘L .snd ℝ ℝ (X 3))

theorem topSrc_eq (f : Src n) (x : X 3) : topSrc f x = (f x).1 := rfl
theorem vec_eq (f : Src n) (x : X 3) (i : Idx) : vec i f x = (f x).2 i := rfl

/-- Scalar double divergence of a matrix field. -/
def ddOp : Fk (n+2) M →L[ℝ] Sc n :=
  ∑ i, ∑ j, d i ∘L d j ∘L slot i j

/-- Vector divergence of a matrix field. -/
def divOp (i : Idx) : Fk (n+1) M →L[ℝ] Sc n :=
  ∑ j, d j ∘L slot i j

/-- Principal part of the constraints. -/
public def Lin : Pair (n+1) →L[ℝ] Src n :=
  Fld.pair ∘L ddOp.prodMap (stack divOp)

theorem top_Lin (u : Pair (n+1)) : topSrc (Lin u) = ∑ i, ∑ j, d i (d j (slot i j u.1)) := by
  change ddOp u.1 = _
  simp only [ddOp, sum_apply, ContinuousLinearMap.comp_apply]

theorem vec_Lin (u : Pair (n+1)) (i : Idx) : vec i (Lin u) = ∑ j, d j (slot i j u.2) := by
  change divOp i u.2 = _
  simp only [divOp, sum_apply, ContinuousLinearMap.comp_apply]

public theorem val_Lin (u : Pair (n+1)) : (Lin u).val = HK.L (raw u) := by
  funext x
  change (topSrc (Lin u) x, fun i => vec i (Lin u) x) = _
  simp only [top_Lin, vec_Lin, d_slot, Fld.sum_apply]
  rfl

end Linear

@[expose] public section

/-- Linear repair operator, consistent across levels, gaining regularity and
respecting symmetry. Right-inverse and locality properties are stated separately. -/
structure Repair where
  op (n : ℕ) : Src n →L[ℝ] Pair (n+1)
  compatible {n m : ℕ} (h : m ≤ n) (f : Src n) :
    down (Nat.succ_le_succ h) (op n f) = op m (lower h f)
  symm {n : ℕ} (f : Src n) : op n f ∈ symmetric (n+1)

namespace Repair
variable (R : Repair)

/-- Same operator with weaker target. It's this norm we can make small. -/
def low : Src 0 →L[ℝ] Pair 0 :=
  down (Nat.zero_le 1) ∘L R.op 0

/-- For sources vanishing on U, the repair respects that vanishing and
is a right inverse on V. -/
def Works (U V : Set (X 3)) : Prop :=
  ∀ f : Src 0, (∀ x ∈ U, f x = 0) →
    (∀ x ∈ U, atX x (R.op 0 f) = 0) ∧
    (∀ x ∈ V, Lin (R.op 0 f) x = f x)

end Repair

end

/-! ## The potential construction

Given any scalar operator-valued matrix `P`, `Lin ∘ fromPot P` acts on
each component separately by the scalar double divergence `ddPot P`.
This identifies exactly the properties we will need from `P`:
* Gain two derivatives Hˢ → Hˢ⁺²; compatible across exponents; symmetric.
* Small H² → H³.
* For sources vanishing on pre, preserve that vanishing and be a right
  inverse of double divergence on a neighborhood of the cut.
-/

section Potential

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {A : Type} [TopologicalSpace A]

theorem continuous_stack {a : A → Idx → E →L[ℝ] Fk n F}
    (h : ∀ i, Continuous (fun x => a x i)) :
    Continuous (fun x => stack (a x)) :=
  continuous_const.clm_comp <|
    (ContinuousLinearMap.piEquivL ℝ E (fun _ : Idx => Fk n F)).continuous.comp
      (continuous_pi h)

theorem slot_stack (a : Idx → Idx → E →L[ℝ] Sc n) (x : E) (i j : Idx) :
    slot i j (stack (fun k => stack (a k)) x) = a i j x := rfl

theorem continuous_pair {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : A → E →L[ℝ] F} {g : A → E →L[ℝ] G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x).prod (g x)) :=
  (ContinuousLinearMap.prodL ℝ).continuous.comp (hf.prodMk hg)

end

abbrev Pot (n m : ℕ) := Idx → Idx → Sc n →L[ℝ] Sc (m+1)

/-- Construct a right-inverse candidate using scalar potentials. -/
def fromPot (P : Pot n m) : Src n →L[ℝ] Pair m :=
  .prod
    (stack fun i => stack fun j => P i j ∘L topSrc)
    (stack fun i => stack fun j => ∑ l, d l ∘L
      ((P j l ∘L vec i) + (P i l ∘L vec j) - (P i j ∘L vec l)))

theorem fromPot_H (P : Pot n m) (f : Src n) (i j : Idx) :
    slot i j (fromPot P f).1 = P i j (topSrc f) := rfl

theorem fromPot_K (P : Pot n m) (f : Src n) (i j : Idx) :
    slot i j (fromPot P f).2 =
      ∑ l, d l (P j l (vec i f) + P i l (vec j f) - P i j (vec l f)) := by
  unfold fromPot
  change slot i j (stack _ f) = _
  rw [slot_stack, sum_apply]
  rfl

theorem continuous_fromPot : Continuous (fromPot (n := n) (m := m)) := by
  unfold fromPot
  refine continuous_pair (continuous_stack fun i => continuous_stack fun j => ?_)
    (continuous_stack fun i => continuous_stack fun j => ?_)
    <;> fun_prop

theorem fromPot_symmetric (P : Pot n m) (hp : ∀ i j, P i j = P j i) (f : Src n) :
    fromPot P f ∈ symmetric m := by
  rw [mem_symmetric]
  intro x
  constructor
  · intro i j
    rw [← slot_eq, ← slot_eq, fromPot_H, fromPot_H, hp i j]
  · intro i j
    rw [← slot_eq, ← slot_eq, fromPot_K, fromPot_K, hp i j]
    simp only [add_comm (P j _ (vec i f))]

def ddPot (P : Pot n (n+1)) (u : Sc n) : Sc n :=
  ∑ i, ∑ j, d i (d j (P i j u))

theorem top_Lin_fromPot (P : Pot n (n+1)) (f : Src n) :
    topSrc (Lin (fromPot P f)) = ddPot P (topSrc f) := by
  simp only [top_Lin, fromPot_H, ddPot]

/-- The cross terms in div K cancel. -/
theorem vec_Lin_fromPot (P : Pot n (n+1)) (f : Src n) (i : Idx) :
    vec i (Lin (fromPot P f)) = ddPot P (vec i f) := by
  simp only [vec_Lin, fromPot_K, map_sum, map_sub, map_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ddPot]
  rw [add_sub_assoc, add_eq_left, sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => dd ..

theorem fromPot_zero_at (P : Pot n m) (f : Src n) (x : X 3)
    (ha : ∀ i j, P i j (topSrc f) x = 0)
    (hb : ∀ i j k, ∀ᶠ y in 𝓝 x, P i j (vec k f) y = 0) :
    atX x (fromPot P f) = 0 := by
  rw [atX_eq]
  refine Prod.ext (funext fun i => funext fun j => ha i j)
    (funext fun i => funext fun j => ?_)
  change slot i j (fromPot P f).2 x = 0
  simp only [fromPot_K, map_sub, map_add, Fld.sum_apply,
    Fld.sub_apply, Fld.add_apply, d_zero _ (hb _ _ _)]
  simp

theorem fromPot_down {n' m' : ℕ} {P : Pot n m} {Q : Pot n' m'}
    (hn : n' ≤ n) (hm : m' ≤ m)
    (h : ∀ i j u, (P i j u).val = (Q i j (lower hn u)).val) (f : Src n) :
    down hm (fromPot P f) = fromPot Q (lower hn f) := by
  refine ext_atX fun x => ?_
  rw [atX_down, atX_eq, atX_eq]
  congr 1
  · exact funext fun i => funext fun j => congrFun (h i j (topSrc f)) x
  · funext i j
    rw [← slot_eq, ← slot_eq]
    simp only [fromPot_K, Fld.sum_apply, val_d, Fld.val_sub, Fld.val_add, h]
    rfl

theorem fromPot_zero : fromPot (0 : Pot n m) = 0 := by
  refine ContinuousLinearMap.ext fun f => ext_atX fun x => ?_
  rw [zero_apply, map_zero]
  exact fromPot_zero_at 0 f x (fun _ _ => rfl) (fun _ _ _ => Eventually.of_forall fun _ => rfl)

def Silent (S : Set (X 3)) (u : Sc n) : Prop := ∀ x ∈ S, u x = 0

theorem works_potential (R : Repair) (P : Pot 0 1) (hP : R.op 0 = fromPot P)
    {U V : Set (X 3)} (hU : IsOpen U)
    (h : ∀ u, Silent U u → (∀ i j, Silent U (P i j u)) ∧ (∀ x ∈ V, ddPot P u x = u x)) :
    R.Works U V := by
  intro f hf
  rw [hP]
  have ha := h (topSrc f) fun x hx => congrArg Prod.fst (hf x hx)
  have hb (k) := h (vec k f) fun x hx => congrFun (congrArg Prod.snd (hf x hx)) k
  refine ⟨fun x hx => fromPot_zero_at P f x (fun i j => ha.1 i j x hx)
    (fun i j k => (hU.eventually_mem hx).mono fun y hy => (hb k).1 i j y hy), ?_⟩
  intro x hx
  apply Prod.ext
  · rw [← topSrc_eq, top_Lin_fromPot, ha.2 x hx, topSrc_eq]
  · funext k
    rw [← vec_eq, vec_Lin_fromPot, (hb k).2 x hx, vec_eq]

end Potential

/-!
## Directional repair operator on a cone

Scalar primitives Bᵢ satisfy div B = Id − S, where S only samples
the far end of the cone. So, on a suitable patch, we can use
the double potential construction with Pᵢⱼ = Bⱼ Bᵢ.
Scaling down the cone makes P small from H² to H³.
-/

def steps (a : Stub 3) : Set (X 3) := insert 0 a.shifts
def tips (a : Stub 3) : Set (X 3) := Metric.closedBall a.v a.r

namespace Primitive

section Coeff

theorem summable (u : Sc n) : Summable (fcr u) :=
  u.has.fcr.tor_summable (gt_embed n)

/-- Fourier coefficients. -/
def cf : Sc n →ₗ[ℝ] D 3 where
  toFun u := fcr u
  map_add' u v := fcr_add_cont u.has.cont v.has.cont
  map_smul' c u := fcr_smul_real c u

theorem syn_cf (u : Sc n) : syn (cf u) = fun x => (u x : ℂ) :=
  syn_fc (u.has.per.comp _) (Complex.continuous_ofReal.comp u.has.cont) (summable u)

theorem slow (u : Sc n) : Slow (cf u) := u.has.fcr.slow

theorem cf_inj : Function.Injective (cf (n := n)) := by
  intro u v h
  replace h := congrArg syn h
  rw [syn_cf, syn_cf] at h
  exact Fld.ext fun x => Complex.ofReal_injective (congrFun h x)

theorem cf_d (i : Idx) (u : Sc (n+1)) : cf (d i u) = dp i (cf u) :=
  fcr_pd_real u.has.per (reg_one u) i

theorem cf_zero_iff (u : Sc n) (S : Set (X 3)) :
    EqIn (cf u) 0 S ↔ ∀ x ∈ interior S, u x = 0 := by
  have h : Summable (cf u) := summable u
  have hz : Summable (0 : D 3) := summable_zero
  rw [eqIn_syn_iff h hz, syn_cf, syn_zero]
  simp [EqOn]

end Coeff

section Operator

variable (a : Stub 3)

theorem size_nonneg : 0 ≤ a.size := add_nonneg (norm_nonneg _) a.pos.le

def decayConst : ℝ := (Stub.primSym_decay 3 0).choose

theorem decayConst_pos : 0 < decayConst := (Stub.primSym_decay 3 0).choose_spec.1

def gain : ℝ := decayConst * (a.size / a.r)

theorem gain_nonneg : 0 ≤ gain a :=
  mul_nonneg decayConst_pos.le (div_nonneg (size_nonneg _) a.pos.le)

theorem decay (i : Idx) (k : Z 3) :
    ‖a.primSym i (lat k)‖ ≤ gain a * wt k ^ (w n - w (n+1)) := by
  have he (n) : w n - w (n+1) = -1 := by unfold w; push_cast; ring
  rw [he, Real.rpow_neg_one, wt, gain, mul_assoc, ← div_eq_mul_inv]
  have h := (Stub.primSym_decay 3 0).choose_spec.2 a i [] le_rfl (lat k)
  change _ ≤ decayConst * (_ ^ ([] : List (Fin 3)).length.succ) at h
  simpa using h

theorem prim_bd (i : Idx) (u : Sc n) :
    (tor 3).Bd (w (n+1)) (a.prim i (cf u)) (gain a * ‖u‖) :=
  u.bd.fcr.tor_multiplier (v := fun k => a.primSym i (lat k)) (decay a i)

theorem prim_bd' (i : Idx) (u : Sc n) :
    (tor 3).Bd (w n) (a.prim i (cf u)) (a.size * ‖u‖) :=
  u.bd.fcr.tor_multiplier (v := fun k => a.primSym i (lat k)) fun k => by
    simpa using a.norm_primSym_le i (lat k)

def b (i : Idx) (u : Sc n) : Sc (n+1) :=
  ⟨_, ((prim_bd a i u).synr (gt_embed _)).has⟩

theorem cf_b (i : Idx) (u : Sc n) :
    cf (b a i u) = a.prim i (cf u) := by
  change fcr (synr _) = _
  rw [fcr_synr ((prim_bd a i u).has.tor_summable (gt_embed _))]
  apply HScale.re_of_bar
  change conjD (a.prim _ _) = _
  rw [a.conjD_prim, show conjD (cf u) = cf u from conjD_fcr _]

theorem b_le (i : Idx) (u : Sc n) : ‖b a i u‖ ≤ gain a * ‖u‖ :=
  ((prim_bd a i u).synr (gt_embed _)).le

/-- Cone primitive associated to the displacement cone `steps a`. -/
def B (i : Idx) : Sc n →L[ℝ] Sc (n+1) :=
  LinearMap.mkContinuous {
    toFun := b a i
    map_add' u v := by
      apply cf_inj
      rw [map_add, cf_b, cf_b, cf_b, map_add, a.prim_add]
    map_smul' c u := by
      apply cf_inj
      simp only [RingHom.id_apply, map_smul, cf_b]
      exact funext fun k => mul_smul_comm c (a.primSym i (lat k)) (cf u k)
  } (gain a) (b_le a i)

theorem cf_B (i : Idx) (u : Sc n) :
    cf (B a i u) = a.prim i (cf u) := cf_b a i u

theorem B_norm (i : Idx) : ‖B (n := n) a i‖ ≤ gain a :=
  ContinuousLinearMap.opNorm_le_bound _ (gain_nonneg a) (b_le a i)

def B0 (i : Idx) : Sc n →L[ℝ] Sc n :=
  lower (Nat.le_succ n) ∘L B a i

theorem B0_norm (i : Idx) : ‖B0 (n := n) a i‖ ≤ a.size := by
  exact ContinuousLinearMap.opNorm_le_bound _ (size_nonneg a) fun u =>
    ((prim_bd' a i u).synr (gt_embed _)).le

theorem B_comm (i j : Idx) (u : Sc n) : B a i (B a j u) = B a j (B a i u) := by
  apply cf_inj
  simp only [cf_B]
  funext
  unfold Stub.prim
  exact mul_left_comm ..

end Operator

open scoped Pointwise

section Locality

variable (a : Stub 3) {S : Set (X 3)}

theorem cf_eqIn {u : Sc n} (h : Silent S u) : EqIn (cf u) 0 S :=
  (cf_zero_iff _ _).mpr fun _ hx => h _ (interior_subset hx)

theorem B_local (hS : IsOpen S) (i : Idx) (u : Sc n)
    (h : Silent (S + a.shifts) u) : Silent S (B a i u) := by
  have hm : ∀ x ∈ cell S, ∀ z ∈ a.shifts, x + z ∈ cell (S + a.shifts) := by
    rintro x ⟨k, hk⟩ z hz
    refine ⟨k, ?_⟩
    rw [hS.add_right.interior_eq, add_right_comm]
    exact Set.add_mem_add (interior_subset hk) hz
  have he := a.prim_local i (slow u) Slow.zero (cf_eqIn h) hm
  rw [← cf_B, a.prim_zero, cf_zero_iff, hS.interior_eq] at he
  exact he

theorem divB_local (hS : IsOpen S) (u : Sc n) (h : Silent (S + tips a) u)
    (x : X 3) (hx : x ∈ S) :
    (∑ i, d i (B a i u)) x = u x := by
  have hv : cf (u - ∑ i, d i (B a i u)) = a.low 0 (cf u) := by
    simp only [map_sub, map_sum, cf_d, cf_B, a.prim_div, sub_sub_cancel]
  have he := a.low_zero_local (slow u) Slow.zero (cf_eqIn h) x
    (fun _ hz => subset_cell hS.add_right (Set.add_mem_add hx hz))
  rw [← hv, syn_cf, a.low_zero, syn_zero, Pi.zero_apply, Complex.ofReal_eq_zero,
    Fld.sub_apply, sub_eq_zero] at he
  exact he.symm

end Locality

variable (a : Stub 3)

def pot : Pot n (n+1) :=
  fun i j => B a j ∘L B a i

theorem pot_zero {S : Set (X 3)} (hS : IsOpen S) (u : Sc n)
    (h : Silent (S + steps a + steps a) u) (i j : Idx) :
    Silent S (pot a i j u) := by
  refine B_local a hS j _ (B_local a hS.add_right i _ ?_)
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
  exact h _ (Set.add_mem_add (Set.add_mem_add hx (mem_insert_of_mem _ hy)) (mem_insert_of_mem _ hz))

theorem pot_div {S : Set (X 3)} (hS : IsOpen S) (u : Sc n)
    (h : Silent (S + tips a + steps a) u) (x : X 3) (hx : x ∈ S) :
    ddPot (pot a) u x = u x := by
  have hb (i : Idx) : Silent (S + tips a) (B a i u) := by
    refine B_local a hS.add_right i u ?_
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact h _ (Set.add_mem_add hy (mem_insert_of_mem _ hz))
  have hu : Silent (S + tips a) u := fun y hy =>
    h y (add_zero y ▸ Set.add_mem_add hy (show (0 : X 3) ∈ steps a from mem_insert _ _))
  refine Eq.trans ?_ (divB_local a hS u hu x hx)
  rw [ddPot, Fld.sum_apply, Fld.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sum]
  apply d_congr
  filter_upwards [hS.mem_nhds hx] with y hy
  exact divB_local a hS _ (hb i) y hy

end Primitive

open Primitive

section Shrink

/-- A sequence of positive unit scales tending to zero. -/
def scale (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity
theorem scale_le (k : ℕ) : scale k ≤ 1 :=
  div_le_one_of_le₀ (by simp) (by positivity)

theorem tendsto_scale : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Rescale a cone. -/
def shrink (k : ℕ) (a : Stub 3) : Stub 3 where
  v := scale k • a.v
  r := scale k * a.r
  pos := mul_pos (scale_pos k) a.pos
  small := by
    rw [norm_smul, Real.norm_of_nonneg (scale_pos k).le, ← mul_add]
    exact (mul_le_of_le_one_left (add_nonneg (norm_nonneg _) a.pos.le) (scale_le _)).trans a.small

theorem shrink_size (k : ℕ) (a : Stub 3) :
    (shrink k a).size = scale k * a.size := by
  simp only [Stub.size, shrink, norm_smul, Real.norm_of_nonneg (scale_pos k).le, mul_add]

theorem shrink_gain (k : ℕ) (a : Stub 3) : gain (shrink k a) = gain a := by
  rw [gain, gain, shrink_size]
  rw [show (shrink k a).r = _ * _ from rfl,
    mul_div_mul_left _ _ (scale_pos k).ne']

/-- The potential is small as a map Hˢ → Hˢ⁺¹. -/
theorem thin (n : ℕ) (a : Stub 3) (i j : Idx) :
    Tendsto (fun k => lower (Nat.le_succ (n+1)) ∘L pot (shrink k a) i j) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun k => scale k * a.size * gain a) (fun k => ?_) ?_
  · rw [← shrink_gain k, ← shrink_size]
    exact (B0 _ j).opNorm_comp_le _ |>.trans
      (mul_le_mul (B0_norm ..) (B_norm ..) (norm_nonneg _) (size_nonneg _))
  · simpa using (tendsto_scale.mul_const a.size).mul_const (gain a)

theorem norm_tip {a : Stub 3} {v} (hv : v ∈ tips a) : ‖v‖ ≤ 1 := by
  have ht := dist_triangle v a.v 0
  rw [dist_zero_right, dist_zero_right, add_comm] at ht
  exact ht.trans ((add_le_add le_rfl (show dist v a.v ≤ a.r from hv)).trans a.small)

theorem unshrink_tip {a : Stub 3} {k : ℕ} {v} (hv : v ∈ tips (shrink k a)) :
    ∃ w ∈ tips a, v = scale k • w := by
  let w := (scale k)⁻¹ • v
  have e : v = scale k • w := (smul_inv_smul₀ (scale_pos k).ne' v).symm
  refine ⟨w, ?_, e⟩
  rw [e] at hv
  change dist (scale k • w) (scale k • a.v) ≤ scale k * a.r at hv
  rw [dist_smul₀, Real.norm_of_nonneg (scale_pos k).le] at hv
  exact (le_of_mul_le_mul_left hv (scale_pos k) : dist w a.v ≤ a.r)

theorem unshrink_step {a : Stub 3} {k : ℕ} {v} (hv : v ∈ steps (shrink k a)) :
    ∃ t ∈ Icc 0 (scale k), ∃ w ∈ tips a, v = t • w := by
  rcases hv with rfl | ⟨t, ht, z, hz, rfl⟩
  · exact ⟨0, left_mem_Icc.mpr (scale_pos k).le, a.v,
      Metric.mem_closedBall_self a.pos.le, (zero_smul _ _).symm⟩
  obtain ⟨w, hw, rfl⟩ := unshrink_tip hz
  exact ⟨_, ⟨mul_nonneg ht.1.le (scale_pos k).le,
    mul_le_of_le_one_left (scale_pos k).le ht.2⟩, w, hw, smul_smul ..⟩

end Shrink

/-!
## Patching cones around a regular cut

Schematically, the resulting repair R can be made as small as desired
(at low order with reduced target regularity). If a source f vanishes
on the pre side then Rf vanishes there too and L(Rf)=f on a fixed
neighborhood of the cut. The properties are robust to small C¹ variations
of the defining function.
-/

open Metric
open scoped ContDiff Real Manifold

/-! ### Periodization helpers -/

section Roll

variable {D : ℕ} {E : Type} [NormedAddCommGroup E]

public theorem rolled {o : X D} {f : X D → E} (hf : Function.support f ⊆ ball o 3)
    {x : X D} (hx : x ∈ ball o 3.2) : roll f x = f x := by
  rw [roll, tsum_eq_single 0, step_zero, add_zero]
  intro k hk
  by_contra hn
  have ha : dist (x + step k) o < 3 := hf hn
  have hb : dist o x < 3.2 := by rw [dist_comm]; exact hx
  have h := dist_triangle (x + step k) o x
  rw [dist_eq_norm_sub (x + step k) x, add_sub_cancel_left] at h
  linarith only [h, ha, hb, norm_step_ge hk, Real.pi_gt_d2]

@[expose] public def zone (o : X D) := closedBall o π

public theorem compact_zone (o : X D) : IsCompact (zone o) := isCompact_closedBall ..

public theorem small_zone (o : X D) : ball o 3 ⊆ zone o :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall Real.pi_gt_three.le)

public theorem zone_sub (o : X D) : zone o ⊆ ball o 3.2 :=
  closedBall_subset_ball (by linarith only [Real.pi_lt_d2])

public theorem zone_shift (o x : X D) : ∃ k, x + step k ∈ zone o := by
  obtain ⟨k, hk, -⟩ := existsUnique_cube (x-o)
  exact ⟨k, by simpa [zone, dist_eq_norm_sub, add_sub_right_comm] using norm_le_of_mem_cube hk⟩

public theorem shift (o x : X D) : ∃ k, x + step k ∈ ball o 3.2 := by
  obtain ⟨k, hk⟩ := zone_shift o x
  exact ⟨k, zone_sub o hk⟩

end Roll

/-! ### Negative side of a cut -/

section Neg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {c : E → ℝ}

/-- The open pre side. -/
@[expose] public def pre (c : E → ℝ) (W : Set E) : Set E := {x ∈ W | c x < 0}

omit [NormedSpace ℝ E] in
public theorem pre_open (hW : IsOpen W) (h : ContinuousOn c W) : IsOpen (pre c W) :=
  h.isOpen_inter_preimage hW isOpen_Iio

public theorem pre_closure (hW : IsOpen W) {x : E} (hx : x ∈ W) (hn : fderiv ℝ c x ≠ 0)
    (hc : c x ≤ 0) : x ∈ closure (pre c W) := by
  by_contra h
  have hm : IsLocalMin c x := by
    filter_upwards [hW.mem_nhds hx, isClosed_closure.isOpen_compl.mem_nhds h] with y hy h'
    exact hc.trans (le_of_not_gt fun hy' => h' (subset_closure ⟨hy, hy'⟩))
  exact hn hm.fderiv_eq_zero

end Neg

/-- A permissibly small perturbation of the cut function. -/
@[expose] public def Close (W : Set (X 3)) (c₀ c : X 3 → ℝ) (ε : ℝ) : Prop :=
  ∀ x ∈ W, DifferentiableAt ℝ c x ∧
    ‖c x - c₀ x‖ ≤ ε ∧ ‖fderiv ℝ c x - fderiv ℝ c₀ x‖ ≤ ε

namespace Geometry

/-- Geometry on one patch, before shrinking the cone. The same radius
controls cone width, patch size and rate of descent. -/
structure Sector (W : Set (X 3)) (c₀ : X 3 → ℝ) where
  center : X 3
  a : Stub 3
  inside : ball center (2*a.r) ⊆ W
  descent : ∀ x ∈ ball center (2*a.r), ∀ v ∈ tips a, fderiv ℝ c₀ x v ≤ -2*a.r

variable {W : Set (X 3)} {c₀ c : X 3 → ℝ} {ε : ℝ}

def Sector.region (s : Sector W c₀) : Set (X 3) := ball s.center s.a.r

theorem exists_test (L : X 3 →L[ℝ] ℝ) (h : L ≠ 0) :
    ∃ v, L v < 0 ∧ ‖v‖ < 1 := by
  have h' : 0 ∈ closure (pre L univ) := pre_closure isOpen_univ trivial (by simpa) (by simp)
  obtain ⟨v, hv, hv'⟩ := Metric.mem_closure_iff.mp h' 1 zero_lt_one
  exact ⟨v, hv.2, by simpa using hv'⟩

theorem exists_sector (hW : IsOpen W) {x : X 3} (hx : x ∈ W)
    (hc : CAt 1 c₀ x) (hn : fderiv ℝ c₀ x ≠ 0) :
    ∃ s : Sector W c₀, x ∈ s.region := by
  obtain ⟨v, hv, hu⟩ := exists_test _ hn
  have h : ∀ᶠ z : (X 3 × X 3) × ℝ in 𝓝 ((x, v), 0), z.1.1 ∈ W ∧
      fderiv ℝ c₀ z.1.1 z.1.2 < -2*z.2 ∧ ‖v‖ + z.2 < 1 := by
    have j : ContinuousAt id ((x, v), (0:ℝ)) := continuousAt_id
    have g := ((hc.fderiv_right (m := 0) (by simp)).continuousAt.comp
      (f := fun z : (X 3 × X 3) × ℝ => z.1.1) j.fst.fst).clm_apply j.fst.snd
    exact (j.fst.fst.eventually (hW.eventually_mem hx)).and <|
      (g.eventually_lt (continuousAt_const.mul j.snd) (by simpa)).and <|
      (continuousAt_const.add j.snd).eventually_lt continuousAt_const (by simpa)
  obtain ⟨δ, pδ, hδ⟩ := Metric.eventually_nhds_iff.mp h
  let r := δ/2
  have pr : 0 < r := by unfold r; positivity
  have hr : r < δ := half_lt_self pδ
  have close (y : X 3) (hy : y ∈ ball x (2*r)) (w : X 3) (hw : dist w v ≤ r) :
      dist ((y, w), r) ((x, v), (0:ℝ)) < δ := by
    have hy' : dist y x < δ := (mem_ball.mp hy).trans_le (by simp [r, mul_div_cancel₀])
    rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right, Real.norm_of_nonneg pr.le]
    exact max_lt (max_lt hy' (hw.trans_lt hr)) hr
  have vd : dist v v ≤ r := by simpa using pr.le
  have sr := (hδ (close x (mem_ball_self (by positivity)) v vd)).2.2.le
  exact ⟨⟨x, ⟨v, r, pr, sr⟩, fun y hy => (hδ (close y hy v vd)).1,
    fun y hy w hw => (hδ (close y hy w hw)).2.1.le⟩, mem_ball_self pr⟩

namespace Sector
variable (s : Sector W c₀)

abbrev zone := ball s.center (2*s.a.r)

theorem sub : s.region ⊆ s.zone :=
  ball_subset_ball (by linarith [s.a.pos])

theorem sub_W : s.region ⊆ W := s.sub.trans s.inside

theorem slope (hc : Close W c₀ c ε) (he : ε ≤ s.a.r)
    {x : X 3} (hx : x ∈ s.zone) {v : X 3} (hv : v ∈ tips s.a) :
    fderiv ℝ c x v ≤ -s.a.r := by
  have h := (fderiv ℝ c x - fderiv ℝ c₀ x).le_of_opNorm_le
    ((hc x (s.inside hx)).2.2.trans he) v
  rw [sub_apply, Real.norm_eq_abs] at h
  have hh := (le_abs_self _).trans (h.trans (mul_le_of_le_one_right s.a.pos.le (norm_tip hv)))
  linarith only [hh, s.descent x hx v hv]

theorem gradient (hc : Close W c₀ c ε) (he : ε ≤ s.a.r)
    {x : X 3} (hx : x ∈ s.region) : fderiv ℝ c x ≠ 0 := by
  intro hf
  have hv : s.a.v ∈ tips s.a := mem_closedBall_self s.a.pos.le
  have h := s.slope hc he (s.sub hx) hv
  rw [hf, zero_apply] at h
  exact (neg_lt_zero.mpr s.a.pos).not_ge h

end Sector

structure Patch (W : Set (X 3)) (c₀ : X 3 → ℝ) extends Sector W c₀ where
  g : X 3 → ℝ
  smooth : ContDiff ℝ ∞ g
  support : Function.support g ⊆ toSector.region

namespace Patch
variable (p : Patch W c₀)

theorem compact : HasCompactSupport p.g :=
  (isCompact_closedBall p.center p.a.r).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (p.support.trans ball_subset_closedBall) isClosed_closedBall)

def weight (n : ℕ) : Sc n :=
  ⟨roll p.g, has_of_smooth _ (per_roll _) (contDiff_roll p.compact p.smooth)⟩

def act (n : ℕ) : Sc n →L[ℝ] Sc n :=
  Fld.bilin (gt_embed n) (ContinuousLinearMap.lsmul ℝ ℝ) (p.weight n)

theorem act_eq {n : ℕ} (f : Sc n) (x : X 3) :
    p.act n f x = roll p.g x * f x := by
  rw [act, Fld.val_bilin]
  rfl

theorem compatible {n m : ℕ} (h : m ≤ n) (f : Sc n) :
    lower h (p.act n f) = p.act m (lower h f) := by
  refine Fld.ext fun x => ?_
  rw [val_lower, act_eq, act_eq]
  rfl

variable {o : X 3}

theorem agree (bo : W ⊆ ball o 3) {x : X 3} (hx : x ∈ ball o 3.2) :
    roll p.g x = p.g x :=
  rolled (p.support.trans (p.toSector.sub_W.trans bo)) hx

/-- Key geometry lemma. For any admissible two-step displacement, if the
starting depth is small enough (compared to length parameter of first step),
we end in the pre region or outside the support of the multiplier. -/
theorem samples (bo : W ⊆ ball o 3) (hc : Close W c₀ c ε) (he : ε ≤ p.a.r)
    {k : ℕ} (hk : 2 * scale k ≤ p.a.r) (hs : scale k ≤ 0.1)
    {f : Sc 0} (hf : Silent (pre c W) f) ⦃x : X 3⦄ (hx : x ∈ W)
    {v : X 3} (hv : v ∈ tips p.a) {t : ℝ} (ht : t ∈ Icc 0 (scale k))
    {z : X 3} (hz : z ∈ steps (shrink k p.a)) (hx' : c x < p.a.r * t) :
    p.act 0 f (x + t • v + z) = 0 := by
  obtain ⟨u, hu, w, hw, rfl⟩ := unshrink_step hz
  let y := x + t • v + u • w
  have hd : dist y x ≤ 2 * scale k := by
    rw [two_mul, show y = x + (_ + _) from add_assoc .., dist_self_add_left]
    have b {t v} (h : t ∈ Icc 0 (scale k)) (hv : v ∈ tips p.a) : ‖t • v‖ ≤ scale k := by
      rw [norm_smul, Real.norm_of_nonneg h.1]
      exact (mul_le_of_le_one_right h.1 (norm_tip hv)).trans h.2
    exact (norm_add_le ..).trans (add_le_add (b ht hv) (b hu hw))
  have hm : y ∈ ball o 3.2 :=
    mem_ball.mpr ((dist_triangle y x o).trans_lt (by linarith only [hd, hs, mem_ball.mp (bo hx)]))
  rw [p.act_eq, p.agree bo hm]
  refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hg => ?_)
  have ha := p.support hg
  refine hf _ ⟨p.toSector.sub_W ha, ?_⟩

  -- Since y is in the patch, both steps fit in the larger zone:
  -- in fact move along one segment and estimate the drop by MVT.
  have xb : x ∈ p.zone := by
    rw [Sector.zone, two_mul, mem_ball]
    refine (dist_triangle x y p.center).trans_lt (add_lt_add_of_le_of_lt ?_ ha)
    rw [dist_comm]
    exact hd.trans hk
  have yb := p.toSector.sub ha
  have cv : Convex ℝ p.zone := convex_ball ..
  obtain ⟨q, hq, eq⟩ := domain_mvt
    (fun x hx => (hc x (p.inside hx)).1.hasFDerivAt.hasFDerivWithinAt) cv xb yb
  have qb := cv.segment_subset xb yb hq
  rw [show y - x = _ + _ from sub_eq_iff_eq_add'.mpr (add_assoc ..), map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul] at eq
  change c y < 0
  linarith only [hx', eq,
    mul_le_mul_of_nonneg_left (p.toSector.slope hc he qb hv) ht.1,
    mul_nonpos_of_nonneg_of_nonpos hu.1 ((p.toSector.slope hc he qb hw).trans
      (neg_nonpos.mpr p.a.pos.le))]

end Patch

variable {K : Set (X 3)}

theorem exists_patches (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (hc : COn 1 c₀ W) (hn : ∀ x ∈ K, fderiv ℝ c₀ x ≠ 0) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Patch W c₀), ∀ x ∈ U, ∑ i, (p i).g x = 1 := by
  obtain ⟨a, ha⟩ := hK.elim_finite_subcover (fun s : Sector W c₀ => s.region)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr
      (exists_sector hW (hKW hx) (hc _ (hKW hx)) (hn _ hx)))
  have hcov : K ⊆ ⋃ i : a, i.val.region := by rw [iUnion_subtype]; exact ha
  have hop : ∀ i : a, IsOpen i.val.region := fun _ => isOpen_ball
  obtain ⟨U, hu, hku, uh, -⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_iUnion hop) hcov
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X 3)
    isClosed_closure _ hop uh
  exact ⟨U, hu, hku, a, inferInstance,
    fun i => ⟨i.val, f i, (f i).contMDiff.contDiff, subset_closure.trans (hf i)⟩,
    fun _ hx => (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (subset_closure hx))⟩

variable {ι : Type} [Fintype ι] (p : ι → Patch W c₀)

/-- Apply a partition of unity on sources, use a double primitive
on each patch, and sum. -/
def recipe (k : ℕ) : Pot n (n+1) :=
  fun i j => ∑ s, pot (shrink k (p s).a) i j ∘L (p s).act n

theorem recipe_apply (k : ℕ) (i j : Idx) (u : Sc n) :
    recipe p k i j u = ∑ s, pot (shrink k (p s).a) i j ((p s).act n u) := by
  simp only [recipe, sum_apply, ContinuousLinearMap.comp_apply]

def patched (k : ℕ) : Repair where
  op _ := fromPot (recipe p k)
  compatible h f := by
    apply fromPot_down
    intro i j u
    simp only [recipe_apply, Fld.val_sum, ← Patch.compatible]
    rfl
  symm f := fromPot_symmetric (recipe p k) (fun i j => ContinuousLinearMap.ext fun u => by
    rw [recipe_apply, recipe_apply]
    exact Finset.sum_congr rfl fun _ _ => B_comm _ j i _) f

theorem tendsto_patched : Tendsto (fun k => (patched p k).low) atTop (𝓝 0) := by
  let Q (k : ℕ) : Pot 0 0 :=
    fun i j => ∑ s, (lower (Nat.le_succ 1) ∘L pot (shrink k (p s).a) i j) ∘L (p s).act 0
  have eq (k) : (patched p k).low = fromPot (Q k) := by
    refine ContinuousLinearMap.ext fun f => fromPot_down (P := recipe p k) (Q := Q k)
      le_rfl (Nat.zero_le 1) (fun i j u => ?_) f
    simp only [recipe_apply, Q, sum_apply, ContinuousLinearMap.comp_apply, Fld.val_sum]
    rfl
  simp_rw [eq, ← fromPot_zero]
  refine (continuous_fromPot.tendsto 0).comp <|
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hc (s) : Continuous (fun L : Sc 0 →L[ℝ] Sc 1 => L ∘L (p s).act 0) :=
    continuous_id.clm_comp continuous_const
  have h := tendsto_finsetSum Finset.univ fun s _ =>
    ((hc s).tendsto 0).comp (thin 0 (p s).a i j)
  simpa [Function.comp_def, Q] using h

theorem ddPot_recipe (k : ℕ) (u : Sc n) :
    ddPot (recipe p k) u = ∑ s, ddPot (pot (shrink k (p s).a)) ((p s).act n u) := by
  simp only [ddPot, recipe_apply, map_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem patched_works {o : X 3} (bo : W ⊆ ball o 3)
    {k : ℕ} (hk : ∀ s, 2 * scale k ≤ (p s).a.r) (hs : scale k ≤ 0.1)
    (hc : Close W c₀ c ε) (he : ∀ s, ε ≤ (p s).a.r) (ho : IsOpen (pre c W))
    {V : Set (X 3)} (hV : IsOpen V) (hVW : V ⊆ W) (hp : ∀ x ∈ V, ∑ s, (p s).g x = 1)
    (hd : ∀ x ∈ V, ∀ s, c x < (p s).a.r * scale k) :
    (patched p k).Works (pre c W) V := by
  apply works_potential _ (recipe p k) rfl ho
  intro u hu
  have sam s := (p s).samples bo hc (he s) (hk s) hs hu
  constructor
  · intro i j x hx
    rw [recipe_apply, Fld.sum_apply]
    refine Finset.sum_eq_zero fun s _ => pot_zero _ ho _ ?_ i j x hx
    rintro _ ⟨_, ⟨y, hy, v, hv, rfl⟩, z, hz, rfl⟩
    obtain ⟨t, ht, w, hw, rfl⟩ := unshrink_step hv
    exact sam s hy.1 hw ht hz
      (hy.2.trans_le (mul_nonneg (p s).a.pos.le ht.1))
  · intro x hx
    rw [ddPot_recipe, Fld.sum_apply]
    have hb : x ∈ ball o 3.2 :=
      ball_subset_ball (by norm_num : (3:ℝ) ≤ 3.2) (bo (hVW hx))
    calc
      _ = ∑ s, (p s).act 0 u x := by
        refine Finset.sum_congr rfl fun s _ => pot_div _ hV _ ?_ x hx
        rintro _ ⟨_, ⟨y, hy, v, hv, rfl⟩, z, hz, rfl⟩
        obtain ⟨w, hw, rfl⟩ := unshrink_tip hv
        exact sam s (hVW hy) hw ⟨(scale_pos k).le, le_rfl⟩ hz (hd y hy s)
      _ = _ := by
        simp only [Patch.act_eq, Patch.agree _ bo hb, ← Finset.sum_mul, hp x hx, one_mul]

end Geometry

open Geometry

/-- Given a regular cut in W, repair sources vanishing in the open negative side,
with P an arbitrary smallness requirement at reduced target regularity.
Uniform in a C¹ neighborhood. -/
public theorem exists_repair {K W : Set (X 3)} {o : X 3} {c₀ : X 3 → ℝ}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (bo : W ⊆ ball o 3)
    (hc : COn 1 c₀ W) (hn : ∀ x ∈ K, c₀ x = 0 ∧ fderiv ℝ c₀ x ≠ 0)
    {P : (Src 0 →L[ℝ] Pair 0) → Prop} (hP : ∀ᶠ A in 𝓝 0, P A) :
    ∃ R : Repair, P R.low ∧
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧
    ∃ ε > 0, ∀ c, Close W c₀ c ε →
      (∀ x ∈ V, fderiv ℝ c x ≠ 0) ∧ R.Works (pre c W) V := by
  obtain ⟨U, hU, KU, ι, inst, p, hu⟩ := exists_patches hK hW hKW hc (fun x hx => (hn x hx).2)
  -- Shrink all cones enough for smallness and to stay inside the patches.
  have h : ∀ᶠ k in atTop, ∀ i, 2 * scale k ≤ (p i).a.r := by
    refine eventually_all.mpr fun i => ?_
    exact (tendsto_scale.const_mul 2).eventually (eventually_le_nhds (by simpa using (p i).a.pos))
  obtain ⟨k, hk, hs, hi⟩ := (((tendsto_patched p).eventually hP).and
    ((tendsto_scale.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 0.1))).and h)).exists

  let ε := scale k * scale k
  have he : 0 < ε := mul_pos (scale_pos k) (scale_pos k)
  have her (i) : ε ≤ (p i).a.r :=
    (mul_le_mul_of_nonneg_right ((scale_le k).trans (by norm_num)) (scale_pos k).le).trans (hi i)
  let V := U ∩ {x ∈ W | c₀ x < ε}
  have hV : IsOpen V :=
    hU.inter ((show ContinuousOn c₀ W from fun x hx => (hc x hx).continuousAt.continuousWithinAt)
      |>.isOpen_inter_preimage hW isOpen_Iio)
  have hVW : V ⊆ W := fun _ hx => hx.2.1
  refine ⟨_, hk, V, hV, fun x hx => ⟨KU hx, hKW hx, (hn x hx).1 ▸ he⟩, hVW, ε, he, ?_⟩
  intro c hcl
  constructor
  · intro x hx
    have hex : ∃ i, (p i).g x ≠ 0 := by
      by_contra! hall
      have := hu x hx.1
      simp [hall] at this
    obtain ⟨i, hi⟩ := hex
    exact (p i).toSector.gradient hcl (her i) ((p i).support hi)
  · have ho := pre_open hW (fun x hx => (hcl x hx).1.continuousAt.continuousWithinAt)
    apply patched_works _ bo hi hs hcl her ho hV hVW (fun x hx => hu x hx.1)
    intro x hx i
    have ha : c x - c₀ x ≤ ε := (le_abs_self _).trans (hcl x (hVW hx)).2.1
    calc
      c x < ε + ε := by linarith only [ha, hx.2.2]
      _ ≤ _ := by
        rw [← two_mul, show ε = _ * _ from rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hi i) (scale_pos k).le

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Correction
