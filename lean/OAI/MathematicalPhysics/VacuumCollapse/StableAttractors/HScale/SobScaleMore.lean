module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Further lemmas about scales

* Conjugation (`reality` bundles a real structure), sums, `Reg`/`Fast`.
* API for `Space` ↔ plain data:
  `pack`, `Op.clm`, `op_of_clm`, `unpack`.
* Model sequence scale and coordinate domination.
* Level-zero pairing and duality bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

open scoped FastAdditive
open scoped ComplexConjugate
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E F : Type}
  [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]

variable (S : HScale E)
variable {s t r C : ℝ} {x y : E}

/-! ## Conjugation -/

lemma bar_bar (x : E) : S.bar (S.bar x) = x := by
  apply S.read_injective
  rw [S.read_bar, S.read_bar]
  funext i
  beta_reduce
  rw [S.flip_flip, starRingEnd_self_apply]

lemma bar_add (x y : E) : S.bar (x+y) = S.bar x + S.bar y := by
  apply S.read_injective
  simp only [read_bar, read_add, Pi.add_apply, map_add]
  rfl

lemma bar_smul (z : ℂ) (x : E) : S.bar (z • x) = conj z • S.bar x := by
  apply S.read_injective
  rw [read_bar, read_smul, read_smul, read_bar]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

def barLinear : E →ₗ⋆[ℂ] E where
  toFun := S.bar
  map_add' := S.bar_add
  map_smul' := S.bar_smul

lemma bar_zero : S.bar 0 = 0 := map_zero S.barLinear

lemma bar_neg (x : E) : S.bar (-x) = -S.bar x := map_neg S.barLinear x

lemma bar_sub (x y : E) : S.bar (x-y) = S.bar x - S.bar y := map_sub S.barLinear x y

lemma norm_bar (s : ℝ) (x : E) : S.norm s (S.bar x) = S.norm s x := by
  unfold norm
  apply congrArg Real.sqrt
  refine Eq.trans ?_ ((S.flip_flip.toPerm S.flip).tsum_eq _)
  refine tsum_congr fun i => ?_
  change _ = (S.w (S.flip i) ^ s * ‖S.read x (S.flip i)‖)^2
  rw [w_flip, read_bar, Complex.norm_conj]

variable {S}

lemma Sq.starSeq {a} (h : Sq S.w s a r) : Sq S.w s (S.starSeq a) r := by
  apply h.comp_inj S.flip_flip.injective
  intro i
  rw [HScale.starSeq, Complex.norm_conj, w_flip]

lemma Bd.bar (h : S.Bd s x r) : S.Bd s (S.bar x) r := by
  apply bd_of_fixed
  · rw [read_bar]
    exact h.toSq.starSeq
  · rw [read_bar, ← S.bar_write h.has.moderate, h.has.write_read]

lemma Has.bar (h : S.Has s x) : S.Has s (S.bar x) := h.bd.bar.has

variable (S)

def conjSpace (s : ℝ) : S.Space s →ₗ⋆[ℂ] S.Space s where
  toFun x := ⟨_, x.property.bar⟩
  map_add' x y := Space.ext (S.bar_add x.val y.val)
  map_smul' z x := Space.ext (S.bar_smul z x.val)

/-- Real structure on the Hilbert space. -/
def reality (s : ℝ) : Reality (S.Space s) where
  «conj» := (S.conjSpace s).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (S.norm_bar s x.val).le)
  invol x := Space.ext (S.bar_bar x.val)

lemma reality_conj (x : S.Space s) : ((S.reality s).conj x).val = S.bar x.val := rfl

lemma reality_norm (x : S.Space s) : ‖(S.reality s).conj x‖ = ‖x‖ := S.norm_bar s x.val

/-! ## Real scalars

We use the restricted action on a complex module (`Module.complexToReal`).
It agrees definitionally with the usual action for ℂ, hence for sequence
spaces, etc. -/

lemma bar_smul_real (c : ℝ) (x : E) : S.bar (c • x) = c • S.bar x := by
  simpa only [Complex.conj_ofReal, Complex.coe_smul] using S.bar_smul (c : ℂ) x

lemma read_smul_real (c : ℝ) (x : E) : S.read (c • x) = c • S.read x :=
  S.read_smul (c : ℂ) x

variable {S}

lemma Space.val_smul_real (c : ℝ) (x : S.Space s) : (c • x).val = c • x.val := rfl

lemma Bd.smul_real (c : ℝ) (h : S.Bd s x r) : S.Bd s (c • x) (|c| * r) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, Complex.coe_smul] using h.smul (c : ℂ)

lemma Has.smul_real (c : ℝ) (h : S.Has s x) : S.Has s (c • x) := h.smul (c : ℂ)

lemma Has.norm_smul_real (c : ℝ) (h : S.Has s x) :
    S.norm s (c • x) = |c| * S.norm s x := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, Complex.coe_smul] using h.norm_smul (c : ℂ)

/-! ## Finite sums -/

section Sum

variable {ι : Type*} {p : Finset ι} {f : ι → E}

lemma bd_sum {g : ι → ℝ} (h : ∀ i ∈ p, S.Bd s (f i) (g i)) :
    S.Bd s (∑ i ∈ p, f i) (∑ i ∈ p, g i) := by
  rw [← p.sum_attach f, ← p.sum_attach g]
  exact Finset.sum_hom_rel (S.bd_zero s) fun i _ _ => (h i i.property).add

lemma has_sum (h : ∀ i ∈ p, S.Has s (f i)) : S.Has s (∑ i ∈ p, f i) :=
  (bd_sum (fun i hi => (h i hi).bd)).has

lemma norm_sum_bound (h : ∀ i ∈ p, S.Has s (f i)) :
    S.norm s (∑ i ∈ p, f i) ≤ ∑ i ∈ p, S.norm s (f i) :=
  (bd_sum (fun i hi => (h i hi).bd)).norm_le

lemma Space.val_sum (p : Finset ι) (u : ι → S.Space s) :
    (∑ i ∈ p, u i).val = ∑ i ∈ p, (u i).val :=
  map_sum (Space.valLinear S s) u p

variable (S p f)

lemma read_sum : S.read (∑ i ∈ p, f i) = ∑ i ∈ p, S.read (f i) :=
  map_sum S.readLinear f p

lemma bar_sum : S.bar (∑ i ∈ p, f i) = ∑ i ∈ p, S.bar (f i) :=
  map_sum S.barLinear f p

end Sum

/-! ## Regular and Fast subspaces -/

variable (S)

lemma reg_zero : S.Reg 0 := (S.has_zero 0).reg

lemma fast_zero : S.Fast 0 := S.has_zero

variable {S}

lemma Fast.reg (h : S.Fast x) : S.Reg x := (h 0).reg

lemma Reg.ok (h : S.Reg x) : S.ok x :=
  let ⟨_, hs⟩ := h; hs.ok

lemma Reg.moderate (h : S.Reg x) : Moderate S.w (S.read x) :=
  let ⟨_, hs⟩ := h; hs.moderate

lemma Reg.write_read (h : S.Reg x) : S.write (S.read x) = x :=
  S.write_read h.ok h.moderate

lemma reg_iff : S.Reg x ↔ S.ok x ∧ Moderate S.w (S.read x) :=
  ⟨fun h => ⟨h.ok, h.moderate⟩, fun ⟨h, _, _, hs⟩ => ⟨_, _, hs, h⟩⟩

lemma Reg.add (hx : S.Reg x) (hy : S.Reg y) : S.Reg (x+y) :=
  let ⟨_, h₁, h₂⟩ := hx.common hy; (h₁.add h₂).reg

lemma Reg.neg (h : S.Reg x) : S.Reg (-x) :=
  let ⟨_, hs⟩ := h; hs.neg.reg

lemma Reg.sub (hx : S.Reg x) (hy : S.Reg y) : S.Reg (x-y) :=
  let ⟨_, h₁, h₂⟩ := hx.common hy; (h₁.sub h₂).reg

lemma Reg.smul (z : ℂ) (h : S.Reg x) : S.Reg (z • x) :=
  let ⟨_, hs⟩ := h; (hs.smul z).reg

lemma Reg.bar (h : S.Reg x) : S.Reg (S.bar x) :=
  let ⟨_, hs⟩ := h; hs.bar.reg

lemma Fast.add (hx : S.Fast x) (hy : S.Fast y) : S.Fast (x+y) :=
  fun _ => (hx _).add (hy _)

lemma Fast.neg (h : S.Fast x) : S.Fast (-x) :=
  fun _ => (h _).neg

lemma Fast.sub (hx : S.Fast x) (hy : S.Fast y) : S.Fast (x-y) :=
  fun _ => (hx _).sub (hy _)

lemma Fast.smul (z : ℂ) (h : S.Fast x) : S.Fast (z • x) :=
  fun _ => (h _).smul z

lemma Fast.bar (h : S.Fast x) : S.Fast (S.bar x) :=
  fun _ => (h _).bar

variable (S)

def regModule : Submodule ℂ E where
  carrier := {x | S.Reg x}
  zero_mem' := S.reg_zero
  add_mem' := Reg.add
  smul_mem' z _ := Reg.smul z

def fastModule : Submodule ℂ E where
  carrier := {x | S.Fast x}
  zero_mem' := S.fast_zero
  add_mem' := Fast.add
  smul_mem' z _ := Fast.smul z

/-! ## Bundled operators -/

open Classical in
/-- Package into a space (zero if invalid). -/
def pack (s : ℝ) (x : E) : S.Space s :=
  if h : S.Has s x then ⟨x, h⟩ else 0

variable {S} {T : HScale F}

lemma Has.pack_val (h : S.Has s x) : (S.pack s x).val = x := by
  rw [pack, dite_eq_left h]

lemma Has.pack_norm (h : S.Has s x) : ‖S.pack s x‖ = S.norm s x := by
  rw [Space.norm_def, h.pack_val]

lemma pack_of_val (u : S.Space s) : S.pack s u.val = u := Space.ext u.property.pack_val

namespace Op

variable {f : E → F}

def linear (h : S.Op s T t f C) : S.Space s →ₗ[ℂ] T.Space t where
  toFun u := ⟨_, h.has u.property⟩
  map_add' u v := Space.ext (h.add u.property v.property)
  map_smul' z u := Space.ext (h.smul z u.property)

/-- The bundled continuous linear operator. -/
def clm (h : S.Op s T t f C) : S.Space s →L[ℂ] T.Space t :=
  h.linear.mkContinuous C fun u => h.norm_le u.property

lemma clm_val (h : S.Op s T t f C) (u : S.Space s) : (h.clm u).val = f u.val := rfl

lemma norm_clm_le (h : S.Op s T t f C) : ‖h.clm‖ ≤ C :=
  h.clm.opNorm_le_bound h.nonneg (fun u => h.norm_le u.property)

lemma sum {ι : Type*} {p : Finset ι} {u : ι → E} (h : S.Op s T t f C)
    (hu : ∀ i ∈ p, S.Has s (u i)) : f (∑ i ∈ p, u i) = ∑ i ∈ p, f (u i) := by
  let v (i : p) : S.Space s := ⟨u i, hu i i.property⟩
  rw [← p.sum_attach u, ← p.sum_attach (fun i => f (u i))]
  change f (∑ i ∈ p.attach, (v i).val) = ∑ i ∈ p.attach, (h.clm (v i)).val
  rw [← Space.val_sum, ← clm_val h, map_sum, Space.val_sum]

end Op

lemma op_of_clm {f : E → F} (L : S.Space s →L[ℂ] T.Space t)
    (le : ‖L‖ ≤ C) (e : ∀ u, (L u).val = f u.val) :
    S.Op s T t f C := by
  have hx (u v : S.Space s) : f (u.val+v.val) = f u.val + f v.val := by
    rw [← Space.val_add, ← e, map_add, Space.val_add, e, e]
  have hz (z : ℂ) (u : S.Space s) : f (z • u.val) = z • f u.val := by
    rw [← Space.val_smul, ← e, map_smul, Space.val_smul, e]
  have hb (u : S.Space s) : T.Bd t (f u.val) (‖L‖ * ‖u‖) := by
    rw [← e]
    exact (L u).bd.mono (L.le_opNorm u)
  apply Op.mono _ le
  exact ⟨fun h₁ h₂ => hx ⟨_, h₁⟩ ⟨_, h₂⟩,
    fun z _ h => hz z ⟨_, h⟩,
    fun h => (hb ⟨_, h.has⟩).mono
      (mul_le_mul_of_nonneg_left h.norm_le (_root_.norm_nonneg L))⟩

/-- The ambient map supplied by one level (zero off that level). -/
def unpack (L : S.Space s →L[ℂ] T.Space t) (x : E) : F :=
  (L (S.pack s x)).val

lemma unpack_val (L : S.Space s →L[ℂ] T.Space t) (u : S.Space s) :
    unpack L u.val = (L u).val := by rw [unpack, pack_of_val]

lemma unpack_op (L : S.Space s →L[ℂ] T.Space t) : S.Op s T t (unpack L) ‖L‖ :=
  op_of_clm L le_rfl (fun u => (unpack_val L u).symm)

variable (S)

/-- Continuous inclusion. -/
def incl (le : t ≤ s) : S.Space s →L[ℂ] S.Space t := (S.op_lower le).clm

lemma incl_val (le : t ≤ s) (u : S.Space s) : (S.incl le u).val = u.val := rfl

lemma norm_incl_le (le : t ≤ s) : ‖S.incl le‖ ≤ 1 := (S.op_lower le).norm_clm_le

lemma incl_injective (le : t ≤ s) : Function.Injective (S.incl le) := by
  intro _ _ e
  have he := congrArg Space.val e
  exact Space.ext he

/-! ## Model space and domination -/

/-- The full sequence scale in which `S` is a retract. -/
abbrev model : HScale (S.Idx → ℂ) :=
  seq S.w S.flip S.one_le S.flip_flip S.w_flip

lemma op_read (s : ℝ) : S.Op s S.model s S.read 1 where
  add _ _ := S.read_add _ _
  smul z _ _ := S.read_smul z _
  bd h := by rw [one_mul]; exact seq_bd.mpr h.toSq

variable {S}

lemma WriteBd.op (h : S.WriteBd s C) : S.model.Op s S s S.write C where
  add ha hb := S.write_add ha.moderate hb.moderate
  smul z _ ha := S.write_smul z ha.moderate
  bd ha := h ha.toSq

lemma op_write (S : HScale E) (s : ℝ) : S.model.Op s S s S.write (S.cost s) :=
  (S.writeBd_cost s).op

lemma Proper.model (h : S.Proper) : S.model.Proper := h

section Dom

variable {I : Type} {w : I → ℝ} {a b : I → ℂ}

lemma Sq.dom_weight (h : Sq w s a r) (hw : ∀ i, 1 ≤ w i) (hc : 0 ≤ C)
    (le : ∀ i, w i ^ t * ‖b i‖ ≤ C * (w i ^ s * ‖a i‖)) :
    Sq w t b (C*r) := by
  refine ⟨mul_nonneg hc h.nonneg, fun p => ?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sums p) (sq_nonneg C))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw i)) _) (_root_.norm_nonneg _))
    (le i) _

lemma Sq.dom (h : Sq w s a r) (hw : ∀ i, 1 ≤ w i) (le : ∀ i, ‖b i‖ ≤ ‖a i‖) :
    Sq w s b r := by
  rw [← one_mul r]
  apply h.dom_weight hw zero_le_one
  intro i
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (le i) (Real.rpow_nonneg (zero_le_one.trans (hw i)) _)

lemma Sq.mult (h : Sq w s a r) (hw : ∀ i, 1 ≤ w i) (hc : 0 ≤ C) {m : I → ℂ}
    (hm : ∀ i, ‖m i‖ ≤ C * w i ^ (s-t)) :
    Sq w t (m * a) (C*r) := by
  apply h.dom_weight hw hc
  intro i
  have hw' := zero_lt_one.trans_le (hw i)
  rw [Pi.mul_apply, norm_mul, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (_root_.norm_nonneg _)
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (hm i) (Real.rpow_nonneg hw'.le _)).trans ?_
  rw [mul_assoc, ← Real.rpow_add hw', sub_add_cancel]

lemma model_fast_finite {a : S.Idx → ℂ} (ha : (Function.support a).Finite) : S.model.Fast a := by
  intro s
  apply seq_has.mpr
  apply summable_of_hasFiniteSupport
  apply ha.subset
  intro i hi
  show a i ≠ 0
  intro e
  exact hi (by simp [e])

lemma model_mult_op {m : S.Idx → ℂ} (hc : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C * S.w i ^ (s-t)) :
    S.model.Op s S.model t (m * ·) C where
  add _ _ := mul_add _ _ _
  smul _ _ _ := mul_smul_comm _ _ _
  bd h := seq_bd.mpr (h.toSq.mult S.one_le hc hm)

end Dom

/-! ## The level-zero pairing -/

variable (S)

/-- The level-zero pairing. Defined on ambient data;
sesquilinear between opposite orders (conjugate-linear first),
with bound `Has.pair_norm_le`.

Don't assume an exact dual norm formula: e.g. for weights `1, 2`, retract
onto the diagonal; on it the bound is strict for any nonzero arguments
if `s ≠ 0` (nonparallel weighted images in the Cauchy-Schwarz step). -/
def pair (x y : E) : ℂ := ∑' i, conj (S.read x i) * S.read y i

lemma pair_conj (x y : E) : conj (S.pair y x) = S.pair x y := by
  unfold pair
  rw [Complex.conj_tsum]
  exact tsum_congr fun i => by rw [map_mul, starRingEnd_self_apply, mul_comm]

lemma pair_smul_left (z : ℂ) (x y : E) : S.pair (z • x) y = conj z * S.pair x y := by
  unfold pair
  rw [read_smul, ← tsum_mul_left]
  exact tsum_congr fun i => by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

lemma pair_smul_right (z : ℂ) (x y : E) : S.pair x (z • y) = z * S.pair x y := by
  rw [← pair_conj, pair_smul_left, map_mul, starRingEnd_self_apply, pair_conj]

lemma pair_zero_left (y : E) : S.pair 0 y = 0 := by
  simpa only [zero_smul, map_zero, zero_mul] using S.pair_smul_left 0 0 y

lemma pair_zero_right (x : E) : S.pair x 0 = 0 := by
  simpa only [zero_smul, zero_mul] using S.pair_smul_right 0 x 0

lemma pair_inner_sum (x : S.Space s) (y : S.Space (-s)) :
    HasSum (fun i => conj (S.read x.val i) * S.read y.val i)
      (inner ℂ (S.encode s x) (S.encode (-s) y)) := by
  refine (lp.hasSum_inner _ _).congr_fun fun i => ?_
  rw [S.encode_eq, S.encode_eq, weight_apply, weight_apply]
  let r := S.w i ^ s
  let r' := S.w i ^ (-s)
  have e : r*r' = 1 := by
    dsimp only [r, r']
    rw [← Real.rpow_add (S.w_pos i), add_neg_cancel, Real.rpow_zero]
  change _ = inner ℂ ((r : ℂ) • S.read x.val i) ((r' : ℂ) • S.read y.val i)
  -- Both weights are real.
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, e, Complex.ofReal_one, one_mul, RCLike.inner_apply, mul_comm]

lemma pair_inner (x : S.Space s) (y : S.Space (-s)) :
    S.pair x.val y.val = inner ℂ (S.encode s x) (S.encode (-s) y) :=
  (S.pair_inner_sum x y).tsum_eq

lemma pair_bar (x y : E) : S.pair (S.bar x) (S.bar y) = conj (S.pair x y) := by
  unfold pair
  rw [Complex.conj_tsum, read_bar, read_bar]
  simp_rw [map_mul]
  exact (S.flip_flip.toPerm S.flip).tsum_eq
    (fun i => conj (conj (S.read x i)) * conj (S.read y i))

variable {S}

lemma Has.pair_summable (hx : S.Has s x) (hy : S.Has (-s) y) :
    Summable fun i => conj (S.read x i) * S.read y i :=
  (S.pair_inner_sum ⟨x, hx⟩ ⟨y, hy⟩).summable

lemma Has.pair_norm_le (hx : S.Has s x) (hy : S.Has (-s) y) :
    ‖S.pair x y‖ ≤ S.norm s x * S.norm (-s) y := by
  let u : S.Space s := ⟨x, hx⟩
  let v : S.Space (-s) := ⟨y, hy⟩
  change ‖S.pair u.val v.val‖ ≤ ‖u‖ * ‖v‖
  rw [pair_inner]
  simpa only [LinearIsometry.norm_map] using
    (norm_inner_le_norm (𝕜 := ℂ) (S.encode s u) (S.encode (-s) v))

lemma Bd.pair_norm_le {q} (hx : S.Bd s x r) (hy : S.Bd (-s) y q) :
    ‖S.pair x y‖ ≤ r*q :=
  (hx.has.pair_norm_le hy.has).trans
    (mul_le_mul hx.norm_le hy.norm_le (S.norm_nonneg _ _) hx.nonneg)

lemma Has.pair_add_left {x'} (hx : S.Has s x) (hx' : S.Has s x') (hy : S.Has (-s) y) :
    S.pair (x+x') y = S.pair x y + S.pair x' y := by
  simp only [pair, read_add, Pi.add_apply, map_add, add_mul]
  exact (hx.pair_summable hy).tsum_add (hx'.pair_summable hy)

lemma Has.pair_add_right {y'} (hx : S.Has s x) (hy : S.Has (-s) y) (hy' : S.Has (-s) y') :
    S.pair x (y+y') = S.pair x y + S.pair x y' := by
  simp only [pair, read_add, Pi.add_apply, mul_add]
  exact (hx.pair_summable hy).tsum_add (hx.pair_summable hy')

lemma Has.pair_prod {x y : E × F} (hx : (S.prod T).Has s x) (hy : (S.prod T).Has (-s) y) :
    (S.prod T).pair x y = S.pair x.1 y.1 + T.pair x.2 y.2 := by
  unfold pair
  exact Summable.tsum_sum (hx.fst.pair_summable hy.fst) (hx.snd.pair_summable hy.snd)

lemma Has.pair_pi {ι : Type} [Countable ι] {x y}
    (hx : (S.pi ι).Has s x) (hy : (S.pi ι).Has (-s) y) :
    (S.pi ι).pair x y = ∑' i, S.pair (x i) (y i) :=
  (hx.pair_summable hy).tsum_prod

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
