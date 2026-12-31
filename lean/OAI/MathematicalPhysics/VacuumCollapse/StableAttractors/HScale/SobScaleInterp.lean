module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Complex.Hadamard

/-!
# Interpolation

Weighted ℓ² interpolation via three-lines, on solid scales with
constant 1. On retracts we pay for the projection on the *domain*
side only.

* `MatOp.interp`: interpolate a matrix bound.
* `Op.interp`: apply this to operators by representing them in
  (possibly redundant) sequence coordinates. Also `Op.interp_with`
  with explicit projection costs, `Op.interp_solid` for solid domain,
  `Bd.interp` for elements (use operators out of the scalar scale).
* Extension/interpolation from a core (e.g. the subspace of fast
  data). `extend` doesn't involve choice of level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

open scoped FastAdditive
open Filter Set
open scoped ComplexConjugate
set_option autoImplicit false

noncomputable section

variable {E F : Type}
  [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]

variable {I J : Type} {w : I → ℝ} {v : J → ℝ}
  {S : HScale E} {T : HScale F}
  {s t C D r q : ℝ} {x : E} {f : E → F}
  {A : J → I → ℂ} {a : I → ℂ} {b : J → ℂ}

variable {s₀ s₁ t₀ t₁ θ : ℝ}

@[expose] public def mix (θ x y : ℝ) := (1-θ)*x + θ*y
@[expose] public def geom (θ x y : ℝ) := x ^ (1-θ) * y ^ θ

public lemma geom_nonneg (θ : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 ≤ geom θ C D :=
  mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg hd _)

public lemma geom_mul (θ : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    geom θ (C*r) (D*q) = geom θ C D * geom θ r q := by
  unfold geom
  rw [Real.mul_rpow hc hr, Real.mul_rpow hd hq, mul_mul_mul_comm]

public lemma geom_self (θ : ℝ) (hr : 0 ≤ r) : geom θ r r = r := by
  rw [geom, ← Real.rpow_add' hr (by rw [sub_add_cancel]; exact one_ne_zero),
    sub_add_cancel, Real.rpow_one]

public lemma mix_neg (θ x y : ℝ) : mix θ (-x) (-y) = -mix θ x y := by
  unfold mix; ring

public lemma mix_zero (x y : ℝ) : mix 0 x y = x := by simp [mix]

public lemma mix_one (x y : ℝ) : mix 1 x y = y := by simp [mix]

public lemma mix_self (θ x : ℝ) : mix θ x x = x := by unfold mix; ring

/-! ## Three lines

For finitely supported test input `a` at the intermediate domain level
and finitely supported dual test `b` at minus the intermediate target level, twist them
coordinatewise on the strip, keeping their bounds with respect to the
levels interpolated at the real part. Evaluate the pairing
`⟨b(conj z), A a(z)⟩` and use three lines. It is bounded-holomorphic
(seen by writing as a finite sum using bounded-holomorphic twisting
factors); edge bounds come from the endpoint operators.
-/

namespace Strip

open Complex.HadamardThreeLines

structure Hol (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bd : ∃ C, ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ C

namespace Hol

variable {f g : ℂ → ℂ}

lemma const (c : ℂ) : Hol (fun _ => c) :=
  ⟨differentiable_const _, _, fun _ _ => le_rfl⟩

lemma mul (hf : Hol f) (hg : Hol g) : Hol (fun z => f z * g z) := by
  refine ⟨hf.diff.mul hg.diff, ?_⟩
  obtain ⟨C, hc⟩ := hf.bd
  obtain ⟨D, hd⟩ := hg.bd
  refine ⟨C*D, fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hc z hz) (hd z hz) (_root_.norm_nonneg _)
    ((_root_.norm_nonneg _).trans (hc z hz))

lemma sum {R : Finset I} {f : I → ℂ → ℂ} (h : ∀ i, Hol (f i)) :
    Hol (fun z => ∑ i ∈ R, f i z) := by
  refine ⟨Differentiable.fun_sum (fun i _ => (h i).diff), ?_⟩
  choose C hc using fun i => (h i).bd
  exact ⟨∑ i ∈ R, C i, fun z hz => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => hc i z hz)⟩

lemma bound (hf : Hol f) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hc : ∀ z, z.re = 0 → ‖f z‖ ≤ C)
    (hd : ∀ z, z.re = 1 → ‖f z‖ ≤ D) : ‖f θ‖ ≤ geom θ C D := by
  refine norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := ↑θ)
    hθ hf.diff.diffContOnCl ?_ hc hd
  obtain ⟨R, hR⟩ := hf.bd
  exact ⟨R, by rintro _ ⟨z, hz, rfl⟩; exact hR z hz⟩

end Hol

def phase (θ m : ℝ) (z : ℂ) : ℂ := Complex.exp (m * (z - θ))

lemma norm_phase (θ m : ℝ) (z : ℂ) :
    ‖phase θ m z‖ = Real.exp (m * (z.re - θ)) := by
  simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma hol_phase (θ m : ℝ) : Hol (phase θ m) := by
  refine ⟨by unfold phase; fun_prop, ?_⟩
  obtain ⟨C, hc⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0 : ℝ) 1) (f := fun x => Real.exp (m*(x-θ))) (by fun_prop)
  refine ⟨C, fun z hz => ?_⟩
  rw [norm_phase]
  exact hc ⟨_, hz, rfl⟩

def twist (w : I → ℝ) (s₀ s₁ θ : ℝ) (a : I → ℂ) (z : ℂ) (i : I) : ℂ :=
  phase θ (Real.log (w i) * (s₀-s₁)) z * a i

lemma sq_twist (hw : ∀ i, 1 ≤ w i) (ha : Sq w (mix θ s₀ s₁) a r) (z : ℂ) :
    Sq w (mix z.re s₀ s₁) (twist w s₀ s₁ θ a z) r := by
  apply ha.comp_inj Function.injective_id
  intro i
  rw [id_eq, twist, norm_mul, norm_phase, ← mul_assoc]
  have hp := zero_lt_one.trans_le (hw i)
  suffices h : w i ^ mix z.re s₀ s₁ * Real.exp (Real.log (w i) * (s₀ - s₁) * (z.re - θ)) =
      w i ^ mix θ s₀ s₁ by rw [h]
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← Real.exp_add]
  congr 1
  unfold mix
  ring

lemma twist_off (ha : (Function.support a).Finite) (z : ℂ) :
    ∀ i, i ∉ ha.toFinset → twist w s₀ s₁ θ a z i = 0 := by
  intro i hi
  rw [twist, finite_off_support ha i hi, mul_zero]

lemma twist_self : twist w s₀ s₁ θ a θ = a := by
  funext i
  rw [twist, phase, sub_self, mul_zero, Complex.exp_zero, one_mul]

lemma hol_twist_conj (i : I) : Hol (fun z => conj (twist w s₀ s₁ θ a (conj z) i)) := by
  simp only [twist, phase, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    map_sub, starRingEnd_self_apply]
  exact (hol_phase _ _).mul (Hol.const _)

lemma hol_twist_pair (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) :
    Hol (fun z => seqPair (twist v t₀ t₁ θ b (conj z))
      (mv A (twist w s₀ s₁ θ a z))) := by
  simp_rw [seqPair_sum_finset (twist_off hb _), mv_sum_finset _ (twist_off ha _)]
  exact Hol.sum fun j => (hol_twist_conj j).mul (Hol.sum fun _ =>
    (Hol.const _).mul ((hol_phase _ _).mul (Hol.const _)))

lemma edge [Countable I] [Countable J] (ha : Sq w (mix θ s₀ s₁) a r)
    (hb : Sq v (-mix θ t₀ t₁) b q) (z : ℂ)
    (h : MatOp w (mix z.re s₀ s₁) v (mix z.re t₀ t₁) A C) :
    ‖seqPair (twist v (-t₀) (-t₁) θ b (conj z))
      (mv A (twist w s₀ s₁ θ a z))‖ ≤ q * (C*r) := by
  rw [← mix_neg] at hb
  have hb' := sq_twist h.one_le' hb (conj z)
  rw [mix_neg, Complex.conj_re] at hb'
  apply hb'.seqPair_norm_le h.one_le'
  rw [neg_neg]
  exact h.sq (sq_twist h.one_le ha z)

end Strip

public section

open Strip in
/-- Matrix interpolation: orders interpolate linearly, bounds geometrically. -/
lemma MatOp.interp [Countable I] [Countable J]
    (h₀ : MatOp w s₀ v t₀ A C) (h₁ : MatOp w s₁ v t₁ A D)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    MatOp w (mix θ s₀ s₁) v (mix θ t₀ t₁) A (geom θ C D) := by
  refine matOp_of_dual h₀.one_le h₀.one_le' (geom_nonneg _ h₀.nonneg h₁.nonneg) ?_
  intro a b r q hf hg ha hb
  have h := (hol_twist_pair (A := A) hf hg).bound hθ
    (fun z hz => edge (C := C) ha hb z (by rw [hz, mix_zero, mix_zero]; exact h₀))
    (fun z hz => edge (C := D) ha hb z (by rw [hz, mix_one, mix_one]; exact h₁))
  rwa [Complex.conj_ofReal, twist_self, twist_self,
    geom_mul θ hb.nonneg hb.nonneg (mul_nonneg h₀.nonneg ha.nonneg)
      (mul_nonneg h₁.nonneg ha.nonneg),
    geom_mul θ h₀.nonneg h₁.nonneg ha.nonneg ha.nonneg,
    geom_self θ hb.nonneg, geom_self θ ha.nonneg] at h

/-! ## Operator interpolation -/

/-- Precompose with `write` to be in the solid-domain case.
The resulting matrix is definitionally the same; the bound is multiplied
by the cost of `write`. -/
lemma Op.mat_with (h : S.Op s T t f C) (hw : S.WriteBd s D) :
    MatOp S.w s T.w t (S.mat T f) (C*D) :=
  (h.comp hw.op).mat

/-- Improve output regularity or constant using boundedness of the matrix. -/
lemma Op.of_mat_bound (h : S.Op s₀ T t₀ f C)
    (hm : MatOp S.w s T.w t (S.mat T f) D) (le : s₀ ≤ s) :
    S.Op s T t f D where
  add hx hy := h.add (hx.lower le) (hy.lower le)
  smul z _ hx := h.smul z (hx.lower le)
  bd hx := by
    have hx' := hx.has.lower le
    refine ⟨?_, (h.has hx').ok⟩
    rw [h.read_eq hx']
    exact hm.sq hx.toSq

lemma min_le_mix (hθ : θ ∈ Icc (0 : ℝ) 1) (x y : ℝ) : min x y ≤ mix θ x y := by
  calc
    _ = mix θ (min x y) (min x y) := (mix_self _ _).symm
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left ..) (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left (min_le_right ..) hθ.1)

lemma Op.interp_with (h₀ : S.Op s₀ T t₀ f C) (h₁ : S.Op s₁ T t₁ f D)
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hw₀ : S.WriteBd s₀ r) (hw₁ : S.WriteBd s₁ q) :
    S.Op (mix θ s₀ s₁) T (mix θ t₀ t₁) f (geom θ (C*r) (D*q)) := by
  have hm := (h₀.mat_with hw₀).interp (h₁.mat_with hw₁) hθ
  -- Use one endpoint result as a baseline for linearity, output validity, and
  -- to know that the matrix represents the operator on these inputs.
  rcases min_le_iff.mp (min_le_mix hθ s₀ s₁) with le | le
  · exact h₀.of_mat_bound hm le
  · exact h₁.of_mat_bound hm le

/-- Operator interpolation, paying projection cost on the domain side. -/
lemma Op.interp (h₀ : S.Op s₀ T t₀ f C) (h₁ : S.Op s₁ T t₁ f D)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.Op (mix θ s₀ s₁) T (mix θ t₀ t₁) f
      (geom θ (C * S.cost s₀) (D * S.cost s₁)) :=
  h₀.interp_with h₁ hθ (S.writeBd_cost _) (S.writeBd_cost _)

lemma Op.interp_solid [S.Solid] (h₀ : S.Op s₀ T t₀ f C) (h₁ : S.Op s₁ T t₁ f D)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.Op (mix θ s₀ s₁) T (mix θ t₀ t₁) f (geom θ C D) := by
  simpa only [mul_one] using h₀.interp_with h₁ hθ (S.solid_writeBd _) (S.solid_writeBd _)

lemma Op.interp_solid_mem [S.Solid] (h₀ : S.Op s₀ T s₀ f C) (h₁ : S.Op s₁ T s₁ f C)
    (hs : s ∈ Icc s₀ s₁) : S.Op s T s f C := by
  have c : Continuous (mix · s₀ s₁) := by unfold mix; fun_prop
  obtain ⟨θ, hθ, rfl⟩ := intermediate_value_Icc zero_le_one c.continuousOn
    (show s ∈ _ by simpa [mix])
  simpa only [geom_self θ h₀.nonneg] using h₀.interp_solid h₁ hθ

lemma Bd.op_smul (h : S.Bd t x C) :
    scalar.Op 0 S t (fun z => z • x) C where
  add _ _ := add_smul _ _ _
  smul _ _ _ := mul_smul _ _ _
  bd := by
    intro z r hz
    rw [mul_comm C]
    exact (h.smul z).mono (mul_le_mul_of_nonneg_right (scalar_bd.mp hz) h.nonneg)

lemma Bd.interp (h₀ : S.Bd s₀ x C) (h₁ : S.Bd s₁ x D)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.Bd (mix θ s₀ s₁) x (geom θ C D) := by
  simpa only [one_smul, mul_one] using
    (h₀.op_smul.interp_solid h₁.op_smul hθ).bd
      (scalar_bd.mpr (show ‖(1 : ℂ)‖ ≤ 1 from norm_one.le))

lemma Has.norm_interp (h₀ : S.Has s₀ x) (h₁ : S.Has s₁ x)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.norm (mix θ s₀ s₁) x ≤ geom θ (S.norm s₀ x) (S.norm s₁ x) :=
  (h₀.bd.interp h₁.bd hθ).norm_le

/-! ## Operators on a core

The core is a linear subspace of the ambient data containing
the basis. Restrict to this subspace when discussing operator
bounds. The subspace need not itself have any particular regularity.
-/

variable {P : Submodule ℂ E}

lemma dense_core (hp : ∀ i, S.basis i ∈ P) (s : ℝ) :
    Dense {x : S.Space s | x.val ∈ P} := by
  intro x
  refine mem_closure_of_tendsto x.expand (Eventually.of_forall fun R => ?_)
  change (∑ i ∈ R, S.read x.val i • S.basisSpace s i).val ∈ P
  rw [Space.val_sum]
  exact P.sum_mem fun i _ => P.smul_mem _ (hp i)

variable (S) in
lemma dense_fast (s : ℝ) : Dense {x : S.Space s | S.Fast x.val} :=
  dense_core (P := S.fastModule) S.fast_basis s

/-- Linear on the core `P`, bounded on its intersection with the space at order `s`.
Here we ask for linearity on all of `P`, which in practice may already
consist of fast data. -/
structure CoreOp (S : HScale E) (s : ℝ) (T : HScale F) (t : ℝ)
    (P : Submodule ℂ E) (f : E → F) (C : ℝ) : Prop where
  basis_mem (i) : S.basis i ∈ P
  add {x y : E} : x ∈ P → y ∈ P → f (x+y) = f x + f y
  smul (z : ℂ) {x : E} : x ∈ P → f (z • x) = z • f x
  bd {x : E} {r : ℝ} : x ∈ P → S.Bd s x r → T.Bd t (f x) (C*r)

variable (S T) in
/-- Operator defined from the matrix of `f`, i.e. based on the images of the projected
basis elements. Gives the continuous extension under `CoreOp`. -/
@[expose] def extend (f : E → F) : E → F := S.act T (S.mat T f)

lemma Op.congr {g} (h : S.Op s T t f C) (e : ∀ ⦃x⦄, S.Has s x → f x = g x) :
    S.Op s T t g C where
  add hx hy := by rw [← e (hx.add hy), h.add hx hy, e hx, e hy]
  smul z _ hx := by rw [← e (hx.smul z), h.smul z hx, e hx]
  bd hx := by rw [← e hx.has]; exact h.bd hx

lemma Op.extend_eq (h : S.Op s T t f C) (hx : S.Has s x) :
    S.extend T f x = f x := by
  rw [extend, act, ← h.read_eq hx, (h.has hx).write_read]

namespace CoreOp

variable (h : S.CoreOp s T t P f C)
include h

lemma nonneg : 0 ≤ C := by
  simpa only [mul_one] using (h.bd P.zero_mem ((S.bd_zero s).mono zero_le_one)).nonneg

lemma has (hp : x ∈ P) (hx : S.Has s x) : T.Has t (f x) :=
  (h.bd hp hx.bd).has

lemma norm_le (hp : x ∈ P) (hx : S.Has s x) :
    T.norm t (f x) ≤ C * S.norm s x :=
  (h.bd hp hx.bd).norm_le

lemma exists_op : ∃ g, S.Op s T t g C ∧ ∀ x ∈ P, S.Has s x → g x = f x := by
  let Q := P.comap (Space.valLinear S s)
  let L : Q →ₗ[ℂ] T.Space t := {
    toFun := fun x => ⟨_, h.has x.property x.val.property⟩
    map_add' := fun x y => Space.ext (h.add x.property y.property)
    map_smul' := fun z x => Space.ext (h.smul z x.property)
  }
  have hd : DenseRange Q.subtype :=
    denseRange_subtype_val.mpr (dense_core h.basis_mem s)
  have hL (x : Q) : ‖L x‖ ≤ C * ‖Q.subtype x‖ :=
    h.norm_le x.property x.val.property
  let G := L.extendOfNorm Q.subtype
  refine ⟨_, (unpack_op G).mono (LinearMap.opNorm_extendOfNorm_le hd h.nonneg hL), ?_⟩
  intro x hp hx
  let u : Q := ⟨⟨x, hx⟩, hp⟩
  have e : G u.val = L u := LinearMap.extendOfNorm_eq hd ⟨_, hL⟩ u
  change unpack G u.val.val = (L u).val
  rw [unpack_val, e]

/-- At every level at which `f` has `CoreOp`, the single operator
`S.extend T f` works as a bounded linear extension. -/
lemma extension : S.Op s T t (S.extend T f) C ∧
    ∀ x ∈ P, S.Has s x → S.extend T f x = f x := by
  obtain ⟨g, hg, e⟩ := h.exists_op
  -- g agrees on the core at this level, hence on the basis;
  -- so `extend` is recovering this individual extension at this level.
  have he : S.mat T g = S.mat T f := by
    funext j i
    rw [mat, mat, e _ (h.basis_mem i) (S.fast_basis i s)]
  have he' : S.extend T g = S.extend T f := by rw [extend, extend, he]
  rw [← he']
  exact ⟨hg.congr (fun _ hx => (hg.extend_eq hx).symm), fun x hp hx =>
    (hg.extend_eq hx).trans (e x hp hx)⟩

lemma op_extend : S.Op s T t (S.extend T f) C := h.extension.1

lemma extend_eq (hp : x ∈ P) (hx : S.Has s x) : S.extend T f x = f x :=
  h.extension.2 x hp hx

omit h

lemma interp_with (h₀ : S.CoreOp s₀ T t₀ P f C) (h₁ : S.CoreOp s₁ T t₁ P f D)
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hw₀ : S.WriteBd s₀ r) (hw₁ : S.WriteBd s₁ q) :
    S.CoreOp (mix θ s₀ s₁) T (mix θ t₀ t₁) P f (geom θ (C*r) (D*q)) :=
  { h₀ with
    bd := fun {x _} hp hx => by
      have e : S.extend T f x = f x := by
        rcases min_le_iff.mp (min_le_mix hθ s₀ s₁) with le | le
        · exact h₀.extend_eq hp (hx.has.lower le)
        · exact h₁.extend_eq hp (hx.has.lower le)
      rw [← e]
      exact (h₀.op_extend.interp_with h₁.op_extend hθ hw₀ hw₁).bd hx }

lemma interp_solid [S.Solid] (h₀ : S.CoreOp s₀ T t₀ P f C)
    (h₁ : S.CoreOp s₁ T t₁ P f D) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    S.CoreOp (mix θ s₀ s₁) T (mix θ t₀ t₁) P f (geom θ C D) := by
  simpa only [mul_one] using h₀.interp_with h₁ hθ (S.solid_writeBd _) (S.solid_writeBd _)

end CoreOp

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
