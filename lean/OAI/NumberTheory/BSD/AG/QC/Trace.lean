module
public import OAI.NumberTheory.BSD.AG.QC.VBPush
public import Mathlib.LinearAlgebra.Trace
public import OAI.NumberTheory.BSD.AG.VB.Hom

/-!
# Trace along finite locally free maps

Main results are `Hom.FLF.trace` on sections of pulled-back vector bundles
(split-field-fiber formula) and `Hom.FLF.retract` for invertible degree.
For A a bundle presenting f_*O, push adjunction gives unit and multiplication.
The categorical trace of left multiplication gives `tr` on A; it extends
to bundles via the projection formula `VB.IsPush.tensor`. On field fibers,
distinct points give distinct characters: preimages of affine opens are
affine and functions there (sections of A over the open) separate points.
Therefore in a split fiber the multiplication is diagonal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

/-! ### Helpers: trace via distinct characters -/

section
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
variable {I : Type} [Fintype I]

private theorem eval_bijective [Module.Finite K V] (hr : Module.finrank K V = Fintype.card I)
    (mul : V → Module.End K V) (e : V)
    (p : I → V →ₗ[K] K) (hp : Function.Injective p) (he : ∀ i, p i e = 1)
    (hm : ∀ i a b, p i (mul a b) = p i a * p i b) :
    Function.Bijective (LinearMap.pi p) := by
  classical
  have interp (i : I) (s : Finset I) (hi : i ∉ s) : ∃ v, p i v = 1 ∧ ∀ j ∈ s, p j v = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨e, he i, by simp⟩
    | @insert j s _ ih =>
      rw [Finset.mem_insert, not_or] at hi
      obtain ⟨v, hv, hv'⟩ := ih hi.2
      obtain ⟨a, ha⟩ : ∃ a, p i a ≠ p j a :=
        not_forall.mp fun h => hi.1 (hp (LinearMap.ext h))
      refine ⟨(p i a - p j a)⁻¹ • (mul a v - p j a • v), ?_, ?_⟩
      · simp only [map_smul, map_sub, hm, hv, smul_eq_mul, mul_one,
          inv_mul_cancel₀ (sub_ne_zero.mpr ha)]
      · intro k hk
        rw [map_smul, map_sub, map_smul, hm, smul_eq_mul, smul_eq_mul]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [sub_self, mul_zero]
        · rw [hv' _ hk, mul_zero, mul_zero, sub_zero, mul_zero]
  apply OrzechProperty.bijective_of_surjective_of_finrank_le
  · choose v hv hv' using fun i => interp i (Finset.univ.erase i) (by simp)
    intro x
    refine ⟨∑ i, x i • v i, funext fun j => ?_⟩
    change p j _ = _
    rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [map_smul, hv, smul_eq_mul, mul_one]
    · intro i _ hij
      rw [map_smul, hv' i j (by simpa using hij.symm), smul_zero]
  · simp [hr]

private theorem trace_from_eval (p : I → V →ₗ[K] K) (hp : Function.Bijective (LinearMap.pi p))
    (f : Module.End K V) (c : I → K) (hc : ∀ i v, p i (f v) = c i * p i v) :
    LinearMap.trace K V f = ∑ i, c i := by
  classical
  let b := Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ hp)
  have he (v : V) (i : I) : b.repr v i = p i v := by simp [b]
  rw [LinearMap.trace_eq_matrix_trace _ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, he, hc, ← he]
  simp

end

namespace VB.IsPush

variable {X Y : Space} {f : AG.Hom Y X}

/-! ### Projection formula -/

section
variable {E : VB X} {F : VB Y} {δ : E.pull f ⟶ᵥ F}

private theorem tensorΓ (h : IsPush f E δ) (V : VB X) :
    Function.Bijective (fun s =>
      (δ.tensor (V.pull f).id).Γ ((E.tensor V).Γpull f s)) := by
  refine (bij_iff_of_square (homEquiv V.dual E).bijective
    (homEquiv (V.dual.pull f) F).bijective ?_).mpr (h.adj V.dual)
  intro u
  have he := Hom.hom_Γ_toSection (V.dual.pull f).id δ (u.pull f)
  unfold Hom.hom at he
  rw [Hom.id_dual] at he
  exact he

/-- Projection formula. -/
theorem tensor (h : IsPush f E δ) (V : VB X) :
    IsPush f (E.tensor V) (δ.tensor (V.pull f).id) :=
  isPush_iff.mpr fun U => tensorΓ (h.restrict U) (V.pull U.incl)

end

/-! ### Algebra structure on pushforward of trivial line -/

local notation "𝟙" => fun X => triv X Unit
variable {A : VB X} {ε : A.pull f ⟶ᵥ 𝟙 Y}

def char (f : AG.Hom Y X) (A : VB X) (ε : A.pull f ⟶ᵥ 𝟙 Y) {R : LR} (y : Y R) :
    (A.ι → R) →ₗ[R] R :=
  (LinearMap.proj ()).comp (ε.fiber ⟨R, y⟩)

/-- On fibers of f, the counit functionals separate points. -/
theorem separate [QCS X] (h : IsPush f A ε) (hf : f.IsAff) {R : LR} {y z : Y R}
    (e : f y = f z) (k : char f A ε y = char f A ε z) : y = z := by
  obtain ⟨U, hy, _, ha⟩ := QCS.affine_basis (X := X) (p := ⟨R, f y⟩) Filter.univ_mem
  have hz : (⟨R, f z⟩ : Point X) ∈ U := by rwa [← e]
  let y' : (f.pre U).space R := ⟨y, hy⟩
  let z' : (f.pre U).space R := ⟨z, hz⟩
  have := hf.affine_pre U
  suffices y' = z' from congrArg Subtype.val this
  apply Affine.point_ext
  intro s
  obtain ⟨t, ht⟩ := (h.restrict U).Γ.2 ((trivΓEquiv _ _).symm (fun _ => s))
  have ht' (w : (f.pre U).space R) :
      char f A ε w.val (fun i => t.val i (f.restrict U w)) = s.val w := by
    have hh := congrArg (fun a => ((𝟙 _).eval ⟨_, w⟩ a) ()) ht
    erw [Hom.eval_Γ, eval_Γpull] at hh
    exact hh
  have e' : f.restrict U y' = f.restrict U z' := Subtype.ext e
  rw [← ht', ← ht', e']
  exact LinearMap.congr_fun k _

def algebraUnit (h : IsPush f A ε) : 𝟙 X ⟶ᵥ A :=
  h.lift (𝟙 Y).id

theorem char_algebraUnit (h : IsPush f A ε) (y : Point Y) (r : Unit → y.R) :
    char f A ε y.x (h.algebraUnit.fiber (f.point y) r) = r () :=
  congrArg (fun k => k.fiber y r ()) (h.comp_lift (V := 𝟙 X) (𝟙 Y).id)

def scale {B : VB X} (δ : B ⟶ᵥ 𝟙 X) (V : VB X) : B.tensor V ⟶ᵥ V :=
  (unitTensor V).hom.comp (δ.tensor V.id)

theorem scale_tmul {B : VB X} (δ : B ⟶ᵥ 𝟙 X) (V : VB X) (x) (b) (v) :
    (scale δ V).fiber x (B.tmul V x b v) = δ.fiber x b () • v := by
  rw [scale, Hom.comp_fiber, LinearMap.comp_apply, Hom.tensor_tmul, unitTensor_tmul]
  rfl

theorem scale_push (h : IsPush f A ε) (V : VB X) :
    IsPush f (A.tensor V) (scale ε (V.pull f)) :=
  (h.tensor V).postIso (unitTensor _)

/-- Multiplication. -/
def algebraMul (h : IsPush f A ε) : A.tensor A ⟶ᵥ A :=
  h.lift (ε.comp (scale ε (A.pull f)))

theorem char_algebraMul (h : IsPush f A ε) (y : Point Y) (a b) :
    char f A ε y.x
      (h.algebraMul.fiber (f.point y) (A.tmul A _ a b)) =
      char f A ε y.x a * char f A ε y.x b := by
  refine Eq.trans (congrArg (fun k => k.fiber y ((A.pull f).tmul (A.pull f) y a b) ())
    (h.comp_lift (V := A.tensor A) (ε.comp (scale ε (A.pull f))))) ?_
  change ε.fiber y ((scale ε (A.pull f)).fiber y ((A.pull f).tmul (A.pull f) y a b)) () = _
  rw [scale_tmul, map_smul]
  rfl

def extend (h : IsPush f A ε) (V : VB X) : V ⟶ᵥ A.tensor V :=
  (h.algebraUnit.tensor V.id).comp (unitTensor V).inv

theorem extend_fiber_apply (h : IsPush f A ε) (V : VB X) (x) (v) :
    (h.extend V).fiber x v = A.tmul V x (h.algebraUnit.fiber x (fun _ => 1)) v := by
  rw [extend, Hom.comp_fiber, LinearMap.comp_apply, unitTensor_inv_fiber, Hom.tensor_tmul]
  rfl

theorem algebraMul_extend (h : IsPush f A ε) :
    h.algebraMul.comp (h.extend A) = A.id := by
  apply h.cancel
  refine Hom.ext fun y => LinearMap.ext fun a => funext fun _ => ?_
  change char f A ε y.x
    (h.algebraMul.fiber _ ((h.extend A).fiber (f.point y) a)) = char f A ε y.x a
  rw [extend_fiber_apply, char_algebraMul, char_algebraUnit, one_mul]

/-! ### Trace -/

def tr (h : IsPush f A ε) : A ⟶ᵥ 𝟙 X :=
  A.trace.comp h.algebraMul.curry

def leftMul (h : IsPush f A ε) (x : Point X) (a : A.Fiber x) : Module.End x.R (A.Fiber x) :=
  A.homFiber A x (h.algebraMul.curry.fiber x a)

theorem leftMul_apply (h : IsPush f A ε) (x) (a b) :
    h.leftMul x a b = h.algebraMul.fiber x (A.tmul A x a b) :=
  h.algebraMul.homFiber_curry a b

theorem tr_fiber_apply (h : IsPush f A ε) (x) (a) :
    h.tr.fiber x a () = LinearMap.trace x.R _ (h.leftMul x a) := by
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun x.R A.ι), LinearMap.toMatrix_eq_toMatrix']
  exact A.trace_fiber_eq (p := x) (h.algebraMul.curry.fiber x a)

theorem tr_algebraUnit (h : IsPush f A ε) (x : Point X) :
    h.tr.fiber x (h.algebraUnit.fiber x (fun _ => 1)) () = A.rank := by
  have left : h.leftMul x (h.algebraUnit.fiber x (fun _ => 1)) = LinearMap.id := by
    refine LinearMap.ext fun b => ?_
    rw [leftMul_apply, ← extend_fiber_apply]
    exact congrArg (fun k => k.fiber x b) h.algebraMul_extend
  rw [tr_fiber_apply, left, LinearMap.trace_id, A.finrank_fiber]

theorem scale_extend (h : IsPush f A ε) (V : VB X) :
    (scale h.tr V).comp (h.extend V) = (A.rank : O X) • V.id := by
  refine Hom.ext fun x => LinearMap.ext fun v => ?_
  rw [Hom.comp_fiber, LinearMap.comp_apply, extend_fiber_apply, scale_tmul,
      tr_algebraUnit, Hom.osmul_fiber]
  change _ = x.eval (A.rank : O X) • v
  rw [map_natCast]

/-! ### Split fiber formula -/

section
variable [QCS X] {K : Type} [Field K] {I : Type} [Fintype I]
  (x : X (.of K)) (y : I → Y (.of K))

theorem tr_split (h : IsPush f A ε) (hf : f.IsAff)
    (hc : A.rank = Fintype.card I) (hy : Function.Injective y) (hfib : ∀ i, f (y i) = x)
    (a : A.ι → K) :
    h.tr.fiber ⟨_, x⟩ a () = ∑ i, char f A ε (y i) a := by
  let p : I → (A.ι → K) →ₗ[K] K := fun i => char f A ε (y i)
  let mul (z : X (.of K)) : (A.ι → K) → Module.End K (A.ι → K) := h.leftMul ⟨_, z⟩
  let e (z : X (.of K)) : A.ι → K := h.algebraUnit.fiber ⟨_, z⟩ (fun _ => 1)
  have he (i) : p i (e x) = 1 := by
    rw [← hfib i]
    exact h.char_algebraUnit ⟨_, y i⟩ (fun _ => 1)
  have hm (i) (a b) : p i (mul x a b) = p i a * p i b := by
    rw [← hfib i]
    exact (congrArg (p i) (h.leftMul_apply ⟨_, f (y i)⟩ a b)).trans (h.char_algebraMul ⟨_, y i⟩ a b)
  have hp : Function.Injective p :=
    fun i j k => hy (h.separate hf ((hfib i).trans (hfib j).symm) k)
  have bij := eval_bijective
    (by rw [Module.finrank_fintype_fun_eq_card]; exact hc) (mul x) (e x) p hp he hm
  rw [tr_fiber_apply]
  exact trace_from_eval p bij (mul x a) (fun i => p i a) (fun i => hm i a)

theorem scale_split (h : IsPush f A ε) (hf : f.IsAff)
    (hc : A.rank = Fintype.card I) (hy : Function.Injective y) (hfib : ∀ i, f (y i) = x)
    (V : VB X) (w) :
    (scale h.tr V).fiber ⟨_, x⟩ w =
      ∑ i, ((scale ε (V.pull f)).fiber ⟨_, y i⟩ w : V.ι → K) := by
  let a : ((A.tensor V).ι → K) →ₗ[K] (V.ι → K) := (scale h.tr V).fiber ⟨_, x⟩
  let b : I → ((A.tensor V).ι → K) →ₗ[K] (V.ι → K) :=
    fun i => (scale ε (V.pull f)).fiber ⟨_, y i⟩
  suffices hh : a = ∑ i, b i by
    change a w = ∑ i, b i w
    rw [hh, LinearMap.sum_apply]
  refine tensor_ext A V ⟨_, x⟩ fun u v => ?_
  have ha : a (A.tmul V ⟨_, x⟩ u v) = h.tr.fiber ⟨_, x⟩ u () • v := scale_tmul ..
  have hb (i) : b i (A.tmul V ⟨_, x⟩ u v) = char f A ε (y i) u • v :=
    scale_tmul ε (V.pull f) ⟨_, y i⟩ u v
  rw [ha, tr_split x y h hf hc hy hfib, Finset.sum_smul, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (hb i).symm

end
end VB.IsPush

namespace Hom.FLF
open VB.IsPush
variable {X Y : Space} [QCS Y] {f : Hom X Y} {d : ℕ}

/-- For a finite locally free map, trace a section of a pulled back
bundle. Evaluation is the sum over any field fiber split as d points. -/
theorem trace (hf : f.FLF d) (V : VB Y) {s : (V.pull f).Raw} (hs : (V.pull f).Section s) :
    ∃ t : V.Raw, V.Section t ∧ ∀ (K : Type) [Field K] (y : Y (.of K))
      {ι : Type} [Fintype ι] (x : ι → X (.of K)),
      Fintype.card ι = d → Function.Injective x → (∀ i, f (x i) = y) →
      ∀ j, t j y = ∑ i, s j (x i) := by
  obtain ⟨A, ε, h, hr⟩ := hf.exists_isPush (VB.triv X Unit)
  rw [VB.rank_triv, Fintype.card_unit, mul_one] at hr
  obtain ⟨u, hu⟩ := (h.scale_push V).Γ.2 ⟨s, hs⟩
  let t := (scale h.tr V).Γ u
  refine ⟨t.val, t.isSection, fun K _ y ι _ x hc hx hfib j => ?_⟩
  have hu' (i) :
      (scale ε (V.pull f)).fiber ⟨_, x i⟩ ((A.tensor V).eval ⟨_, y⟩ u) j = s j (x i) := by
    rw [← hfib i]
    have k := congrArg (fun t => (V.pull f).eval ⟨_, x i⟩ t j) hu
    erw [VB.Hom.eval_Γ, VB.eval_Γpull] at k
    exact k
  change V.eval ⟨_, y⟩ ((scale h.tr V).Γ u) j = _
  rw [VB.Hom.eval_Γ, scale_split y x h hf.isAff (hr.trans hc.symm) hx hfib]
  erw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hu' i

/-- If degree is invertible, V is a retract of the push of pull. -/
theorem retract (hf : f.FLF d) (hu : IsUnit (d : O Y)) (V : VB Y) :
    ∃ (W : VB Y) (ε : W.pull f ⟶ᵥ V.pull f), VB.IsPush f W ε ∧
      ∃ (i : V ⟶ᵥ W) (r : W ⟶ᵥ V), r.comp i = V.id := by
  obtain ⟨A, ε, h, hr⟩ := hf.exists_isPush (VB.triv X Unit)
  rw [VB.rank_triv, Fintype.card_unit, mul_one] at hr
  refine ⟨_, _, h.scale_push V, h.extend V, (hu.unit⁻¹).val • scale h.tr V, ?_⟩
  rw [VB.Hom.osmul_comp, scale_extend, hr, smul_smul]
  rw [show (hu.unit⁻¹).val * (d : O Y) = 1 from hu.unit.inv_mul, one_smul]

end Hom.FLF
end OAI.NumberTheory.BSD.AG
