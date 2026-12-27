module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
public import Mathlib.Algebra.Polynomial.Roots

/-! # Powers, slopes and symmetrization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Cord
open scoped TensorProduct

variable {G : Mesh}

/-- An augmentation and its affine hyperplane. -/
structure Rise (G : Mesh) where
  V : Cord G
  ε : ∀ v, V v →ₗ[ℚ] ℚ
  hom : V.Hom (unit G) ε
  sat : ∀ v, ∃ x, ε v x = 1

namespace Rise
variable (A : Rise G) {v : G.V}

abbrev level (v) := {x : A.V v // A.ε v x = 1}

instance (v) : Nonempty (A.level v) :=
  let ⟨x,h⟩ := A.sat v
  ⟨⟨x,h⟩⟩

@[instance_reducible]
def power : ℕ → Cord G
  | 0 => unit G
  | n+1 => (power n).tensor A.V

def diag : ∀ n, A.V v → A.power n v
  | 0, _ => (1:ℚ)
  | n+1, x => diag n x ⊗ₜ[ℚ] x

lemma diag_step (n) (x : A.V v) : A.diag (n+1) x = A.diag n x ⊗ₜ[ℚ] x := rfl

lemma diag_smul (n) (x : A.V v) (c : ℚ) :
    A.diag n (c • x) = c^n • A.diag n x := by
  induction n with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [diag_step, diag_step, ih, pow_succ,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]

/-- Sum insertions of last letter into a fixed word. -/
def snow : ∀ n v, Module.End ℚ (A.power (n+1) v)
  | 0, _ => LinearMap.id
  | n+1, v => LinearMap.id + ((snow n v).rTensor (A.V v) ∘ₗ (TensorProduct.rightComm ℚ
      (A.power n v) (A.V v) (A.V v)).toLinearMap)

lemma hom_snow (n) : (A.power (n+1)).Hom (A.power (n+1)) (A.snow n) := by
  induction n with
  | zero => exact hom_id _
  | succ n ih =>
    exact (hom_id _).add ((ih.rTensor A.V).comp (over_rightComm (A.power n) A.V A.V))

lemma snow_step (n) (u : A.power n v) (x y : A.V v) :
    A.snow (n+1) v (u ⊗ₜ[ℚ] x ⊗ₜ[ℚ] y) =
      (u ⊗ₜ[ℚ] x ⊗ₜ[ℚ] y) + (A.snow n v (u ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] x) := by
  erw [snow, LinearMap.add_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    TensorProduct.rightComm_tmul,LinearMap.rTensor_tmul]
  rfl

open Polynomial

lemma slope (x y : A.V v) (n) (f : A.power (n+1) v →ₗ[ℚ] ℚ) :
    ∃ p : ℚ[X], (∀ t, p.eval t = f (A.diag (n+1) (x+t • y))) ∧
      p.coeff 1 = f (A.snow n v (A.diag n x ⊗ₜ[ℚ] y)) := by
  induction n with
  | zero =>
    let a := A.diag 0 x
    refine ⟨C (f (a ⊗ₜ[ℚ] x)) + X * C (f (a ⊗ₜ[ℚ] y)), fun t => ?_, ?_⟩
    · rw [eval_add,eval_C,eval_mul,eval_X,eval_C,diag_step,
        TensorProduct.tmul_add,TensorProduct.tmul_smul,map_add,map_smul]
      rfl
    · rw [coeff_add,coeff_C_succ,coeff_X_mul,coeff_C_zero,zero_add]; rfl
  | succ n ih =>
    let g z := f ∘ₗ (TensorProduct.mk ℚ (A.power (n+1) v) (A.V v)).flip z
    obtain ⟨p,e,s⟩ := ih (g x)
    obtain ⟨q,d,_⟩ := ih (g y)
    refine ⟨p + X*q,fun t => ?_,?_⟩
    · rw [eval_add,eval_mul,eval_X,e,d, A.diag_step (n+1),
        TensorProduct.tmul_add,TensorProduct.tmul_smul,map_add,map_smul]
      rfl
    · rw [coeff_add, coeff_X_mul,s, coeff_zero_eq_eval_zero,d,zero_smul,add_zero,
        A.diag_step n, snow_step,map_add,add_comm]
      rfl


def heap (n) (v) : Submodule ℚ (A.power n v) :=
  Submodule.span ℚ (Set.range (fun x : A.level v => A.diag n x.val))

lemma diag_mem (n) (x : A.V v) (hx : A.ε v x ≠ 0) : A.diag n x ∈ A.heap n v := by
  let c := A.ε v x
  have a : A.ε v (c⁻¹ • x) = 1 := by rw [map_smul,smul_eq_mul, inv_mul_cancel₀ hx]
  have k : A.diag n (c⁻¹ • x) ∈ A.heap n v := Submodule.subset_span ⟨⟨_,a⟩,rfl⟩
  rwa [diag_smul, Submodule.smul_mem_iff _ (pow_ne_zero _ (inv_ne_zero hx))] at k

lemma snow_mem (n) (x : A.level v) (y : A.V v) :
    A.snow n v (A.diag n x.val ⊗ₜ[ℚ] y) ∈ A.heap (n+1) v := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := A.heap (n+1) v),
    Submodule.mem_dualCoannihilator]
  intro f hf
  obtain ⟨p,e,s⟩ := A.slope x.val y n f
  let q := 1 + X*C (A.ε v y)
  have nz : q ≠ 0 := fun h => by simpa [q] using congrArg (Polynomial.eval 0) h
  have : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  have z : p=0 := by
    apply (mul_eq_zero.mp (show p*q = 0 from Polynomial.funext fun t => ?_)).resolve_right nz
    rw [eval_mul,eval_zero,e]
    by_cases h : q.eval t = 0
    · rw [h,mul_zero]
    rw [(Submodule.mem_dualAnnihilator f).mp hf _ (A.diag_mem _ _ ?_),zero_mul]
    simpa only [q,x.property,map_add,map_smul,smul_eq_mul,eval_add,eval_one,
      eval_mul,eval_X,eval_C] using h
  rw [← s,z,coeff_zero]

lemma snow_diag (x : A.V v) (n) :
    A.snow n v (A.diag (n+1) x) = ((n:ℚ)+1) • A.diag (n+1) x := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_add (1:ℚ),one_smul]; rfl
  | succ n ih =>
    rw [diag_step,diag_step,snow_step,← diag_step,ih,Nat.cast_succ,
      add_comm ((n:ℚ)+1),add_smul (1:ℚ),one_smul,TensorProduct.smul_tmul']

/-- Symmetrization retracting onto the span of diagonal powers,
even just diagonal powers of level-one vectors. -/
def frost : ∀ n v, Module.End ℚ (A.power n v)
  | 0, _ => LinearMap.id
  | n+1, v => ((n:ℚ)+1)⁻¹ • (A.snow n v ∘ₗ (frost n v).rTensor (A.V v))

lemma hom_frost (n) : (A.power n).Hom (A.power n) (A.frost n) := by
  induction n with
  | zero => exact hom_id _
  | succ n ih => exact ((A.hom_snow n).comp (ih.rTensor A.V)).smul _

lemma frost_diag (x : A.V v) (n) :
    A.frost n v (A.diag n x) = A.diag n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    erw [diag_step,frost,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.rTensor_tmul,ih,← diag_step,snow_diag,← mul_smul,
      inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),one_smul]

lemma frost_mem (n) (x : A.power n v) : A.frost n v x ∈ A.heap n v := by
  induction n with
  | zero =>
    obtain ⟨u,hu⟩ := A.sat v
    change ℚ at x
    have k := (A.heap 0 v).smul_mem (x:ℚ) (A.diag_mem 0 u (by rw [hu]; exact one_ne_zero))
    change (x:ℚ) * 1 ∈ A.heap 0 v at k
    rwa [mul_one] at k
  | succ n ih =>
    change A.power n v ⊗[ℚ] A.V v at x
    induction x with
    | add _ _ i j => rw [map_add]; exact add_mem i j
    | tmul y z =>
      erw [frost,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.rTensor_tmul]
      apply Submodule.smul_mem
      have k : A.heap n v ≤ (A.heap (n+1) v).comap
          (A.snow n v ∘ₗ (TensorProduct.mk ℚ (A.power n v) (A.V v)).flip z) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u,rfl⟩
        exact A.snow_mem n u z
      exact k (ih y)

lemma partition (m n : ℕ) :
    ∃ f, (A.power (m+n)).Hom ((A.power m).tensor (A.power n)) f ∧
      ∀ v x, f v (A.diag (m+n) x) = A.diag m x ⊗ₜ[ℚ] A.diag n x := by
  induction n with
  | zero =>
    refine ⟨_, (over_rid (A.power m)).symm, fun _ _ => ?_⟩
    rfl
  | succ n ih =>
    obtain ⟨f,h,e⟩ := ih
    refine ⟨_, (over_assoc (A.power m) (A.power n) A.V).comp (h.rTensor A.V), fun v x => ?_⟩
    change TensorProduct.assoc ℚ (A.power m v) (A.power n v) (A.V v)
      ((f v).rTensor (A.V v) (A.diag (m+n) x ⊗ₜ[ℚ] x)) = _
    rw [LinearMap.rTensor_tmul,e,TensorProduct.assoc_tmul]
    rfl

end Rise

universe u

/-- A test family: a variable ranging over a single augmentation
hyperplane, related to an external parameter. -/
structure Lens (D : G.V → Type u) where
  A : Rise G
  relates : ∀ v, A.level v → D v → Prop
  total : ∀ v x, ∃ p, relates v x p

namespace Lens
variable {D : G.V → Type u} (R : Lens D)

def Through (X : Cord G) (x : ∀ v, D v → X v) (n : ℕ) : Prop :=
  ∃ f, (R.A.power n).Hom X f ∧
    ∀ v b p, R.relates v b p → f v (R.A.diag n b.val) = x v p

def Play (X : Cord G) (x : ∀ v, D v → X v) : Prop :=
  ∃ n, R.Through X x n

lemma linear {X : Cord G} {g} (hg : R.A.V.Hom X g) {x}
    (e : ∀ v b p, R.relates v b p → g v b.val = x v p) : R.Play X x := by
  refine ⟨1,_,hg.comp (over_lid R.A.V),fun v b p h => ?_⟩
  change g v (TensorProduct.lid ℚ (R.A.V v) ((1:ℚ) ⊗ₜ b.val)) = _
  rw [TensorProduct.lid_tmul,one_smul,e _ _ p h]

lemma fixed {X : Cord G} {z} (hz : X.Fixed z) :
    R.Play X (fun v _ => z v) :=
  ⟨0,_,hz.hom,fun _ _ _ _ => one_smul ℚ _⟩

variable {R} {X Y Z : Cord G}

lemma Through.mono {x n m} (h : R.Through X x n) (l : n ≤ m) : R.Through X x m := by
  induction l with
  | refl => exact h
  | @step m _ ih =>
    obtain ⟨f,hf,e⟩ := ih
    refine ⟨_,(over_rid X).comp (hf.tensor R.A.hom),fun v b p k => ?_⟩
    change TensorProduct.rid ℚ (X v)
      (TensorProduct.map (f v) (R.A.ε v) (R.A.diag m b.val ⊗ₜ[ℚ] b.val)) = _
    rw [TensorProduct.map_tmul,e v b p k,b.property,TensorProduct.rid_tmul,one_smul]

lemma Play.post {x f} (hx : R.Play X x) (hf : X.Hom Y f) :
    R.Play Y (fun v p => f v (x v p)) :=
  let ⟨n,_,h,e⟩ := hx
  ⟨n,_,hf.comp h,fun v b p k => congrArg (f v) (e v b p k)⟩


lemma Play.add {x y} (hx : R.Play X x) (hy : R.Play X y) :
    R.Play X (fun v p => x v p + y v p) := by
  obtain ⟨m,h⟩ := hx
  obtain ⟨n,j⟩ := hy
  obtain ⟨_,hf,e⟩ := h.mono (le_max_left m n)
  obtain ⟨_,hg,g⟩ := j.mono (le_max_right m n)
  exact ⟨max m n,_,hf.add hg,fun v b p k => congrArg₂ (· + ·) (e v b p k) (g v b p k)⟩

lemma Play.pair {x y f} (hx : R.Play X x) (hy : R.Play Y y) (hf : X.Pair Y Z f) :
    R.Play Z (fun v p => f v (x v p) (y v p)) := by
  obtain ⟨m,u,h,e⟩ := hx
  obtain ⟨n,w,g,i⟩ := hy
  obtain ⟨_,a,s⟩ := R.A.partition m n
  refine ⟨m+n,_,hf.lift.comp ((h.tensor g).comp a),fun v b p k => ?_⟩
  refine (congrArg (fun z => TensorProduct.lift (f v)
    (TensorProduct.map (u v) (w v) z)) (s v b.val)).trans ?_
  exact (congrArg (TensorProduct.lift (f v)) (TensorProduct.map_tmul (u v) (w v) _ _)).trans
    ((TensorProduct.lift.tmul (f' := f v) _ _).trans
      (congrArg₂ (fun a b => f v a b) (e v b p k) (i v b p k)))


/-- If we lift the value through a monomorphism, we can lift the
polarized realization too (after symmetrizing its argument). -/
lemma of_embedding {f} (hf : X.Hom Y f) (inj : ∀ v, Function.Injective (f v))
    {x} (h : R.Play Y (fun v p => f v (x v p))) : R.Play X x := by
  choose g e using fun v => (f v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inj v))
  have left v y : g v (f v y) = y := DFunLike.congr_fun (e v) y
  obtain ⟨n,j,hj,s⟩ := h
  refine ⟨n, (fun v => g v ∘ₗ j v ∘ₗ R.A.frost n v),
    hf.of_injective inj ((hj.comp (R.A.hom_frost n)).congr_apply ?_),
    fun v b p k => ?_⟩
  · intro v z
    have u : R.A.heap n v ≤ LinearMap.ker (j v - (f v ∘ₗ g v ∘ₗ j v)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      obtain ⟨p,k⟩ := R.total v b
      rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,
        LinearMap.comp_apply,s v b p k,left,sub_self]
    exact sub_eq_zero.mp (u (R.A.frost_mem n z))
  · rw [LinearMap.comp_apply,LinearMap.comp_apply,R.A.frost_diag,s v b p k,left]

end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
