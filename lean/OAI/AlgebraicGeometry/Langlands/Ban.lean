module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import OAI.NumberTheory.Langlands.UnitBall
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Uniform limit of perfected affinoid functions

A Banach algebra over an algebraically closed complete ultrametric field K,
with the sup norm on classical points. We use the exponential characteristic,
though all applications here are in positive characteristic.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands

universe u v

variable (K : Type u) (A : Type v) [NontriviallyNormedField K]
  [NormedCommRing A] [NormedAlgebra K A]

local notation "X" => A →ₐ[K] K
local notation "q" => ringExpChar K

namespace Ban

variable {K A}

@[expose] public def Approx (f : (X) → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ a : A, ∃ g : (X) → K, ∀ x,
    g x ^ (q ^ n) = x a ∧ dist (f x) (g x) ≤ ε

end Ban

section

local instance : TopologicalSpace (X) := ⊥
local instance : DiscreteTopology (X) := ⟨rfl⟩
open BoundedContinuousFunction
local notation "V" => (X) →ᵇ K

private def seed : Subalgebra K V where
  carrier := {f | ∃ n : ℕ, ∃ a : A, ∀ x, f x ^ (q ^ n) = x a}
  add_mem' := by
    rintro f g ⟨n, a, hf⟩ ⟨m, b, hg⟩
    use n+m, a ^ (q^m) + b ^ (q^n)
    intro x
    rw [BoundedContinuousFunction.add_apply, add_pow_expChar_pow, pow_add, pow_mul, hf,
      mul_comm (q^n), pow_mul, hg]
    simp only [map_add, map_pow]
  mul_mem' := by
    rintro f g ⟨n, a, hf⟩ ⟨m, b, hg⟩
    use n+m, a ^ (q^m) * b ^ (q^n)
    intro x
    rw [mul_apply, mul_pow, pow_add, pow_mul, hf, mul_comm (q^n), pow_mul, hg]
    simp only [map_mul, map_pow]
  algebraMap_mem' c := ⟨0, algebraMap _ _ c, fun x => by rw [pow_zero, pow_one, x.commutes]; rfl⟩

private def hull := (seed K A).topologicalClosure

public structure Ban.Core (K : Type u) [NontriviallyNormedField K] where
  carrier : Type (max u v)
  [ring : NormedCommRing carrier]
  [alg : NormedAlgebra K carrier]

public def Ban.core : Ban.Core.{u, v} K where
  carrier := ↥(hull K A)

@[expose] public def Ban := (Ban.core K A).carrier

namespace Ban

variable {K A}

public instance : NormedCommRing (Ban K A) := (core K A).ring

public instance : NormedAlgebra K (Ban K A) := (core K A).alg

public instance [CompleteSpace K] : CompleteSpace (Ban K A) :=
  IsClosed.completeSpace_coe (s := (hull K A : Set V)) (hs := isClosed_closure)

private def repr (f : Ban K A) : V := (f : hull K A).1

public def eval (x : X) : Ban K A →ₐ[K] K where
  toFun f := repr f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[ext] public theorem ext {f g : Ban K A} (h : ∀ x, eval x f = eval x g) : f = g :=
  Subtype.ext (BoundedContinuousFunction.ext h)

public theorem norm_le_iff {f : Ban K A} {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ x, ‖eval x f‖ ≤ r :=
  norm_le (f := repr f) hr

public theorem approx (f : Ban K A) : Approx (fun x => eval x f) := by
  intro ε hε
  obtain ⟨g, ⟨n, a, hg⟩, hd⟩ := (Metric.mem_closure_iff (s := (seed K A : Set V))).mp
    (f : hull K A).2 ε hε
  exact ⟨n, a, g, fun x => ⟨hg x, (dist_le hε.le).mp hd.le x⟩⟩

variable [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

private lemma bounded {f : (X) → K} {a : A} {n : ℕ} (hf : ∀ x, f x ^ q ^ n = x a) (x) :
    ‖f x‖ ≤ max 1 ‖a‖ := by
  rcases le_total ‖f x‖ 1 with h|h
  · exact h.trans (le_max_left ..)
  have hq : 0 < q ^ n := pow_pos (expChar_pos K _) _
  calc
    ‖f x‖ ≤ ‖f x‖ ^ q ^ n := le_self_pow₀ h hq.ne'
    _ = ‖x a‖ := by rw [← norm_pow, hf]
    _ ≤ ‖a‖ := (Berk.pt x).le_norm a
    _ ≤ _ := le_max_right ..

public theorem exists_of_approx {f : (X) → K} (hf : Approx f) :
    ∃ g : Ban K A, ∀ x, eval x g = f x := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖f x‖ ≤ C := by
    obtain ⟨n, a, g, h⟩ := hf 1 one_pos
    refine ⟨1 + max 1 ‖a‖, fun x => (norm_le_norm_sub_add _ (g x)).trans
      (add_le_add ?_ (bounded (fun x => (h x).1) x))⟩
    exact (dist_eq_norm_sub ..).symm.trans_le (h x).2
  let F : V := ofNormedAddCommGroup f continuous_of_discreteTopology C hC
  refine ⟨⟨F, Metric.mem_closure_iff.mpr ?_⟩, fun _ => rfl⟩
  intro ε hε
  obtain ⟨n, a, g, h⟩ := hf _ (half_pos hε)
  refine ⟨ofNormedAddCommGroup g continuous_of_discreteTopology _
    (bounded (fun x => (h x).1)), ⟨n, a, fun x => (h x).1⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact (dist_le (half_pos hε).le).mpr fun x => (h x).2

end Ban

end

@[expose] public section

namespace Ban

variable {K A}

@[fun_prop] lemma continuous_eval (x : X) : Continuous (eval x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    simpa [dist_eq_norm_sub] using (norm_le_iff (norm_nonneg (f-g))).mp le_rfl x).continuous

lemma norm_eval_le (x : X) (f : Ban K A) : ‖eval x f‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg _)).mp le_rfl x

instance [IsUltrametricDist K] : IsUltrametricDist (Ban K A) := by
  refine ⟨fun f g h => ?_⟩
  rw [dist_eq_norm_sub, norm_le_iff (le_sup_of_le_left dist_nonneg)]
  intro x
  rw [map_sub, ← dist_eq_norm_sub]
  exact (IsUltrametricDist.dist_triangle_max _ (eval x g) _).trans (max_le_max
    (by simpa [dist_eq_norm_sub] using norm_eval_le x (f-g))
    (by simpa [dist_eq_norm_sub] using norm_eval_le x (g-h)))

variable [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

def mk {f : (X) → K} (hf : Approx f) : Ban K A := (exists_of_approx hf).choose

@[simp] theorem eval_mk {f : (X) → K} (hf : Approx f) (x : X) : eval x (mk hf) = f x :=
  (exists_of_approx hf).choose_spec x

set_option backward.isDefEq.respectTransparency.types false in
variable (K A) in
def of : A →ₐ[K] Ban K A where
  toFun a := mk (f := fun x => x a)
    (fun _ h => ⟨0, a, fun x => x a, fun _ => ⟨by simp, by simpa using h.le⟩⟩)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp
  commutes' _ := by ext; simp

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem eval_of (x : X) (a : A) : eval x (of K A a) = x a := by simp [of]

lemma norm_of_le (a : A) : ‖of K A a‖ ≤ ‖a‖ :=
  (norm_le_iff (norm_nonneg _)).mpr fun x => (eval_of x a).symm ▸ (Berk.pt x).le_norm a

variable {B C : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid K B]
  [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C] [CompleteSpace C] [Affinoid K C]

def map (g : A →ₐ[K] B) : Ban K A →ₐ[K] Ban K B where
  toFun f := mk (f := fun x => eval (x.comp g) f) (by
    intro ε hε; obtain ⟨n, a, h, H⟩ := approx f ε hε
    exact ⟨n, g a, fun x => h (x.comp g), fun x => H (x.comp g)⟩)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp
  commutes' _ := by ext; simp

section

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

@[simp] theorem eval_map (x : B →ₐ[K] K) (g : A →ₐ[K] B) (f) :
    eval x (map g f) = eval (x.comp g) f := by simp [map]

lemma norm_map_le (g : A →ₐ[K] B) (f) : ‖map g f‖ ≤ ‖f‖ := by
  rw [norm_le_iff (norm_nonneg _)]
  intro x; rw [eval_map]; exact norm_eval_le _ _

end

@[simp] lemma map_of (g : A →ₐ[K] B) (a) : map g (of K A a) = of K B (g a) := by ext; simp
@[simp] lemma map_id (f) : map (AlgHom.id K A) f = f := by ext; simp

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
lemma map_comp (g : A →ₐ[K] B) (h : B →ₐ[K] C) (f) :
    map (h.comp g) f = map h (map g f) := by ext; simp [AlgHom.comp_assoc]

variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

instance : PerfectRing (Ban K A) p := by
  have hpow : Function.Bijective (fun t : K => t ^ p) := PerfectRing.bijective_frobenius
  have : ExpChar K p := .prime Fact.out
  choose r hr using hpow.2
  change ∀ b, r b ^ p = b at hr
  refine ⟨?_, ?_⟩
  · intro f g h
    ext x; apply hpow.1
    simpa using congrArg (eval x) h
  · intro f
    have happ : Approx (fun x => r (eval x f)) := by
      intro ε hε
      obtain ⟨n, a, g, h⟩ := approx f _ (pow_pos hε p)
      refine ⟨n+1, a, fun x => r (g x), fun x => ⟨?_, ?_⟩⟩
      · rw [pow_succ', pow_mul, show r (g x) ^ q = _ from (ringExpChar.eq K p).symm ▸ hr (g x)]
        exact (h x).1
      · apply le_of_pow_le_pow_left₀ (expChar_pos K p).ne' hε.le
        beta_reduce
        rw [dist_eq_norm_sub, ← norm_pow, sub_pow_expChar, hr, hr, ← dist_eq_norm_sub]
        exact (h x).2
    refine ⟨mk happ, ?_⟩
    ext x; simp [hr]

end Ban

namespace Ban

open NumberTheory.Langlands

variable {K A} [Nontrivial (Ban K A)]

instance : NormOneClass (Ban K A) where
  norm_one := by
    apply le_antisymm
    · rw [norm_le_iff zero_le_one]; intro x; simp
    · by_contra! h
      have : (0 : Ban K A) = 1 := by
        ext x
        exact False.elim ((norm_eval_le x 1).trans_lt h |>.ne (by simp))
      exact zero_ne_one this

instance {p : ℕ} [CharP K p] : CharP (Ban K A) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff K p,
      ← (algebraMap K (Ban K A)).injective.eq_iff, map_natCast, map_zero]

instance : NormPowClass (Ban K A) where
  norm_pow_eq f n := by
    obtain (rfl|hn) := eq_or_ne n 0
    · simp
    let c := ‖f ^ n‖ ^ ((n:ℝ)⁻¹)
    have h : c ^ n = ‖f ^ n‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hn
    refine (norm_pow_le ..).antisymm ?_
    rw [← h]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hc : 0 ≤ c := Real.rpow_nonneg (norm_nonneg _) _
    rw [norm_le_iff hc]
    intro x
    apply le_of_pow_le_pow_left₀ hn hc
    rw [h, ← norm_pow, ← map_pow]
    exact norm_eval_le ..

end Ban

end
end OAI.AlgebraicGeometry.Langlands

namespace OAI.AlgebraicGeometry.Langlands.Ban

public instance {K A : Type} [NontriviallyNormedField K] [NormedCommRing A]
    [NormedAlgebra K A] [IsUltrametricDist K] [CompleteSpace K]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] [IsAlgClosed K]
    [Nontrivial A] : Nontrivial (Ban K A) := by
  obtain ⟨x⟩ := Affinoid.nonempty_pt (A := A) K
  exact ⟨0, 1, fun h => zero_ne_one' K (by simpa using congrArg (eval x) h)⟩

end OAI.AlgebraicGeometry.Langlands.Ban
