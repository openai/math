module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ScalarExtension

/-!
# Scaled endomorphisms of total cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u

variable {k E : Type} [Field k] [Field E] {H : Coh.{u} k E} {A : SchFT k}

structure Bounded (H : Coh.{u} k E) (A : SchFT k) (N : ℕ) : Prop where
  finite (i : ℤ) : Module.Finite E (H.g A i)
  van (i : ℤ) (hi : i < 0 ∨ N < i) : Subsingleton (H.g A i)

structure Op (H : Coh.{u} k E) (A : SchFT k) where
  act (i : ℤ) : Module.End E (H.g A i)
  one : act 0 (H.one A) = H.one A
  mul {i j n : ℤ} (h : i+j=n) (x : H.g A i) (y : H.g A j) :
    act n (H.cup A h x y) = H.cup A h (act i x) (act j y)

namespace Op

variable (F : Op H A)

def total : Module.End E (H.Total A) :=
  Coh.mapTotalₛₗ F.act


lemma total_incl (i : ℤ) (x : H.g A i) : F.total (H.incl A i x) = H.incl A i (F.act i x) :=
  Coh.mapTotalₛₗ_incl ..

lemma maps : Coh.Maps (fun i => (F.act i).toAddMonoidHom) :=
  ⟨F.one, F.mul⟩

lemma total_one : F.total 1 = 1 :=
  F.maps.mapTotal_one

lemma total_mul (x y : H.Total A) : F.total (x*y) = F.total x * F.total y :=
  F.maps.mapTotal_mul x y

def scale (t : Eˣ) : Op H A where
  act i := ((t^i : Eˣ) : E) • (1 : Module.End _ _)
  one := by simp
  mul := by
    rintro i j n rfl x y
    simp only [LinearMap.smul_apply, Module.End.one_apply, zpow_add, Units.val_mul,
      map_smul, smul_smul, mul_comm]

def twist (n : ℕ) (t : Eˣ) : Op H A where
  act i := (scale t).act i * F.act i ^ n
  one := by
    rw [Module.End.mul_apply, Module.End.pow_apply, Function.iterate_fixed F.one,
      (scale t).one]
  mul {i j l} h x y := by
    simp only [Module.End.mul_apply, ← (scale t).mul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, ih, F.mul]


lemma twist_act (n : ℕ) (t : Eˣ) (i : ℤ) :
    (F.twist n t).act i = ((t^i : Eˣ) : E) • F.act i ^ n := by
  ext
  rfl

end Op

variable {N : ℕ}

namespace Bounded

variable (h : Bounded H A N)
include h

lemma total_finite : Module.Finite E (H.Total A) := by
  let := h.finite
  exact Module.Finite.of_injective
    (LinearMap.pi (fun i : Fin (N+1) => H.proj A i.val)) fun x y hxy =>
    Coh.Total.ext fun i => by
      by_cases hi : i < 0 ∨ N < i
      · exact (h.van i hi).elim ..
      · lift i to ℕ using (by omega)
        exact congrFun hxy (⟨i,by omega⟩ : Fin (N+1))

lemma trace (F : Op H A) : LinearMap.trace E _ F.total =
    ∑ i ∈ Finset.range (N+1), LinearMap.trace E _ (F.act i) := by
  have he : F.total = ∑ i ∈ Finset.range (N+1), H.incl A i ∘ₗ F.act i ∘ₗ H.proj A i := by
    ext x i
    by_cases hi : i < 0 ∨ N < i
    · exact (h.van i hi).elim ..
    lift i to ℕ using (by omega)
    rw [Op.total, Coh.proj_mapTotalₛₗ, LinearMap.sum_apply, map_sum,
      Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, Coh.proj_incl]
    · intro j _ hji
      rw [LinearMap.comp_apply, Coh.proj_incl_ne _ _ (by omega)]
  let := h.finite
  let := h.total_finite
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  ext
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Coh.proj_incl]

end Bounded

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf
