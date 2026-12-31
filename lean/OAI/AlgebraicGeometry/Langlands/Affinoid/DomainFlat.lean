module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.Affinoid.AnalyticLocalization

import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.AffinoidNullstellensatz
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Affinoid domains are flat

Via jets: domains induce isomorphisms on infinitesimal neighborhoods
of maximal ideals, by universal property.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Ideal.Quotient

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable (K) in
include K in
private lemma le_of_max (m : Ideal A) (hm : m.IsMaximal)
    {x y : Berk A} (hx : ∀ a ∈ m, x a = 0) (hy : ∀ a ∈ m, y a = 0) (a) :
    x a ≤ y a := by
  let f := liftₐ m (x.val K) (fun b hb => (x.val_eq_zero K b).mpr (hx b hb))
  let g := liftₐ m (y.val K) (fun b hb => (y.val_eq_zero K b).mpr (hy b hb))
  have := finite_quotient K m hm
  let := Ideal.Quotient.field m
  let e := LinearEquiv.ofInjective g.toLinearMap g.injective
  let l := LinearMap.toContinuousLinearMap (f.toLinearMap.comp e.symm.toLinearMap)
  obtain ⟨c,-,hc⟩ := l.bound
  refine Berk.le_of_pow_bound (apply_nonneg y a) c (fun n _ => ?_)
  let r := Ideal.Quotient.mk m (a^n)
  have h := hc (e r)
  change ‖f (e.symm (e r))‖ ≤ c * ‖g r‖ at h
  rw [e.symm_apply_apply] at h
  change ‖x.val K (a^n)‖ ≤ c * ‖y.val K (a^n)‖ at h
  simpa using h

variable (K) in
include K in
lemma eq_of_max (m : Ideal A) (hm : m.IsMaximal)
    {x y : Berk A} (hx : ∀ a ∈ m, x a = 0) (hy : ∀ a ∈ m, y a = 0) :
    x = y :=
  Berk.ext fun a => le_antisymm (le_of_max K m hm hx hy a) (le_of_max K m hm hy hx a)

namespace IsDom

variable {U : Set (Berk A)} {f : A →ₐ[K] B}

lemma exists_jetLift (h : IsDom U f) (m : Ideal A) (hm : m.IsMaximal)
    {x : Berk A} (hx : ∀ a ∈ m, x a = 0) (hx' : x ∈ U) (n : ℕ) :
    ∃ l : B →ₐ[K] A ⧸ m^n, l.comp f = mkₐ K _ := by
  have := Affinoid.isClosed K (m^n)
  refine h.exists_lift _ fun y => ?_
  refine (eq_of_max K m hm hx (y := Berk.map (mkₐ K _) y) ?_) ▸ hx'
  intro a ha
  rw [Berk.map_apply,mkₐ_eq_mk]
  refine eq_zero_of_pow_eq_zero (n := n) ?_
  rw [← map_pow, ← map_pow, eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n), map_zero]

lemma isAnalyticLocalization (h : IsDom U f) : IsAnalyticLocalization f where
  ext := h.ext
  lifts i hi g l eq := h.exists_lift g (by
    intro x
    obtain ⟨y,rfl⟩ := hi x
    change Berk.map (i.comp g) y ∈ U
    rw [eq]
    exact h.mem (Berk.map l y))

lemma map_comap (h : IsDom U f) (m : Ideal B) (hm : m.IsMaximal) :
    (m.comap f).map f = m := by
  have := isNoetherianRing K A
  exact h.isAnalyticLocalization.map_comap m hm

lemma jets (h : IsDom U f) (m : Ideal B) (hm : m.IsMaximal) (n : ℕ) :
    Function.Bijective (Ideal.quotientMapₐ _ f (comap_pow_le f.toRingHom m n)) := by
  have := isNoetherianRing K A
  exact h.isAnalyticLocalization.jets m hm n

lemma flat (h : IsDom U f) : f.Flat := by
  have := isNoetherianRing K A
  exact h.isAnalyticLocalization.flat

end IsDom

variable (K)

include K in
lemma eq_zero_of_cover (a : A)
    (h : ∀ x : Berk A, ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B) (U : Set (Berk A)),
      x ∈ U ∧ IsDom U f ∧ f a = 0) :
    a = 0 := by
  have := isNoetherianRing K A
  refine eq_zero_of_jets (A := A) a fun m hm n => ?_
  obtain ⟨x,hx⟩ := Berk.exists_prime K m hm.isPrime
  obtain ⟨B,f,U,hx',hf,ha⟩ := h x
  obtain ⟨l,hl⟩ := hf.exists_jetLift m hm (fun a => (hx a).mpr) hx' n
  have : mkₐ K (m^n) a = 0 := by rw [← hl]; simp [ha]
  change a ∈ m^n * (⊤ : Ideal A)
  rw [Ideal.mul_top]
  exact eq_zero_iff_mem.mp this

end OAI.AlgebraicGeometry.Langlands.Affinoid
