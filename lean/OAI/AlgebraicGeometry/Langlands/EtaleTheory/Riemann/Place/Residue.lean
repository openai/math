module

import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Extend
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Fixed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Colimit

/-! # Residue of a nontrivial place on a one-variable field -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Place
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def Over (K : Type) [Field K] [Algebra K Ω] (p : Place Ω Ω) :=
  ∀ a, algebraMap K Ω a ∈ p.dom ∧ p (algebraMap K Ω a) = algebraMap K Ω a

lemma alg [IsAlgClosed K] {y : Ω} (h : IsAlgebraic K y) :
    y ∈ Set.range (algebraMap K Ω) := by
  let z : integralClosure K Ω := ⟨y,h.isIntegral⟩
  obtain ⟨a,e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2 z
  exact ⟨a,congrArg Subtype.val e⟩

open Algebra Polynomial

private lemma kernel {p : Place Ω Ω} (hp : p.Over K)
    {y : Ω} (m : y ∈ p.dom) (h : Transcendental K (p y)) :
    ∀ z ∈ adjoin K {y}, z ∈ p.dom ∧ (p z = 0 → z = 0) := by
  let A : Subalgebra K Ω := { p.dom with algebraMap_mem' := fun a => (hp a).1 }
  let f : A →ₐ[K] Ω := { p.on le_rfl with commutes' := fun a => (hp a).2 }
  let y' : A := ⟨_,m⟩
  rw [adjoin_singleton_eq_range_aeval]
  rintro _ ⟨q,rfl⟩
  change aeval y q ∈ p.dom ∧ (p (aeval y q) = 0 → aeval y q = 0)
  rw [show y = A.val y' from rfl, aeval_algHom_apply]
  refine ⟨(aeval y' q).property, fun e => ?_⟩
  have : q = 0 := by
    apply transcendental_iff_injective.mp h
    rw [map_zero]
    exact (aeval_algHom_apply f y' q).trans e
  rw [this,map_zero,map_zero]

open scoped IntermediateField

lemma residue [IsAlgClosed K] {p : Place Ω Ω} (hp : p.Over K)
    {x : Ω} [Algebra.IsAlgebraic K⟮x⟯ Ω] (t : Transcendental K x)
    (m : x ∈ p.dom) (e : p x = 0) (y : Ω) (n : y ∈ p.dom) :
    p y ∈ Set.range (algebraMap K Ω) := by
  by_contra h
  have a : Transcendental K y := by
    intro g
    obtain ⟨u,rfl⟩ := alg g
    exact h ⟨u,(hp u).2.symm⟩
  let F := adjoin K {y}
  have b : IsAlgebraic F x := IsAlgebraic.adjoin_singleton t a
    (IntermediateField.isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨z,v,u,ne,eq⟩ := b.exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero (fun g => t (g.symm ▸ isAlgebraic_zero ..)))
  have c := kernel hp n (fun g => h (alg g))
  let A : Subalgebra F Ω := { p.dom with algebraMap_mem' := fun a => (c _ a.property).1 }
  have l : adjoin F {x} ≤ A := adjoin_le (Set.singleton_subset_iff.mpr m)
  refine ne (Subtype.ext ((c _ u.property).2 ?_))
  change p (algebraMap F Ω u) = 0
  rw [← eq,p.mul m (l v),e,zero_mul]

variable {L : Type} [Field L] {n : ℕ}

omit [Algebra K Ω] in
lemma act_incl {p q : Place Ω L} {R S}
    (hp : R ≤ p.pre S) (hq : R ≤ q.pre S)
    (e : p.dom ≤ p.equalizer q) (α : H R n) :
    act hp α = act hq α := by
  obtain ⟨A,h,z,rfl⟩ := H.represent α
  have r : A.Reads (A.send p S) q R S Subtype.val := by
    refine ⟨hq,fun i y m => ?_⟩
    obtain ⟨_,u,v⟩ := e (i.property m)
    exact ⟨u, v ▸ ((A.send_reads hp).patch i m).2⟩
  rw [act_reads hp (A.send_reads hp) h (h.send hp),act_reads hq r h (h.send hp)]
  apply congrArg
  induction z using Cx.induction with
  | cls z hz =>
    unfold Deck.Reads.hom
    rw [Cx.Hom.H_cls,Cx.Hom.H_cls]
    apply Cx.cls_congr
    exact Subtype.ext (funext fun w =>
      (e (Deck.join_le (A := A) (w := w.map Subtype.val) (fun _ m => (hp m).1)
        (fun i => (w i).property) (z.property _))).2.2)

variable {R : Subring K} {p : Place Ω Ω}
local notation "D" => R.map (algebraMap K Ω)

lemma retracts (r : Place Ω K) (h : r.Retract) : D ≤ r.pre R := by
  rintro _ ⟨y,m,rfl⟩
  exact ⟨(h y).1, (h y).2.symm ▸ m⟩

lemma through (hp : D ≤ p.pre D)
    (c : ∀ y ∈ p.dom, p y ∈ Set.range (algebraMap K Ω))
    (r : Place Ω K) (h : r.Retract) (α : H D n) :
    act (full_mem (algebraMap K Ω) R) (act (retracts r h) (act hp α)) = act hp α := by
  have u : D ≤ (p.thenDo r).pre R := by
    rw [then_pre]; exact hp.trans (p.ahead (retracts r h))
  have v : D ≤ ((p.thenDo r).thenDo (full (algebraMap K Ω))).pre D := by
    rw [then_pre]; exact u.trans ((p.thenDo r).ahead (full_mem _ _))
  rw [← then_act hp _ u, ← then_act u _ v]
  symm
  refine act_incl hp v ?_ α
  intro y m
  obtain ⟨z,e⟩ := c y m
  refine ⟨m,⟨⟨m,e ▸ (h z).1⟩,trivial⟩, ?_⟩
  change p y = algebraMap K Ω (r (p y))
  rw [← e, (h z).2]

end Place
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
