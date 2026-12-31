module

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Pencil
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Place.Residue

/-! # Pure division step -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Place Tester PowerSeries
open scoped IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {n m : ℕ}

lemma exists_retract [IsAlgClosed K] : ∃ r : Place Ω K, r.Retract :=
  along _ (algebraMap K Ω).injective (RingHom.id K)

lemma retraction (r : Place Ω K) (h : r.Retract) {R : Subring K}
    (α : H R n) :
    act (retracts r h) (act (full_mem (algebraMap K Ω) R) α) = α := by
  have i : R ≤ (Place.id K).pre R := by simp
  exact (then_eq (full_mem (algebraMap K Ω) R) (retracts r h) i (fun _ _ => ⟨⟨trivial,(h _).1⟩,trivial,(h _).2⟩) _).trans (id_act i _)

private lemma endpoint [IsAlgClosed Ω] {M : Type} [Field M]
    (j : PS Ω →+* M) (hj : Function.Injective j) (x : Ω) :
    ∃ u : Place M Ω,
      (∀ y, base j y ∈ u.dom ∧ u (base j y) = y) ∧
      j (C x + X) ∈ u.dom ∧ u (j (C x + X)) = 0 := by
  let := (base j).toAlgebra
  refine specialize ?_ 0
  intro h
  obtain ⟨y,e⟩ := alg h
  have eq : C y = C x + X := hj e
  simpa using congrArg (coeff 1) eq

variable [IsAlgClosed K] [CharZero Ω] [IsAlgClosed Ω]
  {x : Ω} [Algebra.IsAlgebraic K⟮x⟯ Ω]
  {R : Subring K} (P : Pool R) (t : Transcendental K x) (hm : m ≠ 0)
include P t hm
local notation "D" => R.map (algebraMap K Ω)
local notation "up" => act (full_mem (algebraMap K Ω) R)

private lemma slide (α : H D n) {E : Type*} [AddCommGroup E] (f : H D n →+ E)
    (kill : ∀ g : H D n →+ H D n, m • f (g α) = 0) :
    ∃ g : H D n →+ H R n, f (up (g α)) = f α := by
  obtain ⟨M,_,_,j,hj⟩ := embed (PS Ω)
  have : CharZero M := charZero_of_injective_ringHom (base j).injective
  obtain ⟨u,r,v⟩ := endpoint j hj x
  have hr : (D).map (base j) ≤ u.pre D := by
    rintro _ ⟨y,k,rfl⟩
    exact ⟨(r y).1,(r y).2.symm ▸ k⟩
  let a := act (n := n) hr
  have re : a (act (full_mem (base j) D) α) = α := by
    have i : D ≤ (Place.id Ω).pre D := by simp
    exact (then_eq (full_mem (base j) D) hr i (fun _ _ =>
      ⟨⟨trivial,(r _).1⟩,trivial,(r _).2⟩) _).trans (id_act i _)
  obtain ⟨p,val,e⟩ := pencil P t hm hj α (f.comp a) (by
    intro g
    rw [probe]
    split
    · rename_i h
      exact kill (a.comp (act h))
    · simp)
  have hp (y) : j (p (algebraMap K Ω y)) = base j (algebraMap K Ω y) := by
    rw [p.commutes,algebraMap_apply]; rfl
  let b := full (j.comp p.toRingHom)
  have hb : D ≤ b.pre ((D).map (base j)) := by
    rintro _ ⟨y,m,rfl⟩
    exact ⟨trivial,_,⟨y,m,rfl⟩,(hp y).symm⟩
  rw [probe_eq _ hb,probe_eq _ (full_mem (base j) D)] at e
  let c := b.thenDo u
  have hc : D ≤ c.pre D := by
    unfold c
    rw [then_pre]
    exact hb.trans (b.ahead hr)
  have k : f (act hc α) = f α :=
    (congrArg f (then_act hb hr hc α)).trans
      (e.trans (congrArg f re))
  have o : c.Over K := by
    intro y
    change ( _ ∧ j (p _) ∈ u.dom ) ∧ u (j (p _)) = _
    rw [hp]
    exact ⟨⟨trivial,(r _).1⟩,(r _).2⟩
  rw [← val] at v
  obtain ⟨w,h⟩ := exists_retract (K := K) (Ω := Ω)
  have g := through hc (residue o t ⟨trivial,v.1⟩ v.2) w h α
  exact ⟨(act (retracts w h)).comp (act hc),(congrArg f g).trans k⟩

structure Round {L : Type} [Field L] (R : Subring L) (n m : ℕ) : Prop where
  inj : ∀ α : H R n, m • α = 0 → α = 0
  surj : ∀ α : H R n, ∃ β, m • β = α

lemma Round.step (a : Round R n m) : Round D n m where
  inj α h := by
    obtain ⟨g,e⟩ := slide P t hm α (AddMonoidHom.id _)
      (fun g => by rw [← map_nsmul, ← map_nsmul,h,map_zero,map_zero])
    change up (g α) = α at e
    rw [← e,a.inj (g α) (by rw [← map_nsmul,h,map_zero]),map_zero]
  surj α := by
    let f := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := H D n) m).range
    have k y : f (m • y) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩
    obtain ⟨g,e⟩ := slide P t hm α f (fun _ => by rw [← map_nsmul,k])
    obtain ⟨y,h⟩ := a.surj (g α)
    rw [← h,map_nsmul,k] at e
    exact (QuotientAddGroup.eq_zero_iff _).mp e.symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

