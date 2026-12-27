module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1

import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# H¹ of a Tate module

If the torsion groups are finite, cocycles assemble from compatible systems
and H¹ of the Tate module identifies with the inverse limit of the finite-level H¹.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

/-- A tower of finite nonempty sets has a compatible sequence. -/
lemma exists_sequence_inverse_finite {T : ℕ → Type*}
    [∀ n, Finite (T n)] [∀ n, Nonempty (T n)]
    (f : ∀ n, T (n+1) → T n) :
    ∃ x : ∀ n, T n, ∀ n, f n (x (n+1)) = x n := by
  let F := Functor.ofOpSequence (fun n => ↾(f n))
  have : ∀ n, Finite (F.obj n) := fun n => inferInstanceAs (Finite (T n.unop))
  have : ∀ n, Nonempty (F.obj n) := fun n => inferInstanceAs (Nonempty (T n.unop))
  obtain ⟨x,hx⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => x (.op n), fun n => ?_⟩
  have h := hx (homOfLE (Nat.le_succ n)).op
  dsimp only [F] at h
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact h

/-- A tower with finite nonempty fibers has a compatible sequence in them. -/
lemma exists_sequence_inverse_fibers {T : ℕ → Type*} (f : ∀ n, T (n+1) → T n)
    (P : ∀ n, T n → Prop) (h : ∀ n, ∃ x, P n x)
    (hfin : ∀ n, Finite {x // P n x})
    (hmap : ∀ n x, P (n+1) x → P n (f n x)) :
    ∃ x : ∀ n, T n, (∀ n, P n (x n)) ∧ ∀ n, f n (x (n+1)) = x n := by
  have : ∀ n, Nonempty {x // P n x} := fun n => (h n).elim fun x hx => ⟨⟨x,hx⟩⟩
  obtain ⟨x,hx⟩ := exists_sequence_inverse_finite (fun n : ℕ =>
    fun x : {x // P (n+1) x} => (⟨f n x, hmap n x x.2⟩ : {x // P n x}))
  exact ⟨fun n => x n, fun n => (x n).2, fun n => congrArg Subtype.val (hx n)⟩

namespace CRep

variable {G : Type} [Group G] [TopologicalSpace G]

lemma H1.finite_mk_fiber {R : Type} [CommRing R] {M : CRep R G} [Finite M] (c : M.H1) :
    Finite {z // H1.mk z = c} := by
  cases c with
  | mk z =>
    refine Finite.of_surjective (fun x : M => (⟨M.coboundary x + z, by simp⟩ :
      {z' // H1.mk z' = H1.mk z})) ?_
    rintro ⟨z', h⟩
    obtain ⟨x, hx⟩ := (H1.mk_eq_mk_iff _ _).mp h
    exact ⟨x, Subtype.ext (by dsimp; rw [hx, sub_add_cancel])⟩

variable (M : CRep ℤ G) [DiscreteTopology M] (p : Nat.Primes)

lemma tateProj_jointly_injective (x y : M.tate p)
    (h : ∀ n, M.tateProj p n x = M.tateProj p n y) :
    x = y :=
  Tate.ext fun n => congrArg Subtype.val (h n)

lemma tateProj_lift (x : ∀ n, M.ctorsP p n)
    (h : ∀ n, M.ctorsLower p (Nat.le_succ n) (x (n+1)) = x n) :
    ∃ y, ∀ n, M.tateProj p n y = x n := by
  refine ⟨⟨fun n => x n, ?_, ?_⟩, fun n => Subtype.ext rfl⟩
  · simpa using ntors.smul_val (x 0)
  · intro n
    have h := congrArg Subtype.val (h n)
    rwa [ctorsLower_val, show n.succ - n = 1 by omega, pow_one] at h

lemma tateProj_Z1_jointly_injective (z z' : (M.tate p).Z1)
    (h : ∀ n, (M.tateProj p n).Z1 z = (M.tateProj p n).Z1 z') :
    z = z' :=
  Z1.ext fun g => M.tateProj_jointly_injective p _ _ fun n => DFunLike.congr_fun (h n) g

lemma tateProj_Z1_lift (z : ∀ n, (M.ctorsP p n).Z1)
    (h : ∀ n, (M.ctorsLower p (Nat.le_succ n)).Z1 (z (n+1)) = z n) :
    ∃ y, ∀ n, (M.tateProj p n).Z1 y = z n := by
  choose x hx using fun g =>
    M.tateProj_lift p (fun n => z n g) (fun n => DFunLike.congr_fun (h n) g)
  refine ⟨.mk x ?_ ?_, fun n => Z1.ext fun g => hx g n⟩
  · exact Tate.continuous_iff.mpr fun n =>
      ((z n).continuous.subtype_val).congr fun g => congrArg Subtype.val (hx g n).symm
  · intro g k
    apply M.tateProj_jointly_injective p
    intro n
    rw [map_add, Hom.comm, hx, hx, hx, (z n).mul]

section
variable [∀ n, Finite (ntors M ((p : ℕ)^n))]

lemma tateProj_H1_lift (c : ∀ n, (M.ctorsP p n).H1)
    (h : ∀ n, (M.ctorsLower p (Nat.le_succ n)).H1 (c (n+1)) = c n) :
    ∃ y, ∀ n, (M.tateProj p n).H1 y = c n := by
  obtain ⟨z, hz, hz'⟩ := exists_sequence_inverse_fibers
    (fun n => (M.ctorsLower p (Nat.le_succ n)).Z1)
    (fun n z => H1.mk z = c n)
    (fun n => H1.mk_surjective (c n))
    (fun n => H1.finite_mk_fiber (c n))
    (fun n z hz => by rw [← Hom.H1_mk, hz, h])
  obtain ⟨y, hy⟩ := M.tateProj_Z1_lift p z hz'
  exact ⟨H1.mk y, fun n => by rw [Hom.H1_mk, hy, hz]⟩

lemma tateProj_H1_jointly_injective (c c' : (M.tate p).H1)
    (h : ∀ n, (M.tateProj p n).H1 c = (M.tateProj p n).H1 c') :
    c = c' := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective c
  obtain ⟨z',rfl⟩ := H1.mk_surjective c'
  obtain ⟨x, hx, hx'⟩ := exists_sequence_inverse_fibers
    (fun n => M.ctorsLower p (Nat.le_succ n))
    (fun n x => (M.ctorsP p n).coboundary x = (M.tateProj p n).Z1 (z - z'))
    (fun n => by rw [map_sub, ← H1.mk_eq_mk_iff]; exact h n)
    (fun n => inferInstance)
    (fun n x hx => by
      rw [← Hom.Z1_coboundary, hx, ← LinearMap.comp_apply, ← Hom.Z1_comp,
        tateProj_ctorsLower])
  obtain ⟨y, hy⟩ := M.tateProj_lift p x hx'
  exact (H1.mk_eq_mk_iff _ _).mpr ⟨y, M.tateProj_Z1_jointly_injective p _ _ fun n =>
    by rw [Hom.Z1_coboundary, hy, hx]⟩

end

@[simp] lemma ctorsLower_H1_tateProj {m n : ℕ} (h : m ≤ n) (c : (M.tate p).H1) :
    (M.ctorsLower p h).H1 ((M.tateProj p n).H1 c) =
      (M.tateProj p m).H1 c := by
  rw [← LinearMap.comp_apply, ← Hom.H1_comp, tateProj_ctorsLower]

end CRep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
