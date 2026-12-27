module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Tautological
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Reach

/-!
# Embedding finite local systems into induced cyclic coefficients
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

variable {X : Land} {p : Nat.Primes}

theorem RawPrimary.bounded {A : Box X}
    (h : RawPrimary p A) (alive : A.Lives) (small : ∀ x, Finite (A.stalk x)) :
    ∃ n, ∀ x (α : A.stalk x), Killed p n α := by
  obtain ⟨s, fs, reach⟩ := finite_reach X
  have := fs.fintype
  choose n k using fun a : (x : s) × (A.stalk x.val).carrier => h _ a.2
  obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
  refine ⟨m, fun x α => ?_⟩
  obtain ⟨y, hy, ⟨t⟩⟩ := reach x
  rw [killed_iff]
  apply (alive t).1
  rw [map_nsmul, map_zero]
  exact (k ⟨⟨y, hy⟩, _⟩).mono (hm ⟨_, rfl⟩)

open Modular.Auto in
private theorem detect {M : Type} [AddCommGroup M] (n : ℕ) (h : ∀ a : M, Killed p n a)
    (a : M) (ha : ∀ f : M →+ ZMod (p.val ^ n), f a = 0) : a = 0 := by
  by_contra ne
  obtain ⟨g, hg⟩ := PMod.detect ⟨n, h a⟩ ne
  choose v e using fun b => (PMod.killed_iff_range n (g b)).mp ((h b).map g)
  have z : v a = 0 := ha
    { toFun := v
      map_zero' := PMod.ι_injective n (by rw [e, map_zero, map_zero])
      map_add' := fun _ _ => PMod.ι_injective n (by rw [map_add, e, e, e, map_add]) }
  exact hg (by rw [← e, z, map_zero])

variable {R : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [IsDomain R] [IsIntegrallyClosed R] {A : Box (spec R)}

theorem normal_embedding_of_killed (a : A.Lives) (s : A.RawSingle 0)
    (small : ∀ x, Finite (A.stalk x))
    (n : ℕ) (h : ∀ x (α : A.stalk x), Killed p n α) :
    ∃ (Y : Land) (f : Y ⟶ spec R), FinMap f ∧ Et f ∧
      ∃ u : A.raw (push f (constant Y (ZMod (p.val ^ n)))), u.Closed 0 ∧ u.Monic := by
  let M := ZMod (p.val ^ n)
  obtain ⟨Y, f, hf, et, e, v, c, w⟩ :=
    normal_tautological a (lives_constant _ M) s (constant_rawSingle _ _)
      (fun _ _ => True) (by simp) (fun x => by
        change Finite {u : A.stalk x →+ M // True}
        have : Finite (A.stalk x →+ M) := Finite.of_injective _ DFunLike.coe_injective
        infer_instance)
  let g := cartPush f (constant Y M)
  refine ⟨Y, f, hf, et, _, g.closed_lift c, fun x => ?_⟩
  rw [injective_iff_map_eq_zero]
  intro α hα
  refine detect n (h x) α fun l => ?_
  obtain ⟨⟨y, rfl⟩, hy⟩ := (e x).surjective ⟨l, trivial⟩
  change (⟨l, trivial⟩ : {u // True}).val α = 0
  erw [← hy, ← w y α, ← g.fac v]
  change revPush f _ y (g.lift v (f y) α) = 0
  rw [hα, map_zero]

/-- A finite primary local system embeds in an induced cyclic system. -/
theorem normal_embedding (a : A.Lives) (s : A.RawSingle 0)
    (small : ∀ x, Finite (A.stalk x)) (h : RawPrimary p A) :
    ∃ (n : ℕ) (Y : Land) (f : Y ⟶ spec R), FinMap f ∧ Et f ∧
      ∃ u : A.raw (push f (constant Y (ZMod (p.val ^ n)))), u.Closed 0 ∧ u.Monic := by
  obtain ⟨n, k⟩ := h.bounded a small
  exact ⟨n, normal_embedding_of_killed a s small n k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
