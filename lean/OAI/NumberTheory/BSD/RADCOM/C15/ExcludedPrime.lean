module
public import OAI.NumberTheory.BSD.RADCOM.KB
public import OAI.NumberTheory.BSD.RADCOM.Prime
public import Mathlib.NumberTheory.Padics.Complex
import all OAI.NumberTheory.RankCircuits.XL.North.Sky
import OAI.NumberTheory.RankCircuits.XL.North.Current
import OAI.NumberTheory.RankCircuits.XL.Seed.Glassy
import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Excluding an irrational candidate

Infinitely often a fixed irrational algebraic number is integral everywhere
over the prime and avoids the prime field everywhere in reduction.
Uses Chebotarev from RankCircuits and orbit counting.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C15

open Filter Topology MulAction
open OAI.NumberTheory.RankCircuits.XL.North

set_option autoImplicit false

private lemma jordan_finite (G X : Type) [Group G] [MulAction G X] [IsPretransitive G X]
    [Nontrivial X] [Finite X] [Finite G] :
    ∃ g : G, ∀ x : X, g • x ≠ x := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  by_contra! h
  have he : fixedBy X (1 : G) = Set.univ := by ext; simp [fixedBy]
  have hQ : Fintype.card (Quotient (orbitRel G X)) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => Quotient.inductionOn₂ a b fun x y =>
      Quotient.sound (exists_smul_eq G y x)
  exact (lt_irrefl (Fintype.card G)) (calc
    _ = ∑ _g : G, 1 := by simp
    _ < ∑ g : G, Fintype.card (fixedBy X g) := by
      refine Finset.sum_lt_sum ?_ ⟨1,Finset.mem_univ _,?_⟩
      · intro g _
        obtain ⟨x,hx⟩ := h g
        exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
      · simpa [he] using (Fintype.one_lt_card (α := X))
    _ ≤ _ := by
      rw [sum_card_fixedBy_eq_card_orbits_mul_card_group]
      simpa using Nat.mul_le_mul_right (Fintype.card G) hQ)

private lemma jordan (G X : Type) [Group G] [MulAction G X] [IsPretransitive G X]
    [Nontrivial X] [Finite X] :
    ∃ g : G, ∀ x : X, g • x ≠ x := by
  let R := (toPermHom G X).range
  have : IsPretransitive R X := by
    rw [isPretransitive_iff]
    intro x y
    obtain ⟨g,hg⟩ := exists_smul_eq G x y
    exact ⟨⟨_,g,rfl⟩, hg⟩
  obtain ⟨⟨_,g,rfl⟩,hg⟩ := jordan_finite R X
  exact ⟨g,hg⟩

private lemma orbit_finite (x : QB) : (orbit GQ x).Finite :=
  (locally_eval ℚ x).range_finite

private lemma frequently_derangement {x : QB} (hx : x ∉ Set.range (algebraMap ℚ QB)) :
    ∃ᶠ p in cofinite, ∀ z : orbit GQ x, loc p (frob p) z.val ≠ z.val := by
  let X := orbit GQ x
  have : Finite X := (orbit_finite x).to_subtype
  have : Nontrivial X := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed, not_forall] at hx
    obtain ⟨σ,hσ⟩ := hx
    exact ⟨⟨⟨_,σ,rfl⟩, ⟨_,mem_orbit_self x⟩, fun h => hσ (congrArg Subtype.val h)⟩⟩
  obtain ⟨g,hg⟩ := jordan GQ X
  have hd : ∀ᶠ h in 𝓝 g, ∀ z : X, h z.val ≠ z.val := by
    rw [eventually_all]
    exact fun z => (eventually_eval ℚ g z.val).mono fun _ hh =>
      fun he => hg z (Subtype.ext (hh.symm.trans he))
  intro hn
  have hfin := eventually_cofinite.mp hn
  obtain ⟨n,hn⟩ := (hfin.image (Subtype.val : Nat.Primes → ℕ)).bddAbove
  let : Chebot := OAI.NumberTheory.RankCircuits.XL.Seed.swoop.2.2
  obtain ⟨p,hp,τ,hτ⟩ := Chebot.often _ _ hd n
  refine hp.not_ge (hn ⟨p,not_not.mpr (fun z hz => hτ (τ • z) ?_),rfl⟩)
  change (_ * τ⁻¹) (τ z.val) = τ z.val
  simp [hz]

private lemma conj_embed (p : Nat.Primes) (f : QB →+* PadicComplex p.val) :
    ∃ σ : GQ, ∀ z, ‖f z‖ = ‖via p (σ z)‖ := by
  let i : QL p →+* PadicComplex p.val :=
    algebraMap (PadicAlgCl p.val) (PadicComplex p.val)
  let := (i.comp (via p)).toAlgebra
  let j : QB →ₐ[ℚ] PadicComplex p.val := { f with commutes' := fun _ => by simp }
  refine ⟨j.restrictNormal' QB, fun z => ?_⟩
  have h : i (via p (j.restrictNormal' QB z)) = f z := j.restrictNormal_commutes QB z
  rw [← h]
  generalize via p _ = y
  change PadicAlgCl p.val at y
  exact norm_algebraMap' (PadicComplex p.val) y

public theorem frequently_excluded {x : KB} (hx : x ∉ Set.range (algebraMap ℚ KB)) :
    ∃ᶠ p : Nat.Primes in cofinite, ∀ f : KB →+* PadicComplex p.val,
      ‖f x‖ ≤ 1 ∧ ‖f (x ^ p.val - x)‖ = 1 := by
  let X := orbit GQ x
  have : Finite X := (orbit_finite x).to_subtype
  have he : ∀ᶠ p in cofinite, ∀ z : X, ‖via p z.val‖ ≤ 1 := by
    rw [eventually_all]
    intro z
    by_cases hz : z.val = 0
    · simp [hz]
    · exact (OAI.NumberTheory.RankCircuits.XL.Seed.eventual_unit _ hz).mono fun _ => le_of_eq
  have hd : ∀ᶠ p in cofinite, ∀ y z : X, y.val ≠ z.val →
      ‖via p (y.val-z.val)‖ = 1 := by
    simp only [eventually_all]
    exact fun _ _ h => OAI.NumberTheory.RankCircuits.XL.Seed.eventual_unit _ (sub_ne_zero.mpr h)
  refine ((frequently_derangement hx).and_eventually (he.and hd)).mono ?_
  rintro p ⟨hder, hi, hs⟩ f
  obtain ⟨σ,hσ⟩ := conj_embed p f
  rw [hσ, hσ, map_sub, map_pow, map_sub, map_pow]
  let z : X := ⟨σ x, σ, rfl⟩
  refine ⟨hi z, ?_⟩
  have h := hs (loc p (frob p) • z) z (hder z)
  change ‖via p (loc p (frob p) z.val - z.val)‖ = _ at h
  rw [map_sub, via_loc] at h
  have hl := froben_frob p _ (hi z)
  rw [norm_sub_rev] at hl
  exact (IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub _ _ _
    (hl.trans_eq h.symm).ne).trans ((max_eq_right (hl.trans_eq h.symm).le).trans h)

end OAI.NumberTheory.BSD.RADCOM.C15
