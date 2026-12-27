module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Hinge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Tower.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind.API

/-!
# Inertia at 2297
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Tower Law Module

local notation "V" => J.Short 2
local notation "U" => Branch (AlgebraicClosure ℚ)
local notation "f" => algebraMap ℚ (AlgebraicClosure ℚ)
local notation "v" => ratPlace special
private abbrev dy : Nat.Primes := ⟨2,Nat.prime_two⟩

private def sign : V →ₗ[ZMod 2] (U → ZMod 2) :=
  (J.descent.sign f).toZModLinearMap 2

private lemma fixes (σ) (x) :
    J.ρₙ 2 σ x = x ↔ ∀ a, sign x (perm ℚ σ a) = sign x a := by
  have e (a) : sign (J.ρₙ 2 σ x) (perm ℚ σ a) = sign x a :=
    J.descent.sign_map («f» := f) (g := f) σ.toRingEquiv.toRingHom
      (RingHom.ext σ.commutes) x a
  constructor
  · intro h; simpa only [h] using e
  intro h
  refine J.descent.sign_injective f (funext ?_)
  intro b
  obtain ⟨a,rfl⟩ := (perm ℚ σ).surjective b
  exact (e a).trans (h a).symm

private def diff (a b : U) : V →ₗ[ZMod 2] ZMod 2 where
  toFun x := sign x b - sign x a
  map_add' x y := by simp; abel
  map_smul' c x := by
    simp [mul_sub]

open Classical in
private lemma diff_surj {a b} (ne : a ≠ b) : Surjective (diff a b) := by
  intro c
  let s := fun i => c - if a = i then c else 0
  have ok : ∑ i, s i = 0 := by
    simp [s,Finset.sum_sub_distrib,Branch.card,show (5 : ZMod 2) = 1 by decide]
  obtain ⟨x,hx⟩ := (J.descent.sign_image f s).mpr ok
  change sign x = _ at hx
  refine ⟨x,?_⟩
  change sign x b - sign x a = c
  simp [hx,s,ne]

private lemma special_rank :
    finrank (ZMod 2) (hinge J v dy) + 1 = 2 * J.dim := by
  classical
  obtain ⟨σ,hσ,⟨a,b,ne,e⟩,s⟩ := exists_swap_support
  have eq : hinge J v dy = LinearMap.ker (diff a b) := by
    ext x
    rw [LinearMap.mem_ker]
    change _ ↔ sign x b - sign x a = 0
    rw [sub_eq_zero]
    constructor
    · intro h
      have := (fixes σ x).mp (h σ hσ) a
      rwa [e,Equiv.swap_apply_left] at this
    · intro h τ ht
      apply (fixes τ x).mpr
      have both (i) (hi : i ∈ (perm ℚ τ).support) : sign x i = sign x a := by
        have z := s τ ht hi
        rw [e, Equiv.Perm.support_swap ne,Finset.mem_insert,Finset.mem_singleton] at z
        rcases z with rfl|rfl
        · rfl
        · exact h
      intro i
      by_cases hi : perm ℚ τ i = i
      · rw [hi]
      · have m := Equiv.Perm.mem_support.mpr hi
        exact (both _ (Equiv.Perm.apply_mem_support.mpr m)).trans (both _ m).symm
  have n := (diff a b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (diff_surj ne),finrank_top,finrank_self] at n
  rw [eq,add_comm,n]
  exact J.finrank_short 2

lemma often_ray : ∀ᶠ p in cofinite, ∃ w, w ≠ 0 ∧ Ray (splitImage J p) w := by
  refine hinge_often J v dy ?_ (by decide) special_rank
  let A := J.locAV v
  have : A.localNeron.scheme.GeomConnected := Wind.model_connected special
  change (A.localNeron.scheme.bc (IsLocalRing.residue _)).GeomConnected
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
