module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Provision.EffaceTop

/-!
# Tables via coinduction and degree-one effacement
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open BSDSpec.Laurent.Layers

namespace Provision

open CRep _root_.CategoryTheory CategoryTheory Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Table

variable {P : Type} [Group P] [TopologicalSpace P]
    {R : Type} [CommRing R] (M : CRep R G) (N : Level G) (i : P →ₜ* G)

/-- Table equals coinduction; inversion switches conventions. -/
theorem presentation (hi : IsOpenEmbedding i) (hr : i.range = N.toSubgroup) :
    ∃ e : M.table N.quotient ≅ (M.res i).coind i hi,
      M.tableUnit N.quotient ≫ e.hom = M.coindDiag i hi := by
  let D := G ⧸ N.toSubgroup
  have : IsDiscreteAction G D := by
    constructor
    intro t g
    exact ((isOpen_discrete {g • t}).preimage
      ((N.quotient.continuous).mul continuous_const)).mem_nhds rfl
  have hs : MulAction.stabilizer G (1 : D) = i.range := by
    rw [hr]
    exact MulAction.stabilizer_quotient _
  let inv : (D → M) →ₗ[R] (D → M) := LinearMap.pi fun t => LinearMap.proj t⁻¹
  have cont : Continuous inv := continuous_pi fun t => continuous_apply _
  have sq (x) : inv (inv x) = x := funext fun t => congrArg x (inv_inv t)
  let s : M.table N.quotient ≅ M.perm D := {
    hom := ⟨inv, fun g x => funext fun t => by
      change M.ρ g (x (t⁻¹ * _)) = M.ρ g (x (N.quotient g⁻¹ * t)⁻¹)
      rw [mul_inv_rev, map_inv, inv_inv], cont⟩
    inv := ⟨inv, fun g x => funext fun t => by
      change M.ρ g (x (N.quotient g⁻¹ * t⁻¹)) = M.ρ g (x (t * _)⁻¹)
      rw [mul_inv_rev, map_inv], cont⟩
    hom_inv_id := CRep.hom_ext sq
    inv_hom_id := CRep.hom_ext sq
  }
  exact ⟨s ≪≫ M.permCoind i hi 1 hs, rfl⟩

lemma table_zero [IsTopologicalGroup P] (hi : IsOpenEmbedding i)
    (hr : i.range = N.toSubgroup) {j} (h : M.restH i j = 0) :
    (M.tableUnit N.quotient).H j = 0 := by
  obtain ⟨e,he⟩ := presentation M N i hi hr
  have hd : (M.coindDiag i hi).H j = 0 := by
    rw [← cancel_mono (shapiroH i hi (M.res i) j).hom, coindDiag_shapiroH, h,
      Limits.zero_comp]
  have eq : M.tableUnit N.quotient = M.coindDiag i hi ≫ e.inv := by
    rw [← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [eq, Hom.H_comp, hd, Limits.zero_comp]

end Table

section Clears
variable {P R : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    {e : ℕ} {H N : Level G}

omit [IsTopologicalGroup G] in
lemma clears_one (he : e ≠ 0)
    (χ : G →ₜ* (ZMod e)ˣ) (h : Clears χ H N)
    (i : P →ₜ* G) (hi : IsOpenEmbedding i) (hr : i.range = H.toSubgroup)
    (M : CRep ℤ P) [DiscreteTopology M] (k : KilledBy e M)
    (act : ∀ (t : M →+ ZMod e) g x, t (M.ρ g x) = (χ (i g)).val * t x)
    (ψ : R →ₜ* P) (mem : ∀ g, i (ψ g) ∈ N) :
    M.restH ψ 1 = 0 := by
  choose a ha using fun g : H.toSubgroup =>
    show ∃ p, i p = g.val from show g.val ∈ i.range by rw [hr]; exact g.prop
  have cont : Continuous a := hi.isInducing.continuous_iff.mpr
    ((show i ∘ a = Subtype.val from funext ha).symm ▸ continuous_subtype_val)
  have mul (g g') : a (g * g') = a g * a g' := hi.injective (by
    rw [map_mul,ha,ha,ha]; rfl)
  have : NeZero e := ⟨he⟩
  have cyc : CyclicOf e (ZMod e) :=
    ⟨he,inferInstance, by rw [Nat.card_eq_fintype_card, ZMod.card]⟩
  ext x
  change M.restH ψ 1 x = 0
  apply (M.res ψ).h1Equiv.injective
  obtain ⟨z,hz⟩ := H1.mk_surjective (M.h1Equiv x)
  rw [map_zero, h1Equiv_rest, ← hz, restH1_mk]
  suffices M.restZ1 ψ z = 0 by rw [this, map_zero]
  ext g
  refine cyc.eq_zero k fun t => ?_
  have hg : t (z (a ⟨_,h.1 (mem g)⟩)) = 0 := h.2 (fun b => t (z (a b)))
    ((continuous_of_discreteTopology (f := t)).comp (z.continuous.comp cont))
    (fun b b' => by rw [mul, z.mul, map_add, act, ha]) _ (mem g)
  rw [show a _ = ψ g from hi.injective (ha ⟨_,h.1 (mem g)⟩)] at hg
  exact hg

private lemma local_one {χ : G →ₜ* (ZMod e)ˣ}
    (M : Raw.FRep G) (he : e ≠ 0)
    (s : Split e H (probe M)) (u : ∀ g ∈ H, χ g = 1)
    (h : Clears χ H N) :
    (M.obj.tableUnit N.quotient).H 1 = 0 := by
  let i : H.toSubgroup →ₜ* G := ⟨H.toSubgroup.subtype,continuous_subtype_val⟩
  let j : N.toSubgroup →ₜ* H.toSubgroup :=
    ⟨Subgroup.inclusion h.1, continuous_subtype_val.subtype_mk _⟩
  refine table_zero M.obj N (i.comp j) N.isOpen'.isOpenEmbedding_subtypeVal
    N.toSubgroup.range_subtype ?_
  have z := clears_one he χ h i H.isOpen'.isOpenEmbedding_subtypeVal
    H.toSubgroup.range_subtype (M.obj.res i) s.1 (fun t g x => by
      rw [u (i g) g.prop, Units.val_one, one_mul]
      exact congrArg t (s.2 _ g.prop x))
    j (fun g => g.prop)
  rw [restH_comp, z, Limits.comp_zero]

end Clears

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {two : HasTwo S} {r : Ref K}

lemma localTest {d : ℤ} (v : SPlace K S) (M : Raw.FRep (GalAbs v.val.Completion)) {N}
    (hd : d = 2 ∨ d = 3)
    (test : (tableau two r).LocalTest d v (probe M) N) :
    (M.obj.tableUnit N.quotient).H (d-1) = 0 := by
  by_cases hv : (tableau two r).arch v
  · have inj : Function.Injective N.quotient := by
      rw [injective_iff_map_eq_one]
      intro x hx
      have : x ∈ N.toSubgroup := (QuotientGroup.eq_one_iff x).mp hx
      rw [test.1 hv] at this
      exact this
    have := M.obj.subsingleton_H_table N.quotient inj (show 0 < d-1 by omega)
    ext
    exact Subsingleton.elim _ _
  rcases hd with rfl|rfl
  · obtain ⟨e,H,k,s,u,h⟩ := test.2 hv
    exact local_one M k s u h
  · exact local_two hv M test

end Provision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
