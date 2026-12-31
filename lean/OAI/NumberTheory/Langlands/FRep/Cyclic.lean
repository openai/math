module

public import OAI.NumberTheory.Langlands.FRep.CliffordInd
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import OAI.NumberTheory.Langlands.FRep.Frobenius

/-!
# Clifford theory for cyclic quotients

Restriction is multiplicity-free. Extension of invariant simples (finite cyclic).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands
open Langlands

open Function

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
  {X : FRep k G} {S : FRep k H}

def preserves (X : FRep k G) (U : Submodule k X) : Subgroup G where
  carrier := {g | ∀ x ∈ U, X.ρ g x ∈ U}
  one_mem' _ hx := by rw [map_one]; exact hx
  mul_mem' := by rintro _ _ hg hh x hx; rw [map_mul]; exact hg _ (hh x hx)
  inv_mem' := by
    intro g hg x hx
    have hh : Injective ((X.ρ g).restrict (p := U) (q := U) hg) :=
      fun _ _ h => Subtype.ext ((X.ρ_bijective g).1 (congrArg Subtype.val h))
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hh (⟨x, hx⟩ : U)
    have he : X.ρ g y.val = x := congrArg Subtype.val hy
    rw [← he, Representation.inv_self_apply]
    exact y.prop

variable [IsAlgClosed k]

theorem Simple.iso_res_of_generator (hx : X.Simple) (hs : S.Simple)
    (f : H →* G) (g : G) (σ : H →* H) (e : ∀ h, g * f (σ h) = f h * g)
    (gen : f.range ⊔ Subgroup.zpowers g = ⊤)
    (hi : S.Embeds (X.comp f)) (hst : S.Iso (S.comp σ)) :
    S.Iso (X.comp f) := by
  obtain ⟨a⟩ := hst
  obtain ⟨u₀, hu₀⟩ := (homDim_pos ..).mp (hs.embeds_iff.mp hi)
  have : Nontrivial (S.Hom (X.comp f)) := ⟨_, _, hu₀⟩
  let b : ((X.comp f).comp σ).Hom (X.comp f) :=
    Hom.mk' _ _ (X.ρ g) (fun h x => by
      change X.ρ g (X.ρ (f (σ h)) x) = X.ρ (f h) (X.ρ g x)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, e])
  let t : Module.End k (S.Hom (X.comp f)) :=
    { toFun := fun u => b.comp ((u.restrict σ).comp a.toIntertwiningMap)
      map_add' := fun _ _ => DFunLike.ext _ _ (fun _ => b.map_add _ _)
      map_smul' := fun _ _ => DFunLike.ext _ _ (fun _ => b.map_smul _ _) }
  obtain ⟨c, hc⟩ := t.exists_eigenvalue
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  let U : Submodule k X := u.range.toSubmodule
  have hstable : ⊤ ≤ X.preserves U := by
    rw [← gen, sup_le_iff, Subgroup.zpowers_le]
    constructor
    · rintro _ ⟨h, rfl⟩ _ ⟨s, rfl⟩
      exact ⟨_, u.comm h s⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨s, rfl⟩ := a.surjective s
      have eq : X.ρ g (u (a s)) = c • u s := DFunLike.congr_fun hu.apply_eq_smul s
      change X.ρ g (u (a s)) ∈ U
      rw [eq]
      exact ⟨_, u.map_smul _ _⟩
  let T : X.Subrep := ⟨U, fun h x hx => hstable (show h ∈ (⊤ : Subgroup G) from True.intro) x hx⟩
  rcases hx.eq_bot_or_top T with h|h
  · exact absurd (u.range_eq_bot.mp (Subrepresentation.ext
      (congrArg (fun V : X.Subrep => V.toSubmodule) h))) hu.2
  · exact ⟨u.ofBijective ⟨hs.injective hu.2, u.range_eq_top.mp (Subrepresentation.ext
      (congrArg (fun V : X.Subrep => V.toSubmodule) h))⟩⟩

theorem exists_gen_of_cyclic {Q : Type*} [Group Q] [IsCyclic Q] (φ : G →* Q)
    (U : Subgroup G) (h : φ.ker ≤ U) :
    ∃ g, U ⊔ Subgroup.zpowers g = ⊤ := by
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := φ.range)
  obtain ⟨g, rfl⟩ := φ.rangeRestrict_surjective q
  refine ⟨g, top_unique fun x _ => ?_⟩
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hq (φ.rangeRestrict x))
  rw [← map_zpow] at hz
  have hm : x * (g ^ z)⁻¹ ∈ U := h (by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have : φ (g ^ z) = φ x := congrArg Subtype.val hz
    rw [this, mul_inv_cancel])
  rw [← inv_mul_cancel_right x (g ^ z)]
  apply Subgroup.mul_mem _ (Subgroup.mem_sup_left hm)
  exact Subgroup.mem_sup_right ⟨z, rfl⟩

variable {N : Subgroup G} [N.Normal] [IsCyclic (G ⧸ N)]
  {i : Irr k N}

theorem Simple.iso_res_of_cyclic (hx : X.Simple) {S : FRep k N} (hs : S.Simple)
    (hi : S.Embeds (X.comp N.subtype))
    (hst : ∀ g : G, (S.conjugate g).Iso S) :
    (X.comp N.subtype).Iso S := by
  obtain ⟨g, hg⟩ := exists_gen_of_cyclic (QuotientGroup.mk' N) N.subtype.range (by simp)
  exact (hx.iso_res_of_generator hs _ g (MulAut.conjNormal g⁻¹).toMonoidHom
    (fun n => by simp [mul_assoc]) hg hi (hst g).symm).symm

theorem Simple.res_clifford_of_cyclic (hx : X.Simple)
    (hi : i ∈ (X.comp N.subtype).factors) :
    ((X.clifford i).comp (Subgroup.inclusion i.le_inertia)).Iso i.out := by
  let f := Subgroup.inclusion i.le_inertia
  let φ := (QuotientGroup.mk' N).comp i.inertia.subtype
  obtain ⟨g, hg⟩ := exists_gen_of_cyclic φ f.range
    (fun x hx => ⟨⟨x, (QuotientGroup.eq_one_iff _).mp hx⟩, rfl⟩)
  refine ((hx.clifford hi).iso_res_of_generator i.simple_out f g
    (MulAut.conjNormal (g : G)⁻¹).toMonoidHom (fun n => ?_) hg ?_ ?_).symm
  · ext; simp [f, mul_assoc]
  · exact (X.clifford_isotypic i).embeds (hx.dim_clifford_pos hi)
  · exact ((i.smul_eq_iff _ _).mp ((i.mem_inertia g).mp g.prop)).symm

theorem Simple.count_res_of_cyclic [DecidableEq (Irr k N)] (hx : X.Simple)
    (hi : i ∈ (X.comp N.subtype).factors) :
    (X.comp N.subtype).factors.count i = 1 := by
  apply Nat.eq_of_mul_eq_mul_right i.simple_out.dim_pos
  rw [one_mul, ← hx.semisimple.dim_clifford]
  exact (hx.res_clifford_of_cyclic hi).dim

variable (N) in
theorem Simple.nodup_factors_res_of_cyclic (hx : X.Simple) :
    (X.comp N.subtype).factors.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro i
  by_cases hi : i ∈ (X.comp N.subtype).factors
  · exact (hx.count_res_of_cyclic hi).le
  · rw [Multiset.count_eq_zero.mpr hi]; exact Nat.zero_le _

variable [N.FiniteIndex]

theorem Simple.exists_extension_of_cyclic {S : FRep k N} (hs : S.Simple)
    (h : ∀ g : G, (S.conjugate g).Iso S) :
    ∃ X : FRep k G, X.Simple ∧ (X.comp N.subtype).Iso S := by
  have hp : 0 < (S.ind N.subtype).dim := by
    rw [dim_ind _ N.subtype_injective]
    exact Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hs.dim_pos
  obtain ⟨X, hx, hd⟩ := exists_simple_quotient hp
  rw [homDim_ind_left _ _ N.subtype_injective] at hd
  exact ⟨X, hx, hx.iso_res_of_cyclic hs (hs.embeds_iff.mpr hd) h⟩

end OAI.NumberTheory.Langlands.FRep
