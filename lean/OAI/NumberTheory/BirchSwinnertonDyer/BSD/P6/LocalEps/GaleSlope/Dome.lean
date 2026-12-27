module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.DiscIndex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Perm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension

/-! # Permutation conductor formula on a finite quotient -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


structure Dome (p : Nat.Primes) extends Base p where
  [gal : IsGalois ℚ_[p] carrier]
attribute [instance] Dome.gal
instance : CoeSort (Dome p) Type := ⟨fun M => M.carrier⟩

namespace Dome

open _root_.Representation Representation Herbrand
open scoped LocalNorm

variable (M : Dome p)
abbrev G := Gal(M/ℚ_[p])
abbrev val := IsScalarTower.toAlgHom ℚ_[p] M (PadicAlgCl p)
abbrev q : Gp p →* M.G := (GalAbs.quotient M.val).toMonoidHom
abbrev I : Subgroup M.G := localLower ℚ_[p] M 0

theorem surj : Function.Surjective M.q := GalAbs.quotient_surjective _
theorem mapI : (localInertia ℚ_[p]).map M.q = M.I :=
  map_localInertia_quotient ..
theorem q_mem {g} (hg : g ∈ localInertia ℚ_[p]) : M.q g ∈ M.I :=
  M.mapI ▸ ⟨_, hg, rfl⟩

/-- Finite sum for the Artin conductor on the quotient. -/
def cost : (M.G → ℚ) →ₗ[ℚ] ℝ where
  toFun f := (∑ g, jump (localLower ℚ_[p] M) g * ((f 1 : ℝ) - f g)) / localRam ℚ_[p] M
  map_add' f h := by
    rw [← add_div, ← Finset.sum_add_distrib]
    refine congrArg (· / _) (Finset.sum_congr rfl (fun g _ => ?_))
    simp only [Pi.add_apply, Rat.cast_add]
    ring
  map_smul' a f := by
    rw [RingHom.id_apply, Rat.smul_def, ← mul_div_assoc, Finset.mul_sum]
    refine congrArg (· / _) (Finset.sum_congr rfl (fun g _ => ?_))
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
    ring

theorem cost_apply (f : M.G → ℚ) :
    M.cost f = (∑ g, jump (localLower ℚ_[p] M) g * ((f 1 : ℝ) - f g)) / localRam ℚ_[p] M := rfl

theorem cost_congr (f f' : M.G → ℚ)
    (h : ∀ g ∈ localInertia ℚ_[p], f (M.q g) = f' (M.q g)) :
    M.cost f = M.cost f' := by
  have h' : f 1 = f' 1 := by rw [← map_one M.q]; exact h 1 (Subgroup.one_mem _)
  rw [cost_apply, cost_apply]
  refine congrArg (· / _) (Finset.sum_congr rfl (fun g _ => ?_))
  by_cases hg : g ∈ M.I
  · rw [← M.mapI] at hg
    obtain ⟨τ,hτ,rfl⟩ := hg
    rw [h', h _ hτ]
  · simp [jump_of_notMem hg]

lemma cost_perm (K : Base p) (H : Subgroup M.G)
    (h : H.comap M.q = K.iota.toMonoidHom.range) :
    M.cost (fun g => (permCount H g : ℚ)) = K.discVal := by
  rw [K.iota_range] at h
  have hK : K.range ≤ M.range := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M.range]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have ht : M.q τ = 1 := by
      ext x
      apply embedding_injective M.val
      exact (GalAbs.quotient_apply M.val τ x).trans
        ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ _ ⟨x,rfl⟩)
    have hh : τ ∈ K.range.fixingSubgroup := by
      rw [← h, Subgroup.mem_comap, ht]
      exact H.one_mem
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh x hx
  let i := K.inclusion M.toEmbedded hK
  have hi (x) : M.val (i x) = algebraMap _ _ x := K.algebraMap_inclusion ..
  let f (g : M.G) : K →ₐ[ℚ_[p]] M := g.toAlgHom.comp i
  have sur (j) : ∃ g, f g = j := by
    obtain ⟨g,hg⟩ := exists_gal_postcomp i j
    exact ⟨g,DFunLike.ext _ _ hg⟩
  have stab (g) : g ∈ H ↔ f g = i := by
    obtain ⟨τ,rfl⟩ := M.surj g
    rw [← Subgroup.mem_comap, h, IntermediateField.mem_fixingSubgroup_iff]
    have he (x : K) : τ (algebraMap _ _ x) = M.val (f (M.q τ) x) := by
      rw [← hi]; exact (GalAbs.quotient_apply M.val τ (i x)).symm
    constructor
    · intro ht
      ext x
      apply embedding_injective M.val
      rw [← he, hi]; exact ht _ ⟨_,rfl⟩
    · rintro hh _ ⟨x,rfl⟩
      exact (he x).trans (by rw [hh]; exact hi x)
  have pc (g) : permCount H g =
      Nat.card {j : K →ₐ[ℚ_[p]] M // g.toAlgHom.comp j = j} := by
    apply perm_shows _ f sur _ _ _ (fun _ => rfl)
    intro x y
    rw [stab, DFunLike.ext_iff, DFunLike.ext_iff]
    exact forall_congr' (fun z => eq_comm.trans x.symm_apply_eq.symm)
  have po : permCount H 1 = Nat.card (K →ₐ[ℚ_[p]] M) :=
    (pc 1).trans (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl)))
  have hp := localRam_pos ℚ_[p] M
  rw [cost_apply, div_eq_iff (by positivity), mul_comm]
  push_cast
  simp_rw [po, pc]
  exact_mod_cast (disc_index K M.toBase i).symm

/-- Every subgroup of the quotient is realized by a local base. -/
theorem exists_base (H : Subgroup M.G) :
    ∃ K : Base p, H.comap M.q = K.iota.toMonoidHom.range := by
  have ho : IsOpen (↑(H.comap M.q) : Set (Gp p)) :=
    (H.comap M.q).isOpen_of_mem_nhds (mem_of_superset
      ((GalAbs.quotient_openKer M.val).mem_nhds (M.q.ker.one_mem)) (fun g hg => by
        rw [SetLike.mem_coe, Subgroup.mem_comap, show M.q g = 1 from hg]; exact H.one_mem))
  obtain ⟨K,h,hK⟩ := (base p).exists_range_res _ ho
  rw [Base.res_base] at hK
  exact ⟨K,hK.symm⟩

/-- Cofinality. -/
theorem exists_dome {s : Set (Gp p)} (hs : s ∈ 𝓝 1) :
    ∃ N : Dome p, (N.q.ker : Set (Gp p)) ⊆ s := by
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_subset hs
  refine ⟨{ Base.ofField L.toIntermediateField with gal := inferInstanceAs (IsGalois ℚ_[p] L) },
    hL⟩

end Dome
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
