module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.Rational
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Stable p-adic lattices and inverting p on continuous cohomology

Continuous cochains with rational coefficients have bounded denominators,
so the comparison is direct. Applies to any compact group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory

open Module Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A stable ℤp-lattice. -/
structure ZLattice (p : Nat.Primes) (W : CRep ℚ_[p] G) where
  T : CRep ℤ_[p] G
  inc : SHom (algebraMap ℤ_[p] ℚ_[p]) T W
  injective : Function.Injective inc
  span : Submodule.span ℚ_[p] (Set.range inc) = ⊤
  [free : Module.Free ℤ_[p] T]
  [finite : Module.Finite ℤ_[p] T]
  [top : IsModuleTopology ℤ_[p] T]

variable {p : Nat.Primes} {W : CRep ℚ_[p] G}

namespace ZLattice

attribute [instance] free finite top

variable (L : W.ZLattice p)

lemma invertsP : InvertsP L.inc.hom := .of_injective L.injective L.span

lemma finrank : Module.finrank ℤ_[p] L.T = Module.finrank ℚ_[p] W :=
  L.invertsP.finrank.symm

def res {G' : Type} [Group G'] [TopologicalSpace G'] (φ : G' →ₜ* G) :
    (W.res φ).ZLattice p where
  T := L.T.res φ
  inc := L.inc.res φ
  injective := L.injective
  span := L.span

end ZLattice

section

variable (W) [IsModuleTopology ℚ_[p] W]

lemma qp_t2 [Module.Finite ℚ_[p] W] : T2Space W :=
  let e := (Free.chooseBasis ℚ_[p] W).equivFun
  T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)

variable [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]

private lemma isOpen_of_basis {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] W)
    (S : Submodule ℤ_[p] W) (h : ∀ i, b i ∈ S) : IsOpen (S : Set W) := by
  have h' (i) : ∀ᶠ w in 𝓝 (0 : W), ‖b.repr w i‖ ≤ 1 := by
    have hc := IsModuleTopology.continuous_of_linearMap (b.coord i)
    exact (hc.norm.tendsto 0).eventually (ge_mem_nhds (by simp))
  have hS : ∀ᶠ w in 𝓝 (0 : W), w ∈ S := by
    filter_upwards [eventually_all.mpr h'] with w hw
    rw [← b.sum_repr w]
    apply S.sum_mem
    intro i _
    let z : ℤ_[p] := ⟨_,hw i⟩
    rw [show b.repr w i • b i = z • b i from algebraMap_smul ℚ_[p] z (b i)]
    exact S.smul_mem z (h i)
  exact S.toAddSubgroup.isOpen_of_mem_nhds hS

end

namespace ZLattice

variable [IsModuleTopology ℚ_[p] W] (L : W.ZLattice p)

lemma embedding : IsEmbedding L.inc := by
  have := L.invertsP.finite
  have := qp_t2 W
  have := Module.Finite.compactSpace ℤ_[p] L.T
  exact (L.inc.cont.isClosedEmbedding L.injective).isEmbedding

lemma isOpen : IsOpen (Set.range L.inc) := by
  let := Module.compHom W (algebraMap ℤ_[p] ℚ_[p])
  let : IsScalarTower ℤ_[p] ℚ_[p] W := IsScalarTower.of_compHom _ _ _
  let b := Free.chooseBasis ℤ_[p] L.T
  exact isOpen_of_basis W (L.invertsP.basis b) L.inc.hom.overBase.range
    (fun i => ⟨b i, (L.invertsP.basis_apply b i).symm⟩)

lemma surj_compact {s : Set W} (hs : IsCompact s) :
    ∃ n : ℕ, ∀ y ∈ s, ∃ x, L.inc x = (p.val ^ n : ℕ) • y := by
  let U (n : ℕ) := (fun y : W => (p.val ^ n : ℕ) • y) ⁻¹' Set.range L.inc
  have h : Monotone U := monotone_nat_of_le_succ (by
    rintro n y ⟨x, hx⟩
    exact ⟨p.val • x, by rw [map_nsmul, hx, pow_succ']; exact (mul_smul _ _ _).symm⟩)
  exact hs.elim_directed_cover U (fun n => L.isOpen.preimage (by fun_prop))
    (fun y _ => Set.mem_iUnion.mpr (L.invertsP.surj y)) h.directed_le

end ZLattice

lemma zp_moduleTopology (p : Nat.Primes) (A : Type) [AddCommGroup A] [Module ℤ_[p] A]
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul ℤ_[p] A] [T2Space A]
    [Free ℤ_[p] A] [Module.Finite ℤ_[p] A] : IsModuleTopology ℤ_[p] A := by
  let e := (Free.chooseBasis ℤ_[p] A).equivFun.symm
  have hc : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hd : Continuous e.symm :=
    (hc.isClosedEmbedding e.injective).isEmbedding.continuous_iff.mpr
      (continuous_id.congr (fun x => (e.apply_symm_apply x).symm))
  exact IsModuleTopology.iso ⟨e, hc, hd⟩

section

variable (W) [IsModuleTopology ℚ_[p] W] [Module.Finite ℚ_[p] W]
    [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]

lemma exists_zLattice_of_stable
    (S : Submodule ℤ_[p] W) (fg : S.FG)
    (sp : Submodule.span ℚ_[p] (S : Set W) = ⊤)
    (stable : ∀ (g : G) (x : W), x ∈ S → W.ρ g x ∈ S) :
    ∃ L : W.ZLattice p, Set.range L.inc = S := by
  have : ContinuousSMul ℤ_[p] ℚ_[p] := ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  have : ContinuousSMul ℤ_[p] W := IsScalarTower.continuousSMul ℚ_[p]
  have : Module.IsTorsionFree ℤ_[p] W := .trans ℚ_[p]
  have := qp_t2 W
  have := Module.Finite.of_fg fg
  have : Free ℤ_[p] S := inferInstance
  have := zp_moduleTopology p S
  let T : CRep ℤ_[p] G := CRep.of (W := S) {
    toFun := fun g => ((W.ρ g).restrictScalars ℤ_[p]).restrict (fun {x} => stable g x)
    map_one' := LinearMap.ext fun x => Subtype.ext (by
      change W.ρ 1 x = x
      simp)
    map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by
      change W.ρ (g*h) x = W.ρ g (W.ρ h x)
      simp)
  } (Continuous.subtype_mk
    (continuous_ρ continuous_fst (continuous_subtype_val.comp continuous_snd)) _)
  let i : SHom (algebraMap ℤ_[p] ℚ_[p]) T W :=
    ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => (algebraMap_smul _ _ _).symm⟩,
      fun _ _ => rfl, continuous_subtype_val⟩
  have hi : Set.range i = S := Subtype.range_val
  exact ⟨{
    T := T
    inc := i
    injective := Subtype.val_injective
    span := by rw [hi]; exact sp
  }, hi⟩

end

lemma exists_zLattice (p : Nat.Primes) (W : CRep ℚ_[p] G)
    [CompactSpace G] [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W] :
    Nonempty (W.ZLattice p) := by
  let := Module.compHom W (algebraMap ℤ_[p] ℚ_[p])
  let : IsScalarTower ℤ_[p] ℚ_[p] W := IsScalarTower.of_compHom _ _ _
  let b := Free.chooseBasis ℚ_[p] W
  let S := Submodule.span ℤ_[p] (Set.range b)
  let D : Submodule ℤ_[p] W := {
    carrier := {x | ∀ g, W.ρ g x ∈ S}
    zero_mem' := by simp
    add_mem' := fun hx hy g => by rw [map_add]; exact S.add_mem (hx g) (hy g)
    smul_mem' := fun z _ hx g => by rw [← algebraMap_smul ℚ_[p] z, map_smul, algebraMap_smul]; exact S.smul_mem z (hx g)
  }
  have hfg : D.FG := (show S.FG from Submodule.fg_span (Set.finite_range _)).of_le
    (fun x hx => by simpa using hx 1)
  have hst : ∀ g x, x ∈ D → W.ρ g x ∈ D :=
    fun g x hx g' => by simpa using hx (g'*g)
  suffices h : Submodule.span ℚ_[p] (D : Set W) = ⊤ by
    obtain ⟨L,_⟩ := exists_zLattice_of_stable W D hfg h hst; exact ⟨L⟩
  have ho := isOpen_of_basis W b S (fun i => Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨_,v,_,hov,hu,hv,h⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : W))) (ho.preimage W.cont)
    (by rintro ⟨g,x⟩ ⟨_, rfl⟩; change W.ρ g 0 ∈ S; simp)
  apply top_unique
  intro x _
  have ht : Tendsto (fun n => (p.val : ℚ_[p]) ^ n • x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(p.val : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).smul_const x
  obtain ⟨n,hn⟩ := (ht.eventually (hov.mem_nhds (hv rfl))).exists
  have hd : (p.val : ℚ_[p]) ^ n • x ∈ D := fun g =>
    @h (g,_) ⟨hu trivial, hn⟩
  rw [← inv_smul_smul₀ (pow_ne_zero n
    (show (p.val : ℚ_[p]) ≠ 0 by exact_mod_cast p.prop.ne_zero)) x]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hd)

end BSD.Common.CRep

namespace BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory

namespace ZLattice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : Nat.Primes} {W : CRep ℚ_[p] G} (L : W.ZLattice p)

lemma C_injective (i : ℤ) : Function.Injective (L.inc.C i) := by
  intro x y h
  cases i with
  | negSucc _ => exact cochains_eq_neg (by omega) ..
  | ofNat n =>
    exact ContinuousMap.ext fun g => L.injective (DFunLike.congr_fun h g)

variable [CompactSpace G] [IsModuleTopology ℚ_[p] W]

lemma C_surj (i : ℤ) (y : W.cochains.X i) :
    ∃ (n : ℕ) (x : L.T.cochains.X i), L.inc.C i x = (p.val ^ n : ℕ) • y := by
  cases i with
  | negSucc _ => exact ⟨0, 0, cochains_eq_neg (by omega) ..⟩
  | ofNat k =>
    change W.Cochain k at y
    obtain ⟨n,hn⟩ := L.surj_compact (isCompact_range y.continuous)
    choose z hz using fun g => hn (y g) (Set.mem_range_self g)
    have hc : Continuous z :=
      L.embedding.continuous_iff.mpr
        ((y.continuous.const_smul (p.val ^ n : ℕ)).congr (fun g => (hz g).symm))
    exact ⟨n, (⟨z,hc⟩ : L.T.Cochain k), ContinuousMap.ext hz⟩


lemma invertsP_H (i : ℤ) : InvertsP (L.inc.H i) where
  surj y := by
    obtain ⟨w,hw,rfl⟩ := W.cochains.exists_cls i y
    obtain ⟨n,z,hz⟩ := L.C_surj i w
    have hc : L.T.cochains.d i (i+1) z = 0 := by
      apply L.C_injective
      rw [← SHom.d_C, hz, map_nsmul, hw, smul_zero, map_zero]
    refine ⟨n,L.T.cochains.cls i z hc,?_⟩
    rw [SHom.H_cls, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← W.cochains.cls_smul]
    apply CochainComplex.cls_congr
    rw [hz, Nat.cast_smul_eq_nsmul]
  ker {x} hx := by
    obtain ⟨w,_,rfl⟩ := L.T.cochains.exists_cls i x
    rw [SHom.H_cls, CochainComplex.cls_eq_zero_iff] at hx
    obtain ⟨t,ht⟩ := hx
    obtain ⟨n,z,hz⟩ := L.C_surj _ t
    use n
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← L.T.cochains.cls_smul,
      CochainComplex.cls_eq_zero_iff]
    refine ⟨z, L.C_injective i ?_⟩
    rw [← SHom.d_C, hz, map_nsmul, ht, Nat.cast_smul_eq_nsmul, map_nsmul]

lemma invertsP_H1 : InvertsP L.inc.H1 :=
  (L.invertsP_H 1).transport _ _ (fun x => (L.inc.h1Equiv_H x).symm)

lemma invertsP_invts : InvertsP L.inc.invts :=
  (L.invertsP_H 0).transport _ _ (fun x => (L.inc.h0Equiv_H x).symm)


omit [IsTopologicalGroup G] [CompactSpace G] [IsModuleTopology ℚ_[p] W] in
lemma Z1_injective : Function.Injective L.inc.Z1 :=
  fun _ _ h => Z1.ext fun g => L.injective (DFunLike.congr_fun h g)

lemma invertsP_Z1 : InvertsP L.inc.Z1 where
  surj y := by
    obtain ⟨n,z,hz⟩ := L.C_surj 1 (W.to1 y)
    have hc : L.T.cochains.d 1 (1+1) z = 0 := by
      apply L.C_injective
      rw [← SHom.d_C, hz, map_nsmul, d_to1, smul_zero, map_zero]
    refine ⟨n,L.T.from1 z hc,W.to1_injective ?_⟩
    change L.inc.C 1 (L.T.to1 (L.T.from1 z hc)) = _
    rw [to1_from1, hz, map_nsmul]
  ker hx := ⟨0, by rw [(map_eq_zero_iff _ L.Z1_injective).mp hx, smul_zero]⟩

end ZLattice
end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
