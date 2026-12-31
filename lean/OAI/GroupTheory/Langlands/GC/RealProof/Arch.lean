module

public import OAI.NumberTheory.Langlands.ArchClosure
public import OAI.GroupTheory.Langlands.GC.Arch
public import OAI.GroupTheory.Langlands.GC.Roots
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Archimedean Galois groups
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

namespace RealProof

open NumberTheory.Langlands

open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

theorem subsingleton (h : absDegree K = 2) : Subsingleton (AbsGal K) := by
  refine ⟨fun g k ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
  obtain ⟨a,ha⟩ := surjective_archEmb h (archAlgEquiv K x)
  obtain rfl : algebraMap K _ a = x := (archAlgEquiv K).injective (by simpa using ha)
  rw [g.commutes,k.commutes]

theorem exists_neg (h : absDegree K = 1) : ∃ g : AbsGal K, g ≠ 1 := by
  by_contra! hn
  obtain ⟨x,hx⟩ := (archAlgEquiv K).surjective Complex.I
  obtain ⟨a,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := K) x).mpr (fun g ↦ by rw [hn g]; rfl)
  obtain ⟨b,rfl⟩ := surjective_realHom h a
  simpa using congrArg Complex.im hx

theorem conjugate {g : AbsGal K} (hg : g ≠ 1) (x) :
    archAlgEquiv K (g x) = conj (archAlgEquiv K x) := by
  let e := archAlgEquiv K
  have hi : Isometry e := isometry_archAlgEquiv K
  have hi' : Isometry e.symm := by
    intro a b
    rw [← hi _ _,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  let f := e.toRingHom.comp (g.toRingEquiv.toRingHom.comp e.symm.toRingHom)
  have hf : Continuous f :=
    (hi.comp ((isometry_of_isAlgebraic g.toAlgHom).comp hi')).continuous
  have sq (x) : e (g x) = f (e x) := by
    change _ = e (g (e.symm _))
    rw [RingEquiv.symm_apply_apply]
  rcases eq_archEmb_or_conj f hf with h | h
  · exact (hg (DFunLike.ext _ _ fun y ↦ e.injective
      (by rw [sq,h,archEmb_complex]; rfl))).elim
  · rw [sq,h,archEmb_complex]; rfl

variable {p : ℕ} [NeZero p]

theorem neg {g : AbsGal K} (hg : g ≠ 1) (z) :
    (roots K p).ρ g z = -z := by
  apply Mu.ext
  rw [Mu.val_act,Mu.val_neg]
  apply (archAlgEquiv K).injective
  rw [conjugate hg,map_inv₀]
  symm
  apply Complex.inv_eq_conj
  obtain ⟨n,h⟩ := Mu.root z
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne (p^n)) |>.mp
  rw [← norm_pow,← map_pow,h,map_one,norm_one,one_pow]

theorem all {g : AbsGal K} (hg : g ≠ 1) (t : AbsGal K) : t = 1 ∨ t = g :=
  or_iff_not_imp_left.mpr fun ht ↦ DFunLike.ext _ _ fun x ↦
    (archAlgEquiv K).injective (by rw [conjugate hg,conjugate ht])

theorem euler (X : DM p (roots K p)) :
    Nat.card (X.A.H 1) * Nat.card X.A ^ absDegree K =
      Nat.card (X.A.H 0) * Nat.card (X.B.H 0) := by
  rcases absDegree_arch K with h | h
  · obtain ⟨g,hg⟩ := exists_neg h
    have : Finite (AbsGal K) := Set.finite_univ_iff.mp
      (((Set.finite_singleton g).insert 1).subset (fun x _ ↦ all hg x))
    have : DiscreteTopology (AbsGal K) := Finite.instDiscreteTopology
    rw [h,pow_one]
    refine X.euler_real g hg ?_ (all hg) (neg hg)
    exact (all hg _).resolve_right (fun e ↦ hg (mul_left_cancel (e.trans (mul_one _).symm)))
  · have := subsingleton h
    rw [h]
    exact X.euler_complex

end RealProof

end OAI.GroupTheory.Langlands.GC
