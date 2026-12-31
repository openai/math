module

public import OAI.NumberTheory.Langlands.BZ.FormDeformation
public import OAI.NumberTheory.Langlands.SmRep.Positive
public import OAI.NumberTheory.Langlands.SmRep.Avg
import OAI.NumberTheory.Langlands.SmRep.Irred
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Deformation of unitarity by checking each finite level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Compression

open scoped ComplexConjugate
open FormDeformation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]



variable {π : SmRep G}

private abbrev Forms (π : SmRep G) := π.conjugate.Hom π.dual

private def RealForm (f : Forms π) := ∀ x y, conj (f.pairing (π.bar x) y) = f.pairing (π.bar y) x

private def adj (f : Forms π) : Forms π :=
  SmRep.Hom.ofPairing _ _
  { toFun := fun x =>
      { toFun := fun y => conj (f.pairing (π.bar y) (π.unbar x))
        map_add' := by intros; simp
        map_smul' := by intros; simp [map_smulₛₗ] }
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp [map_smulₛₗ] }
  (by
    intro g x y
    change conj (f.pairing (π.bar (π.ρ g y)) (π.ρ g (π.unbar x))) = _
    rw [π.bar_ρ, f.pairing_invariant]
    rfl)

private lemma real_adj (f : Forms π) : RealForm (f + adj f) := by
  intro x y
  change conj (f.pairing _ _ + conj (f.pairing (π.bar y) x)) =
    f.pairing (π.bar y) x + conj (f.pairing (π.bar x) y)
  rw [map_add,starRingEnd_self_apply,add_comm]



private lemma adj_I (f : Forms π) : adj (Complex.I • f) = -(Complex.I • adj f) := by
  ext x
  apply π.dual_ext
  intro y
  change conj (Complex.I * f.pairing (π.bar y) (π.unbar x)) =
    -(Complex.I * conj (f.pairing (π.bar y) (π.unbar x)))
  simp

private lemma exists_real (hn : Nontrivial π) (e : π.conjugate.IsIso π.dual) (v : π) :
    ∃ f : Forms π, RealForm f ∧ f ≠ 0 ∧ 0 ≤ (f.pairing (π.bar v) v).re := by
  obtain ⟨e⟩ := e
  obtain ⟨f,i,n⟩ : ∃ f : Forms π, RealForm f ∧ f ≠ 0 := by
    let f := e.toHom
    rcases eq_or_ne (f + adj f) 0 with z | n
    · refine ⟨_, real_adj (Complex.I • f), ?_⟩
      rw [adj_I, eq_neg_of_add_eq_zero_right z, smul_neg, neg_neg, ← two_smul ℂ,
        smul_smul]
      apply smul_ne_zero (by simp)
      obtain ⟨x,n⟩ := exists_ne (0:π)
      intro q
      exact n (π.bar.injective (e.injective (show f (π.bar x) = f (π.bar 0) from by simp [q])))
    exact ⟨_, real_adj f, n⟩
  rcases le_total 0 (f.pairing (π.bar v) v).re with p|p
  · exact ⟨_,i,n,p⟩
  refine ⟨-f,?_,neg_ne_zero.mpr n,neg_nonneg.mpr p⟩
  intro x y
  change conj (-f.pairing (π.bar x) y) = -_
  rw [map_neg,i]
  rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {K : Subgroup G} (h : IsCompact (K : Set G))
variable (u : V ≃ₗ[ℂ] π.fixed (K : Set G))

def pr : π →ₗ[ℂ] V :=
  u.symm.toLinearMap.comp ((π.avg K).codRestrict _ (π.avg_mem h))

def move (g : G) (v : V) := pr h u (π.ρ g (u v))

private lemma pr_u (v : V) : pr h u (u v) = v := by
  apply u.injective
  rw [pr, LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  exact Subtype.ext (π.avg_fixed h (u v).property)

private lemma cyclic (i : π.Irred) : Cyclic (move h u) := by
  intro x n L z
  have nx : (u x).val ≠ 0 := fun q =>
    n (u.injective (by rw [map_zero]; exact Subtype.ext q))
  have b : ⊤ ≤ (L.comp (pr h u)).ker := by
    change (⊤ : π.Sub).toSubmodule ≤ _
    rw [← i.span nx,π.toSubmodule_span_singleton,Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    exact z g
  ext y
  rw [← pr_u h u y]
  exact b (show (u y).val ∈ _ from trivial)

private lemma pr_pair (f : Forms π) (x : V) (y : π) :
    f.pairing (π.bar (u x)) (u (pr h u y)) = f.pairing (π.bar (u x)) y := by
  have e : (u (pr h u y)).val = π.avg K y := by
    rw [pr, LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]; rfl
  rw [e,f.pairing_apply,← π.eval_avg h,π.dual.avg_fixed h]
  · rfl
  intro g hg
  rw [← f.comm,← π.bar_ρ,(u x).property g hg]

variable [FiniteDimensional ℂ V]

private def cut (f : Forms π) : Form V :=
  letI : FiniteDimensional ℝ V := inferInstance
  LinearMap.toContinuousLinearMap
  { toFun := fun x => LinearMap.toContinuousLinearMap
      ((f.pairing (π.bar (u x))).comp
        ((π.fixed (K:Set G)).subtype.comp u.toLinearMap))
    map_add' := by intros; ext; simp
    map_smul' := by
      intro r x
      ext; simp
      rw [← Complex.coe_smul, map_smul, Submodule.coe_smul_of_tower,
        map_smulₛₗ, map_smul, Complex.conj_ofReal, LinearMap.smul_apply, smul_eq_mul] }

private lemma cut_invariant {f : Forms π} (hf : RealForm f) :
    Invariant (move h u) (cut u f) := by
  refine ⟨fun _ _ => hf _ _, fun g x y => ?_⟩
  change f.pairing (π.bar (u x)) (u (pr h u _)) =
    f.pairing (π.bar (u (pr h u _))) (u y)
  rw [pr_pair,← hf (u y),pr_pair,hf]
  symm
  rw [← f.pairing_invariant g, ← π.bar_ρ, ← π.ρ_mul,
    mul_inv_cancel, π.ρ_one]

include h in
private lemma cut_ne [Nontrivial V] (i : π.Irred) {f : Forms π} (n : f ≠ 0) : cut u f ≠ 0 := by
  intro z
  obtain ⟨x,nx⟩ := exists_ne (0:V)
  have p : f (π.bar (u x)) = 0 := by
    apply π.dual_ext
    intro y
    change f.pairing (π.bar (u x)) y = 0
    rw [← pr_pair h]
    change cut u f x _ = 0
    simp [z]
  have q := i.conjugate.injective n (p.trans (map_zero _).symm)
  exact nx (u.injective (Subtype.ext (π.bar.injective (by simp [q]))))

variable {T : Type} [TopologicalSpace T]

structure Family (π : T → SmRep G) : Prop where
  irred (t : T) : (π t).Irred
  hermitian (t : T) : (π t).conjugate.IsIso (π t).dual
  base : ∃ t, (π t).Unitarizable

structure Level (π : T → SmRep G) where
  K : Subgroup G
  compact : IsCompact (K : Set G)
  V : Type
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  [finite : FiniteDimensional ℂ V]
  u (t : T) : V ≃ₗ[ℂ] (π t).fixed (K : Set G)
  continuous (g : G) (x : V) : Continuous (fun t => move compact (u t) g x)

attribute [instance] Level.group Level.space Level.finite

variable [PreconnectedSpace T] {ρ : T → SmRep G} (a : Family ρ)
include a

private lemma definite (L : Level ρ) (v : L.V) (hv : v ≠ 0)
    {t : T} {f : Forms (ρ t)} (i : RealForm f) (n : f ≠ 0)
    (b : 0 ≤ (cut (L.u t) f v v).re) : PD (cut (L.u t) f) := by
  have : Nontrivial L.V := ⟨v,0,hv⟩
  refine deform v (fun t => move L.compact (L.u t)) hv L.continuous
    (fun t => cyclic _ _ (a.irred t)) ?_ ?_ t (cut_invariant _ _ i)
    (cut_ne L.compact _ (a.irred t) n) b
  · intro t
    obtain ⟨_,j,m,c⟩ := exists_real (a.irred t).nontrivial (a.hermitian t) (L.u t v)
    exact ⟨_,cut_invariant _ _ j, cut_ne L.compact _ (a.irred t) m,c⟩
  · obtain ⟨s,c,hc⟩ := a.base
    have j : RealForm ((ρ s).innerHom c hc) := fun x y => c.conj_inner_symm y x
    refine ⟨s,_,cut_invariant _ _ j,fun x hx => ?_⟩
    exact SmRep.positive_innerHom c hc (L.u s x)
      (fun z => hx ((L.u s).injective (by rw [map_zero]; exact Subtype.ext z)))

theorem Family.unitary (t : T)
    (levels : ∀ x y : ρ t, ∃ L : Level ρ, x ∈ (ρ t).fixed (L.K : Set G) ∧
                                         y ∈ (ρ t).fixed (L.K : Set G)) :
    (ρ t).Unitarizable := by
  have := (a.irred t).nontrivial
  obtain ⟨v,nv⟩ := exists_ne (0:ρ t)
  obtain ⟨f,i,n,b⟩ := exists_real (a.irred t).nontrivial (a.hermitian t) v
  refine SmRep.Hom.Positive.unitarizable (f := f) (fun x nx => ?_)
  obtain ⟨L,j,k⟩ := levels v x
  obtain ⟨w,rfl⟩ : ∃ w, (L.u t w).val = v := ⟨(L.u t).symm ⟨_,j⟩,by simp⟩
  obtain ⟨y,rfl⟩ : ∃ y, (L.u t y).val = x := ⟨(L.u t).symm ⟨_,k⟩,by simp⟩
  exact definite a L w (by rintro rfl; simp at nv) i n b y (by rintro rfl; simp at nx)

omit [PreconnectedSpace T] a in
lemma continuous_move {J : Type} (k : IsCompact (K : Set G)) (o : IsOpen (K : Set G))
    (u : ∀ t, V ≃ₗ[ℂ] (ρ t).fixed (K : Set G))
    (p : J → V →ₗ[ℂ] ℂ) (separate : ∀ x, (∀ j, p j x = 0) → x = 0)
    (eval : ∀ j, ∃ q : ∀ t, (ρ t) →ₗ[ℂ] ℂ, (∀ t v, p j v = q t (u t v)) ∧
      ∀ g v, Continuous (fun t => q t ((ρ t).ρ g (u t v))))
    (g : G) (x : V) :
    Continuous (fun t => move k (u t) g x) := by
  have ker : (LinearMap.pi p).ker = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun v e => separate v (congrFun e)
  apply (LinearMap.isClosedEmbedding_of_injective ker).isEmbedding.continuous_iff.mpr
  refine continuous_pi fun j => ?_
  change Continuous (fun t => p j (move k (u t) g x))
  obtain ⟨q,e,c⟩ := eval j
  let L := K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp K.subtype)
  have : CompactSpace K := isCompact_iff_compactSpace.mp k
  have := L.quotient_finite_of_isOpen (o.preimage
    (show Continuous (fun w : K => g⁻¹ * w.val * g⁻¹⁻¹) by fun_prop))
  let := Fintype.ofFinite (K ⧸ L)
  have val t : p j (move k (u t) g x) =
      (Fintype.card (K ⧸ L) : ℂ)⁻¹ • ∑ w : K ⧸ L,
        q t ((ρ t).ρ (w.out.val * g) (u t x)) := by
    rw [e t,move, pr, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    change q t ((ρ t).avg K _) = _
    rw [(ρ t).avg_eq_sum_quotient k L _ (fun _ => Quotient.out_eq _) _ ?_,
      map_smul, map_sum]
    · simp only [SmRep.ρ_mul]
    · intro w hw
      have hw' : g⁻¹ * w.val * g⁻¹⁻¹ ∈ K := hw
      convert congrArg ((ρ t).ρ g) ((u t x).property _ hw') using 1
      rw [← SmRep.ρ_mul, ← SmRep.ρ_mul]
      group
  simp_rw [val]
  have cf (w : K ⧸ L) := c (w.out.val * g) x
  exact (continuous_finsetSum Finset.univ (fun w _ => cf w)).const_smul
    (Fintype.card (K ⧸ L) : ℂ)⁻¹

end OAI.NumberTheory.Langlands.BZ.Compression
