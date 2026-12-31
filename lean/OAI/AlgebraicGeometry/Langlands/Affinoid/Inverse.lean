module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Diagonal
public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import OAI.AlgebraicGeometry.Langlands.FiniteCriterion
import OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom.DomainTopology
import OAI.AlgebraicGeometry.Langlands.Affinoid.Pure
import OAI.AlgebraicGeometry.Langlands.Affinoid.Height
import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import Mathlib.RingTheory.Nakayama

/-!
# Local inverse by diagonal and shrinking
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Set Function Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

lemma MonoOn.surjective {f : A →ₐ[K] B} (h : MonoOn f univ)
    (hf : f.Finite) : Surjective f := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  let N := LinearMap.range (Algebra.linearMap A B)
  intro b
  change b ∈ N
  by_contra hn
  have hn' : N.colon {b} ≠ ⊤ := by simpa [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton]
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hn'
  suffices H : ⊤ ≤ N ⊔ m • (⊤ : Submodule A B) by
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      Module.Finite.fg_top le_rfl H
    have hrm : r ∈ m := hle (Submodule.mem_colon_singleton.mpr
      (hr' (Submodule.smul_mem_pointwise_smul b r _ Submodule.mem_top)))
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.sub_mem hrm hr))
  rw [Ideal.smul_top_eq_map]
  let I := m.map f
  have := isClosed K I
  let q := Ideal.Quotient.mkₐ K I
  obtain ⟨x,hx⟩ := exists_pt_of_maximal K m hm
  have he a : q (f a) = algebraMap K _ (x a) := by
    rw [← q.commutes, ← f.commutes, ← sub_eq_zero, ← map_sub, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_map_of_mem
    rw [← hx]
    simp
  have hq (t) : ∃ k, q t = algebraMap K _ k := by
    cases subsingleton_or_nontrivial (B ⧸ I)
    · exact ⟨0, Subsingleton.elim ..⟩
    obtain ⟨y⟩ := nonempty_pt (A := B ⧸ I) K
    let q' := (Algebra.ofId K (B ⧸ I)).comp (y.comp q)
    have eq : q = q' := by
      refine h (.of K _) q q' (fun _ => trivial) (fun _ => trivial) ?_
      ext a
      change q (f a) = algebraMap K _ (y (q (f a)))
      rw [he, y.commutes]; rfl
    exact ⟨_,DFunLike.congr_fun eq t⟩
  intro t _
  obtain ⟨k,hk⟩ := hq t
  refine Submodule.mem_sup.mpr ⟨_, ⟨algebraMap K A k,rfl⟩, t - f (algebraMap K A k), ?_,
    add_sub_cancel _ _⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [map_sub,hk,f.commutes,q.commutes,sub_self]

variable {f : A →ₐ[K] B} {y : Berk B}

/-- Local finiteness criterion. -/
lemma finite_near (hy : y ∈ Berk.inner K B) {U : Set (Berk B)} (hu : U ∈ nhds y)
    (hi : ∀ z ∈ U, Berk.map f z = Berk.map f y → z = y) :
    ∃ S ∈ nhds (Berk.map f y),
      ∀ (C : AffinoidAlg K) (V : Set (Berk A)) (g : A →ₐ[K] C),
        V ⊆ S → V ∈ nhds (Berk.map f y) → IsDom V g →
        ∃ (D : AffinoidAlg K) (i : B →ₐ[K] D) (j : C →ₐ[K] D),
          i.comp f = j.comp g ∧ j.Finite ∧ ∃ W ∈ nhds y, W ⊆ U ∧ IsDom W i := by
  obtain ⟨P,hP,⟨B',r,hr⟩,hPu⟩ := exists_region K hu
  obtain ⟨y',rfl⟩ := hr.surj (mem_of_mem_nhds hP)
  obtain ⟨n,x,hx,hxy⟩ := Berk.exists_inner_gen (Berk.mem_inner_dom hr hy hP)
  let q := r.comp f
  have ho : IsOpen {z : Berk B' | ∀ k, z (x k) < 1} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (Berk.continuous_eval _) continuous_const
  have hs : Berk.map q ⁻¹' {Berk.map q y'} ⊆ {z | ∀ k, z (x k) < 1} := by
    intro z hz
    rw [show z = y' from hr.injective (hi _ (hPu (hr.mem z)) hz)]
    exact hxy
  obtain ⟨S,ho,hy',hs'⟩ := Berk.exists_nhds_of_fiber q ho hs
  refine ⟨S, ho.mem_nhds (hy' rfl), fun C V g hV hv hg => ?_⟩
  obtain ⟨D,i,j,hp⟩ := exists_pushout q g
  refine ⟨D,i.comp r,j,hp.eqn,(hx.over q).finite_over hg.mem ?_ hp,
    _, ?_, ?_, (hp.symm.base_change_dom hg).comp hr⟩
  · exact fun _ hz => hs' (hV hz)
  · exact hr.image_mem_nhds hP ((Berk.continuous_map q).continuousAt hv)
  · exact image_subset_iff.mpr fun z _ => hPu (hr.mem z)

variable {p : ℕ} [Fact p.Prime] [CharP K p]

lemma closed_near (hy : y ∈ Berk.inner K B) (hs : SpansAt p f y)
    (hsurj : Surjective (Berk.mapH f (y := y) rfl))
    {U : Set (Berk B)} (hu : U ∈ nhds y) :
    ∃ S ∈ nhds (Berk.map f y),
      ∀ (C : AffinoidAlg K) (V : Set (Berk A)) (g : A →ₐ[K] C),
        V ⊆ S → V ∈ nhds (Berk.map f y) → IsDom V g →
        ∃ (D : AffinoidAlg K) (i : B →ₐ[K] D) (j : C →ₐ[K] D),
          i.comp f = j.comp g ∧ Surjective j ∧ ∃ W ∈ nhds y, W ⊆ U ∧ IsDom W i := by
  obtain ⟨U',hu',hm,hi⟩ := monoOn_and_isolated hs hsurj
  obtain ⟨S,hS,h⟩ := finite_near (f := f) hy (inter_mem hu hu') (fun z hz => hi z hz.2)
  refine ⟨S,hS,fun C V g hV hv hg => ?_⟩
  obtain ⟨D,i,j,he,hj,W,hW,hWu,hi⟩ := h C V g hV hv hg
  refine ⟨D,i,j,he,MonoOn.surjective ?_ hj,W,hW,hWu.trans inter_subset_left,hi⟩
  intro E u v _ _ he'
  refine hi.ext (hm E _ _ (fun z => (hWu (hi.mem (Berk.map u z))).2)
    (fun z => (hWu (hi.mem (Berk.map v z))).2) ?_)
  rw [AlgHom.comp_assoc,AlgHom.comp_assoc,he, ← AlgHom.comp_assoc,
    ← AlgHom.comp_assoc, he']

omit [IsAlgClosed K] in
lemma IsDom.of_equiv (e : A ≃ₐ[K] B) : IsDom univ e.toAlgHom := by
  refine ⟨fun _ => trivial,?_⟩
  intro T _ _ _ _ ht g hg hm
  refine ⟨g.comp e.symm.toAlgHom, ⟨hg.comp (continuous _), by ext; simp⟩, ?_⟩
  rintro j ⟨-,rfl⟩
  ext
  simp

lemma iso_near {d} (ha : PureDim A d) (hb : PureDim B d)
    (hy : y ∈ Berk.inner K B) (hs : SpansAt p f y)
    (hsurj : Surjective (Berk.mapH f (y := y) rfl))
    {U : Set (Berk B)} (hu : U ∈ nhds y) :
    ∃ S ∈ nhds (Berk.map f y),
      ∀ (C : AffinoidAlg K) (V : Set (Berk A)) (g : A →ₐ[K] C),
        V ⊆ S → V ∈ nhds (Berk.map f y) → IsDom V g → IsDomain C →
        ∃ l : B →ₐ[K] C, l.comp f = g ∧ ∃ W ∈ nhds y, W ⊆ U ∧ IsDom W l := by
  obtain ⟨S,hS,h⟩ := closed_near hy hs hsurj hu
  refine ⟨S,hS,fun C V g hV hv hg hd => ?_⟩
  obtain ⟨D,i,j,he,hj,W,hW,hWu,hi⟩ := h C V g hV hv hg
  have : Nontrivial D := by
    obtain ⟨z,-⟩ := hi.surj (mem_of_mem_nhds hW)
    exact z.nontrivial
  let e := AlgEquiv.ofBijective j
    ⟨(ha.dom hg).injective (hb.dom hi) j (.of_surjective j hj),hj⟩
  refine ⟨e.symm.toAlgHom.comp i, ?_,W,hW,hWu,?_⟩
  · rw [AlgHom.comp_assoc,he]
    ext a
    exact e.symm_apply_apply _
  · simpa [hi.range] using (IsDom.of_equiv e.symm).comp hi

lemma iso_near_curve (ha : Berk.IsCurve A) (hb : PureDim B 1)
    (hy : y ∈ Berk.inner K B) (hs : SpansAt p f y)
    (hsurj : Surjective (Berk.mapH f (y := y) rfl))
    {U : Set (Berk B)} (hu : U ∈ nhds y) :
    ∃ S ∈ nhds (Berk.map f y),
      ∀ (C : AffinoidAlg K) (V : Set (Berk A)) (g : A →ₐ[K] C),
        V ⊆ S → V ∈ nhds (Berk.map f y) → IsDom V g → IsConnected V →
        ∃ l : B →ₐ[K] C, l.comp f = g ∧ ∃ W ∈ nhds y, W ⊆ U ∧ IsDom W l := by
  obtain ⟨S,hS,h⟩ := iso_near ha.pure hb hy hs hsurj hu
  refine ⟨S,hS,fun C V g hV hv hg hd => ?_⟩
  have := (ha.dom hg hd).1
  exact h C V g hV hv hg inferInstance

end OAI.AlgebraicGeometry.Langlands.Affinoid
