module

public import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.Radicial
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import OAI.NumberTheory.Langlands.AG.TotalAffine
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.FpqcDesc

/-!
# Proof of proper descent of bundle sections

We look at the closed graph in the total space of the bundle. Over a perfect affine test,
the reduced graph is affine, integral (by universal closedness), surjective and radicial.
So it copies that affine, giving a section lifting the test. Now glue, using uniqueness
on the overlaps, which are reduced.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {A B C : CommAlgCat.{0} k}

namespace DescentGlue

open Langlands

variable {g : X ⟶ Z} {b : Z ⟶ Y}

private def Single (g : X ⟶ Z) (b : Z ⟶ Y) : Prop :=
  ∀ (L : CommAlgCat.{0} k), IsField L → ∀ (x x' : X L),
    b.app (g.app x) = b.app (g.app x') → g.app x = g.app x'

private lemma lift (z : Z A) (p : PrimeSpectrum A)
    (hz : point z p ∈ range (ptMap g)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
      (φ : A ⟶ CommAlgCat.of k L) (x : X (CommAlgCat.of k L)),
      primeMap φ ⊥ = p ∧ g.app x = Z.map φ z := by
  obtain ⟨u, hu⟩ := hz
  cases u with
  | point B x q =>
    obtain ⟨L, _, _, ψ, φ, -, hp, e⟩ := (point_eq_iff_field _ _ _ _).mp hu
    exact ⟨L, _, _, φ, X.map ψ x, hp, by rw [Hom.naturality, e]⟩

private lemma compare_field (hs : Single g b)
    (z z' : Z A) (e : b.app z = b.app z') (p : PrimeSpectrum A)
    (hz : point z p ∈ range (ptMap g)) (hz' : point z' p ∈ range (ptMap g)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
      (φ : A ⟶ CommAlgCat.of k L),
      primeMap φ ⊥ = p ∧ Z.map φ z = Z.map φ z' := by
  obtain ⟨K, _, _, φ, x, hφ, hx⟩ := lift z p hz
  obtain ⟨L, _, _, ψ, y, hψ, hy⟩ := lift (g := g) (Z.map φ z') ⊥ (by rwa [point_map, hφ])
  refine ⟨L, _, _, φ ≫ ψ, by rw [primeMap_comp, hψ, hφ], ?_⟩
  rw [map_comp, map_comp, ← hy, ← hx, ← g.naturality]
  apply hs _ (Field.toIsField L)
  rw [g.naturality, hx, hy]
  simp only [Hom.naturality, e]

private lemma eq_red [IsReduced A] (v w : A)
    (h : ∀ p : PrimeSpectrum A, v-w ∈ p.asIdeal) : v = w := by
  have : v-w ∈ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨-, hp⟩
    exact h ⟨P, hp⟩
  exact sub_eq_zero.mp (IsReduced.eq_zero _ this)

private lemma compare_red (hs : Single g b) (ha : Affine b)
    [IsReduced A] (z z' : Z A) (e : b.app z = b.app z')
    (hz : ∀ p, point z p ∈ range (ptMap g)) (hz' : ∀ p, point z' p ∈ range (ptMap g)) :
    z = z' := by
  obtain ⟨B, f, i, sq⟩ := ha.exists_sq (ofPoint (b.app z))
  obtain ⟨u, hu, eu⟩ := sq.exists_app z (𝟙 A) (Y.map_id _).symm
  obtain ⟨v, hv, ev⟩ := sq.exists_app z' (𝟙 A) (e.symm.trans (Y.map_id _).symm)
  rw [← hu, ← hv]
  suffices u = v from congrArg _ this
  change (show B ⟶ A from u) = v
  ext x
  refine eq_red _ _ fun p => ?_
  obtain ⟨L, _, _, φ, hp, h⟩ := compare_field hs z z' e p (hz _) (hz' _)
  have E : (Spec B).map φ u = (Spec B).map φ v := by
    apply sq.app_ext
    · rw [i.naturality, i.naturality, hu, hv, h]
    · rw [Hom.naturality, Hom.naturality, eu, ev]
  rw [← hp, mem_primeMap]
  change φ.hom _ = 0
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun (w : B ⟶ CommAlgCat.of k L) => w.hom x) E

private def Good (g : X ⟶ Z) {U : Space k} (a : U ⟶ Z) : Prop :=
  ∀ p, ptMap a p ∈ range (ptMap g)

private lemma compare_hom (hs : Single g b) (ha : Affine b)
    {U : Space k} (hr : Reduced U) (a a' : U ⟶ Z)
    (e : a ≫ b = a' ≫ b)
    (h : Good g a) (h' : Good g a') : a = a' := by
  have ee {A} (x : U A) : b.app (a.app x) = b.app (a'.app x) := congrArg (·.app x) e
  ext A x
  refine ha.representable.relFpqc.eq (ee x) (((mem_red x).mp (hr x)).mono ?_)
  rintro B φ ⟨C, _, y, -, ψ, hy⟩
  have E := compare_red hs ha (a.app y) (a'.app y) (ee y) (fun _ => h (point y _))
    (fun _ => h' (point y _))
  rw [← a.naturality, ← a'.naturality, ← hy, a.naturality, a'.naturality, E]

-- Realize a closed set as a reduced affine closed subscheme on it.
private lemma realize {T : Set (Spec B).Pt} (hT : IsClosed T) :
    ∃ (C : CommAlgCat.{0} k) (_ : IsReduced C) (φ : B ⟶ C),
      ClosedImm (Spec.map φ) ∧ range (ptMap (Spec.map φ)) = T := by
  let S := (ptSpec B).symm ⁻¹' T
  have hs := hT.preimage (ptSpec B).symm.continuous
  let I := PrimeSpectrum.vanishingIdeal S
  let C := CommAlgCat.of k (B ⧸ I)
  let u := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  refine ⟨C, (I.isRadical_iff_quotient_reduced).mp
    (PrimeSpectrum.isRadical_vanishingIdeal _), u,
    (closedImm_spec _).mpr (Ideal.Quotient.mkₐ_surjective k I), ?_⟩
  have he : range (primeMap u) = S := by
    change range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans hs.closure_eq
  rw [← (ptSpec C).symm.surjective.range_comp (ptMap (Spec.map u))]
  have E : ptMap (Spec.map u) ∘ (ptSpec C).symm = (ptSpec B).symm ∘ primeMap u :=
    funext (ptMap_ptSpec_symm u)
  rw [E, range_comp, he]
  exact image_preimage_eq _ (ptSpec B).symm.surjective

private lemma closed_transfer {U V W : Space k} {t : U ⟶ V} {v : V ⟶ W}
    {S : Space k} {j : S ⟶ V}
    (hu : UniversallyClosed (t ≫ v)) (ho : Surjective (ptMap (t ≫ v)))
    (hc : ClosedImm j) (he : range (ptMap j) = range (ptMap t)) :
    UniversallyClosed (j ≫ v) ∧ Surjective (ptMap (j ≫ v)) := by
  constructor
  · refine UniversallyClosed.of_surjective (f := pb.snd t j) ?_ ?_
    · rw [← Category.assoc, ← (pb.isPullback t j).w, Category.assoc]
      exact (hc.pb_fst t).universallyClosed.comp hu
    · intro p
      change p ∈ range _
      rw [(pb.isPullback t j).flip.range_ptMap, ← he]
      exact mem_range_self p
  · intro p
    obtain ⟨x, rfl⟩ := ho p
    obtain ⟨y, ey⟩ : ptMap t x ∈ range (ptMap j) := he.symm ▸ mem_range_self x
    exact ⟨y, by simp only [ptMap_comp, ey]⟩

private lemma iso_spec
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing A p] [IsReduced C]
    (φ : A ⟶ C) (hu : UniversallyClosed (Spec.map φ)) (ho : Surjective (ptMap (Spec.map φ)))
    (hr : ∀ (L : CommAlgCat.{0} k) [IsReduced L], Injective ((Spec.map φ).app (A := L))) :
    IsIso (Spec.map φ) := by
  have : IsReduced A := presentation_reduced_ring _ p
  have hi : Injective φ := by
    intro r t e
    refine eq_red _ _ fun P => ?_
    obtain ⟨q, hq⟩ := ho ((ptSpec A).symm P)
    have := congrArg (ptSpec A) hq
    rw [ptSpec_ptMap, (ptSpec A).apply_symm_apply] at this
    rw [← this, mem_primeMap]
    change φ.hom r = φ.hom t at e
    change φ.hom _ ∈ _
    rw [map_sub, e, sub_self]
    exact Ideal.zero_mem _
  let := φ.hom.toRingHom.toAlgebra
  have : Algebra.IsIntegral A C := ⟨(universallyClosed_spec _).mp hu⟩
  have hs : Surjective (algebraMap A C) := by
    refine surjective_radicial p ?_
    intro L _ _ f g
    let := ((algebraMap A L).comp (algebraMap k A)).toAlgebra
    let lift (h : C →ₐ[A] L) : C ⟶ CommAlgCat.of k L := CommAlgCat.ofHom
      { h.toRingHom with
        commutes' := by
          intro r
          rw [← φ.hom.commutes r]
          exact h.commutes _ }
    have E : lift f = lift g := by
      apply hr (CommAlgCat.of k L)
      change φ ≫ lift f = φ ≫ lift g
      ext x
      exact (f.commutes x).trans (g.commutes x).symm
    ext x
    exact congrArg (fun h => h.hom x) E
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hi, hs⟩
  exact ⟨Spec.map (inv φ), by simp [← Spec.map_comp], by simp [← Spec.map_comp]⟩

private lemma lift_test
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing A p]
    (hs : Single g b) (ha : Affine b)
    (hu : UniversallyClosed (g ≫ b)) (ho : Surjective (ptMap (g ≫ b)))
    (y : Spec A ⟶ Y) :
    ∃ l, l ≫ b = y ∧ Good g l := by
  obtain ⟨B, f, i, sq⟩ := ha.exists_sq y
  obtain ⟨C, _, j, hj, he⟩ := realize
    ((hu.of_comp ha.separated).isClosed_range.preimage (continuous_ptMap i))
  have ok : Good g (Spec.map j ≫ i) := by
    intro t
    rw [ptMap_comp]
    change _ ∈ ptMap i ⁻¹' range (ptMap g)
    rw [← he]
    exact mem_range_self t
  have sq' := (pb.isPullback g i).paste_vert sq
  obtain ⟨hu', ho'⟩ := closed_transfer (hu.base sq') (by
    intro t
    change t ∈ range _
    rw [sq'.flip.range_ptMap]
    exact ho _) hj (by rw [(pb.isPullback g i).flip.range_ptMap, he])
  have hi : IsIso (Spec.map j ≫ Spec.map f) := by
    rw [← Spec.map_comp] at hu' ho' ⊢
    refine iso_spec p _ hu' ho' ?_
    rw [Spec.map_comp]
    intro L _ x x' e
    apply (Space.mono_iff_injective _).mp hj.mono L
    refine sq.app_ext ?_ e
    rw [comp_app, comp_app] at e
    refine compare_red hs ha _ _ (by rw [sq.w_app, sq.w_app, e]) ?_ ?_
    · intro q
      exact ok (point x q)
    · intro q
      exact ok (point x' q)
  refine ⟨inv (Spec.map j ≫ Spec.map f) ≫ Spec.map j ≫ i, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc (Spec.map j),
      IsIso.inv_hom_id_assoc]
  · intro t
    rw [ptMap_comp]
    exact ok _

open QC

private lemma lift_sec {M : QC Y} (l : X ⟶ M.total)
    {a : X ⟶ Y} (e : l ≫ M.totalProj = a) :
    ∃ s : ((pull a).obj M).Sec, totalLift a s = l := by
  subst a
  exact ⟨M.taut.pull l, rfl⟩

private lemma read {M : QC Y} {x x' : Y A} {u : M.obj x} {v : M.obj x'}
    (e : x = x') (h : (⟨x, u⟩ : M.total A) = ⟨x', v⟩) :
    M.move e u = v := by
  cases h
  rfl

end DescentGlue

open DescentGlue QC in
theorem properDescent (k : Type) [CommRing k] : ProperDescent k := by
  constructor
  intro X Y f hy hu ho hx M hm s hs
  let g := totalLift f s
  have sg : Single g M.totalProj :=
    fun L hL x x' e => total_ext e (hs L hL _ _ e)
  obtain ⟨p, _, _, ι, A, a, hA, hj, hr⟩ := hy
  have local_sec (i : ι) :
      ∃ t : ((pull (a i)).obj M).Sec, Good g (totalLift (a i) t) := by
    have := hA i
    obtain ⟨l, el, h⟩ := lift_test p sg hm.affine hu ho (a i)
    obtain ⟨t, rfl⟩ := lift_sec l el
    exact ⟨t, h⟩
  choose t ht using local_sec
  let l i := totalLift (a i) (t i)
  obtain ⟨u, hu⟩ := hj.exists_sec t (by
    intro i j B y z e
    have E : pb.fst (a i) (a j) ≫ l i = pb.snd _ _ ≫ l j := by
      refine compare_hom sg hm.affine (hr i j) _ _ (pb.isPullback _ _).w ?_ ?_
      · intro q
        rw [ptMap_comp]
        exact ht _ _
      · intro q
        rw [ptMap_comp]
        exact ht _ _
    exact read e (congrArg (·.app (A := B) ⟨(y, z), e⟩) E))
  let l := totalLift (𝟙 Y) u
  have hl : Good g l := by
    intro q
    obtain ⟨i, x, rfl⟩ := hj.pt q
    have e : a i ≫ l = totalLift (a i) (t i) :=
      congrArg (totalLift (a i)) (hu i)
    rw [← ptMap_comp, e]
    exact ht _ _
  have E : f ≫ l = g := by
    refine compare_hom sg hm.affine hx _ _ rfl ?_ (fun q => mem_range_self _)
    intro q
    rw [ptMap_comp]
    exact hl _
  refine ⟨u, Sec.ext fun A x => ?_⟩
  exact read (M := M) (x := f.app x) rfl (congrArg (·.app x) E)

end OAI.NumberTheory.Langlands.AG
