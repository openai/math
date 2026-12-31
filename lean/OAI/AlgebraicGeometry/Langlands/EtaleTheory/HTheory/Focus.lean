module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Palette
import OAI.NumberTheory.Langlands.BlochKato.Sight.Sweep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shapes
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Preirreducible
import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Langlands.AG.T0

/-!
# Projections with a transverse fibre
-/


noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

namespace Focus

open NumberTheory.Langlands

open BlochKato.Sight

variable {K : Type} [Field K] {d : ℕ} {X Y : Over (spec K)}

lemma flat {P : Space ℤ} [IsScheme P] (a : P ⟶ spec K) : Flat a := by
  apply Locally.of_onCharts
  intro A x _
  let := (poly a x).hom.toRingHom.toAlgebra
  exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat (aff K) A))

lemma open_sharp (a : X ⟶ Y) : IsOpen (Sharp a.left) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨_,i,h,e,g⟩ =>
    Filter.mem_of_superset (h.isOpen.mem_nhds e) (fun _ r => ⟨_,i,h,r,g⟩)

lemma fiber (a : X ⟶ Y) (hp : LocallyFinitePresentation a.left)
    (v : spec K ⟶ Y.left)
    (t : ∀ y, ptMap v y ∉ ptMap a.left '' (Sharp a.left)ᶜ) :
    Etale (pb.snd a.left v) := by
  have s := pb.isPullback a.left v
  have h := hp.base s
  have := h.representable.scheme
  refine etale_iff.mpr ⟨flat _, Locally.of_local h.representable ?_,h⟩
  intro z
  have hz : ptMap (pb.fst a.left v) z ∈ Sharp a.left :=
    by_contra fun g => t (ptMap _ z) ⟨_,g,by rw [← ptMap_comp, s.w,ptMap_comp]⟩
  obtain ⟨_,i,o,⟨u,e⟩,g⟩ := hz
  have r := pb.isPullback i (pb.fst a.left v)
  obtain ⟨w,_,k⟩ := r.exists_pt u z e
  exact ⟨_,_,o.base r,⟨w,k⟩,g.base (r.paste_vert s)⟩

lemma high (hy : SPD Y d) (hne : Nonempty Y.left.Pt) :
    ∃ y : Y.left.Pt, dimCl y = d := by
  have := hy.haveScheme
  obtain ⟨y,h,_⟩ := pt_exists_isMin_scheme hne.some
  exact ⟨_,hy.abs_pure _ h⟩

lemma high_generic (hy : SPD Y d) [IrreducibleSpace Y.left.Pt]
    {y : Y.left.Pt} (h : dimCl y = d) : IsGenericPoint y Set.univ := by
  have := hy.haveScheme
  have := pt_quasiSober Y.left
  have k := (IrreducibleSpace.isIrreducible_univ Y.left.Pt).isGenericPoint_genericPoint
    isClosed_univ
  have e := k.specializes (Set.mem_univ y)
  change _ ≤ y at e
  rwa [← e.eq_of_not_lt (fun t =>
    ((dimCl_add_one_le t).trans (hy.abs_pure.dimCl_le _)).not_gt
      (by rw [h]; exact (ENat.lt_add_one_iff (by simp)).mpr le_rfl))]

lemma height (hy : SPD Y d) (a : X ⟶ Y) (ha : FiniteMap a.left)
    (x : X.left.Pt) : dimCl (ptMap a.left x) = dimCl x :=
  IntegralMap.fibersPureDim ha.integralMap |>.dimCl_spec
    ha.integralMap.locallyFiniteExpansion
    hy.smooth.locallyFiniteExpansion (Field.toIsField (aff K)) x

lemma spec_irred : IrreducibleSpace (spec K).Pt := by
  exact (ptSpec (aff K)).symm.surjective.irreducibleSpace (ptSpec (aff K)).symm.continuous

lemma proj_irred : IrreducibleSpace (proj K (d+1)).left.Pt :=
  letI := spec_irred (K := K)
  ProjSpace.irreducible (spec K) (Fin (d+1))

lemma proj_spd [Grass.API] [AmpleAPI] : SPD (proj K (d+1)) d :=
  let h := QC.free_fin_hasRank (spec K) (d+1)
  ⟨⟨Grass.smooth_π h.isBundle 1,proper_projSpace ..⟩,
    ⟨proper_projSpace ..,_,ProjSpace.relAmple_O1 ..⟩, by
      have r := Grass.fibersPureDim_π h 1; simp at r; exact r⟩

lemma polynomial_point [Infinite K] {ι : Type}
    {U : Set (Spec (AffSpace.Poly (aff K) ι)).Pt}
    (h : IsOpen U) (ne : U.Nonempty) :
    ∃ v : spec K ⟶ Spec (AffSpace.Poly (aff K) ι),
      v ≫ Spec.map (AffSpace.polyMap _ _) = 𝟙 _ ∧ ∀ z, ptMap v z ∈ U := by
  obtain ⟨z,hz⟩ := ne
  let e := ptSpec (AffSpace.Poly (aff K) ι)
  obtain ⟨_,⟨_,⟨r,rfl⟩,rfl⟩,hr,j⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    (show e z ∈ e.symm ⁻¹' U from (e.symm_apply_apply z).symm ▸ hz)
    (h.preimage e.symm.continuous)
  have r0 : r ≠ 0 := fun eq => hr (eq.symm ▸ Ideal.zero_mem _)
  obtain ⟨x,hx⟩ := not_forall.mp (MvPolynomial.funext_iff.not.mp r0)
  let v : AffSpace.Poly (aff K) ι ⟶ aff K := ofRingMap (MvPolynomial.eval x)
  have a : AffSpace.polyMap _ _ ≫ v = 𝟙 _ :=
    CommAlgCat.hom_ext (AlgHom.ext (MvPolynomial.eval_C (f := x)))
  refine ⟨Spec.map v,congrArg Spec.map a,fun y => ?_⟩
  rw [← e.symm_apply_apply (ptMap _ _)]
  apply j
  rw [ptSpec_ptMap]
  rw [show ptSpec _ y = ⊥ from Subsingleton.elim _ _]
  rw [map_zero] at hx
  exact hx

lemma vertex [Infinite K] {U : Set (proj K (d+1)).left.Pt}
    (h : IsOpen U) (ne : U.Nonempty) :
    ∃ v : basePt K ⟶ proj K (d+1), ∀ z, ptMap v.left z ∈ U := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨i,x,rfl⟩ := ProjSpace.cover_chart (spec K) (ι := Fin (d+1)) y
  let k := AffSpace.ofSpec (aff K) {j // j ≠ i}
  let j := k ≫ ProjSpace.chart _ i
  have e : ptMap k (ptMap (inv k) x) = x := by
    rw [← ptMap_comp,IsIso.inv_hom_id, ptMap_id]
  have r : (ptMap j ⁻¹' U).Nonempty :=
    ⟨ptMap (inv k) x, show ptMap j _ ∈ U by rw [ptMap_comp,e]; exact hy⟩
  obtain ⟨v,b,a⟩ := polynomial_point (h.preimage (continuous_ptMap j)) r
  refine ⟨Over.homMk (v ≫ j) b, ?_⟩
  exact fun z => show ptMap (v ≫ j) z ∈ U by rw [ptMap_comp]; exact a z

end Focus

open Focus NumberTheory.Langlands.BlochKato.Sight

variable {K : Type} [Field K] [Grass.API] [AmpleAPI]
    {X : Over (spec K)} {d : ℕ}

lemma Front.on_target (p : Front X d) (h : SPD X d) (ne : Nonempty X.left.Pt) :
    Function.Surjective (ptMap p.f.left) := by
  have := proj_irred (K := K) (d := d)
  obtain ⟨x,hx⟩ := high h ne
  have hy := high_generic proj_spd ((height proj_spd p.f p.finite x).trans hx)
  exact fun _ => (hy.specializes (Set.mem_univ _)).mem_closed
    p.finite.proper.universallyClosed.isClosedMap.isClosed_range ⟨x,rfl⟩

variable [Infinite K] [EmbeddingAPI]

lemma front_very (h : SPD X d) (L : QC.Line X.left) (e : VeryAmple X.hom L) :
    ∃ p : Front X d, p.line = L.cls := by
  obtain ⟨a,r,g,j,b⟩ := projection e h.proper h.smooth h.pure
  let f : X ⟶ proj K (d+1) := Over.homMk a r
  have := proj_irred (K := K) (d := d)
  have hy := proj_spd (K := K) (d := d)
  obtain ⟨y,u⟩ := high hy inferInstance
  obtain ⟨v,t⟩ := vertex ((g.proper.universallyClosed.isClosedMap _
    (open_sharp f).isClosed_compl).isOpen_compl) ⟨y, fun ⟨x,k,w⟩ =>
      k (b x (by erw [← height hy f g x, w, u]))⟩
  refine ⟨⟨f,g,v,fiber f ?_ v.left t⟩,j⟩
  exact .of_comp (by rw [Over.w]; exact h.smooth.locallyFinitePresentation)
    hy.proper.finiteType.locallyFiniteType

lemma front_hyper (h : SPD X d) {l} (e : IsHyperplane X l) :
    ∃ p : Front X d, p.line = l := by
  obtain ⟨n,i,g,rfl⟩ := e
  exact front_very h ((ProjSpace.O1 _ _).pull i.left) (by
    rw [← Over.w i]
    exact .of_immersion g.immersion g.affine.quasiCompact)

lemma front_ample (h : SPD X d) {L : QC.Line X.left} (e : Ample L) :
    ∃ (p : Front X d) (n : ℕ), 0 < n ∧ p.line = n • L.cls := by
  obtain ⟨n,hpos,r⟩ := e.exists_veryAmple h.proper.finiteType (.spec _)
  obtain ⟨p,j⟩ := front_very h _ r
  exact ⟨p,n.toNat,by omega,by rw [j,L.cls_pow,← natCast_zsmul, Int.toNat_of_nonneg hpos.le]⟩

public theorem hasFronts : HasFronts K := by
  intro X d h
  obtain ⟨_,e⟩ := h.projective.exists_ample (.spec _)
  exact ⟨(front_ample h e).choose⟩

lemma cone (h : SPD X d) :
    ∃ P : Pic X.left → Prop,
      (∀ {l k}, P l → P k → ∀ n : ℕ, P (l + n • k)) ∧
      (∀ l, ∃ p q, P p ∧ P q ∧ l = p-q) ∧
      (∀ {l}, P l → ∃ (p : Front X d) (n : ℕ), 0 < n ∧ p.line = n • l) := by
  refine ⟨(fun l => ∃ L, Ample L ∧ L.cls = l), ?_, ?_, ?_⟩
  · rintro _ _ ⟨L,a,rfl⟩ ⟨M,b,rfl⟩ n
    induction n with
    | zero => exact ⟨L,a,by simp⟩
    | succ n ih =>
      obtain ⟨N,c,e⟩ := ih
      exact ⟨_,c.mul b,by rw [QC.Line.cls_mul,e,add_assoc,succ_nsmul]⟩
  · intro l
    obtain ⟨L,a⟩ := h.projective.exists_ample (.spec _)
    obtain ⟨n,e,b⟩ := ((a.eventually_line l.rep).and (Filter.eventually_gt_atTop 0)).exists
    exact ⟨_,_,⟨_,e,rfl⟩,⟨_,a.pow b,rfl⟩,by rw [QC.Line.cls_mul,Pic.cls_rep,add_sub_cancel_right]⟩
  · rintro _ ⟨_,a,rfl⟩
    exact front_ample h a

public theorem palette : Palette K where
  fronts := hasFronts
  hyper h e := front_hyper h e
  surj := Front.on_target
  cone := cone

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
