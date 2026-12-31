module

public import OAI.NumberTheory.Langlands.AG.EG.Plain.Cap
public import OAI.NumberTheory.Langlands.AG.CapBundle
public import OAI.NumberTheory.Langlands.AG.EG.Wide
import OAI.NumberTheory.Langlands.AG.WK.Ambient.Small
import OAI.NumberTheory.Langlands.AG.PairTensor
import OAI.NumberTheory.Langlands.AG.EtaleAtlas
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.StalkDefs

/-! # Ordinary case

Detection on a single flat atlas; ordinary scheme G comparison and
bundle formulas.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X : Space k} {s : Set X.Pt}

namespace EG

lemma detect {G : GD X} {A} (x : G.net.pt A) (hx : FpqcSurj (ofPoint x.val)) : Detect x := by
  intro M w p B y
  obtain ⟨d,h⟩ := exists_flat_cover_common x.property hx y.property
  let z (i) : G.net.pt (d.B i) := ⟨X.map (d.f i) y.val, by
    rw [ofPoint_map]; exact (show Flat _ from locally_spec.mpr (d.flat i)).comp y.property⟩
  apply d.finitePresentation_desc (fun i => w (x := y) (y := z i) (G.step rfl) (d.flat i))
  intro i
  obtain ⟨f,hf,e⟩ := h i
  exact WK.Ambient.bc_fp (w (x := x) (y := z i) (G.step e) hf) p


lemma plain (X : Space k) [FTSep X] : Plain X := by
  obtain ⟨A,p,e,hp⟩ := exists_affine_atlas X
  let f : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  have h := e.smooth.locallyFinitePresentation.locallyFiniteType.comp
    (FTSep.finiteType X).locallyFiniteType
  have sq : IsPullback (𝟙 (Spec A)) (Spec.map f) (p ≫ toPt X) (ptIso k).inv :=
    .of_horiz_isIso ⟨Subsingleton.elim ..⟩
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp (h.base sq).spec
  have := Algebra.FiniteType.isNoetherianRing k A
  let x : (D X).net.pt A := ⟨p.app (𝟙 A), by simpa using e.smooth.flat⟩
  have hx : FpqcSurj (ofPoint x.val) := by simpa [x]
  have n : (D X).CanNet :=
    ⟨⟨_,_,x.property,hx⟩, (OpenImm.of_isIso (𝟙 X)).locally _⟩
  have c : Coherent A := fun _ _ _ _ _ _ => by apply Module.finitePresentation_of_finite
  have d := detect x hx
  refine ⟨coh_of_detect n d c,?_⟩
  intro M s
  constructor
  · rintro ⟨m,h⟩
    have w : (mnet M).Wet := fun _ _ _ _ _ a _ => cart M a
    have : Module.Finite A ((mnet M).obj x) := m x.val
    refine ⟨w,d w (by apply Module.finitePresentation_of_finite),?_⟩
    intro _ _ y b
    apply (m.subsingleton_iff y.val).mpr
    exact fun q t => b (h (((IsLocalRing.specializes_closedPoint q).map (continuous_point y.val))
      |>.mem_closed m.isClosed_smallSupport t))
  · intro m
    have mf : M.IsFinite := by
      refine QC.isFinite_of_chart fun A z hz => ?_
      have : Module.FinitePresentation A (M.obj z) := m.fp ⟨z,hz.flat⟩
      infer_instance
    refine ⟨mf,?_⟩
    intro z hz
    obtain ⟨B,b,hb,q,rfl⟩ := IsScheme.exists_chart z
    let y : (D X).net.pt (atAlg q) := ⟨X.map (toAt q) b, by
      rw [ofPoint_map]
      exact (show Flat _ from locally_spec.mpr (flat_toLoc _)).comp hb.flat⟩
    have eq : point y.val (IsLocalRing.closedPoint _) = point b q := by
      dsimp [y]; rw [point_map,primeMap_toAt_closed]
    rw [← eq] at hz ⊢
    by_contra hh
    exact (mf.subsingleton_iff y.val).mp (m.supp y hh) _ hz


/-! For cap against bundles and Koszul complexes, exhibit a
quasi-isomorphism from the tensor representing cap to a
single coherent module, all on flat points. -/

open BComplex
open scoped TensorProduct

variable {L M N : QC X}

private def swap (L M : QC X) : MD.Cross (mnet L) (mnet M) (mnet (M.tensor L)) where
  op _ := (TensorProduct.comm _ _ _).toLinearMap
  bij _ := (TensorProduct.comm _ _ _).bijective
  nat _ _ _ := QC.tensor_map_tmul ..

private def unit (M : QC X) : MD.Cross (mnet (QC.unit X)) (mnet M) (mnet M) where
  op _ := (TensorProduct.lid _ _).toLinearMap
  bij _ := (TensorProduct.lid _ _).bijective
  nat a _ _ := ((mnet M).map a).map_smulₛₗ _ _

private lemma square (a : L.Sec) (M : QC X) ⦃A⦄ (x : (D X).net.pt A) (r : A) (m : M.obj x.val) :
    (mMap (a.right M)).app x ((unit M).op x (r ⊗ₜ m)) =
    (swap L M).op x ((mMap a.hom).app x r ⊗ₜ m) := by
  change (a.right M).app x.val (r • m) = m ⊗ₜ a.hom.app x.val r
  rw [QC.Sec.right_app, QC.Sec.hom_app]
  exact TensorProduct.smul_tmul _ _ _

private lemma module_num (E : Bund X) (M : QC X) :
    ∃ f : torCD (WPerf.bundle E) M ⟶ (mnet (M.tensor E.obj)).single 0, CD.QI f :=
  let i := swap E.obj M
  ⟨⟨i.singles,fun a => Rel.of (i.nat_single a)⟩,
    fun _ x => (isEqv_of_bijective (i.bij x)).qi⟩

private lemma cone_tensor {T : Mesh k} {A B C D U : MD T}
    (i : MD.Cross A U C) (j : MD.Cross B U D) (f : A ⟶ B) (g : C ⟶ D)
    (h : ∀ ⦃R⦄ (x : T.pt R) m u,
      g.app x (i.op x (m ⊗ₜ u)) = j.op x (f.app x m ⊗ₜ u)) :
    ∃ v : (MD.pair f).tensor (U.single 0) ⟶ MD.pair g, CD.QI v :=
  ⟨⟨MD.sqCone i j f g h, fun a => Rel.of (MD.sqCone_nat i j f g h a)⟩,
    fun _ x => (MD.sqCone_eqv i j f g h x).qi⟩

private lemma cone_num (B : QC.Line X) (a : B.sheaf.Sec) (M : QC X) :
    ∃ f : torCD (WPerf.kosz B a) M ⟶ MD.pair (mMap (a.right M)), CD.QI f :=
  cone_tensor (unit M) (swap _ _) (mMap a.hom) (mMap (a.right M)) (square a M)

variable [FTSep X]

private lemma quotient {f : L ⟶ M} {g : M ⟶ N} (s : SEPair f g) :
    ∃ e : MD.pair (mMap f) ⟶ (mnet N).single 0, CD.QI e := by
  have := s.shortExact
  have mf : Mono f := this.mono_f
  have eg : Epi g := this.epi_g
  have h {A} (x : (D X).net.pt A) :
      SES (((mMap f).single 0).app x) (((mMap g).single 0).app x) := by
    refine ⟨?_, QC.exact_flat this.exact x.property, QC.surjective_of_epi g x.val⟩
    have := QC.ev_leftExact_flat x.property
    exact (ModuleCat.mono_iff_injective ((QC.ev x.val).map f)).mp inferInstance
  exact ⟨⟨fun x => (h x).q,fun a => rel_ext (fun m => (mMap g).nat a m.1)⟩,
    fun _ x => (h x).qi⟩

variable [MeshAPI k] (d : Plain X)

private lemma collapse (P : CD (D X).net) (p : CD.Good (Ok (D X) s) P)
    (z : G s) (e : d.equiv s z = Groth.euler _ P)
    (q : ∃ f : P ⟶ (mnet N).single 0, CD.QI f) :
    N.CohOn s ∧ z = G.cl s N := by
  obtain ⟨_,i⟩ := q
  have n := (replete.bij ((mnet N).bij_unit 0)).mpr (((i.good (d.coh.wide s)).mp p).2 0)
  refine ⟨d.good.mpr n, (d.equiv s).injective ?_⟩
  rw [e, d.cl (d.good.mpr n)]
  exact (Groth.euler_qi (d.coh.wide s) p i).trans (Groth.euler_single replete n)

lemma bundle_api : CapBundleAPI k where
  cap_bundle {X} _ E _ _ m := by
    have d := plain X
    have p := (WPerf.bundle E).supp_univ
    exact (collapse d _ (d.tor_good Set.inter_subset_right p m) _
      (d.of_cl _ p m) (module_num E _)).2
  cap_kosz {X} _ B a _ _ _ ha h {M} _ m _ e := by
    have d := plain X
    have p := (WPerf.supp_kosz B a).mono ha
    refine collapse d _ (d.tor_good h p m) _ (d.of_cl _ p m) ?_
    obtain ⟨f,i⟩ := cone_num B a M
    obtain ⟨g,j⟩ := quotient e
    exact ⟨f ≫ g,fun _ x => (j x).comp (i x)⟩
  cap_kosz_unit {X} _ B a _ ha _ _ e := by
    have d := plain X
    have p := (WPerf.supp_kosz B a).mono ha
    refine collapse d _ (d.coh.good (P := lifted (WPerf.kosz B a)) p) _ ?_ (quotient e)
    erw [WK.kosz,d.gclass,lift_of p,euler_of]

end EG

end OAI.NumberTheory.Langlands.AG
