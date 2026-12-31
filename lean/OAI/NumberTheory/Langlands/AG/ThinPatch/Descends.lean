module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.VFull
public import OAI.NumberTheory.Langlands.AG.ThinPatch.PatchMap
public import OAI.NumberTheory.Langlands.AG.ChartBuild.Sheaf
public import OAI.NumberTheory.Langlands.AG.DescentAPI
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

/-!
# Projective modification descends across a thin patch
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace ThinPatch

open Langlands

variable (l : ℕ) [Fact l.Prime] [ZeroCast k l] [PerfectRing k l]

lemma quotient_perfect [FpqcSheaf X] {ι : Type*} {V : ι → Space k}
    {a : ∀ i, V i ⟶ X} (j : FpqcJoint a) (v : ∀ i, IsPerfect l (V i))
    (w : ∀ i r, IsPerfect l (pb (a i) (a r))) : IsPerfect l X := by
  have := ChartBuild.fpqc_Perf l X
  let p := perfection.proj l X
  let b i := perfection.homLift l (a i)
  have eq i : b i ≫ p = a i := perfection.homLift_proj ..
  have pair i r : pb.fst (a i) (a r) ≫ b i = pb.snd _ _ ≫ b r := by
    refine perfection.hom_ext l ?_
    dsimp [p] at eq
    rw [Category.assoc,eq,Category.assoc,eq,(pb.isPullback _ _).w]
  obtain ⟨s,h⟩ := j.exists_desc b (fun i r A x y e =>
    congrArg (fun f : pb (a i) (a r) ⟶ X.perfection l =>
      f.app ⟨⟨x,y⟩,e⟩) (pair i r))
  have e : s ≫ p = 𝟙 X := j.hom_ext (fun i => by rw [← Category.assoc,h,eq,Category.comp_id])
  have : IsIso s := ⟨p,e,perfection.hom_ext l (by
    change _ ≫ p = _ ≫ p
    rw [Category.assoc,e,Category.comp_id,Category.id_comp])⟩
  exact (OpenImm.of_isIso s).isPerfect l

variable {t : Param X} {f : U ⟶ X} {l}

lemma left_open (t : Param X) : OpenImm (left t).ι :=
  openImm_onSet ((t.sec.isClosed_zeroSet (QC.unit_isLine _).isBundle).isOpen_compl)

lemma Setup.isPerfect (h : Setup l t f) [FpqcSheaf X] (u : IsPerfect l U)
    (b : IsPerfect l (left t).space) : IsPerfect l X := by
  have v : ∀ i, IsPerfect l (Patch t f i)
    | true => u
    | false => b
  refine quotient_perfect l h.both v ?_
  rintro (_ | _) i
  · change IsPerfect l (pb (left t).ι (side t f i))
    exact ((left_open t).base (pb.isPullback _ _)).isPerfect l
  exact h.perfect (pb.isPullback _ _) (v i)

lemma IsoUnit.left {q : Y ⟶ X} (e : IsoUnit t q) : IsIso (leftMap t q) := by
  refine (Space.isIso_iff_bijective _).mpr (fun A => ?_)
  rw [Function.bijective_iff_existsUnique]
  intro x
  obtain ⟨y,d,u⟩ := e x.val ((in_locus _ _).mp x.property)
  obtain ⟨z,g,h⟩ := (left_sq t q).exists_app x y d.symm
  refine ⟨z,g,fun w j => (left_sq t q).app_ext (j.trans g.symm) ?_⟩
  rw [h]
  exact u _ (congrArg Subtype.val j)

variable {p : Y ⟶ U}

/-- Vertical polarization present. -/
structure Projective (l : ℕ) [Fact l.Prime] [ZeroCast k l] [PerfectRing k l]
    (t : Param X) (q : Z ⟶ X) : Prop where
  perfect : IsPerfect l Z
  polarized : ∃ L : VLine (t.over q), RelAmple q L.line.val
  uc : UniversallyClosed q
  iso : IsoUnit t q

lemma Projective.rep {q : Z ⟶ X} (m : Projective l t q) : Representable q :=
  let ⟨_,a⟩ := m.polarized; a.representable

variable [AmpleAPI] [AmpleDescent]

lemma descend_properties [FpqcSheaf X] (x : PlotPerfect l X)
    (h : Setup l t f) (m : Projective l (t.over f) p)
    {q : Z ⟶ X} [FpqcSheaf Z] {i : Y ⟶ Z}
    (sq : IsPullback i p q f) (e : IsoUnit t q) :
    Projective l t q := by
  have k' := h.base sq.flip
  have := x.perfect
  have := m.perfect
  have y := (h.dom x).of_rep m.rep
  have := e.left
  refine ⟨k'.isPerfect m.perfect ?_,?_,?_,e⟩
  · have := (left_open t).isPerfect l
    exact (OpenImm.of_isIso (leftMap t q)).isPerfect l
  · have eq : (t.over f).over p = (t.over q).over i :=
      congrArg (fun z => t.over z) sq.w.symm
    have w := m.polarized
    rw [eq] at w
    obtain ⟨L,a⟩ := w
    obtain ⟨D,r,-⟩ := k'.lift_line y L
    refine ⟨D,RelAmple.of_fpqcJoint (relFpqc q) h.both ?_⟩
    rintro (_ | _)
    · exact RelAmple.factor (left_sq t q).flip
        ((Affine.of_isIso _).quasiAffine.relAmple _) (pb.isPullback _ _)
        (𝟙 _) (Category.id_comp _)
    · refine RelAmple.factor sq ?_ (pb.isPullback _ _) (𝟙 _) (Category.id_comp _)
      exact a.of_iso ((EQC.forget _).mapIso r.symm)
  · refine FpqcLocal.of_joint UniversallyClosed (relFpqc q) h.both ?_
    rintro (_ | _)
    · exact BaseStable.factor UniversallyClosed (left_sq t q).flip
        (ClosedImm.of_isIso _).universallyClosed (pb.isPullback _ _)
        (𝟙 _) (Category.id_comp _)
    · exact BaseStable.factor UniversallyClosed sq m.uc (pb.isPullback _ _)
        (𝟙 _) (Category.id_comp _)

theorem Projective.descend (api : HasSchemeRed k)
    [FpqcSheaf X] (x : PlotPerfect l X)
    (h : Setup l t f) (m : Projective l (t.over f) p) :
    ∃ (Z : Space k) (q : Z ⟶ X) (i : Y ⟶ Z),
      Projective l t q ∧ IsPullback i p q f := by
  have := (h.dom x).perfect
  have := m.perfect
  obtain ⟨_,a⟩ := m.polarized
  obtain ⟨_,_,_,_,e,sq⟩ := bare api x h.thin h.aff m.iso m.rep m.uc a.separated
  exact ⟨_,_,_,descend_properties x h m sq e,sq⟩

end ThinPatch
end OAI.NumberTheory.Langlands.AG
