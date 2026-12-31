module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.RealPic
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.RealSource
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.TraceNormProperties

/-!
# All Picard images are single
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

section
variable {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : InfinitePlace F} {P : Prolong K ι v}
  {w : InfinitePlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

lemma time_map (d : Q.D) : P.time (b.map d) = Q.time d := by simp [Prolong.time_apply]

lemma norm_pic [HasPicard K] [PicardLaws K] (d : Q.D) :
    IdeleClass.norm b.a.f.base (pic Q d) = pic P (b.map d) := by
  rw [pic_apply,pic_apply,b.coe_map]
  exact PicardLaws.norm b.a _

lemma onto_complex (h : absDegree v.Comp = 2) : Surjective b.map := by
  intro x
  apply (b.mem_range_map_iff_toGal _).mpr
  exact ⟨1,by rw [map_one,AbsGal.eq_one_of_complex h (P.toGal _)]⟩
end

variable [StabProjection K] [HasPicard K] [PicardLaws K]
  [GlobalWeilLaws] [WeilLocalization] [HasWeilMap K] [SmallSingles K]
  {v : InfinitePlace F} (P : Prolong K ι v)

private lemma via_source (src : HasRealSource v) (d : P.D) :
    pic P d ∈ range (IdeleClass.single v) := by
  refine single_of_tiny P (fun x ht _ => ?_) d
  obtain ⟨R,_,_,g,hr,hu⟩ := src
  let u := v.comap g
  let A := Prolong.std K (.of (algebraMap ℚ R)) u
  obtain ⟨b,hb,-⟩ := LocalArc.exists_mapBar A P g rfl
  have de : absDegree u.Comp = 1 := u.absDegree_comp.trans (InfinitePlace.mult_isReal ⟨_,hr⟩)
  obtain ⟨w,a,ha⟩ := SmallSingles.hits P x ht
  obtain ⟨c,hc⟩ := real_single A de (b.map x)
  have nz : c ≠ 1 := by
    intro e
    rw [e,map_one] at hc
    rw [← time_map b,← time_pic,← hc,map_one] at ht
    exact not_tiny ht
  have he : u.toPlace = w.toPlace.restrict g := by
    by_contra ne
    refine nz ((IdeleClass.single_mem_range ne c).mp ?_)
    rw [hc,← norm_pic,← ha,hb,IdeleClass.norm_single g rfl]
    exact mem_range_self _
  have : w = v := hu _ (Place.infinite.inj he.symm)
  subst w
  exact ⟨_,ha⟩

lemma arch_single (d : P.D) : pic P d ∈ range (IdeleClass.single v) := by
  rcases v.isReal_or_isComplex with h|h
  · exact real_single P (v.absDegree_comp.trans (InfinitePlace.mult_isReal ⟨_,h⟩)) d
  obtain ⟨E,_,_,f,w,hw,-,hs⟩ := dominate v h
  let Q := Prolong.std K (.of (algebraMap ℚ E)) w
  obtain ⟨b,-⟩ := LocalArc.exists_mapBar P Q f (congrArg _ hw)
  have de : absDegree v.Comp = 2 := v.absDegree_comp.trans (InfinitePlace.mult_isComplex ⟨_,h⟩)
  obtain ⟨x,rfl⟩ := onto_complex b de d
  obtain ⟨a,ha⟩ := via_source Q hs x
  rw [← norm_pic,← ha, IdeleClass.norm_single _ b.restrict]
  exact mem_range_self _

variable (K) in
theorem singles [PicardFinite K] : Singles K where
  hits {F _ _ ι v} P d := by
    cases v with
    | finite v =>
      rw [pic_apply,← PicardFinite.image_DF v P.pt P.place]
      exact ⟨_,d.prop,rfl⟩
    | infinite v => exact arch_single P d

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
