module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ComplexModel
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.RealPic
public import OAI.NumberTheory.Langlands.MotionIndex

/-!
# Determining squares by global transfer
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open GroupTheory.Langlands Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

omit [Stabilizers K] in
private lemma ver_two {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    (a : MotionArc K ι ι') (ha : a.f.base.degree = 2)
    {A : Type} [CommGroup A] (χ : ZF K ι' →* A)
    (x : ZF K ι) (nx : x ∉ range a.map) (y) (hy : a.map y = x^2) :
    ver a.map.toMonoidHom χ x = χ y := by
  let r : Bool → ZF K ι := (cond · x 1)
  let H := a.map.toMonoidHom.range
  have h : ((1 : ZF K ι) : _ ⧸ H) ≠ (x : _ ⧸ H) :=
    fun e => nx (show x ∈ H from by simpa only [inv_one,one_mul] using QuotientGroup.eq.mp e)
  have hi : Injective (fun i => (r i : _ ⧸ H)) := by
    rintro (_|_) (_|_)
    · intros; rfl
    · intro e; exact (h e).elim
    · intro e; exact (h e.symm).elim
    · intros; rfl
  have hb : Bijective (fun i => (r i : _ ⧸ H)) := by
    let := Fintype.ofFinite (_ ⧸ H)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hi, ?_⟩
    simp only [← Nat.card_eq_fintype_card]
    rw [← Subgroup.index_eq_card,a.index_map,ha]
    simp
  rw [ver_eval _ χ a.map_injective x r hb (cond · y 1)]
  · simp
  · rintro (_|_)
    · exact ⟨true,by simp [r]⟩
    · exact ⟨false,by simpa [r,sq] using hy⟩

variable [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [HasPicard K] [Singles K] [PicardLaws K] [SingledKernel K] [LocalLaws K]
  [GlobalWeilLaws] [WeilLocalization] [HasWeilMap K] [SmallSingles K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : InfinitePlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

open Langlands.LocalWeil

lemma minus_square (rv : absDegree v.Comp = 1) (cw : absDegree w.Comp = 2) (deg : b.a.f.base.degree = 2)
    (Y : Chart Q) (d : P.D) (x : LocalWeil v.Comp)
    (hg : P.toGal d = toGalois _ x) (ht : P.time d = ntime _ x) (hne : P.toGal d ≠ 1)
    (y : LocalWeil w.Comp) (hy : LocalWeil.map b.g b.continuous y = x^2) :
    b.map (Y.ρ y) = d^2 := by
  have nd : d.val ∉ range b.a.map := by rwa [← b.mem_range_map,plus_range b cw]
  obtain ⟨e,he⟩ : d^2 ∈ range b.map := by
    rw [plus_range b cw,map_pow,sq]
    exact (congrArg (P.toGal d * ·) (AbsGal.arch_inv (P.toGal d))).symm.trans (mul_inv_cancel _)
  have he' : b.a.map e.val = d.val^2 := by rw [← b.coe_map,he]; rfl
  obtain ⟨l,hl⟩ := WeilLocalization.exists_loc ι v P.loc P.loc_base
  obtain ⟨a,ha⟩ := MotionArc.exists_arc GlobalWeilCompact ι ι' b.a.f
  obtain ⟨r,hr,er⟩ := hl.restrict a w Q.loc Q.loc_base b.g b.continuous (by rw [ha]; exact b.square)
  have hy' : a.map (r y) = (l x)^2 := by rw [er,hy,map_pow]
  have nx : l x ∉ range a.map := by
    rwa [a.mem_range_map,hl.gal,← hg,P.galMap_toGal,ha,← b.a.mem_range_map]
  have pe : pic Q e = IdeleClass.map b.a.f.base (pic P d) :=
    (ver_two b.a deg (picard K ι').toMonoidHom _ nd _ he').symm.trans
      (PicardLaws.transfer _ _)
  have py : GW.classArith ι' (r y) = IdeleClass.map a.f.base (GW.classArith ι (l x)) :=
    (ver_two a (by rwa [ha]) (GW.classArith ι').toMonoidHom _ nx _ hy').symm.trans
      (GlobalWeilLaws.ver_classArith _ _)
  suffices Y.ρ y = e from this ▸ he
  apply injective_target Q cw
  apply IdeleClass.single_injective
  rw [Y.picard,← IsWeilLocalization.classArith_apply hr,py,single_target,pe,
    real_pic P rv _ _ hg ht,← hl.classArith_apply,ha]

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
