module

public import OAI.ArithmeticGeometry.Langlands.AlgHeckeChar.AlgHecke
public import OAI.ArithmeticGeometry.Langlands.Avatar.Correction
public import OAI.ArithmeticGeometry.Langlands.LocalAvatar.LocalAPI
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.GlobalReciprocity

import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.FinitePlace
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.LocalWeil.Degree
import OAI.NumberTheory.Langlands.ArchGalois
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Rank-one realizations

Use geometric normalization of local and global class field theory.
The p-adic correction has positive exponent; at arithmetic Weil
elements this corrects the raw representation to the WD character.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Avatar

open GroupTheory.Langlands NumberTheory.Langlands

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

open LocalWeil Filter Topology

variable {X : FRep (QpBar p) (AbsGal F)} {k : (F →+* QpBar p) → ℤ}

def corrected (X : FRep (QpBar p) (AbsGal F)) (k : (F →+* QpBar p) → ℤ)
    (v : Place F) (g : LocalWeil v.Comp) : QpBar p :=
  X.char (v.loc.galMap (toGalois _ g)) * pCorr k (Idele.single v (classArith _ g))

lemma corrected_inf (X : FRep (QpBar p) (AbsGal F)) (k : (F →+* QpBar p) → ℤ)
    (v : InfinitePlace F) (g : LocalWeil v.Comp) :
    corrected X k v.toPlace g = X.char (v.loc.galMap (toGalois _ g)) := by
  simp [corrected,pCorr_inf]

lemma corrected_fin (X : FRep (QpBar p) (AbsGal F)) (k : (F →+* QpBar p) → ℤ)
    (v : FinPlace F) (g : LocalWeil v.Comp) :
    corrected X k v.toPlace g =
      (X.loc v).char (toGalois _ g) *
        ∏ᶠ τ : PEmbedding p v.Comp, τ.1 (classArith _ g) ^ k (pEmbeddingRes ⟨v,τ⟩) := by
  rw [corrected,pCorr_single]; rfl

lemma corrected_away (X : FRep (QpBar p) (AbsGal F)) (k : (F →+* QpBar p) → ℤ)
    (v : FinPlace F) (hne : v.p.val ≠ p) (g : LocalWeil v.Comp) :
    corrected X k v.toPlace g = (X.loc v).char (toGalois _ g) := by
  have : IsEmpty (PEmbedding p v.Comp) :=
    not_nonempty_iff.mp <| by rwa [PEmbedding.nonempty_iff,v.resChar_comp]
  let : Fintype (PEmbedding p v.Comp) := Fintype.ofIsEmpty
  simp [corrected_fin,finprod_eq_prod_of_fintype]

lemma corrected_one (hd : X.dim = 1) (k : (F →+* QpBar p) → ℤ) (v : Place F) :
    corrected X k v 1 = 1 := by simp [corrected,hd]

lemma eventually_away : ∀ᶠ v : FinPlace F in cofinite, v.p.val ≠ p := by
  rw [eventually_cofinite]
  exact (FinPlace.finite_over F ⟨p, Fact.out⟩).subset (fun v hv => Subtype.ext (not_ne_iff.mp hv))

lemma unramified_iff [LocalReciprocity] (hd : X.dim = 1) (k : (F →+* QpBar p) → ℤ)
    (v : FinPlace F) (hne : v.p.val ≠ p) :
    (X.loc v).Unramified ↔ ∀ g : LocalWeil v.Comp, classArith _ g ∈ v.toPlace.ringUnits →
      corrected X k v.toPlace g = 1 := by
  have hd' : (X.loc v).dim = 1 := hd
  simp only [corrected_away _ _ _ hne,FinPlace.mem_ringUnits_iff_ordHom,
    LocalReciprocity.ordHom_classArith]
  constructor
  · intro h g hg
    have hh : toGalois _ g ∈ AbsGal.inertia _ := by
      rw [← mem_inertia,WeilDegree.mem_inertia,deg_eq,hg]; rfl
    calc
      _ = (X.loc v).char 1 := by simp only [FRep.char,h _ hh,map_one]
      _ = 1 := by simp [hd']
  · intro h σ hσ
    rw [AbsGal.mem_inertia] at hσ
    obtain ⟨g,rfl,hg⟩ := exists_lift_na σ 0 (by simp [hσ])
    specialize h g (Multiplicative.toAdd.injective hg)
    rw [(FRep.iso_line hd').char, FRep.char_line] at h
    rw [FRep.ρ_of_dim_one hd', h,one_smul]; rfl

structure Realizes (χ : AlgHeckeChar F (QpBar p)) (X : FRep (QpBar p) (AbsGal F)) : Prop where
  dim : X.dim = 1
  continuous : X.IsContinuous
  formula (v : Place F) (g : LocalWeil v.Comp) :
    corrected X χ.label v g = χ.φ (Idele.single v (classGeom _ g))

lemma pCorr_ok (k : (F →+* QpBar p) → ℤ) (x : Fˣ) :
    pCorr k (Idele.principal F x) = labelPower k x := by
  ext; rw [pCorr_principal _ pEmbeddingRes_surjective,labelPower_val]

theorem realize_line [LocalReciprocity] [GlobalReciprocity]
    (χ : AlgHeckeChar F (QpBar p)) :
    ∃ b : AbsGal F →ₜ* QpBar p, Realizes χ (FRep.line b.toMonoidHom) ∧
      ∀ (v : FinPlace F), v.p.val ≠ p →
        ∀ l : ClosureHom F v.Comp, l.base = algebraMap F v.Comp → ∀ w,
          b (l.galMap (toGalois _ w)) = χ.φ (Idele.single v.toPlace (classGeom _ w)) := by
  let f : Idele F →ₜ* (QpBar p)ˣ :=
    ⟨χ.φ * (pCorr χ.label).toMonoidHom, χ.continuous.mul (pCorr _).continuous⟩
  have he (x : Idele F) : f x = χ.φ x * pCorr χ.label x := rfl
  have : TotallyDisconnectedSpace (QpBar p)ˣ :=
    Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨ψ,hψ⟩ := GlobalReciprocity.exists_desc_classGeom f (fun x => by
    rw [he,χ.principal,pCorr_ok,inv_mul_cancel])
  let b : AbsGal F →ₜ* QpBar p :=
    ⟨(Units.coeHom _).comp ψ.toMonoidHom,Units.continuous_val.comp ψ.continuous⟩
  have hx : Realizes χ (FRep.line b.toMonoidHom) := by
    refine ⟨FRep.dim_line _, (FRep.isContinuous_line_iff _).mpr b.continuous,fun v g => ?_⟩
    rw [corrected,FRep.char_line]
    change (ψ _ : QpBar p) * _ = _
    rw [hψ v v.loc rfl,he,classGeom_apply,map_inv,map_inv (pCorr _),
      Units.val_mul,mul_assoc, ← Units.val_mul,inv_mul_cancel]
    simp
  refine ⟨b,hx,fun v hv l hl g => ?_⟩
  rw [← hx.formula,corrected_away _ _ v hv]
  change b _ = (FRep.line _).char _
  rw [FRep.char_line]
  exact congrArg Units.val ((hψ _ l hl g).trans (hψ _ v.loc rfl g).symm)

theorem realize [LocalReciprocity] [GlobalReciprocity]
    (χ : AlgHeckeChar F (QpBar p)) : ∃ X, Realizes χ X :=
  let ⟨_,h,_⟩ := realize_line χ; ⟨_,h⟩

variable {χ : AlgHeckeChar F (QpBar p)}

lemma Realizes.finitelyRamified [LocalReciprocity] (h : Realizes χ X) :
    X.FinitelyRamified := by
  filter_upwards [eventually_away (p := p), Place.eventually_iff_finite.mp
    (Idele.eventually_single_mem χ.smooth)] with v hv hh
  refine (unramified_iff h.dim χ.label v hv).mpr fun g hg => ?_
  rw [h.formula,classGeom_apply,show χ.φ _ = 1 from hh _ (Subgroup.inv_mem _ hg)]
  rfl

variable [PeriodRings] [LocalWDData] [LocalAvatar]

private lemma Realizes.loc (h : Realizes χ X) (v : FinPlace F) :
    (X.loc v).LocalGeometric ∧ ∀ τ, (X.loc v).localHT τ = {χ.label (pEmbeddingRes ⟨v,τ⟩)} := by
  apply LocalAvatar.of_eventually h.dim (h.continuous.loc v)
  let f := (Idele.single v.toPlace).comp (classGeom _)
  filter_upwards [f.continuous.tendsto' _ _ (map_one f) χ.smooth] with g hg
  rw [← corrected_fin,h.formula]
  exact congrArg Units.val (show χ.φ (f g) = 1 from hg)

lemma Realizes.geometric [LocalReciprocity] (h : Realizes χ X) : X.Geometric :=
  ⟨h.continuous,h.finitelyRamified,fun v => (h.loc v).1⟩

lemma Realizes.ht (h : Realizes χ X) (τ) : X.ht τ = {χ.label τ} := by
  induction τ using pEmbedding_induction with
  | localize v τ =>
    rw [X.ht_local]; exact (h.loc v).2 _

lemma effective [LocalReciprocity] [GlobalReciprocity]
    (χ : AlgHeckeChar F (QpBar p)) (h : ∀ τ, 0 ≤ χ.label τ) :
    ∃ b : AbsGal F →ₜ* QpBar p, (FRep.line b.toMonoidHom).Geometric ∧
      (FRep.line b.toMonoidHom).Effective ∧
      ∀ (v : FinPlace F), v.p.val ≠ p →
        ∀ l : ClosureHom F v.Comp, l.base = algebraMap F v.Comp → ∀ w,
          b (l.galMap (toGalois _ w)) = χ.φ (Idele.single v.toPlace (classGeom _ w)) := by
  obtain ⟨b,hx,hb⟩ := realize_line χ
  refine ⟨b,hx.geometric,fun τ a ha => ?_,hb⟩
  rw [hx.ht,Multiset.mem_singleton] at ha
  rw [ha]; exact h _

lemma wd_corrected (hd : X.dim = 1) (v : FinPlace F)
    (hv : (X.loc v).LocalGeometric) (hk : ∀ τ, X.ht τ = {k τ})
    (g : LocalWeil v.Comp) :
    (X.wd v).r.char g = corrected X k v.toPlace g := by
  rw [corrected_fin]
  exact LocalAvatar.formula hd hv _ (fun τ => by rw [← X.ht_local]; exact hk _) _

lemma Realizes.wd (h : Realizes χ X) (v : FinPlace F) (g : LocalWeil v.Comp) :
    (X.wd v).r.char g = χ.φ (Idele.single v.toPlace (classGeom _ g)) :=
  (wd_corrected h.dim _ (h.loc v).1 h.ht g).trans (h.formula _ g)

private lemma eventually_corrected (hd : X.dim = 1) (h : X.Geometric)
    (hk : ∀ τ, X.ht τ = {k τ}) (v : Place F) :
    ∀ᶠ g in 𝓝 1, corrected X k v g = 1 := by
  cases v with
  | finite v =>
    filter_upwards [(X.wd v).openKer.eventually] with g hg
    calc
      _ = (X.wd v).r.char g := (wd_corrected hd v (h.loc v) hk _).symm
      _ = (X.wd v).r.char 1 := by simp only [FRep.char,hg,map_one]
      _ = 1 := by rw [wd_corrected hd v (h.loc v) hk,corrected_one hd]
  | infinite v =>
    have := AbsGal.finite_arch v.Comp
    have he : ∀ᶠ g in 𝓝 1, toGalois v.Comp g = 1 :=
      ((toGalois v.Comp).continuous.tendsto' _ _ (map_one (toGalois v.Comp))).eventually
        (show ∀ᶠ x in 𝓝 1, x = (1 : AbsGal v.Comp) by simp)
    filter_upwards [he] with g hg
    rw [corrected_inf,hg,map_one]
    simp [hd]

variable [LocalReciprocity]

private lemma smooth (hd : X.dim = 1) (h : X.Geometric)
    (hk : ∀ τ, X.ht τ = {k τ}) (u : Idele F →ₜ* (QpBar p)ˣ)
    (hu : ∀ (v : Place F) (g : LocalWeil v.Comp),
      (u (Idele.single v (classArith _ g)) : QpBar p) = corrected X k v g) :
    ∀ᶠ x in 𝓝 1, u x = 1 := by
  apply eventually_one
  · intro v
    have hm := (LocalReciprocity.isTopAb_classArith v.Comp).isOpenQuotientMap.map_nhds_eq 1
    rw [map_one] at hm
    rw [← hm,eventually_map]
    filter_upwards [eventually_corrected hd h hk v] with g hg
    exact Units.ext ((hu v g).trans hg)
  · filter_upwards [eventually_away (p := p),h.finitelyRamified] with v hv hnr
    intro x hx
    obtain ⟨g,rfl⟩ := LocalReciprocity.surjective_classArith _ x
    exact Units.ext ((hu _ g).trans ((unramified_iff hd k v hv).mp hnr g hx))

variable [GlobalReciprocity] [GeoAPI]

theorem classify (h : X.Geometric) (hd : X.dim = 1) :
    ∃ χ, Realizes χ X := by
  let k (τ) := (X.ht τ).sum
  have hk (τ) : X.ht τ = {k τ} := by
    induction τ using pEmbedding_induction with
    | localize v τ =>
      obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (((h.loc v).localHT_card τ).trans hd)
      simp [k,X.ht_local,ha]

  let f : AbsGal F →ₜ* (QpBar p)ˣ := ⟨X.det.toHomUnits,
    Units.isEmbedding_val₀.continuous_iff.mpr h.isContinuous.continuous_det⟩
  let t := (TopAb.lift f).comp (artGlobal F)
  let u := t.comp (IdeleClass.mk F) * pCorr k
  have hu (v : Place F) (g : LocalWeil v.Comp) :
      (u (Idele.single v (classArith _ g)) : QpBar p) = corrected X k v g := by
    change ((TopAb.lift f (artGlobal F (IdeleClass.single v (classArith _ g)))) : QpBar p)
        * (pCorr k (Idele.single v (classArith _ g)) : QpBar p) = _
    rw [GlobalReciprocity.artGlobal_single_classArith v v.loc rfl,TopAb.lift_mk,
      corrected,(FRep.iso_line hd).char,FRep.char_line]
    rfl

  let χ : AlgHeckeChar F (QpBar p) :=
    { label := k
      φ := u.toMonoidHom⁻¹
      smooth := (smooth hd h hk u hu).mono fun x hx =>
        show (u x)⁻¹ = 1 by rw [hx,inv_one]
      principal := fun x => congrArg Inv.inv (show
          t (IdeleClass.mk F (Idele.principal F x)) * pCorr k (Idele.principal F x) =
          labelPower k x by rw [IdeleClass.mk_principal,map_one,pCorr_ok,one_mul]) }

  refine ⟨χ,hd,h.isContinuous,fun v g => ?_⟩
  change corrected X k _ _ = ((u _)⁻¹ : (QpBar p)ˣ)
  rw [classGeom_apply,map_inv,map_inv,inv_inv,hu]

end OAI.ArithmeticGeometry.Langlands.Avatar
