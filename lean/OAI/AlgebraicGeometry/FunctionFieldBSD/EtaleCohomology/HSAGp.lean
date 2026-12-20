module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.FinitePt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Strict
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSSetup
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSLES
import OAI.NumberTheory.Transcendence.Deep.CD.Field
import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite-field cohomology of an algebraic group
Including a vanishing criterion in terms of the Lang map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp
open _root_.AlgebraicGeometry CategoryTheory OverPoint OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods OAI.AlgebraicGeometry.FunctionFieldBSD

variable {S X Y : Scheme.{0}} [IsLocallyNoetherian S] (A : AGp S)
variable {k : Type} [Field k] [Finite k]

lemma et_finiteField_torsion (s : Sp k ⟶ S) (x : (Sp k).GeomPt) :
    IsAddTorsion ((A.et s).stalk x) := by
  intro a
  obtain ⟨U,t,r,⟨b,h⟩,rfl⟩ := (A.et s).sheets.exists_good a
  obtain ⟨L,_,_,_,_,i,_,hr,e⟩ := Deep.CD.chart U.hom t.up.center
  have := Deep.CD.sp_etale (K := k) (L := L)
  let V := Scheme.EtChart.of (Sp.map (algebraMap k L))
  let j : V ⟶ U := ⟨i,e⟩
  have hjet : ∀ {C D : (Sp k).EtChart} (f : C ⟶ D), Etale f.left := by intros; infer_instance
  have := hjet j
  have hr' : t.up.center ∈ Set.range j.left := hr
  obtain ⟨v⟩ := (t.up.nonempty_lift_iff j.left).mpr hr'
  let w : x.Lift V.hom := ⟨v.hom,by rw [← j.w,v.fac_assoc]; exact t.fac⟩
  have hw : w.res j = t := Lift.ext v.fac
  rw [h, ← hw, A.etGerm_res s j]
  let s' : S.pt L := ⟨V.hom ≫ s⟩
  have : Finite L := Module.finite_of_finite k
  have := A.finite_pt s'
  have : Finite (Sec A (V.hom ≫ s)) := Finite.of_equiv _ (Sec.ofPt (q := s')).toEquiv
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (isOfFinAddOrder_of_finite (Sec.pull j.left (j.w_assoc s) b))
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [← map_nsmul,he,map_zero]⟩

section

variable {s : X ⟶ S} {t : Y ⟶ S} {π : Y ⟶ X} {φ : Y ⟶ Y}

abbrev hsEt (H : HS.Setup π φ) (e : π ≫ s = t) : HS.Data (A.et s) (A.et t) where
  res := A.etPull π e
  Φ := A.etPull φ (by rw [← e,← Category.assoc,H.over])
  comm := by
    rw [etPull_comp]
    exact (show ∀ f g : Y ⟶ X, f = g → ∀ (hf : f ≫ s = t) (hg : g ≫ s = t),
        A.etPull f hf = A.etPull g hg from by rintro _ _ rfl; intros; rfl)
      _ _ H.over _ _

lemma hsEt_valid (H : HS.Setup π φ) (e : π ≫ s = t) :
    (A.hsEt H e).Valid := by
  have := H.sul
  exact ⟨H,rfl,rfl,A.etPull_bijective π e⟩

end

variable [HS.{0}]

/-- Finite-field H¹ of an algebraic group as Frobenius coinvariants;
higher cohomology vanishes. -/
lemma et_finiteField_H_one
    {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (s : Sp k ⟶ S) (t : S.pt Ω) (h : Sp.map (algebraMap k Ω) ≫ s = t.hom)
    (σ : Ω →+* Ω) (frob : HS.IsFrob k σ) (e : t.map σ = t) :
    (∃ d : A.pt t →+ (A.et s).H 1,
      Function.Exact (fun x => A.map σ e x - x) d ∧ Function.Surjective d)
      ∧ ∀ i : ℤ, 1 < i → Subsingleton ((A.et s).H i) := by
  have over : σ.comp (algebraMap k Ω) = algebraMap k Ω := RingHom.ext fun x => by
    let := Fintype.ofFinite k
    have eqx : algebraMap k Ω x ^ Nat.card k = algebraMap k Ω x := by
      rw [← map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [RingHom.comp_apply]
    rcases frob with hσ | hσ
    · rw [hσ,eqx]
    · exact ((map_pow σ _ _).symm.trans (congrArg σ eqx)).symm.trans (hσ _)
  have base : HS.Setup (Sp.map (algebraMap k Ω)) (Sp.map σ) :=
    .mk (a := 𝟙 _) (b := 𝟙 _) (.of_vert_isIso ⟨by simp⟩)
      (by rw [← Sp.map_comp,over]) frob (by simp)
  let D := A.hsEt base h
  have q : D.frame.hs.Qiso :=
    HS.qiso (A.hsEt_valid base h) (A.et_finiteField_torsion s)
  have L := D.les q
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have surj (i j : ℤ) (hi : i+1=j) (hj : j ≠ 0) : Function.Surjective (D.δ q hi) := by
    have := (A.et t.hom).H_sepClosed hj
    exact fun y => (L.left hi y).mp (Subsingleton.elim ..)
  let E := A.etH0Pt t
  refine ⟨⟨(D.δ q (show 0+1=1 by rfl)).comp E.toAddMonoidHom,?_,
    (surj 0 1 rfl one_ne_zero).comp E.surjective⟩, ?_⟩
  · intro x
    rw [AddMonoidHom.comp_apply, L.right]
    have action y : D.Φ.H 0 (E y) = E (A.map σ e y) := A.etPull_H0Pt σ e y
    change (∃ y, y - D.Φ.H 0 y = E x) ↔ ∃ y, A.map σ e y - y = x
    rw [E.surjective.exists]
    simp only [action, ← map_sub, E.injective.eq_iff]
    constructor <;> rintro ⟨y,rfl⟩ <;> exact ⟨-y, by simp [sub_eq_add_neg, add_comm]⟩
  · intro j hj
    have := (A.et t.hom).H_sepClosed (i := j-1) (by omega)
    exact (surj _ j (sub_add_cancel ..) (by omega)).subsingleton

lemma et_finiteField_Lang
    {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (s : Sp k ⟶ S) (t : S.pt Ω) (h : Sp.map (algebraMap k Ω) ≫ s = t.hom)
    (σ : Ω →+* Ω) (frob : HS.IsFrob k σ) (e : t.map σ = t)
    (surj : Function.Surjective (fun x => A.map σ e x - x)) :
    Subsingleton ((A.et s).H 1) := by
  obtain ⟨d,hd,hs⟩ := (A.et_finiteField_H_one s t h σ frob e).1
  exact ⟨fun a b => by
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    rw [(hd x).mpr (surj x), (hd y).mpr (surj y)]⟩

lemma et_finiteField_high (s : Sp k ⟶ S) {i : ℤ} (hi : 1 < i) :
    Subsingleton ((A.et s).H i) := by
  let := Fintype.ofFinite k
  let f := FiniteField.frobeniusAlgHom k (AlgebraicClosure k)
  refine (A.et_finiteField_H_one s ⟨_⟩ rfl f.toRingHom (Or.inl ?_) ?_).2 i hi
  · intro x
    rw [Nat.card_eq_fintype_card]
    rfl
  · refine Scheme.pt.ext ?_
    change Sp.map _ ≫ _ ≫ s = _
    rw [← Category.assoc, ← Sp.map_comp]
    rw [show f.toRingHom.comp (algebraMap k _) = _ from RingHom.ext f.commutes]

end OAI.NumberTheory.Transcendence.AGp
