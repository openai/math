module

public import OAI.NumberTheory.Langlands.MotionWeil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative.Conductor

import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Identification of conductor levels

Define the conductor level on the global Weil group directly via
field fixation and the class kernel (intersecting conjugates).
Every Weil map has precisely the requisite preimage.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative

open GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {g : Config F} {S : Finset Nat.Primes}

def weilQuiet (U : Conductors g S) : Subgroup GlobalWeil :=
  (((ideles U).map (IdeleClass.mk g.E)).comap (GW.classArith g.i).toMonoidHom).map
    (ZF.subtype GlobalWeilCompact g.i).toMonoidHom

def weilKernel (U : Conductors g S) : Subgroup GlobalWeil := (weilQuiet U).normalCore

instance (U : Conductors g S) : (weilKernel U).Normal := Subgroup.normalCore_normal _

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K] [Picard K]
  {P : MotionHom K GlobalWeilCompact} (hp : IsWeilMap P)

include hp

lemma mem_weilQuiet (U : Conductors g S) (z : TimeGroup K) :
    P.hom z ∈ weilQuiet U ↔ z.1 = 1 ∧ z.2 ∈ quiet g K (ideles U) := by
  constructor
  · rintro ⟨w,hw,e⟩
    obtain ⟨⟨t,x⟩,rfl⟩ := (P.hom_mem_range g.i z).mp ⟨w,e⟩
    have he : P.homF g.i (t,x) = w := by
      apply ZF.subtype_injective
      rw [P.subtype_homF]
      exact e.symm
    subst w
    change ∃ y ∈ ideles U, IdeleClass.mk g.E y = GW.classArith g.i _ at hw
    rw [hp.classArith_homF] at hw
    have ht : t = 1 := by
      obtain ⟨_,⟨y,-,rfl⟩,hy⟩ := hw
      change (t,x).1 = 1
      rw [← Picard.time g.i, ← hy, ← IdeleClass.mem_modOne_iff_time]
      exact (IdeleClass.mk_mem_modOne _).mpr (Idele.finiteUnits_le_modOne _ y.property)
    subst t
    exact ⟨rfl, (mem_quiet g K _ x).mpr hw⟩
  · rintro ⟨ht,x,hx,hx'⟩
    refine ⟨P.homF g.i (1,x), ?_, ?_⟩
    · change ∃ y ∈ ideles U, IdeleClass.mk g.E y = GW.classArith g.i _
      rw [hp.classArith_homF]
      exact hx
    · have : ZF.subtype K g.i (1,x) = z := Prod.ext ht.symm hx'
      exact (P.subtype_homF ..).trans (congrArg _ this)

variable [Stabilizers K] [StabProjection K] [HasWeilMap K]

lemma mem_weilKernel (U : Conductors g S) (z : TimeGroup K) :
    P.hom z ∈ weilKernel U ↔ z.1 = 1 ∧ z.2 ∈ level K U := by
  constructor
  · intro h
    refine ⟨((mem_weilQuiet hp U z).mp (Subgroup.normalCore_le _ h)).1, fun x => ?_⟩
    have hw := h (P.hom (1,x))
    rw [← map_inv, ← map_mul, ← map_mul, mem_weilQuiet hp] at hw
    exact hw.2
  · rintro ⟨ht,h⟩ y
    obtain ⟨x,rfl⟩ := hp.surjective y
    rw [← map_inv, ← map_mul, ← map_mul, mem_weilQuiet hp]
    exact ⟨by simp [ht], h x.2⟩

open _root_.Topology

omit hp in
private lemma same_quot {A B C : Type}
    [Group A] [Group B] [Group C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (p : A →* B) (q : A →* C) (s : IsQuotientMap p) (t : IsQuotientMap q)
    (h : ∀ a, p a = 1 ↔ q a = 1) :
    ∃ e : B ≃ₜ* C, ∀ a, e (p a) = q a := by
  have h' a b : p a = p b ↔ q a = q b := by
    simpa only [map_div, div_eq_one] using h (a/b)
  choose i hi using s.surjective
  choose j hj using t.surjective
  let r x := q (i x)
  let v y := p (j y)
  have hr a : r (p a) = q a := (h' ..).mp (hi _)
  have hv a : v (q a) = p a := (h' ..).mpr (hj _)
  refine ⟨{ toFun := r
            invFun := v
            left_inv := fun x => (hv _).trans (hi x)
            right_inv := fun x => (hr _).trans (hj x)
            map_mul' := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, hr⟩
  · intro x y
    obtain ⟨a,rfl⟩ := s.surjective x
    obtain ⟨b,rfl⟩ := s.surjective y
    rw [← map_mul, hr, hr, hr, map_mul]
  · rw [s.continuous_iff, show r ∘ p = q from funext hr]
    exact t.continuous
  · rw [t.continuous_iff, show v ∘ q = p from funext hv]
    exact s.continuous

lemma level_weil_equiv [GlobalWeilLaws] (U : Conductors g S) :
    ∃ e : TimeGroup (K ⧸ level K U) ≃ₜ* (GlobalWeil ⧸ weilKernel U),
      ∀ z : TimeGroup K, e (z.1, z.2) = QuotientGroup.mk (P.hom z) := by
  have h : IsProperMap P.hom := by
    refine isProperMap_of_comp_of_t2 P.hom.continuous continuous_fst ?_
    rw [show Prod.fst ∘ P.hom = Prod.fst from funext hp.time]
    exact isProperMap_fst_of_compactSpace
  refine same_quot ((MonoidHom.id _).prodMap (QuotientGroup.mk' (level K U)))
    ((QuotientGroup.mk' (weilKernel U)).comp P.hom.toMonoidHom) ?_ ?_ ?_
  · exact (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  · exact (QuotientGroup.isQuotientMap_mk _).comp
      (h.isClosedMap.isQuotientMap h.continuous hp.surjective)
  · intro z
    change (z.1, (QuotientGroup.mk z.2 : K ⧸ level K U)) = 1 ↔
      (QuotientGroup.mk (P.hom z) : GlobalWeil ⧸ weilKernel U) = 1
    rw [Prod.ext_iff, QuotientGroup.eq_one_iff, mem_weilKernel hp]
    exact and_congr_right' (QuotientGroup.eq_one_iff _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
