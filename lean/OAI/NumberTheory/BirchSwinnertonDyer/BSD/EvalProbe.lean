module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Inverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Generated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JumpProbe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ControlProbe

/-!
# Measurement and rank topology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Limits Functor Category
open SharedCat Log
open scoped ERankMetric ENNReal

variable (R : Realization) {m n : ℕ}

theorem read_reflects {S : Subring (End (R.Wmod m))} (h : MatrixClosed S) :
    (R.read m S).ReflectsIsomorphisms := by
  have := h.reflects
  change (RawOver.forget S ⋙ R.evalMod m).ReflectsIsomorphisms
  infer_instance

def applyEnlarge {S T : Subring (End (R.Wmod m))} (h : S ≤ T) :
    Obj.change (RawOver.enlarge h) ⋙ R.apply m T ≅ R.apply m S :=
  R.sat.applyChange (RawOver.enlarge h) (R.read m T)

theorem continues_enlarge {S T : Subring (End (R.Wmod m))} (h : S ≤ T) :
    PMatProbe.Continues (R.apply m S) (R.apply m T) (Obj.change (RawOver.enlarge h)) :=
  RankProbe.Bounds.of_iso (Iso.refl _) (isoWhiskerLeft _ (R.applyEnlarge h).symm) (.refl _)

section

variable (h : m ∣ n) {S : Subring (End (R.Wmod n))} {T : Subring (End (R.Wmod m))}
    (hS : ∀ x ∈ S, R.red h x ∈ T)

theorem erk_baseChange_le {X Y : Obj (RawOver S)} (hX : (reps _).essImage X) (f : X ⟶ Y) :
    erk ((Obj.change (RawOver.baseChange (R.red h) hS) ⋙ R.apply m T).map f) ≤
    erk ((R.apply n S).map f) := by
  have := (R.isReduction_applyTrans_of_rep h hS hX).epi
  rw [← erk_epi_comp ((R.applyTrans h hS).app X), ← NatTrans.naturality]
  exact erk_comp_le_left _ _

theorem continues_baseChange : PMatProbe.Continues (R.apply n S) (R.apply m T)
    (Obj.change (RawOver.baseChange (R.red h) hS)) := by
  intro X Y
  refine ⟨1, fun f => ?_⟩
  rw [one_smul]
  exact R.erk_baseChange_le h hS ((reps _).obj_mem_essImage _) _

end

lemma finite_Wmod [NeZero m] : elen (R.Wmod m) ≠ ∞ := by
  change (R.Wmod m).entropy ≠ ∞
  rw [entropy_Wmod]
  exact ENNReal.ofReal_ne_top

lemma probe_evalMod [NeZero m] : RankProbe (R.evalMod m) :=
  Raw.probe R.finite_Wmod

lemma probe_read [NeZero m] {S : Subring (End (R.Wmod m))}
    (h : IsClosed (S : Set (End (R.Wmod m)))) : RankProbe (R.read m S) :=
  RawOver.probe R.finite_Wmod h

lemma probe_apply [NeZero m] {S : Subring (End (R.Wmod m))}
    (h : IsClosed (S : Set (End (R.Wmod m)))) : PMatProbe (R.apply m S) :=
  (R.probe_read h).of_iso (R.applyReps m S).symm

end BSD.P2.Realization

namespace BSD.SharedCat.Generated

open _root_.CategoryTheory CategoryTheory P2

universe u

variable {A B : Type*} [Category.{u} A] [Category.{u} B] [Preadditive A] [Preadditive B]

lemma apply {P : Probe.{u}} {F G : A ⥤ P.RAb} [hF : F.Additive] [hG : G.Additive]
    (h : Generated F G) :
    Generated (P.apply F) (P.apply G) := by
  have : Generated (⟨F, hF⟩ : A ⥤+ P.RAb) ⟨G, hG⟩ :=
    of_map (AdditiveFunctor.forget _ _) h
  exact this.map (P.applyFunctor A)

lemma change_apply {P : Probe.{u}} {F G : A ⥤ B} [F.Additive] [G.Additive] (h : Generated F G)
    (H : B ⥤ P.RAb) [H.Additive] :
    Generated (Obj.change F ⋙ P.apply H) (Obj.change G ⋙ P.apply H) :=
  (h.whiskerRight H).apply.iso (P.applyChange _ _).symm (P.applyChange _ _).symm

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]

lemma continues {F : Obj A ⥤ Obj B} {P : Obj A ⥤ C} {Q : Obj B ⥤ C}
    (h : Generated (F ⋙ Q) P) : PMatProbe.Continues P Q F :=
  (h.whiskerLeft _).bounds

end BSD.SharedCat.Generated

namespace BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Functor
open SharedCat Log RawOver
variable (R : Realization) {m : ℕ}
    {S T U : Subring (End (R.Wmod m))}
    (K : Kronecker (ctrl S) (ctrl T) (ctrl U))

lemma generated_dayLeft (h : T ≤ U) {X : Obj (RawOver S)} (hx : (reps _).essImage X) :
    Generated (K.biAdd.day.left X ⋙ R.apply m U) (R.apply m T) := by
  obtain ⟨Y, ⟨e⟩⟩ := hx
  refine ((generated_left h K Y).change_apply (R.read m U)).iso
    (isoWhiskerRight ?_ _) (R.applyEnlarge h)
  exact (K.biAdd.dayLeftReps _).symm.trans (K.biAdd.day.toFunctor.mapIso e)

lemma continues_dayLeft (h : T ≤ U) {X : Obj (RawOver S)} (hx : (reps _).essImage X) :
    PMatProbe.Continues (R.apply m T) (R.apply m U) (K.biAdd.day.left X) :=
  (R.generated_dayLeft K h hx).continues

lemma generated_dayRight (h : S ≤ U) {X : Obj (RawOver T)} (hx : (reps _).essImage X) :
    Generated (K.biAdd.day.right X ⋙ R.apply m U) (R.apply m S) := by
  obtain ⟨Y, ⟨e⟩⟩ := hx
  refine ((generated_right h K Y).change_apply (R.read m U)).iso
    (isoWhiskerRight ?_ _) (R.applyEnlarge h)
  exact (K.biAdd.dayRightReps _).symm.trans (K.biAdd.day.flip.toFunctor.mapIso e)

lemma continues_dayRight (h : S ≤ U) {X : Obj (RawOver T)} (hx : (reps _).essImage X) :
    PMatProbe.Continues (R.apply m S) (R.apply m U) (K.biAdd.day.right X) :=
  (R.generated_dayRight K h hx).continues

end BSD.P2.Realization

namespace BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Functor

theorem isIso_of_essImage {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (I : A ⥤ B) [I.Full] (F : B ⥤ C) [(I ⋙ F).ReflectsIsomorphisms] {X Y : B}
    (hX : I.essImage X) (hY : I.essImage Y) (f : X ⟶ Y) (hf : IsIso (F.map f)) :
    IsIso f := by
  obtain ⟨X', ⟨e⟩⟩ := hX
  obtain ⟨Y', ⟨d⟩⟩ := hY
  obtain ⟨g, hg⟩ := I.map_surjective (e.hom ≫ f ≫ d.inv)
  have : IsIso ((I ⋙ F).map g) := by
    rw [Functor.comp_map, hg, F.map_comp, F.map_comp]
    exact inferInstanceAs (IsIso (F.map e.hom ≫ F.map f ≫ F.map d.inv))
  have := isIso_of_reflects_iso g (I ⋙ F)
  have : IsIso (f ≫ d.inv) := IsIso.of_isIso_fac_left hg.symm
  exact IsIso.of_isIso_fac_right (rfl : f ≫ d.inv = _)

end BSD.SharedCat

namespace BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory SharedCat Log
variable (R : Realization) {m n : ℕ}
    {S : Subring (End (R.Wmod n))}
    {T : Subring (End (R.Wmod m))}
    {X Y : Obj (RawOver S)}

theorem apply_reflects [(R.read n S).ReflectsIsomorphisms]
    (hX : (reps _).essImage X) (hY : (reps _).essImage Y)
    (f : X ⟶ Y) (hf : IsIso ((R.apply n S).map f)) : IsIso f := by
  have := reflectsIsomorphisms_of_iso (R.applyReps n S).symm
  exact isIso_of_essImage _ _ hX hY f hf

variable [NeZero n] (h : m ∣ n) (hS : ∀ x ∈ S, R.red h x ∈ T)

theorem isIso_apply_iff (hX : (reps _).essImage X) (hY : (reps _).essImage Y)
    (f : X ⟶ Y) (t : ℕ) (d : n ∣ m^t) :
    IsIso ((R.apply n S).map f) ↔
      IsIso ((Obj.change (RawOver.baseChange (R.red h) hS) ⋙ R.apply m T).map f) := by
  obtain ⟨k, e⟩ := id h
  have e' := e.trans (mul_comm _ _)
  apply (R.flatRed_applyTrans_of_rep h hS hX k e').isIso_iff
    (R.flatRed_applyTrans_of_rep h hS hY k e') ((R.applyTrans h hS).naturality f) t
  rwa [← e]

theorem baseChange_reflects [(R.read n S).ReflectsIsomorphisms]
    (hX : (reps _).essImage X) (hY : (reps _).essImage Y)
    (f : X ⟶ Y) (t : ℕ) (d : n ∣ m^t)
    (hf : IsIso ((Obj.change (RawOver.baseChange (R.red h) hS)).map f)) :
    IsIso f :=
  R.apply_reflects hX hY f <| (R.isIso_apply_iff h hS hX hY f t d).mpr
    ((R.apply m T).map_isIso ((Obj.change (RawOver.baseChange (R.red h) hS)).map f))

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
