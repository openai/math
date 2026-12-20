module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBBasis
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.NumberTheory.Transcendence.Deep.Et.LocTower
import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.RadicialLift

/-!
# Unit p-bases are stable under étale maps
-/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
open OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry CategoryTheory CommRingCat

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

lemma etale_pow (c : (p : R) = 0) (f : R →+* S) [Etale (Sp.map f)] :
    IsPushout (ofHom f) (ofHom (fro p c)) (ofHom (fro p (fro_char f c))) (ofHom f) := by
  have h := OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.etale_power p (Sp.map f)
    (Scheme.natCast_zero_Sp p (fro_char f c)) (Scheme.natCast_zero_Sp p c)
  unfold Scheme.frobenius at h
  rw [Scheme.iterateFrobenius_Sp' p (fro_char f c), Scheme.iterateFrobenius_Sp' p c] at h
  suffices sq : IsPullback (ofHom (fro p (fro_char f c))).op (ofHom f).op
      (ofHom f).op (ofHom (fro p c)).op from sq.unop.flip
  refine .of_map Scheme.Spec ?_ h
  exact congrArg (fun z => (ofHom z).op) (fro_comp p c f)

section

variable {t : R} (h : PB p t)
include h

lemma etaleSp (f : R →+* S) [Etale (Sp.map f)] : PB p (f t) := by
  have b := (h.ringBasis.pushout_iff (fro_comp p h.char f)).mp (etale_pow h.char f)
  simp only [RingBasis, Function.comp_apply, map_pow, fro_apply] at b
  exact of_sum (h.unit.map f) (fro_char f h.char) b

lemma etale (f : R →+* S) (e : f.Etale) : PB p (f t) := by
  have : Etale (Sp.map f) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr e
  exact h.etaleSp f

lemma etalePt (x : (Sp R).pt S) [Etale x.hom] : PB p (x.toRingHom t) := by
  have : Etale (Sp.map x.toRingHom) := by
    change Etale (Sp.pt _).hom
    rw [Sp.pt_toRingHom]
    infer_instance
  exact h.etaleSp _

end

open Spread Filter
variable {I : Type} [Preorder I] [OrderTop I] [Stages I]

lemma tower (A : RingTower I) [A.Good] (t : ∀ i, A.obj i)
    (e : ∀ {i j} (f : i ≤ j), A.map f (t i) = t j)
    (h : ∀ i, i ≠ ⊤ → PB p (t i)) : PB p (t ⊤) := by
  have map {i j} (f : i ≤ j) (c : Fin p → A.obj i) :
      A.map f (sum p (t i) c) = sum p (t j) (A.map f ∘ c) :=
    (sum_map _ _).trans (by rw [e])
  obtain ⟨k,hk,-⟩ := RingTower.Good.surj (t ⊤)
  refine of_sum ?_ (fro_char (A.map le_top).hom (h k hk).char) ⟨?_,?_⟩
  · rw [← e (le_top (a := k))]
    exact (h k hk).unit.map _
  · intro c d he
    have lift (c : Fin p → A.obj ⊤) :
        ∀ᶠ i in stages I, ∃ u : Fin p → A.obj i, A.map le_top ∘ u = c := by
      filter_upwards [eventually_all.mpr fun n => A.eventually_lift (c n)] with i hi
      choose u hu using hi
      exact ⟨u,funext hu⟩
    obtain ⟨i,hi,⟨u,rfl⟩,⟨v,rfl⟩⟩ := ((lift c).and (lift d)).exists_stage
    rw [← map, ← map] at he
    obtain ⟨j,hj,f,hf⟩ := RingTower.Good.inj hi _ _ he
    rw [map,map] at hf
    have hh := (h j hj).bijective.injective hf
    ext n
    simpa only [Function.comp_apply, A.map_map] using
      congrArg (A.map le_top) (congrFun hh n)
  · intro x
    obtain ⟨i,hi,y,rfl⟩ := RingTower.Good.surj x
    obtain ⟨c,rfl⟩ := (h i hi).bijective.surjective y
    exact ⟨_,(map le_top c).symm⟩

attribute [local implicit_reducible] WithTop.recTopCoe

lemma stalk {t : R} (h : PB p t) (x : (Sp R).GeomPt) :
    PB p (x.locPoint.toRingHom t) := by
  refine tower x.locRingTower (fun i => Sp.pre (x.locProj i) t) ?_ ?_
  · intro i j f
    suffices (x.locRingTower.map f).hom.comp (Sp.pre (x.locProj i)) =
        Sp.pre (x.locProj j) from DFunLike.congr_fun this t
    rw [← Sp.pre_map (RingHom.comp ..), Sp.map_comp, Sp.map_pre]
    exact congrArg Sp.pre (x.locProj_nat f)
  · intro i hi
    have : Etale (Sp.map (Sp.pre (x.locProj i))) := by
      rw [Sp.map_pre]; exact x.locProj_etale hi
    exact h.etaleSp _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
