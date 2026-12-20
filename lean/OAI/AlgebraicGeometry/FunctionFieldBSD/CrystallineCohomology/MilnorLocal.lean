module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.RingTheory.Localization.Ideal
/-!
# Milnor square: uniqueness over local patches
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry


universe u

namespace AlgebraicGeometry.Scheme.Milnor

open RingHom Ideal.Quotient
open Ideal.Quotient renaming mk → qmk

variable {R A B T T' : Type u} [CommRing R] [CommRing A] [CommRing B]
  [CommRing T] [CommRing T'] {X : Scheme.{u}}
  {f : R →+* A} {g : R →+* B} {x : X.pt A} {y : X.pt B}

/-- Agreement of two test points over affines over Spec R, on any common specialization. -/
def Agree (f : R →+* A) (x : X.pt A) (g : R →+* B) (y : X.pt B) : Prop :=
  ∀ ⦃C : Type u⦄ [CommRing C] (h : A →+* C) (k : B →+* C),
    h.comp f = k.comp g → x.map h = y.map k

lemma Agree.symm (h : Agree f x g y) : Agree g y f x :=
  by intro _ _ k l e; exact (h l k e.symm).symm

lemma Agree.self (hf : Function.Surjective f) (x : X.pt A) : Agree f x f x := by
  intro C _ h k e
  apply congrArg
  ext a
  obtain ⟨r,rfl⟩ := hf a
  exact DFunLike.congr_fun e r

lemma Agree.of_map {r : R →+* T} {z : X.pt T} (h : Agree r z f x)
    (k : T →+* T') {r' : R →+* T'} (e : k.comp r = r') :
    Agree r' (z.map k) f x := by
  subst r'
  intro C _ i j he
  rw [pt.map_map]
  exact h _ _ (by rw [comp_assoc,he])

lemma agree_id_iff {z : X.pt R} :
    Agree (.id R) z f x ↔ z.map f = x := by
  constructor
  · intro h
    exact (h f (.id A) (by simp)).trans x.map_id
  · rintro rfl
    intro C _ i j e
    rw [pt.map_map,← e, comp_id]

def Glue (f : R →+* A) (x : X.pt A) (g : R →+* B) (y : X.pt B)
    (r : R →+* T) (z : X.pt T) : Prop :=
  Agree r z f x ∧ Agree r z g y

lemma Glue.map {r : R →+* T} {z : X.pt T} (h : Glue f x g y r z)
    (k : T →+* T') {r' : R →+* T'} (e : k.comp r = r') :
    Glue f x g y r' (z.map k) :=
  ⟨h.1.of_map k e,h.2.of_map k e⟩

lemma factors_left (hf : Function.Surjective f) (r : R →+* T) :
    ∃ i : A →+* T ⧸ (ker f).map r, i.comp f = (qmk _).comp r :=
  ⟨f.liftOfSurjective hf ⟨(qmk _).comp r, fun _ hz =>
    eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz)⟩,
    RingHom.ext fun _ => by rw [comp_apply,liftOfSurjective_comp_apply]⟩

lemma agree_quot (hf : Function.Surjective f) {r : R →+* T}
    {i : A →+* T ⧸ (ker f).map r} (e : i.comp f = (qmk _).comp r) {z : X.pt T} :
    Agree r z f x ↔ z.map (qmk ((ker f).map r)) = x.map i := by
  refine ⟨fun h => h _ _ e.symm, fun hz => ?_⟩
  intro C _ j k h
  have le : (ker f).map r ≤ ker j :=
    Ideal.map_le_iff_le_comap.mpr fun a ha =>
      show (j.comp r) a = 0 from by rw [h,comp_apply,mem_ker.mp ha,map_zero]
  let l := lift _ j fun _ ha => le ha
  have jl : l.comp (qmk _) = j := RingHom.ext fun _ => rfl
  have kl : l.comp i = k := by
    rw [← cancel_right hf, comp_assoc, e, ← comp_assoc, jl, h]
  rw [← jl,← kl,← pt.map_map,← pt.map_map,hz]

private lemma ext_local {I J : Ideal T} (he : I ⊓ J = ⊥)
    [IsLocalRing T] {z w : X.pt T}
    (hI : z.map (qmk I) = w.map (qmk I)) (hJ : z.map (qmk J) = w.map (qmk J)) :
    z = w := by
  by_cases hi : I = ⊤
  · rw [hi, top_inf_eq] at he
    subst J
    let r := lift ⊥ (.id T) fun _ hx => hx
    have hr : r.comp (qmk _) = .id T := RingHom.ext fun _ => rfl
    rw [← z.map_id, ← w.map_id, ← hr, ← pt.map_map, ← pt.map_map, hJ]
  have := Ideal.Quotient.nontrivial_iff.mpr hi
  have := IsLocalHom.of_surjective (qmk I) mk_surjective
  have := IsLocalRing.of_surjective (qmk I) mk_surjective
  have hs : z.support = w.support := by
    rw [← z.support_map (qmk I), ← w.support_map (qmk I), hI]
  refine z.eq_of_evalOs' w _ hs rfl (RingHom.ext fun a => ?_)
  have hk (K : Ideal T) (h : z.map (qmk K) = w.map (qmk K)) :
      z.evalOs' _ hs a - w.evalOs' _ rfl a ∈ K := by
    have : (qmk K).comp (z.evalOs' _ hs) = (qmk K).comp (w.evalOs' _ rfl) := by
      apply ptOs_map_injective
      rw [← pt.map_map, ← pt.map_map, pt.ptOs_map_evalOs', pt.ptOs_map_evalOs', h]
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun this a)
  exact sub_eq_zero.mp (he.le ⟨hk I hI,hk J hJ⟩)

lemma Glue.unique_atPrime
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ker f ⊓ ker g = ⊥)
    (P : Ideal R) [P.IsPrime] {z w : X.pt (Localization.AtPrime P)}
    (hz : Glue f x g y (algebraMap _ _) z)
    (hw : Glue f x g y (algebraMap _ _) w) : z = w := by
  obtain ⟨i,hi⟩ := factors_left hf (algebraMap R (Localization.AtPrime P))
  obtain ⟨j,hj⟩ := factors_left hg (algebraMap R (Localization.AtPrime P))
  refine ext_local ?_
    (((agree_quot hf hi).mp hz.1).trans ((agree_quot hf hi).mp hw.1).symm)
    (((agree_quot hg hj).mp hz.2).trans ((agree_quot hg hj).mp hw.2).symm)
  rw [← IsLocalization.map_inf P.primeCompl, h, Ideal.map_bot]

def supportOfLocal [IsLocalRing T] (r : R →+* T) : PrimeSpectrum R :=
  ⟨Ideal.comap r (IsLocalRing.maximalIdeal T), inferInstance⟩

lemma factors_support [IsLocalRing T] (r : R →+* T) :
    ∃ f : Localization.AtPrime (supportOfLocal r).asIdeal →+* T,
      f.comp (algebraMap R _) = r :=
  have h (a : (supportOfLocal r).asIdeal.primeCompl) : IsUnit (r a) :=
    not_not.mp a.2
  ⟨IsLocalization.lift h, RingHom.ext fun _ => by rw [comp_apply,IsLocalization.lift_eq]⟩

lemma ext (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ker f ⊓ ker g = ⊥)
    {z w : X.pt R} (hA : z.map f = w.map f) (hB : z.map g = w.map g) :
    z = w := by
  have hz : Glue f (w.map f) g (w.map g) (.id R) z :=
    ⟨agree_id_iff.mpr hA,agree_id_iff.mpr hB⟩
  have hw : Glue f (w.map f) g (w.map g) (.id R) w :=
    ⟨agree_id_iff.mpr rfl,agree_id_iff.mpr rfl⟩
  apply pt.ext_local
  intro S _ _ r
  obtain ⟨i,hi⟩ := factors_support r
  rw [← hi, ← pt.map_map, ← pt.map_map,
    Glue.unique_atPrime hf hg h _ (hz.map _ (comp_id _)) (hw.map _ (comp_id _))]

end AlgebraicGeometry.Scheme.Milnor
