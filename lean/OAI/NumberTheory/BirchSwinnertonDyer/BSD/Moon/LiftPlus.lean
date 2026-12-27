module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Plus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusLift

/-!
# Lifts and the absolute integral closure
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
open AlgebraicGeometry CategoryTheory IsLocalRing
open BSDSpec.Moon

variable {R K L : Type} [CommRing R] [Field K] [Field L] [Algebra R K]

private theorem through_plus {T F : Type} [CommRing T] [IsIntegrallyClosed T] [Field F]
    [Algebra T F] [IsFractionRing T F]
    (r : R →+* T) (ι : AlgebraicClosure K →+* F)
    (e : (algebraMap T F).comp r = ι.comp (algebraMap R _)) :
    ∃ v : Plus R K →+* T, v.comp (algebraMap R _) = r ∧
      ∀ a, algebraMap T F (v a) = ι a.val := by
  have hi := IsFractionRing.injective T F
  have h (a : Plus R K) : IsIntegral T (ι a.val) :=
    IsIntegral.map_of_comp_eq r ι e a.property
  obtain ⟨v, hv⟩ := through_ring (ι.comp (algebraMap (Plus R K) _)) _ hi fun a =>
    (isIntegrallyClosed_iff F).mp ‹_› (h a)
  exact ⟨v, RingHom.ext fun a => hi ((DFunLike.congr_fun hv _).trans
    (DFunLike.congr_fun e a).symm), DFunLike.congr_fun hv⟩

local notation:max "sm" f:max => Spec.map (CommRingCat.ofHom f)

theorem plus_of_lift [IsAlgClosed L] (x : R →+* L) (q : ℕ)
    (σ : Gal(AlgebraicClosure K/K))
    (h : Lift (sm (algebraMap R K)) (sm x (closedPoint L)) q σ) :
    ∃ u : Plus R K →+* L, u.comp (algebraMap R _) = x ∧
      ∀ a, u (Plus.act R σ a) ^ q = u a := by
  obtain ⟨T, F, _, _, _, _, _, _, _, j, ι, s, t, g, c, tσ, ts, res⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r : R →+* T, sm r = j :=
    ⟨(Spec.preimage j).hom, Spec.map_preimage _⟩
  rw [← Spec.map_comp, ← Spec.map_comp] at g
  have e := congrArg CommRingCat.Hom.hom (Spec.map_injective g)
  obtain ⟨v, over, ev⟩ := through_plus r ι e
  have aa (a : Plus R K) : v (Plus.act R σ a) = s (v a) := by
    apply IsFractionRing.injective T F
    rw [← ts, ev, ev, tσ]
    rfl
  let w := (residue T).comp v
  have hw : (RingHom.ker w).comap (algebraMap R _) ≤ RingHom.ker x := by
    intro b hb
    have : b ∈ (sm r (closedPoint T)).asIdeal := by
      change residue T (v (algebraMap R _ b)) = 0 at hb
      rw [← RingHom.comp_apply v, over, residue_eq_zero_iff] at hb
      exact hb
    rw [c] at this
    change ¬ IsUnit (x b) at this
    simpa [isUnit_iff_ne_zero] using this
  obtain ⟨u, wu, over⟩ := lift_ac_over x _ hw
  refine ⟨u, over, fun a => ?_⟩
  rw [← map_pow, ← sub_eq_zero, ← map_sub]
  apply wu
  rw [RingHom.mem_ker, map_sub, map_pow, RingHom.comp_apply, aa, res]
  exact sub_self _

theorem lift_of_plus [IsFractionRing R K] (q : ℕ)
    (σ : Gal(AlgebraicClosure K/K)) (u : Plus R K →+* L)
    (h : ∀ a, u (Plus.act R σ a) ^ q = u a) :
    Lift (sm (algebraMap R K)) (sm (u.comp (algebraMap R _)) (closedPoint L)) q σ := by
  have qne : q ≠ 0 := by rintro rfl; simpa using h 0
  obtain ⟨s, hs⟩ := Hub.lift u ((Hub.i u).comp (Plus.act R σ)) fun a ha =>
    (Hub.isUnit u (Plus.act R σ a)).mpr fun e => ha (by rw [← h, e, zero_pow qne])
  let r := (Hub.i u).comp (algebraMap R _)
  let t := σ.toRingEquiv.toRingHom
  let := (Plus.gen u).toAlgebra
  have := Plus.gen_fraction u
  refine ⟨Hub u, AlgebraicClosure K, _, inferInstance, inferInstance, Plus.hub_closed u, _, _,
    inferInstance, sm r, .id _, s, t, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun b => DFunLike.congr_fun (Plus.gen_i u) _)
  · apply PrimeSpectrum.ext
    ext b
    change (¬ IsUnit (Hub.i u (algebraMap R _ b))) ↔ ¬ IsUnit (u (algebraMap R _ b))
    rw [Hub.isUnit, isUnit_iff_ne_zero]
  · suffices t.comp (Plus.gen u) = (Plus.gen u).comp s from DFunLike.congr_fun this
    apply Hub.ext u
    rw [RingHom.comp_assoc, Plus.gen_i, RingHom.comp_assoc, hs, ← RingHom.comp_assoc, Plus.gen_i]
    rfl
  · intro a
    let w := Hub.out u
    have ha : w (s a) ^ q = w a := by
      have hi b : w (Hub.i u b) = u b := DFunLike.congr_fun (Hub.out_i u) b
      have hi' b : w (s (Hub.i u b)) ^ q = u b := by
        rw [← RingHom.comp_apply s, hs, RingHom.comp_apply, hi, h]
      obtain ⟨⟨b, c⟩, e⟩ := IsLocalization.surj (hubIdeal u).primeCompl a
      change a * Hub.i u c = Hub.i u b at e
      apply mul_right_cancel₀ (show u c ≠ 0 from c.property)
      calc
        _ = u b := by rw [← hi' c, ← mul_pow, ← map_mul, ← map_mul, e, hi']
        _ = _ := by rw [← hi, ← hi, ← map_mul, e]
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact fun hu => (hu.map w).ne_zero (by rw [map_sub, map_pow, ha, sub_self])

theorem lift_iff_plus [IsFractionRing R K] [IsAlgClosed L] (x : R →+* L) (q : ℕ)
    (σ : Gal(AlgebraicClosure K/K)) :
    Lift (sm (algebraMap R K)) (sm x (closedPoint L)) q σ ↔
      ∃ u : Plus R K →+* L, u.comp (algebraMap R _) = x ∧
        ∀ a, u (Plus.act R σ a) ^ q = u a := by
  refine ⟨plus_of_lift x q σ, ?_⟩
  rintro ⟨u, rfl, h⟩
  exact lift_of_plus q σ u h

theorem lift_iff_plus_ac [IsFractionRing R K] (x : R →+* L) (q : ℕ)
    (σ : Gal(AlgebraicClosure K/K)) :
    Lift (sm (algebraMap R K)) (sm x (closedPoint L)) q σ ↔
      ∃ u : Plus R K →+* AlgebraicClosure L,
        u.comp (algebraMap R _) = (algebraMap L _).comp x ∧
        ∀ a, u (Plus.act R σ a) ^ q = u a := by
  have : sm ((algebraMap L (AlgebraicClosure L)).comp x) =
      sm (algebraMap L (AlgebraicClosure L)) ≫ sm x := by rw [← Spec.map_comp]; rfl
  rw [← lift_iff_plus, this, Scheme.Hom.comp_apply,
    Subsingleton.elim (sm (algebraMap L (AlgebraicClosure L)) (closedPoint _)) (closedPoint L)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
