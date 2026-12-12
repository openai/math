module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.InertiaCriterion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic
public import Mathlib.RingTheory.AdjoinRoot
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
Affine smooth coordinate; adjoining roots. Following RingBasic etc.,
including coordinate lifting and standard AdjoinRoot patterns.
Dense samples argument adapting MarkedSystems.Puiseux.MildProof.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Tangent
open RingHom Polynomial

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

def axis [Algebra ℚ A] (t : A) : ℚ[X] →+* A :=
  eval₂RingHom (algebraMap ℚ _) t

lemma axis_X [Algebra ℚ A] (t : A) : axis t X = t := by simp [axis]

lemma axis_ext {f g : ℚ[X] →+* A} (h : f X = g X) : f = g :=
  ringHom_ext (RingHom.congr_fun
    (Subsingleton.elim (f.comp Polynomial.C) (g.comp Polynomial.C))) h

abbrev Clear [Algebra ℚ A] (t : A) := (axis t).Smooth

namespace Clear

variable [Algebra ℚ A] {t : A}

lemma smooth (h : Clear t) : Algebra.Smooth ℚ A := by
  rw [← smooth_algebraMap,
    Subsingleton.elim (algebraMap ℚ A) ((axis t).comp (algebraMap ℚ ℚ[X]))]
  exact .comp (smooth_algebraMap.mpr (.mk)) h

lemma lift (h : Clear t) [Algebra ℚ B] {p : B →+* C}
    (surj : Function.Surjective p) (sq : ker p ^ 2 = ⊥)
    (f : A →+* C) (u : B) (hu : p u = f t) :
    ∃ g : A →+* B, p.comp g = f ∧ g t = u := by
  obtain ⟨g,hg,e⟩ := h.formallySmooth.lift surj ⟨2,sq⟩ (a := f) (r := axis u)
    (axis_ext (by simpa only [comp_apply,axis_X]))
  exact ⟨g,hg, by simpa only [comp_apply,axis_X] using RingHom.congr_fun e X⟩

local notation "J" => (Ideal.span (Singleton.singleton t))
local notation "D" => (A ⧸ J)

lemma divisor (h : Clear t) : Algebra.Smooth ℚ D := by
  have := h.smooth
  have := Algebra.FinitePresentation.of_finiteType (R := ℚ) (A := D) |>.mp inferInstance
  suffices (algebraMap ℚ D).FormallySmooth by
    have := formallySmooth_algebraMap.mp this
    exact .mk
  refine .of_lift ?_
  intro S _ p surj sq r _
  let := r.toAlgebra
  obtain ⟨g,hg,e⟩ := h.lift surj sq (Ideal.Quotient.mk J) 0 (by simp)
  refine ⟨Ideal.Quotient.lift J g ?_, ?_, Subsingleton.elim ..⟩
  · intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [e]
  · ext a
    exact RingHom.congr_fun hg _

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems in
lemma dense (h : Clear t) : ∃ ι : Type, Finite ι ∧ ∃ x : ι → A →+* ℂ,
    (∀ i, x i t = 0) ∧ ∀ a, (∀ i, x i a = 0) → t ∣ a := by
  have := h.divisor
  have := Algebra.FiniteType.isNoetherianRing ℚ D
  choose x hx using fun p : minimalPrimes D => Puiseux.Tab.generic p.1 p.2
  refine ⟨_, (minimalPrimes.finite_of_isNoetherianRing D).to_subtype,
    fun p => (x p).comp (Ideal.Quotient.mk J), fun p => by simp, ?_⟩
  intro a ha
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have : IsReduced D := isReduced_of_smooth ℚ D
  apply IsNilpotent.eq_zero
  change _ ∈ (⊥ : Ideal D).radical
  rw [← Ideal.sInf_minimalPrimes]
  refine Ideal.mem_sInf.mpr fun p hp => ?_
  rw [show p = _ from (hx ⟨p,hp⟩).symm]
  exact ha ⟨p,hp⟩

end Clear

variable (t : A) (e : ℕ+)

abbrev Root := AdjoinRoot (X ^ (e:ℕ) - Polynomial.C t)

namespace Root

abbrev base : A →+* Root t e := algebraMap _ _
def u : Root t e := AdjoinRoot.root _

lemma pow : u t e ^ (e:ℕ) = base t e t := by
  have := AdjoinRoot.eval₂_root (X ^ (e:ℕ) - Polynomial.C t)
  simpa [sub_eq_zero] using! this

def lift (f : A →+* B) (v : B) (h : v ^ (e:ℕ) = f t) : Root t e →+* B :=
  AdjoinRoot.lift f v (by simp [h])

lemma lift_u (f : A →+* B) (v : B) h : lift t e f v h (u t e) = v :=
  AdjoinRoot.lift_root _

lemma lift_base (f : A →+* B) (v : B) h (a) : lift t e f v h (base t e a) = f a :=
  AdjoinRoot.lift_of ..

variable {t e} in
lemma ext {f g : Root t e →+* B} (b : ∀ a, f (base t e a) = g (base t e a))
    (v : f (u t e) = g (u t e)) : f = g :=
  AdjoinRoot.ringHom_ext (RingHom.ext b) v

lemma monic : Monic (X ^ (e:ℕ) - Polynomial.C t) :=
  monic_X_pow_sub_C _ e.pos.ne'

lemma finite : Module.Finite A (Root t e) :=
  (monic t e).finite_adjoinRoot

lemma clear [Algebra ℚ A] (h : Clear t) : Clear (u t e) := by
  have := h.smooth
  have := finite t e
  let := (axis (u t e)).toAlgebra
  change Algebra.Smooth ℚ[X] (Root t e)
  constructor
  · change (axis (u t e)).FormallySmooth
    refine .of_lift ?_
    intro S _ p surj sq r hr
    let := (r.comp Polynomial.C).toAlgebra
    have hv : p (r X) = u t e := (RingHom.congr_fun hr X).trans (axis_X _)
    obtain ⟨g,hg,eq⟩ := h.lift surj sq (base t e) (r X ^ (e:ℕ)) (by rw [map_pow,hv,pow])
    refine ⟨lift t e g (r X) eq.symm, Root.ext ?_ ?_, axis_ext ?_⟩
    · intro a
      rw [comp_apply,lift_base]
      exact RingHom.congr_fun hg _
    · rw [comp_apply,lift_u,hv,id_apply]
    · rw [comp_apply,axis_X,lift_u]
  · have := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := ℚ[X]) (A := Root t e)
      (Subsingleton.elim ..)
    have := Algebra.FiniteType.trans (R := ℚ) (S := A) (A := Root t e)
    apply Algebra.FinitePresentation.of_finiteType.mp
    exact Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _

lemma dense {ι : Type} (x : ι → Root t e →+* ℂ) (hx : ∀ i, x i (u t e) = 0)
    (h : ∀ a, (∀ i, x i (base t e a) = 0) → t ∣ a)
    (b : Root t e) (hb : ∀ i, x i b = 0) : u t e ∣ b := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective b
  rw [← modByMonic_add_div p X, modByMonic_X, map_add, map_mul] at hb ⊢
  change u t e ∣ base t e _ + u t e * _
  refine dvd_add ?_ (dvd_mul_right ..)
  have ha : t ∣ p.eval 0 := h _ (fun i => by
    have g := hb i
    change x i (base t e _ + u t e * _) = _ at g
    rwa [map_add,map_mul,hx,zero_mul,add_zero] at g)
  refine dvd_trans ?_ (map_dvd (base t e) ha)
  rw [← pow]
  exact dvd_pow_self _ e.pos.ne'

end Root
end OAI.AlgebraicGeometry.ZilberPink.Tangent
