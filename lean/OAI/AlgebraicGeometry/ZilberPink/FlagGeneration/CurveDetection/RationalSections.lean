module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Localization
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Cuts and sections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {E : IntermediateField ℚ ℂ} {ι κ : Type}

lemma exists_rat (P : Plain E ι) :
    ∃ x : ι → ℚ, (fun i => (x i : ℂ)) ∈ P.good := by
  by_contra h
  apply P.ne
  let f := algebraMap ℚ E
  refine MvPolynomial.funext_set (fun _ => Set.range f)
    (fun _ => Set.infinite_range_of_injective f.injective) (fun x hx => ?_)
  rw [map_zero]
  by_contra hz
  choose y hy using (show ∀ i, ∃ r, f r = x i from fun i => hx i (Set.mem_univ _))
  apply h
  refine ⟨y,?_⟩
  have : (fun i => (y i : ℂ)) = (algebraMap E ℂ) ∘ x :=
    funext fun i => by rw [Function.comp_apply,← hy]; exact (cast_q _ _).symm
  change MvPolynomial.aeval _ _ ≠ 0
  rw [this,MvPolynomial.aeval_def, ← MvPolynomial.eval₂_comp]
  exact (map_ne_zero _).mpr hz

variable [FiniteDimensional ℚ E] [Finite ι] [Finite κ]
  {P : Plain E ι} {Q : Plain E κ}

lemma exists_rat_pt (P : Plain E ι) :
    ∃ (s : P.H.Pt) (x : ι → ℚ), P.coord s = fun i => (x i : ℂ) := by
  obtain ⟨x,h⟩ := exists_rat P
  exact ⟨_,x,P.coord_point _ h⟩

lemma section_open (f : Hom P.H Q.H) {g : κ → ι} (hg : Function.Injective g)
    (e : ∀ i, f.ψ (Q.X i) = P.X (g i))
    {d : P.A} (h : d ≠ 0) :
    ∃ p : MvPolynomial κ E, p ≠ 0 ∧
      ∀ (S : Hall) (k : Hom S Q.H), IsUnit (k.ψ (Q.alg p)) →
        ∃ j : Hom S P.H, f.comp j = k ∧ IsUnit (j.ψ d) := by
  classical
  obtain ⟨R,a,u⟩ := Plain.exists_unit h
  obtain ⟨x,hx⟩ := R.exists_field
  let v : ι → MvPolynomial κ E :=
    Function.extend g MvPolynomial.X (MvPolynomial.C ∘ x)
  let p := MvPolynomial.aeval v R.poly
  have vg i : v (g i) = MvPolynomial.X i := hg.extend_apply ..
  refine ⟨p, ?_, fun S k hk => ?_⟩
  · let y := algebraMap E ℂ ∘ x
    have eq : (fun i => MvPolynomial.aeval (y ∘ g) (v i)) = y := by
      funext i
      by_cases hi : ∃ j, g j = i
      · obtain ⟨j,rfl⟩ := hi
        rw [vg,MvPolynomial.aeval_X]; rfl
      · dsimp only [v,Function.extend]
        rw [dite_eq_right hi,Function.comp_apply,MvPolynomial.aeval_C]
        rfl
    have : MvPolynomial.aeval (y ∘ g) p ≠ 0 := by
      unfold p; rw [MvPolynomial.comp_aeval_apply,eq]; exact hx
    intro z
    exact this (by rw [z,map_zero])
  · let b i := k.ψ (Q.alg (v i))
    have defn : R.Defined S k.le b := by
      refine (R.defined_iff ..).mpr fun t => ?_
      have val r : MvPolynomial.aeval (Q.coord (k.pt t)) r = t (k.ψ (Q.alg r)) :=
        (Q.apply_alg (k.pt t) r).symm
      have w : MvPolynomial.aeval (Q.coord (k.pt t)) p ≠ 0 := by
        rw [val]; exact (hk.map t.toRingHom).ne_zero
      unfold p at w
      have eq : (fun i => MvPolynomial.aeval (Q.coord (k.pt t)) (v i)) = t ∘ b :=
        funext fun i => val _
      rw [MvPolynomial.comp_aeval_apply,eq] at w
      exact w
    refine ⟨a.incl.comp (R.liftHom S _ _ defn), Q.ext_hom S fun i => ?_, u.map (R.liftHom S _ _ defn).ψ⟩
    rw [Hom.comp_ψ,RingHom.comp_apply,e,Hom.comp_ψ,RingHom.comp_apply,a.incl_X,R.liftHom_X]
    dsimp only [b]
    rw [vg]; rfl

lemma strip_cut (B : P.Strip) {d : B.total.A} (h : d ≠ 0) :
    ∃ C : P.Strip, ∀ s z, C.Good s z ↔ ∃ hz, (B.make s z hz) d ≠ 0 := by
  let := B.ringMap.toAlgebra
  have : IsLocalization.Away B.poly B.total.A := B.loc
  obtain ⟨⟨p,r⟩,hr⟩ := IsLocalization.surj (Submonoid.powers B.poly) d
  have u : IsUnit (B.ringMap r) := IsLocalization.map_units B.total.A r
  change d * B.ringMap r = B.ringMap p at hr
  have pne : p ≠ 0 := fun e => mul_ne_zero h u.ne_zero (by rw [hr,e,map_zero])
  refine ⟨⟨_,mul_ne_zero B.ne pne⟩,fun s z => ?_⟩
  change ev s z (B.poly * p) ≠ 0 ↔ _
  rw [map_mul,mul_ne_zero_iff]
  change B.Good s z ∧ _ ↔ _
  by_cases hz : B.Good s z
  · let t := B.make s z hz
    have w := B.ringMap_apply (B.make s z hz) p
    rw [← hr,map_mul,B.make_base,B.make_z] at w
    change t d * _ = ev s z p at w
    rw [and_iff_right hz,← w,mul_ne_zero_iff,and_iff_left ((Plain.unit_hall _ _).mp u t)]
    exact ⟨fun g => ⟨hz,g⟩,fun ⟨_,g⟩ => g⟩
  · simp [hz]
