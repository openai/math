module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.RealSquare
import OAI.NumberTheory.Langlands.LocalWeil.Presentation

/-!
# Real presentation from a complex one
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [HasPicard K] [Singles K] [PicardLaws K] [SingledKernel K] [LocalLaws K]
  [GlobalWeilLaws] [WeilLocalization] [HasWeilMap K] [SmallSingles K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : InfinitePlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

open Langlands.LocalWeil

/-- Construct the other sheet. We know squares there; applying that
information to j and z·j gives the required conjugation relation. -/
lemma real_chart (rv : absDegree v.Comp = 1) (cw : absDegree w.Comp = 2)
    (deg : b.a.f.base.degree = 2) (Y : Chart Q) :
    ∃ X : Chart P, Along b X Y := by
  let twist : ℂˣ →ₜ* ℂˣ := ⟨b.g.archTwistUnits,b.g.continuous_archTwistUnits b.continuous⟩
  let s := (ofComplex w.Comp).comp twist
  have es (z) : LocalWeil.map b.g b.continuous (s z) = ofComplex v.Comp z := by
    change LocalWeil.map b.g b.continuous (ofComplex _ (b.g.archTwistUnits z)) = _
    rw [map_ofComplex,b.g.archTwistUnits_involutive b.continuous]
  have onto : Surjective s :=
    (surjective_ofComplex cw).comp (b.g.archTwistUnits_involutive b.continuous).surjective
  let f := b.map.comp (Y.ρ.comp s)
  have ef (z) : f z = b.map (Y.ρ (s z)) := rfl
  have gf (z) : P.toGal (f z) = 1 := (plus_range b cw _).mp ⟨_,rfl⟩
  have tm (d) : P.time (b.map d) = Q.time d := by simp [Prolong.time_apply]
  have tf (z) : P.time (f z) = ntime _ (ofComplex v.Comp z) := by
    rw [ef,tm,Y.time, ← es,ntime_map]


  obtain ⟨k,gk,tk⟩ := P.exists_toGal_time_inf (AbsGal.archConj v.Comp) 1
  have ne := AbsGal.archConj_ne_one rv
  have sk : k^2 = f (-1) :=
    (minus_square b rv cw deg Y k (j _) (by rw [gk,toGalois_j])
      (by rw [tk,ntime_j]) (gk.symm ▸ ne) (s (-1)) (by rw [es,j_sq rv])).symm
  have cf (z) : k * f z = f (star z) * k := by
    have h : f (z * (star z * (-1))) = (f z * k)^2 :=
      minus_square b rv cw deg Y _ (ofComplex _ z * j _)
        (by rw [map_mul,map_mul,gf,gk,toGalois_ofComplex,toGalois_j])
        (by rw [map_mul,map_mul,tf,tk,ntime_j])
        (by rwa [map_mul,gf,gk,one_mul]) (s (z * (star z * (-1)))) (by
          rw [es,map_mul,map_mul, sq,mul_assoc,← mul_assoc (j _),j_mul_ofComplex rv,
              mul_assoc _ (j _),← sq,j_sq rv])
    rw [map_mul,map_mul, ← sk,sq,sq,mul_assoc (f z),mul_right_inj,
      ← mul_assoc, ← mul_assoc k,mul_left_inj] at h
    exact h.symm

  obtain ⟨ρ,hρ,hj⟩ := exists_archLift v.Comp f.toMonoidHom k
    (fun _ => sk) (fun _ => cf) (by omega)
  change ∀ z, _ = f z at hρ
  have cont : Continuous ρ := by
    rw [continuous_arch_iff]
    simp_rw [hρ]
    exact map_continuous _
  have gal (x) : P.toGal (ρ x) = toGalois _ x := by
    induction x using arch_cases <;> simp [hρ,hj,gf,gk,toGalois_ofComplex,toGalois_j]
  have time (x) : P.time (ρ x) = ntime _ x := by
    induction x using arch_cases <;> simp [hρ,hj,tf,tk]
  have picard (x) : target P (ρ x) = classArith _ x := by
    apply IdeleClass.single_injective
    rw [single_target]
    exact real_pic P rv _ _ (gal x) (time x)
  have along (x) : b.map (Y.ρ x) = ρ (LocalWeil.map b.g b.continuous x) := by
    obtain ⟨z,rfl⟩ := onto x
    rw [es,hρ,ef]

  refine ⟨⟨⟨ρ,cont⟩,⟨?_,?_⟩,gal,time,picard⟩,along⟩
  · apply (injective_iff_map_eq_one ρ).mpr
    intro x h
    have : toGalois _ x = 1 := by rw [← gal,h,map_one]
    obtain ⟨z,rfl⟩ := (toGalois_eq_one_iff_arch _ _).mp this
    rw [← es,← along] at h
    have hz : s z = 1 := Y.bij.1 (b.map_injective (by rw [h,map_one,map_one]))
    rw [← es,hz,map_one]
  · intro d
    have plus (d) (h : P.toGal d = 1) : d ∈ range ρ := by
      obtain ⟨e,rfl⟩ := (plus_range b cw _).mpr h
      obtain ⟨x,rfl⟩ := Y.bij.2 e
      exact ⟨_,(along x).symm⟩
    change d ∈ range ρ
    rcases AbsGal.eq_one_or_archConj (P.toGal d) with h|h
    · exact plus _ h
    obtain ⟨x,hx⟩ := plus (d / k) (by rw [map_div,h,gk,div_self'])
    exact ⟨x * j _, by rw [map_mul,hx,hj,div_mul_cancel]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
