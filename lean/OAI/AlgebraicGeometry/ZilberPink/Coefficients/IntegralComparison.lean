module

import all OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Global
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Global
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# Integral comparison for a calibrated family
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open _root_.AlgebraicGeometry Cell GeometricFamilies GradedPolarizationLaws Module OAI.NumberTheory.Transcendence.IteratedPeriods

variable {H : Hall}
  {ι : Type} {B : RationalPrincipalOpen ι} {n : Type} [DecidableEq n] [Fintype n]

omit [DecidableEq n] [Fintype n] in
 private lemma transportIntegral {M N V W : Type*}
     [AddCommGroup M] [AddCommGroup N] [AddCommGroup V] [AddCommGroup W]
     [Module ℤ M] [Module ℤ N] [Module ℤ V] [Module ℤ W] [Module ℚ V] [Module ℚ W]
     {f : M →ₗ[ℤ] V} {g : N →ₗ[ℤ] W} {b : Basis n ℚ V} {c : Basis n ℚ W}
     (h : IntegralBasis f b) (u : M → N) (v : V →ₗ[ℤ] W)
     (e : ∀ x, g (u x) = v (f x)) (hu : Function.Surjective u)
     (hc : ∀ i, c i = v (b i)) : IntegralBasis g c := by
   unfold OAI.NumberTheory.Transcendence.IntegralBasis RespectsLattice at h ⊢
   rw [show ⇑c = v ∘ b from funext hc, Set.range_comp, ← Submodule.map_span, h]
   ext w
   constructor
   · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
     exact ⟨u x, e x⟩
   · rintro ⟨y, rfl⟩
     obtain ⟨x, rfl⟩ := hu y
     exact ⟨f x, ⟨x, rfl⟩, (e x).symm⟩

 lemma marked [BettiMarkingLaws]
    (X : CohomologyFamily B) (cal : CalibratedFamily X) (e : X.Frame n) {d : B.R →+* H.A}
    {Y : Cell (SchFT H.A)} {f : Along Y X.cell (Sp.map d)} (hf : f.IsCart)
    (h : Compatible Y) :
    ∃ (b : X.Sheet n (spot d)) (m : Marking H n Y X.d), m.Lattice ∧
      ∀ s j, f.pullB ℚ X.d (spot_eq d s) (b.b s j) = m.b s j := by
  obtain ⟨z,hz⟩ := (cal.well n).exists_integral e (spot d H.zero)
  obtain ⟨b,hb⟩ := X.exists_sheet (spot d) H.zero z
  obtain ⟨m,hm,-⟩ := BettiMarkingLaws.marking (BettiMarkingLaws.solid h) H.zero
    (z.map (hf.pullBEquiv ℚ X.d (spot_eq d H.zero)))
  refine ⟨b,m,?_,fun s j => ?_⟩
  · apply BettiMarkingLaws.integral_basis (BettiMarkingLaws.solid h) m H.zero
    rw [hm]
    let : Algebra ℤ ℤ := Algebra.id ℤ
    refine transportIntegral hz (f.pullB ℤ X.d (spot_eq d H.zero))
      ((f.pullB ℚ X.d (spot_eq d H.zero)).restrictScalars ℤ) ?_ ?_ ?_
    · exact f.postS_pullB X.d (spot_eq d H.zero) (algebraMap ℤ ℚ).toAddMonoidHom
    · exact (hf.bijective_pullB ℤ _ _).surjective
    · intro; rw [Basis.map_apply]; rfl
  · let u := PathConnectedSpace.somePath H.zero s
    rw [← b.travels ⟦u⟧, hb, CohomologyFamily.transportFrame_apply,
      ← BettiMarkingLaws.move (BettiMarkingLaws.solid h) m ⟦u⟧, hm, Basis.map_apply]
    exact f.pullB_trPath ℚ _ (BettiMarkingLaws.solid h) X.stiff
      (u.map (H.seat.comp H.loc).continuous) (u.map (spot d).continuous)
      (fun t => spot_eq d (u t)) (spot_eq d H.zero) (spot_eq d s) _

variable [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation] [Frames.PeriodBC] [HBFinite]

lemma panelBC
    (X : CohomologyFamily B) (cal : CalibratedFamily X) (e : X.Frame n)
    {d : B.R →+* H.A} {Y : Cell (SchFT H.A)}
    {f : Along Y X.cell (Sp.map d)} (hf : f.IsCart) :
    ∃ (Q : Panel 2 H n) (b : X.Sheet n (spot d)),
      Q.Sound ∧ (Q.Integral ∧ Q.BettiIntegral) ∧ ∀ s, (Q.P s)⁻¹ = X.comparison e (b.b s) := by
  have h := (GradedPolarizationLaws.compact X.cell X.good.smooth X.good.projective).pull hf
  obtain ⟨b,m,lat,hm⟩ := marked X cal e hf h
  obtain ⟨e',he⟩ := cal.frame e f hf (by simp)
  obtain ⟨Q,hQ,-⟩ := MarkedGeneratorLaws.panel 2 h m e'
  refine ⟨Q,b,GriffithsVariation.sound h hQ, BettiMarkingLaws.integral hQ.toDefinesArithmeticTransport lat,fun s => ?_⟩
  let g := Sp.map (H.eval s)
  have hg := Y.isCart_bc g
  have eg : g.pt (Sp.pt (.id ℂ)) = H.seat (H.loc s) := Geo.hol_pt_comp rfl
  obtain ⟨r,hb,hd,eq⟩ := FitsPeriod.exists_frames (hQ.period s) hg eg
  rw [eq, inv_inv]
  change (r.arch ⊤).P = (X.realization e (b.b s)).P
  refine congrArg Groups.RSys.P <| (cal.well _).arch (hg.comp' hf _ (Sp.map_comp ..).symm)
    (x := spot d s) (h := (B.evaluate_ofHom ((H.eval s).comp d)).symm) ⟨fun j => ?_, fun j => ?_⟩
  · rw [← hd, he, Along.pullN_comp']
  · rw [← hb, Along.pullB_comp' _ _ eg (spot_eq d s), hm]

public lemma panel
    (X : CohomologyFamily B) (cal : CalibratedFamily X) (e : X.Frame n) (d : B.R →+* H.A) :
    ∃ (Q : Panel 2 H n) (u : C(H.Mark, B.domain)) (b : X.Sheet n u),
      (∀ s i, (u s).val i = H.eval s (d (B.coordinate i))) ∧
      Q.Sound ∧ (Q.Integral ∧ Q.BettiIntegral) ∧ ∀ s, (Q.P s)⁻¹ = X.comparison e (b.b s) := by
  obtain ⟨Q,b,h⟩ := panelBC X cal e (X.cell.isCart_bc (Sp.map d))
  exact ⟨Q,_,b,fun _ _ => rfl, h⟩

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
