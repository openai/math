module
public import OAI.NumberTheory.EllipticRank.Oscillator.Joggle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Params Chassis Sheets Plates Trial Factory
set_option synthInstance.maxSize 4096

variable (z : Station) {p : HPrime}

theorem sec_onMiddle {x} (h : z.Has p) (U : (z.V x).Sub) :
    (z.sec x).red p U = z.onMiddle p U := by
  rw [sec_red,onMiddle,onDouble,← z.secBack_red h]
  have e (V : (z.V₂ x p).Sub) : (z.V₂ x p).hull V.zone = V := by
    apply Sub.zone_injective
    simp only [hull,inf_eq_left.mpr V.hi,sup_eq_left.mpr V.lo]
  rw [e]

theorem fine_paint {U} (u : z.FineCut U) {s} (l : z.Live s) (h : z.Has p)
    {x} (a : z.Wide x) :
    z.paint s p .canon (z.restrict U s.mu) =
      (z.ey s p x).image (z.onMiddle p (z.restrict U x)) := by
  symm
  apply Sub.eq_of_le_of_dim_ge
  · rw [← z.sec_onMiddle h]
    exact (z.slot_spec_ev l h a.width 0).red_maps (u.ev l a.width)
  · rw [u.ey_image_dim l h a,paint,(z.home ..).dim_red h,u.dim_restrict l.mu]

variable {S T : Slot} (h : p ∈ z.hits S T)

/-- Restrictions of the same fine cut agree at a hit. -/
theorem fine_hit {U} (u : z.FineCut U) :
    z.poolLowCut h (z.restrict U S.mu) = z.poolHighCut h (z.restrict U T.mu) := by
  have a : z.Wide z.floorWide := by trop
  have g := z.hits_has h
  have l := z.hits_low h
  have r := z.hits_high h
  rw [poolLowCut_eq,poolHighCut_eq,lensLowAt,lensHighAt,
    z.fine_paint u l g a,z.fine_paint u r g a,← Hom.image_comp,← Hom.image_comp,
    lensLow,lensHigh,z.lensOn_ey (z.hits_pairing h) l (HitSide.lo.low_sub ..).le r
      (HitSide.lo.high_sub ..).le a.width]

theorem prism_pair (s : S.Good z.u) (t : T.Good z.u) :
    ∃ q, z.LightPipe s (z.hits_has h) (z.lensLow .lo S T p) q ∧
      z.LightPipe t (z.hits_has h) (z.lensHigh .lo S T p) q := by
  have l := z.hits_low h
  have r := z.hits_high h
  have g := z.hits_pairing h
  have e := (HitSide.lo.low_sub S T p).le
  have d := (HitSide.lo.high_sub S T p).le
  have w := fun {A} (j : z.OK A) =>
    let a := z.okLocal_vertical.mpr (j.integralAt p)
    let b := z.coherent_vertical p A
    z.beam_commOn g l e r d a a b b (by standardize; exact fun _ _ => rfl)
  exact ⟨fun A => z.beam _ _ p (z.vertical p A) (z.vertical p A),
    ⟨z.loOn_surj g l e,fun j => (w j).1⟩,⟨z.hiOn_surj g r d,fun j => (w j).2⟩⟩

end OAI.NumberTheory.RankCircuits.Square.Station
