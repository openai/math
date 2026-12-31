module

public import OAI.NumberTheory.Langlands.AG.Orbit.Detect
public import OAI.NumberTheory.Langlands.AG.Orbit.Root
public import OAI.NumberTheory.Langlands.AG.Orbit.Probe.Cech

/-!
# Calibration criterion
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Langlands

open Space

variable (k : Type) [Field k]
variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k]
variable [BMLaws (Space k)] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable [CycleAPI k] [FlatAPI k] [QPFlatAPI k] [SmoothModelAPI k] [ChargeAPI k]
variable [ChowModelAPI k] [TotalChowAPI k] [RegSmoothAPI k]
variable [ChartedAPI k] [TargetLocal (k := k) Affine]
variable [WK.StackAPI k] [WK.TowerAPI k] [WK.EGAPI k]

theorem calibration
    (net : ∀ {Y : Space k} {H : GD Y}, Charted Y → Charted H.arr → Flat H.src → H.GoodNet) :
    EOCalibrationAPI k := by
  constructor
  intro p _ _ _ B Y U G H π act s hs h qb qg shy hh fl M r n rank free _ f a u e thin span
  let := ZeroCast.charP k p
  let E : Probe G := ⟨_,_,act⟩
  let X : Nest G := ⟨_,_,_,a.trans act.map⟩
  let i : X ⟶ E.self := ⟨_,a,rfl,rfl⟩
  let Q := frame M n
  have fits : Fits i u s := ⟨e⟩
  have clear : Clear p X := ⟨shy.charted.isPerfect p,hh.isPerfect p⟩
  have := qb.charted.isPerfect p
  have := qg.charted.isPerfect p
  have x := abundant clear shy (net shy.charted hh fl)
  have := qb.qcSepScheme
  have smooth : Sleek Q.base := sleek (frame_bs n rank) qb
  have := smooth.smooth.1.scheme
  have refl := refracts n rank

  -- The ordinary probe detects operations, by smoothness with support section.
  have m : ((EQC.pull (X.cut (X.space.red u).ι).root).obj M).Spans n := span
  obtain ⟨leg⟩ := meet m
  have detect := senses p refl (fits.closed hs) leg

  -- Čech exactness, by EG ambient excision.
  obtain ⟨comp,_,_,amb,⟨j⟩⟩ := foundation x.live.reg fl rank.isBundle.isFinite thin m
  have rt := root_scheme p Q.space
  have x₁ := x.on Q smooth rt
  have x₂ := x₁.on Q smooth rt
  have x₃ := x₂.on Q smooth rt
  have cech := Q.exactK_of_local smooth.smooth.flat smooth.sep
    smooth.smooth.locallyFinitePresentation.locallyFiniteType
    amb x₁.live.reg x₂.live.reg x₃.live.reg j

  -- Pass to perfection and invoke the calibration argument.
  obtain ⟨V,_,_,_,r,d,eqv,one⟩ := free
  let P : Probe G := ⟨_,_,r⟩
  let b : P.self ⟶ Q.self := ⟨_,eqv.map,rfl,rfl⟩
  have db : Displays p b.obj := display d
  have pv : IsPerfect p V := db.src
  have pc : Clear p P.self := ⟨pv,r.cart.sq.isPerfect p⟩
  have two := free_on p db refl pc one
  exact Probe.calibrate E P hs (h P.self.root one) (h (P.on P.self).root two) fits
    (P.exactK_perfection Q b db clear x₁.ready x₂.ready comp cech)
    (senses_perfection p db clear detect)

end Orbit
end OAI.NumberTheory.Langlands.AG
