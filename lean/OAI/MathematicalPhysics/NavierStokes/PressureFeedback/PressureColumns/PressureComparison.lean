module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureColumns.Stages
import OAI.Analysis.AsymptoticField.Length
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Linger

/-!
# Pressure comparison with the smooth geometry
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureColumns

open Analysis.AsymptoticField Set Cadence PressureLaw LocalProgram
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-!
## Pressure layers in late labels

The vertical coordinate is untouched by the chart. The oscillatory
slice masks use exactly the same fast phases; each difference from
one has an inexpensive primitive.
-/

namespace Layers
open Metric WindingPlacement

variable [Scale] [p : Params]
wvariable LaunchLabels.Address HarmonicTransfer.FarApart GridOK

variable {f : 𝓡 → 𝓡} (v : Venue)

private lemma fee (x : AsymptoticVector3) :
    PositiveOrderJetBound ((cloudy v).thin x) cue x (closedBall 0 1) := by
  refine cue_jet ?_ _
  rintro d (⟨h, _⟩ | ⟨_, h⟩)
  · rw [show d 2 = 0 from h, mul_zero, norm_zero]
    exact zero_le_one
  rw [norm_mul]
  change ‖d‖ ≤ (cost 800.2)⁻¹ at h
  trop [h, GridOK.norm_kappa, norm_le_pi_norm d 2]

private lemma layer (h : VorticityClearance.Layer.Loop f) : Layer v (fun x => f (cue x)) := by
  have r := (h.reg.after cue_regular).mono (subset_univ v.b.Ω)
  refine ⟨.of_cjet rfl r (Real.exp_pos _).le
    (fun x _ _ => ((h.jet _).comp (fee v x)).mono (by trop)),
    r.sub (.const _), by trop, ?_⟩
  refine ⟨_, ((RegularOn.const kappa⁻¹).mul (h.reg'.after cue_regular)).mono (subset_univ _),
    fun x _ => by rw [norm_mul]; trop [(h.jet' (cue x)).norm, GridOK.norm_kappa],
    fun x _ d => ?_⟩
  rw [phased h.reg', h.primitive]
  rfl

end Layers

/-!
## Comparison calculus

Two interpolation rules, one on spacetime (horizontal derivatives)
and one in spatial displacement (label-difference prices).
Identification and comparison of the adjusted wave.
-/

section
open MovingDomain

variable [Scale]

lemma pairInterp {U D : Set AsymptoticVector3} {f : Map} {x y : AsymptoticVector3} {A B : ℝ}
    (op : IsOpen U) (thick : JetThick U D)
    (reg : RegularOn f U) (bill : ∀ a ∈ U, JetBound D f a A)
    (distance : ∀ a ∈ U, ∀ b ∈ U, a - b = x - y → ‖f a - f b‖ ≤ B)
    (hx : x ∈ U) (hy : y ∈ U) :
    ShiftPair f x y D B := by
  let S := (x + ·) ⁻¹' U ∩ (y + ·) ⁻¹' U
  have hm {z a} (h : a + z ∈ U) {v} (hv : v ∈ D) {c : 𝓡} (hc : ‖c‖ < 1) :
      a + (z + c • v) ∈ U := by
    rw [← add_assoc]
    exact thick _ h _ hv _ hc
  have st : JetThick S D := fun _ h _ hv _ hc => ⟨hm h.1 hv hc, hm h.2 hv hc⟩
  have hg : RegularOn (fun z => f (x + z) - f (y + z)) S :=
    (reg.comp ((RegularOn.const x).add .id) fun _ h => h.1).sub
      (reg.comp ((RegularOn.const y).add .id) fun _ h => h.2)
  have hop : IsOpen S := (op.preimage (continuous_const.add continuous_id)).inter
    (op.preimage (continuous_const.add continuous_id))
  have h0 : 0 ∈ S := ⟨show x + 0 ∈ U by rwa [add_zero], show y + 0 ∈ U by rwa [add_zero]⟩
  exact hg.interp hop Subset.rfl st.step
    (fun _ h => (jet_add (bill _ h.1)).sub (jet_add (bill _ h.2)))
    (fun _ h => distance _ h.1 _ h.2 (add_sub_add_right_eq_sub ..)) _ h0

lemma horizontalInterp
    {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {b : Board} {T : Set 𝓡} {D : Set AsymptoticVector3} {f : FieldOn E} {A B : ℝ}
    (hb : b.OK) (sub : T ⊆ b.U) (thick : JetThick b.Ω D) (hB : 0 ≤ B)
    (bill : Tab ((Drum.space T D ∅ 0).box b) f A)
    (bound : ∀ p ∈ b.slab T, ‖f p‖ ≤ B) :
    Tab ((Drum.space T D ∅ 0).box b) f B := by
  have hs := prod_mono sub (Subset.refl b.Ω)
  refine .of_cjet rfl bill.reg hB fun p hp ht => ?_
  have st : JetThick (b.slab T) (((Drum.space T D ∅ 0).box b).thin p) := by
    rintro x hx ⟨s, v⟩ (⟨rfl, hv⟩ | ⟨hs, _⟩) t h
    · refine ⟨?_, thick _ hx.2 _ hv _ h⟩
      change x.1 + t • (0 : 𝓡) ∈ T
      rw [smul_zero, add_zero]
      exact hx.1
    · exact hs.elim
  exact bill.reg.interp hb.isOpen hs st.step
    (fun _ h => bill.cjet (hs h) h.1) bound p ⟨ht, hp.2⟩

/-! ### Wave algebra -/

open Matrix

namespace Waves

def unit (x : AsymptoticVector3) := (clen x)⁻¹ • x

def belt (x : AsymptoticVector3) := vecMulVec (unit x) (unit x)

lemma belt_eq (x : AsymptoticVector3) :
    belt x = (x ⬝ᵥ x)⁻¹ • vecMulVec x x := by
  rw [belt, unit, smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq, inv_pow, sq_clen]

variable {Y : Path} {p : Event}

abbrev n (Y : Path) (p : Event) := Atlas.normal Y p

lemma cross (pos : 0 < (MovingDomain.frame Y p).det) :
    (scan Y).N p = (MovingDomain.frame Y p).det • n Y p := by
  have e : (MovingDomain.frame Y p).adjugate =
    (MovingDomain.frame Y p).det • (MovingDomain.frame Y p)⁻¹ := by
    rw [inv_def, Ring.inverse_eq_inv, smul_inv_smul₀ pos.ne']
  have h := adjugate_eq_cross (MovingDomain.frame Y p) 2
  rw [n, Atlas.normal, asymptoticUnitVec, mulVec_single_one]
  rw [e] at h
  exact h.symm

lemma direction (pos : 0 < (MovingDomain.frame Y p).det) :
    (scan Y).n p = unit (n Y p) := by
  rw [Stream.n, cross pos, clen_smul, abs_of_pos pos, _root_.mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ pos.ne', mul_one, unit]

lemma wave (Y : Path) (p : Event) :
    Atlas.wave Y p = -(skew Y p * belt (n Y p)) := by
  change vecMulVec ((n Y p ⬝ᵥ n Y p)⁻¹ • ((-skew Y p) *ᵥ n Y p)) (n Y p) = _
  rw [smul_vecMulVec, ← mul_vecMulVec, neg_mul, belt_eq, smul_neg, Matrix.mul_smul]

lemma adjusted (pos : 0 < (MovingDomain.frame Y p).det) :
    (scan Y).adjusted p = MovingDomain.strainY Y p + skew Y p * belt (n Y p) := by
  rw [Stream.adjusted, direction pos]
  rfl

lemma vacuum (pos : 0 < (MovingDomain.frame Y p).det) :
    Atlas.vacuum Y p = (scan Y).adjusted p := by
  rw [Atlas.vacuum, wave, sub_neg_eq_add, adjusted pos]
  rfl

end Waves

end

namespace Parallel

variable [Scale] [p : Params]
-- As in the rest of this directory, grouping lemmas at common levels
-- of wiring prerequisites for simplicity (not minimizing dependencies).

wvariable HarmonicTransfer.FarApart GridOK Calendar Routes
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂
  Plots YardLaws ReferenceMotion.Plate.Static Playbill.Premiered Geo.Final.Premium
  ReferenceMotion.Plate.Room VorticityClearance.Across
    Atlas.Premium Atlas.Poster WindingPlacement.ArcOK

variable {t : 𝓡} {x y v : AsymptoticVector3} {T : Set 𝓡} {P : ℝ}
variable {q : Event}

abbrev slab := wide ×ˢ ward

omit [ReferenceMotion.Plate.Static] [ReferenceMotion.Plate.Room]

omit [Encore] [GridOK] [Calendar] [Routes] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
    [YardLaws] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
    [Repinning.Base] [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
    [Playbill.GhostID] [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma slab_dom : slab ⊆ site.b.dom := prod_mono wide_high Subset.rfl

omit [Calendar] [HarmonicTransfer.Material.Farm] [Plots] [YardLaws] [ReferenceMotion.Plate]
    [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
    [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
    [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma evening (ht : t ∈ wide) : Atlas.Evening t :=
  have hi := wide_high ht
  have j := high_J hi
  ⟨j, (depth_d j).symm.trans_le ((depth_high hi).trans (by tfast))⟩

omit [Calendar] [Plots] [YardLaws] [ReferenceMotion.Plate]
    [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
    [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
    [Playbill.Premiered] [Geo.Final.Premium] [VorticityPreparation.LaunchDepth.Cabinet]
    [VorticityClearance.Across] [Atlas.Premium] [WindingPlacement.ArcOK] in
lemma atlas (hq : q ∈ slab) : Atlas.Compare shade sun q :=
  Shade.pair.compare (evening hq.1) (ward_field hq.2)

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
    [Cadence.Act] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
    [Depth₁] [WindingPlacement.Interlude] [Depth₂] [Plots] [ReferenceMotion.Plate]
    [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
    [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
    [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma thick : JetThick ward width := by
  intro x hx v hv c hc
  have fee : 1 ≤ primary ^ 4 := by tfast
  have h := width_large v hv c (hc.le.trans fee)
  exact YardLaws.add hx (h.1.trans (by tfast))

-- Leave room for Build.
abbrev gap := fine ^ 2
abbrev box := comparison.box site.b

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
    [Cadence.Act] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
    [Depth₁] [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.Material.Farm] [Plots]
    [YardLaws] [ReferenceMotion.Plate] [LaunchLabels.Address]
    [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
    [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
    [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma card_gap : Atlas.card ≤ gap := by tfast
omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
    [Cadence.Act] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
    [Depth₁] [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.Material.Farm] [Plots]
    [YardLaws] [ReferenceMotion.Plate] [LaunchLabels.Address]
    [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
    [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
    [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma gap_fine : gap ≤ fine := by tfast

omit [Encore] [GridOK] [Calendar] [Routes] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
    [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
    [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
    [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma bind {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : FieldOn E}
    (bill : Tab box f P)
    (bound : ∀ q ∈ slab, ‖f q‖ ≤ gap) : Tab box f gap :=
  horizontalInterp high_board wide_high thick (sq_nonneg _) bill bound

section

lemma same : Tab box (shade - sun) gap :=
  bind (Shade.check.position.sub Sun.check.position)
    fun _ hq => (atlas hq).close.trans card_gap

lemma col {i : Fin 3} (hi : i ≠ 2) :
    Tab box (fun q => (MovingDomain.frame shade q).col i - (MovingDomain.frame sun q).col i) gap := by
  refine bind ((Shade.check.stream_rate.F.col i).sub (Sun.check.stream_rate.F.col i)) ?_
  intro q hq
  have h := (atlas hq).horizontal i hi
  rw [Matrix.sub_mulVec, asymptoticUnitVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  exact h.trans card_gap

lemma density : Tab box ((scan shade).density - (scan sun).density) gap := by
  refine bind (Shade.check.stream_rate.F.det.sub Sun.check.stream_rate.F.det) ?_
  intro q hq
  change ‖(MovingDomain.frame shade q).det - (MovingDomain.frame sun q).det‖ ≤ _
  rw [Shade.density (Shade.high_pad (slab_dom hq)),
    Sun.run.euler.move.vol _ (Sun.high_pad (slab_dom hq))]
  exact (Shade.pull_near.density _ (ward_field hq.2)).trans (by tfast)

end

omit [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂]
    [YardLaws] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
    [Repinning.Base] [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
    [Playbill.GhostID] [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma skew_fee {Y : Path} (j : Job Y high comparison primary) :
    Tab box (skew Y) primary :=
  let h := j.stream_rate.A
  (h.transpose.sub h).mono (max_le le_rfl le_rfl)

omit [Encore] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁]
    [WindingPlacement.Interlude] [Depth₂] [YardLaws] [ReferenceMotion.Plate]
    [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
    [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
    [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma gives : (cloudy site).Gives comparison where
  span := Subset.rfl
  pace _ := empty_subset _
  thin _ _ hv := Or.inl ⟨hv.1, hv.2.trans (by tfast)⟩
  thick := Or.inr (Or.inl rfl)

lemma pin (layer : Layer site VorticityClearance.rhythm) :
    Tab box (fun q => skew shade q - VorticityClearance.rhythm q.2 • skew sun q) gap :=
  have fee : Tab box (fun q => VorticityClearance.rhythm q.2) (cost 545) :=
    (layer.bill.restrict gives.spatial).static
  bind ((skew_fee Shade.check).sub (fee.smul (skew_fee Sun.check)))
    fun _ hq => (atlas hq).skew.trans card_gap

omit [Calendar] [WindingPlacement.ArcOK] in
lemma vacuum (hq : q ∈ slab) :
    ‖(scan shade).adjusted q - (scan sun).adjusted q‖ ≤ gap := by
  have hs := slab_dom hq
  rw [← Waves.vacuum (Sun.regular.pos _ (Sun.high_pad hs)),
    ← Waves.vacuum (Shade.regular.pos _ (Shade.high_pad hs))]
  exact (atlas hq).quiet.trans card_gap

omit [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂]
    [YardLaws] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
    [Repinning.Base] [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
    [Playbill.GhostID] [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [Atlas.Charts] [Atlas.Premium]
    [VorticityClearance.Motif] [Atlas.Poster] [WindingPlacement.ArcOK] in
lemma adjusted_fee {Y : Path} (j : Job Y high comparison primary) :
    Tab box (scan Y).adjusted (primary ^ 100) :=
  (j.rate le_rfl).L.fst.snd

lemma streams : (scan sun).Compare box (scan shade) gap where
  Y := same
  left := col (by decide)
  right := col (by decide)
  density := density
  adjusted := bind ((adjusted_fee Shade.check).sub (adjusted_fee Sun.check))
    fun _ => vacuum

lemma companion : smooth.Companion box shadow fine :=
  Build.companion high_board Sun.check.drum rfl Sun.check.ok Shade.check.ok
    tail_wide Sun.check.one Sun.check.stream_rate Shade.check.stream_rate streams (by tfast)

variable [Geo.CollarTheory]

omit [Plots] [VorticityPreparation.LaunchDepth.Cabinet] [VorticityClearance.Across]
    [Atlas.Premium] [WindingPlacement.ArcOK] in
lemma distance (ht : t ∈ wide) (hx : x ∈ ward) (hy : y ∈ ward)
    {a b} (ha : a ∈ ward) (hb : b ∈ ward) (e : a - b = x - y) :
    ‖(shade - sun) (t, a) - (shade - sun) (t, b)‖ ≤
      fine * (‖sun (t, x) - sun (t, y)‖ ⊔ bandwidth⁻¹) := by
  apply (Shade.pair.closePair (evening ht) (ward_field ha) (ward_field hb)).trans
  rw [e]
  trop [Sun.stencil.apart (wide_high ht) hx hy]

lemma step (ht : t ∈ wide) :
    StepTogether ward width (slice sun t) (slice shade t) bandwidth⁻¹ fine :=
  let bill := same.slice (wide_high ht) ht
  fun _ hx _ hy =>
    pairInterp region.isOpen thick bill.reg (fun _ ha => bill.cjet ha (mem_univ _))
      (fun _ ha _ hb => distance ht hx hy ha hb) hx hy

variable [FinalInsertion.Collars]

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
    [CoupledStages.StageGeometry] [Playbill.GhostID] [Playbill.Premiered] [Geo.Final.Premium] in
lemma clearDay (layer : Layer site VorticityClearance.rhythm) (masks : ∀ i, Layer site (mask i)) :
    ClearDay site clear where
  venue := site_ok
  vie := Shade.wideRun.vie
  support := Shade.holds high_season
  rate := Shade.work.rate (by tfast)
  move := Shade.peakLeaves.outer.move wide_high hours_calendar cloud.base
  dir i := Shade.hub i
  horizontal i _ := Shade.hub_horizontal i
  layer := layer
  mask := masks

lemma matchUp (c : ClearDay site clear) : Matchup site smooth clear where
  day := Sun.day
  clear := c
  companion := companion
  pin := (pin c.layer).mono gap_fine
  step _ := step

end Parallel

theorem compare [Geo.CollarTheory] :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes
      HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂
      Plots YardLaws ReferenceMotion.Plate.Static Playbill.Premiered Geo.Final.Premium
      ReferenceMotion.Plate.Room VorticityClearance.Across Atlas.Premium
        Atlas.Poster WindingPlacement.ArcOK Designation FinalInsertion.CollarLaw)
      (: LocalProgram.Compare) := by
  filter_upwards
  intros
  obtain ⟨rfl, rfl, rfl⟩ := (inferInstance : Designation)
  let := clock
  let := floor
  let := office
  exact {
    matchup := Parallel.matchUp (Parallel.clearDay
      (Layers.layer site VorticityClearance.Motif.loop)
        (fun i => Layers.layer site (VorticityClearance.Layer.port (.port i))))
    y := Parallel.same
    density := Parallel.density
    hours := inter_subset_left
    smooth_space := fun _ h => Sun.space (Sun.high_pad h)
    clears := fun _ h => Shade.space (Shade.high_pad h) }

end PressureFeedback.PressureColumns

end

end OAI.MathematicalPhysics.NavierStokes
