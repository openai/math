module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.ShortMid
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Platform
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.FocusingSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseMemoryOperations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Gauge

open Analysis.AsymptoticField Set ThroughLayer Schwarz Bore ElasticDrive
open scoped FastPack

variable [Scale] [ExRad]

/-- Complex spatial derivative of the potential of a Schwarz change. -/
abbrev velocity (d : Delta) (s : Segment) (e : Side) (t : 𝓡) :=
  cgrad univ (fun x => (d.total e).deep s (t, x))

variable [Capacity] [Reference] [Vacuum]

abbrev dryDatum := ExteriorPotential.cvt .inner origin.iY origin.iF

variable [Platform]

structure Precise (d : Delta) : Prop where
  pre (e : Side) {t} : t ∈ Segment.full.tile.dom → t ≤ Time.start →
    ∀ x ∈ (PhysicalExtension.cartTile e).dom, ‖velocity d .full e t x‖ ≤ Real.exp (-0.22) / ‖t‖
  inner {t} : t ∈ timeTile.dom →
    ∀ x ∈ (PhysicalExtension.cartTile .inner).dom,
      ‖velocity d .full .inner t x - combine (Vel dryDatum) (t, x)‖ ≤ Real.exp (-20)
  outer {t} : t ∈ timeTile.dom →
    ∀ x ∈ (PhysicalExtension.cartTile .outer).dom, ‖velocity d .full .outer t x‖ ≤ Real.exp (-20)

variable [Params] [Maker] [Register]

class VelocityLaw : Prop where
  precise {c : Call} : c.OK → Precise (correction c)

end HarmonicTransfer.Gauge

end

/-!
## Estimating the actual vacuum velocity

Reduce the estimates to flat datum estimates on the two solution
tiles, and check those on each.
-/

noncomputable section

namespace HarmonicTransfer.Gauge

open Analysis.AsymptoticField Set ThroughLayer ExteriorPotential Packet
open scoped FastPack

section
variable [Scale]

/-- Right price to estimate the velocity on a time slice. -/
def PaysFlat {τ : Tile 𝓡} (e : Side) (t : 𝓡) (g : Sheet τ) (A : ℝ) :=
  ∀ z i, ‖PhysicalExtension.supply e g i (t, z)‖ ≤ A ∧
    ‖dz (PhysicalExtension.supply e g) i (t, z)‖ ≤ A

private theorem PaysFlat.sync {τ σ} {e : Side} {f : Sheet τ} {g : Sheet σ}
    {t : 𝓡} {A} {times : Set 𝓡} (h : PaysFlat e t f A)
    (hf : Sync times f g)
    (hτ : t ∈ τ.dom) (hσ : t ∈ σ.dom) (ht : t ∈ times) :
    PaysFlat e t g A := by
  have H : Sync times (PhysicalExtension.supply e f) (PhysicalExtension.supply e g) := by
    cases e
    · exact hf.relax
    · exact hf.red
  intro z i
  rw [← H i (t, z) ⟨hτ, trivial⟩ ⟨hσ, trivial⟩ ht,
    ← H.dz i (t, z) ⟨hτ, trivial⟩ ⟨hσ, trivial⟩ ht]
  exact h z i

open Segment Bore

section

wvariable Law

private abbrev datum (d : Docket) := (d.wall full).flat (d.base full)

wvariable PhysicalExtension.Laws

omit [Params] in
private theorem small {d : Docket} (h : d.Fit)
    {t} (ht : t ∈ full.tile.dom) {e} {A} (hp : PaysFlat e t (datum d e) A)
    (x) (hx : x ∈ (PhysicalExtension.cartTile e).dom) :
    ‖velocity (make d) full e t x‖ ≤ A := by
  obtain ⟨hr, hb⟩ := Law.bulk h full e
  rw [velocity, hb]
  exact PhysicalExtension.grad_bound ht (fun _ _ => by rw [hr]) (fun i z => (hp z i).1)
    (fun i z => (hp z i).2) hx

wvariable PlatformLaw

omit [Params] in
private theorem inner {d : Docket} (h : d.Fit) {t} (ht : t ∈ full.tile.dom)
    {x} (hx : x ∈ (PhysicalExtension.cartTile .inner).dom) :
    velocity (make d) full .inner t x = combine (Vel (datum d .inner)) (t, x) := by
  obtain ⟨hr, hb⟩ := Law.bulk h full .inner
  rw [velocity, hb]
  funext j
  refine (PhysicalExtension.speed_sum ht (fun _ _ => by rw [hr]) hx j).unique ?_
  have H : HasSum (fun i => strand (Vel (datum d .inner)) i (t, x) j)
      (combine (Vel (datum d .inner)) (t, x) j) :=
    (Vel (datum d .inner) j).summable.hasSum.map (TrigonometricField.evL (t, x))
      (TrigonometricField.evL (t, x)).continuous
  simp only [PlatformLaw.strand_vel] at H
  exact H

end

/-! ### Pre estimate for supply: no loss at low bandwidth -/

section
open FocusingFixedPoint Memory

private theorem price_time {t} (ht : t ∈ win.tile.dom) :
    thin * chart.τ t ≤ Real.exp (-0.22) / ‖t‖ := by
  rw [Chart.τ, chart_S ht, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  change Real.exp (-0.410) * ‖B‖ ≤ _
  tfast

variable [Vacuum] [Layout]

private theorem preMerit {p : ProfileData} (h : Merit p) (R) (e) {t} (ht : t ∈ win.tile.dom) :
    PaysFlat e t ((p.wall R).flat p.base e) (Real.exp (-0.22) / ‖t‖) := by
  intro z i
  have hx : (t, z) ∈ win.slab.dom := ⟨ht, trivial⟩
  have H : Pays (chart.box (t, z))
    (PhysicalExtension.supply e ((p.wall R).flat p.base e)) (thin * chart.τ t) := by
    cases e
    · exact plain_relax (h.flat_inner R hx)
    · rw [PhysicalExtension.supply, red_eq]
      refine Pays.add_same (plain_relax ((h.flat R _ hx).mean.dz_box.mono ?_)) (h.flat_pane R _ hx)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (chart.ζ_le_τ _) (Real.exp_pos _).le
  refine ⟨(H.norm i).trans (price_time ht), (H.dz_box.norm i).trans (le_trans ?_ (price_time ht))⟩
  exact mul_le_of_le_one_left H.nonneg (chart.ζ_lt_one _).le

end

/-! ### What would suffice in emission -/

open ContinuationToEmission.EmissionFeedback

section

wvariable ContinuationToEmission.BridgeOK RegisterOK

abbrev emit (c : Call) := (emission c).wall.flat (ebase c)

/-- Prices of flat datum to check in emission. -/
structure EmitPrices [ElasticDrive.Reference] (c : Call) : Prop where
  inner : ‖emit c .inner - dryDatum‖ ≤ Real.exp (-100)
  outer {t} : t ∈ timeTile.dom → PaysFlat .outer t (emit c .outer) (Real.exp (-20))

variable [SliceAPI]

private theorem emit_sync {c : Call} (hc : c.OK) (e : Side) :
    Sync univ (emit c e) (datum (docket c) e) := by
  unfold datum
  rw [RegisterOK.wall, RegisterOK.base]
  have h := ContinuationToEmission.BridgeOK.solves c hc
  exact h.emit.wall.flat h.emitBase h.last.conforms.valid.wall
    (h.along full).conforms.valid.wall isOpen_univ _

wvariable ContinuationToEmission.PreludeOK TuneOK FocusingFixedPoint.IsFocusingSolution

private theorem pricePre {c : Call} (hc : c.OK) (e : Side) {t}
    (ht : t ∈ full.tile.dom) (ht' : t ≤ Time.start) :
    PaysFlat e t (datum (docket c) e) (Real.exp (-0.22) / ‖t‖) := by
  have he : Early t := early_start.mono ht'
  have hp := mem_pre ht he
  unfold datum
  rw [RegisterOK.wall, RegisterOK.base]
  have h := ContinuationToEmission.BridgeOK.solves c hc
  refine PaysFlat.sync ?_ (h.pre.wall.flat h.preBase (h.along pre).conforms.valid.wall
    (h.along full).conforms.valid.wall isOpen_early e) hp ht he
  exact preMerit (FocusingFixedPoint.IsFocusingSolution.new
    (ContinuationToEmission.PreludeOK.supplies _ hc.note).good).toMerit _ e hp

wvariable PhysicalExtension.Laws Law PlatformLaw ElasticDrive.Reference

/-- Reduction for both stages: Pre solved; emission given prices
on the flat data. -/
theorem precise_of_emit {c : Call} (hc : c.OK) (he : EmitPrices c) : Precise (correction c) := by
  have hd := RegisterOK.fit hc
  refine ⟨fun e {_} ht ht' => small hd ht (pricePre hc e ht ht'), ?_, ?_⟩
  · intro t ht x hx
    have ht' := last_sub_full ht
    change ‖velocity (make (docket c)) _ _ t x - _‖ ≤ _
    rw [inner hd ht' hx]
    refine (PlatformLaw.local_sub ht' ht hx (M := Real.exp (-100)) ?_).norm.trans ?_
    · intro i z _
      rw [← emit_sync hc _ i (t, z) ⟨ht, trivial⟩ ⟨ht', trivial⟩ trivial]
      exact (Packet.norm_at_le (emit c .inner - dryDatum) i (t, z)).trans he.inner
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by norm_num)
  · intro t ht
    exact small hd (last_sub_full ht)
      ((he.outer ht).sync (emit_sync hc _) ht (last_sub_full ht) trivial)

end

/-! ### Emission prices from Engine and Bed -/

variable [Vacuum]

/-- At this stage datum errors are far below the accuracy required. -/
private theorem nearby [Global] {y y' f f' : Skt}
    (hv : Valid y') (hf : ‖f'‖ ≤ 1)
    (dy : ‖y - y'‖ ≤ Real.exp (-200)) (df : ‖f - f'‖ ≤ Real.exp (-200))
    (e : Side) : ‖cvt e y f - cvt e y' f'‖ ≤ Real.exp (-100) := by
  let s := {p : Skt × Skt | Valid p.1 ∧ ‖p.2‖ ≤ 1}
  have rig : RigOn (fun p => cvt e p.1 p.2) s :=
    fun _ d h => (all_disc d.fst d.snd (fun z hz => (h z hz).1)).cvt e
  refine (rig.norm_sub_le (fun _ h => (norm_cvt_le _ h.1 _).trans h.2)
    (Real.exp_pos (-100)) (by tfast) (x := (y, f)) (y := (y', f')) ?_).trans_eq (mul_one _)
  intro t ht
  refine ⟨?_, um_add ((norm_smul_le_of_le ht df).trans (by tfast)) hf⟩
  change ‖t • (y - y') + y' - _‖ ≤ _
  rw [add_sub_assoc]
  exact um_add ((norm_smul_le_of_le ht dy).trans (by tfast)) hv

private theorem base_cvt [LowQual] [Global] {y f : Skt} (hy : y.Base) (hf : f.Base)
    (hv : Valid y) (e : Side) : Base (cvt e y f) :=
  base_iff.mpr ⟨((all_single hv hy.single hf.single).cvt e).sole,
    (all_horizontal (k := fun _ => ‖HarmonicTransfer.sig‖) Panel.baseOK.t
      ⟨Panel.baseOK.z, by intros; exact le_rfl⟩ hv
      hy.horizontal hf.horizontal).cvt e⟩

section
variable [AxisymmetricTransport] [BedEst] [LowQual] [Global]

private theorem quiet_outer {y f : Skt} (dy : ‖y - AxisymmetricTransport.oY‖ ≤ Real.exp (-1e5))
    (df : ‖f - AxisymmetricTransport.oF‖ ≤ Real.exp (-1e5)) :
    ‖red (cvt .outer y f)‖ ≤ Real.exp (-40) := by
  have hv : Valid AxisymmetricTransport.oY := BedEst.norm_oY_sub.trans (by tfast)
  have hb := base_cvt BedEst.base_oY BedEst.base_oF hv .outer
  have hf := BedEst.norm_oF.trans (show _ ≤ 1 by tfast)
  have hd := nearby hv hf (dy.trans (by tfast)) (df.trans (by tfast)) .outer
  rw [← sub_add_cancel (cvt _ y f)
    (cvt .outer AxisymmetricTransport.oY AxisymmetricTransport.oF), map_add]
  refine um_add ((red_bound _).trans ?_) ?_
  · exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (by tfast)
  · rw [hb.sole.red_eq]
    refine hb.dz_bound.trans ((mul_le_mul_of_nonneg_left ((norm_cvt_le _ hv _).trans hf)
      (inv_nonneg.mpr (norm_nonneg _))).trans (by tfast))

private theorem outer_any {y f : Skt} (dy : ‖y - AxisymmetricTransport.oY‖ ≤ Real.exp (-1e5))
    (df : ‖f - AxisymmetricTransport.oF‖ ≤ Real.exp (-1e5)) (t) :
    PaysFlat .outer t (cvt .outer y f) (Real.exp (-20)) := by
  intro z i
  have h := quiet_outer dy df
  exact ⟨(Packet.norm_at_le ..).trans (h.trans (by tfast)),
    (Packet.norm_at_le ..).trans ((dz_bound _).trans
      ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by tfast)))⟩

end

open ElasticDrive
section
variable [Challenge] [Reference] [Global]

private theorem inner_any {y f : Skt} {s : Duo ElasticDrive.State}
    (h : ElasticDrive.Bounds s (Real.exp (-1e6)))
    (dy : ‖y - (s .wet).iY‖ ≤ Real.exp (-1e12))
    (df : ‖f - (s .wet).iF‖ ≤ Real.exp (-1e12)) :
    ‖cvt .inner y f - dryDatum‖ ≤ Real.exp (-100) := by
  have use {p : Duo Skt} {A} (hp : Fits p A) :
      ‖p .wet‖ ≤ A := (norm_le_pi_norm p .wet).trans hp.norm
  have hf := (use h.iF.fits).trans (show _ ≤ 1 by tfast)
  refine um_trans'
    (nearby (h.valid _) hf (dy.trans (by tfast)) (df.trans (by tfast)) .inner)
    (nearby (h.valid _) hf ?_ ?_ .inner)
  · rw [norm_sub_rev, State.iY, State.iY, add_sub_add_left_eq_sub]
    exact (use h.diY.delta).trans (by tfast)
  · rw [norm_sub_rev]
    exact (use h.iF.delta).trans (by tfast)

end

wvariable ContinuationToEmission.FromWork BedEst Global LowQual Release.Law FullBounds

private theorem ready {c : Call} (hc : c.OK) : EmitPrices c := by
  obtain ⟨x, hx, k⟩ := ContinuationToEmission.FromWork.produced c hc
  obtain ⟨q, hq, e, _⟩ := (Release.Law.result hx).request
  have h : Full (fun w => (x.s w).engine) := ⟨q, hq, e.symm⟩
  exact ⟨inner_any (FullBounds.bounds h) k.inner_y.norm k.inner_f.norm,
    fun {t} _ => outer_any k.outer_y.norm k.outer_f.norm t⟩

end

public theorem velocityStep :
    WStep (Law RegisterOK
      ExteriorPotential.Global ExteriorPotential.SliceAPI
        ExteriorPotential.LowQual PhysicalExtension.Laws Bore.PlatformLaw
      ContinuationToEmission.PreludeOK TuneOK ContinuationToEmission.BridgeOK FocusingFixedPoint.IsFocusingSolution
      BedEst ContinuationToEmission.FromWork Release.Law ElasticDrive.FullBounds)
        (: VelocityLaw) := by
  filter_upwards with p
  intros
  exact ⟨fun hc => precise_of_emit hc (ready hc)⟩

end HarmonicTransfer.Gauge

end

end OAI.MathematicalPhysics.NavierStokes
