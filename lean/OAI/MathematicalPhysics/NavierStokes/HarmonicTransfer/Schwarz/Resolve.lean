module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Localize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtensionPatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.CoreScaleGeometry
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Resolution of velocities after passing to the world solution

* Comparing with self, the jumped highs agree exactly.
* Master-minus-bass is tiny by interior estimates for through solutions.
  Leak is tiny too.
* Also off center the velocity itself is tiny (as well as jets on the
  collar).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

open Set Filter Topology EmissionCurve.Shoal

local instance : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist

section Restore

/-!
## Restoring the physical cylinder piece

Given a `Piece`,
in particular a deep potential together with Cauchy traces on the wall.
Work in station coordinates. The deep potential determines our physical
field, in the core ball (up to the cut). In fact by wall continuation it
agrees with inflation of the traces in a collar through the cut.

The highs also vanish on a band; hence we can truncate here, getting an
actual solution on the whole cut space. We use this for exact comparison.
-/

open Column

abbrev liftX (t : 𝓡) (x : AsymptoticVector3) := x + (U * t) • asymptoticUnitVec 2

variable {s : Segment} {t : 𝓡}

/-! ### Potential-gradient pair -/

/-- Apply a part componentwise. -/
def skip (u : Part) : (Fin 3 → 𝓒) →L[𝓡] AsymptoticVector3 :=
  .pi fun i => u ∘L .proj i

section
variable [ExRad] {i : Side}

namespace Piece

abbrev probe (p : Piece i) (s) (t) (x : AsymptoticVector3) := p.deep s (t, x)

/-- The complex physical potential-gradient pair (in station coordinates). -/
def wavelet (p : Piece i) (s : Segment) (t : 𝓡) (x : AsymptoticVector3) : Water 𝓒 :=
  (p.probe s t (liftX t x), cgrad univ (p.probe s t) (liftX t x))

theorem fits (p : Piece i) (ht : t ∈ s.tile.dom) :
    (PhysicalExtension.cartTile i).Fits (p.probe s t) :=
  (p.deep s).fits.comp (.prodMk (.const ht) .id)

end Piece

theorem Piece.wavelet_add (p q : Piece i) (ht : t ∈ s.tile.dom) {x}
    (hx : liftX t x ∈ (PhysicalExtension.cartTile i).dom) :
    (p + q).wavelet s t x = p.wavelet s t x + q.wavelet s t x :=
  let hm := (PhysicalExtension.cartTile i).isOpen.mem_nhds hx
  Prod.ext rfl (((p.fits ht).1.regAt hm).cgrad_add ((q.fits ht).1.regAt hm))

private theorem wavelet_still {p : Piece i} (hp : p.Good) (ht : t ∈ s.tile.dom)
    (u) {S} (hm : MapsTo (liftX t) S (PhysicalExtension.cartTile i).dom) :
    Still S (fun x => part u (p.wavelet s t x)) := by
  have hf := (p.fits ht).1
  have ho := (PhysicalExtension.cartTile i).isOpen
  have rx : RegularOn (liftX t) S := RegularOn.id.add (.const _)
  have d (x v) : HasRegularDerivAlongAt x v (liftX t) v :=
    (HasRegularDerivAlongAt.id.add (.const _)).of_eq (add_zero _)
  refine ⟨((hf.comp rx hm).clm u).prod
    (((hf.cgrad_univ ho).comp rx hm).clm (skip u)), ?_, ?_⟩
  · intro x hx
    have rf := hf.regAt (ho.mem_nhds (hm hx))
    exact funext fun j => (((d x _).after _ rf).clm u).eqn.symm
  · intro x hx
    have rf := hf.regAt (ho.mem_nhds (hm hx))
    let g := cgrad univ (p.probe s t)
    have h : cdiv univ g (liftX t x) = 0 := rf.cdiv_cgrad.trans (hp.harm s t ht _ (hm hx))
    change cdiv univ (fun y => skip u (g (liftX t y))) x = 0
    suffices cdiv univ (fun y => skip u (g (liftX t y))) x =
        u (cdiv univ g (liftX t x)) from this.trans (by rw [h, map_zero])
    rw [cdiv, cdiv, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(((d x (asymptoticUnitVec j)).after g rf.cgrad).clm (skip u)).eqn]
    rfl

end

/-! ### Collar agreement -/

section
variable [EmissionCurve]

namespace Piece

open ExteriorPotential
variable [Params] [EmissionCurve.Props]

variable [ExRad] [Inflator] [InflateAPI]

/-- Sample deep at collar point. Use wall continuation to compute both by the
same evaluation of `TracePair`, at packets equal to the radial area and radius. -/
private theorem window {i} {p : Piece i} (hp : p.Good)
    {z : AsymptoticVector3} (hx : Core (z 0)) (hz : inReach z)
    (ht : t ∈ s.tile.dom) (u) :
    branch (p.air s) t u z = part u (p.wavelet s t (EmissionCurve.chart z)) := by
  let x := z 0
  let a := z 1
  let b := EmissionCurve.r x + z 2
  let Y := b ^ 2 / 2
  let E := Packet.eval (t, boost t x) a (b := s.slab)
  let y : Sheet s.tile := Y • 1
  let r : Sheet s.tile := b • 1
  have hy : ‖y - half‖ < reach := by
    rw [half_real, ← sub_smul, norm_smul, norm_one, mul_one]
    exact EmissionCurve.area_buffer hx hz (by tfast) reach_lt_one.le
  have ev (d : 𝓡) : E (d • 1) = (d : 𝓒) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (E.restrictScalars 𝓡).commutes d
  have hz' := hz.trans reach_lt_one
  have point : liftX t (EmissionCurve.chart z) = polar (boost t x) a Y := by
    rw [EmissionCurve.chart_core hx hz']
    ext j
    fin_cases j <;> simp [liftX, boost, asymptoticUnitVec] <;> rfl
  have g : readAir (face t z) (z 2) (p.air s) =
      (TracePair.atY (τ := s.tile) (p.trace s) y r).via E :=
    inflate_graph _ hy.le ht hx hz a
      ((ev Y).trans (by unfold Y; rw [map_div₀, map_pow, map_ofNat])) (ev b)
  have w := PhysicalExtension.wall ht (hp.patch s t ht (boost t x)) hy (by simp [y]) a
  dsimp only at w
  rw [show E y = _ from ev Y, cre_ofReal] at w
  rw [branch, g, wavelet, point]
  refine Prod.ext (congrArg u w.1.symm) ?_
  let v := TracePair.vel (τ := s.tile) (p.trace s) y
  -- Cylindrical → Cartesian components
  have eb : csqrt (2 * Y) = b := Polar.rad_half_sq (EmissionCurve.radius_pos x hz').le
  have scale (q : 𝓡) d : q * u (E (r * v d)) = u (E (v d) * ↑(b * q)) := by
    rw [map_mul, show E r = _ from ev b, ← smul_eq_mul, ← map_smul, Algebra.smul_def,
      map_mul (algebraMap 𝓡 𝓒)]
    rw [mul_comm, mul_comm _ (E (v d)), mul_assoc]
  rw [show cgrad univ (p.probe s t) _ = PhysicalExtension.velocity _
    (fun d => E (v d)) from w.2, polar, eb]
  ext j
  fin_cases j
  · exact (congrArg₂ (· - ·) (scale _ _) (scale _ _)).trans (map_sub u ..).symm
  · exact (congrArg₂ (· + ·) (scale _ _) (scale _ _)).trans (map_add u ..).symm
  · rfl

end Piece

end

/-! ### Truncated restoration -/

section
/-- Core ball in station coordinates. -/
abbrev fair : Set AsymptoticVector3 := Metric.ball 0 (scalePowerNorm 0.105)

variable [EmissionCurve]

omit [EmissionCurve] in
theorem mem_fair {x} : x ∈ fair ↔ ‖x‖ < scalePowerNorm 0.105 := mem_ball_zero_iff

private def box (i : Side) := {x ∈ fair | Gap.onSide i 0 (EmissionCurve.rimGap x)}

variable [Params] [EmissionCurve.Props]

private theorem box_op (i) : OpenRep (box i) := by
  refine (OpenRep.ball ..).inter ?_
  cases i
  · exact (OpenRep.Iio _).preimage EmissionCurve.regular_rimGap.ni
  · exact (OpenRep.Ioi _).preimage EmissionCurve.regular_rimGap.ni

theorem lift_mem [ExRad] {x} (hx : x ∈ fair) :
    liftX t x ∈ (PhysicalExtension.cartTile (EmissionCurve.rimSide x)).dom :=
  EmissionCurve.mem_cartTile (mem_fair.mp hx).le _

theorem fair_core {y : AsymptoticVector3} (hy : y ∈ arch fair) : Core (y 0) :=
  EmissionCurve.core_of_chart (hy.1.trans Column.reach_lt_one) (mem_fair.mp hy.2).le

private theorem fair_porch : porch s fair ⊆ s.zone Core :=
  fun _ hx => ⟨hx.1, fair_core ⟨Column.height_zero, hx.2⟩⟩

variable [ExRad] [Inflator]

open Classical in
/-- Truncation outside the physical core. -/
def basin (p : ∀ i, Piece i) (s : Segment) : House s :=
  (fun i => (p i).air s, fun t x => if x ∈
    fair then (p (EmissionCurve.rimSide x)).wavelet s t x else 0)

variable {p : ∀ i, Piece i}

omit [Params] [EmissionCurve.Props] in
theorem basin_fair {x} (hx : x ∈ fair) :
    (basin p s).well t x = (p (EmissionCurve.rimSide x)).wavelet s t x := ite_eq_left hx

private theorem basin_still (hp : ∀ i, (p i).Good) (ht : t ∈ s.tile.dom) (u) :
    Still (fair ∩ domain) ((basin p s).current t u) := by
  have g (i) : Still (box i) ((basin p s).current t u) :=
    (wavelet_still (hp i) ht u (S := box i) fun _ hx => by
      have q := lift_mem (t := t) hx.1
      rwa [EmissionCurve.rimSide_eq hx.2] at q).congr (box_op i).isOpen
      (fun _ hx => by rw [House.current, basin_fair hx.1, EmissionCurve.rimSide_eq hx.2])
  refine ((g .inner).union (g .outer) (box_op _) (box_op _)).mono fun x hx => ?_
  rcases ((EmissionCurve.domain_iff (mem_fair.mp hx.1).le).mp hx.2).lt_or_gt with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨hx.1, h⟩

theorem basin_room [InflateAPI]
    (hp : ∀ i, (p i).Good) {S} (hs : S ⊆ fair) :
    Room S (basin p s) where
  air i := (inflate_vac ..).mono (fun _ hx => fair_porch ⟨hx.1, hs hx.2⟩)
  well ht _ := (basin_still hp ht _).mono fun _ hx => ⟨hs hx.1, hx.2⟩
  join {t u y i} ht _ hy he := by
    have g : y ∈ arch fair := ⟨hy.1, hs hy.2⟩
    rw [House.current, basin_fair g.2, EmissionCurve.rimSide_chart (hy.1.trans Column.reach_lt_one)
      (mem_fair.mp g.2).le he]
    exact Piece.window (hp i) (fair_core g) hy.1 ht u

end

/-!
### High fields already provide a global solution

The restored deep field vanishes in an outer band. Thus it extends
by zero, making a global harmonic pair with the same jumps.
-/

open IsUltrametricDist

private theorem lift_big (ht : t ∈ s.tile.dom)
    {x : AsymptoticVector3} (hx : scalePowerNorm 0.095 < ‖x‖) :
    scalePowerNorm 0.095 < ‖liftX t x‖ := by
  have h : ‖(U * t) • (asymptoticUnitVec 2 : AsymptoticVector3)‖ < ‖x‖ := by
    simpa [norm_smul, norm_asymptoticUnitVec] using
      (drift ht).trans_lt (lt_of_le_of_lt (by tfast) hx)
  rw [liftX, um_add_eq_left h]
  exact hx

variable [ExRad]

private theorem vacant {i} {p : Piece i} (hp : p.High) (ht : t ∈ s.tile.dom)
    {x} (hx : liftX t x ∈ (PhysicalExtension.cartTile i).dom) (hb : scalePowerNorm 0.095 < ‖x‖) :
    p.wavelet s t x = 0 := by
  have e : p.probe s t =ᶠ[𝓝 (liftX t x)] fun _ => 0 := by
    filter_upwards [(PhysicalExtension.cartTile i).isOpen.mem_nhds hx,
      continuous_norm.continuousAt (lt_mem_nhds (lift_big ht hb))] with y hy h
    change scalePowerNorm 0.095 < ‖y‖ at h
    refine hp.compact _ _ ht _ hy ?_
    by_cases b : 1 ≤ area y
    · exact Or.inr (Or.inr b)
    left
    by_contra! q
    apply h.not_ge
    have bn := norm_mono (area_nonneg y) (not_le.mp b).le
    rw [norm_one, norm_area_eq] at bn
    rw [norm_asymptoticVector3_max]
    trop [q.le, bn]
  exact Prod.ext e.self_of_nhds ((cgrad_congr e).trans (cgrad_const ..))

variable [EmissionCurve] [Inflator]

namespace Delta

abbrev top (d : Delta) (s) := basin d.high s

namespace Ready

variable {d : Delta} (h : d.Ready)
include h

theorem exits [Params] [EmissionCurve.Props]
    (ht : t ∈ s.tile.dom) {x} (hx : scalePowerNorm 0.095 < ‖x‖) :
    (d.top s).well t x = 0 := by
  by_cases g : x ∈ fair
  · exact (basin_fair g).trans (vacant (h.high _) ht (lift_mem g) hx)
  · exact ite_eq_right g

variable [Params] [EmissionCurve.Props] [InflateAPI]

private theorem fair_room : Room fair (d.top s) :=
  basin_room (fun i => (h.high i).toGood) Subset.rfl

private theorem global_still (ht : t ∈ s.tile.dom) {u} (hu : u ∈ parts) :
    Still domain ((d.top s).current t u) := by
  obtain ⟨K, hk, hin, hout⟩ := exists_kSet_between_balls (0 : AsymptoticVector3)
    (show scalePowerNorm 0.095 < scalePowerNorm 0.105 by tfast)
  have op := hk.cSet.openRep_compl
  have far : Still Kᶜ ((d.top s).current t u) := by
    refine Still.zero.congr op.isOpen fun x hx => ?_
    rw [House.current, h.exits ht (lt_of_not_ge fun b => hx (hin (mem_closedBall_zero_iff.mpr b)))]
    exact Prod.ext (map_zero _) (funext fun _ => map_zero _)
  refine ((h.fair_room.well ht hu).union far
    ((OpenRep.ball ..).inter domain_rep) op).mono fun x hx => ?_
  by_cases hx' : x ∈ K
  · exact Or.inl ⟨hout hx', hx⟩
  · exact Or.inr hx'

variable [PagesTheory]

omit [Params] [EmissionCurve.Props] in
private theorem top_vac (i) :
    s.column.Vacuum s.skin.dom s.surface ((d.top s).air i) := by
  let : CellCap s.skin := ⟨_, qBand.radius_pos, qBand.radius_le⟩
  have k : s.column.Vacuum (s.zone Core) s.surface ((d.top s).air i) :=
    inflate_vac ..
  have z : (FiberEquations.fld s.skin Face.et Face.ex Face.ea).Patch (s.zone Far) :=
    ⟨broad_far.zone s, fun _ hx => hx.1⟩
  have l := Vacuum.zero.congr z Page.WallEq.refl
    (w := s.surface) (high_zero (h.high i) s).symm
  have merge {f g} (a : s.column.Over (s.zone Core) f g) (b : s.column.Over (s.zone Far) f g) :
      s.column.Over s.skin.dom f g := by
    intro x hx
    rcases mid_or_ends x.1.2 with hm | he
    · exact a _ ⟨hx, hm.core⟩
    · exact b _ ⟨hx, he.far⟩
  exact ⟨merge k.gh l.gh, merge k.gx l.gx, merge k.ga l.ga, merge k.div l.div⟩

theorem top_room : Room univ (d.top s) where
  air i := (h.top_vac i).mono fun _ hx => hx.1
  well ht hu := (h.global_still ht hu).mono inter_subset_right
  join {t u y i} ht hu hy k := by
    by_cases m : EmissionCurve.chart y ∈ fair
    · exact h.fair_room.join ht hu ⟨hy.1, m⟩ k
    have q := not_lt.mp (mt mem_fair.mpr m)
    have far : Far (y 0) := by
      rw [EmissionCurve.chart_size (hy.1.trans Column.reach_lt_one)] at q
      exact le_trans (by tfast)
        ((le_max_iff.mp q).resolve_left (not_le.mpr (by tfast)))
    have e : readAir (face t y) (y 2) ((d.top s).air i) = 0 :=
      airEq_iff.mp (high_zero (h.high i) s) _ ⟨s.skin_mem.mpr ht, far⟩ _ hy.1
    rw [branch, e, turn_zero, House.current, h.exits ht (lt_of_lt_of_le (by tfast) q)]
    exact (Prod.ext (map_zero u) (funext fun _ => map_zero u)).symm

end Ready

end Delta
end Restore

/-! ## Jumped comparisons -/

open ClearRoom
open IsUltrametricDist

local instance : IsUltrametricDist (Fin 3 → 𝓒) := ModelVectorSpace.ultraDist

variable {s : Segment} {t : 𝓡}

private theorem sample_bound (a : s.Sky) (x y) :
    ‖(readAir x y a).v‖ ≤ ‖a.v‖ :=
  max_le_max (TrigonometricField.norm_apply_le ..)
    (max_le_max (TrigonometricField.norm_apply_le ..) (TrigonometricField.norm_apply_le ..))

variable [EmissionCurve]

private theorem hush {f : TrigonometricField s.skin.sky} (h : s.column.Over (s.zone Far) f 0) :
    s.SkySmall (s.zone Far) f small := by
  intro x hx y hy
  have germ : ⇑f =ᶠ[𝓝 (x, y)] fun _ => 0 :=
    mem_of_superset (((broad_far.zone s).prod Column.heightTile.isOpen).mem_nhds
      (show (x, y) ∈ _ from ⟨hx, hy⟩)) (fun _ hz => h _ hz.1 _ hz.2)
  exact (JetBound.zero (by tfast)).congr germ

abbrev send (c : Source) (s : Segment) := jumped (c.pair s)

theorem send_add (a b : Source) (s) : send (a + b) s = send a s + send b s := by
  rw [send, Source.pair_add]
  exact Prod.ext (sprays_add ..) (funext fun t => funext fun x => map_add (EmissionCurve.sea t x) ..)

section
variable [Params] [EmissionCurve.Props]

theorem cut_send {c : Source} (h : c.Tuned) : cut (send c s).air = c.pair s :=
  h.twin.recovers s

variable [NearlyInternal.ColKernelTheory]

/-- At a point with no boundary data nearby, apply interior estimates
including across any nearby cut. -/
private theorem bypass {W} {c : Source} (g : c.Tuned)
    (hw : c.Wallet s t (pulse s t) W loud)
    (ht : t ∈ s.tile.dom) {x} (hx : x ∈ domain)
    (no : ∀ y ∈ porch s (Metric.ball x buffer), readPair y (c.pair s) = 0) :
    ‖((send c s).well t x).2‖ ≤ small :=
  let hr : ClearRoom (Metric.ball x buffer) (send c s) :=
    ⟨jumped_room _, fun _ hy => by rw [cut_send g]; exact no _ hy, .ball _ (by tfast)⟩
  (hr.waft ht (fun _ hy => sea_pot hw ht hy.2) (by tfast) (by tfast)).speed
    ⟨Metric.mem_ball_self (by tfast), hx⟩ (by tfast)

end

variable [ExRad] [Inflator]

/-- Low jumped solution minus restored cylinder bass. -/
def diff (d : Delta) (c : Source) (s : Segment) : House s :=
  send c s - basin d.low s

abbrev delta (d : Delta) (e : EchoEnd) := diff d (mellow d e)

theorem delta_split (d e) (s) :
    delta d e s = diff d (master d) s + send (leak d e) s := by
  rw [delta, diff, mellow, send_add, diff, add_sub_right_comm]

/-!
## The jumped highs agree exactly with self

The discrepancy vanishes by Liouville and decay at infinity.
After cancellation, only the lows matter in returning corrections.
-/

variable [Params] [EmissionCurve.Props] [InflateAPI] [PagesTheory] [NearlyInternal.ColKernelTheory]
variable {d : Delta} {e : EchoEnd}

namespace Delta.Ready

variable (h : d.Ready)
include h

private theorem null (ht : t ∈ s.tile.dom) :
    let a := jumped (edge d s) - d.top s
    (∀ x ∈ domain, House.well a t x = 0) ∧
    ∀ y, inReach y → ∀ i, readAir (face t y) (y 2) (House.air a i) = 0 := by
  let c := jumped (edge d s)
  have clear : ClearRoom univ (c - d.top s) := by
    refine (jumped_room _).clear_sub h.top_room Roomy.all (fun x _ => congrArg (readPair x) ?_)
    exact h.edge_twin.recovers s
  let F := edge d s
  have tnorm : Tendsto (fun x : AsymptoticVector3 => ‖x‖)
    (Bornology.cobounded AsymptoticVector3) atTop :=
    tendsto_norm_cobounded_atTop
  refine clear.null ht (squeeze_zero_norm' ?_ (tnorm.const_div_atTop (‖F‖ * EmissionCurve.span)))
  filter_upwards [tnorm.eventually (eventually_gt_atTop EmissionCurve.span),
    tnorm.eventually (eventually_gt_atTop (scalePowerNorm 0.095))] with x hs hb
  change ‖(EmissionCurve.sea t x F).1 - ((d.top s).well t x).1‖ ≤ _
  rw [h.exits ht hb, Prod.fst_zero, sub_zero]
  exact (EmissionCurve.JumpSolver.sea_basic F ht
    (EmissionCurve.SolveTheory.clear_far x hs)).decay.norm

private theorem myself_well (ht : t ∈ s.tile.dom) {x} (hx : x ∈ domain) :
    (jumped (edge d s)).well t x = (d.top s).well t x :=
  sub_eq_zero.mp ((h.null ht).1 x hx)

private theorem myself_air (s : Segment) :
    (jumped (edge d s)).air = d.highs s := by
  funext i
  let a := (jumped (edge d s)).air i
  let b := d.highs s i
  have e (z : Face × 𝓡) (hz : z ∈ s.skin.sky.dom) :
      readAir z.1 z.2 a = readAir z.1 z.2 b :=
    sub_eq_zero.mp ((h.null hz.1.1.1).2 (Gap.coord (z.1.1.2, z.1.2) z.2) hz.2 i)
  exact Air.Key.ext fun k => TrigonometricField.ext fun z hz => k.eq_via (e z hz)

end Delta.Ready

variable [FarApart]

/-- Court ball: through comparison after removing the leak. -/
abbrev plaza := Metric.ball (0 : AsymptoticVector3) court
/-- Notch radius: through comparison even including the leak. -/
abbrev notch := scalePowerNorm 0.095

namespace Inlet
variable (h : Inlet d e)
include h

theorem world_eq (s : Segment) :
    Schwarz.world d e s = (send (mellow d e) s).air + d.highs s := by
  change sprays _ = _
  rw [h.patch_eq, sprays_add, ← h.ready.myself_air]
  rfl

theorem discrepancy (s) (i) :
    world d e s i - d.self i s = (delta d e s).air i := by
  change world _ _ _ _ - d.both s i = _
  rw [h.world_eq, d.split, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  rfl

private theorem sea_eq (ht : t ∈ s.tile.dom) {x} (hx : x ∈ domain) :
    EmissionCurve.sea t x (patch d e s) = (send (mellow d e) s).well t x + (d.top s).well t x := by
  rw [h.patch_eq, map_add, ← h.ready.myself_well ht hx]
  rfl

theorem on_remote (ht : t ∈ s.tile.dom) {x} (hx : x ∈ domain) (hb : scalePowerNorm 0.095 < ‖x‖) :
    EmissionCurve.sea t x (patch d e s) = (send (mellow d e) s).well t x := by
  rw [h.sea_eq ht hx, h.ready.exits ht hb, add_zero]

theorem on_fair (ht : t ∈ s.tile.dom) {x} (hx : x ∈ domain) (xf : x ∈ fair) :
    EmissionCurve.sea t x (patch d e s) - (d.total (EmissionCurve.rimSide x)).wavelet s t x =
      (delta d e s).well t x := by
  rw [h.sea_eq ht hx, Delta.total, Piece.wavelet_add _ _ ht (lift_mem xf)]
  change _ = (send (mellow d e) s).well t x - (basin d.low s).well t x
  rw [Delta.top, basin_fair xf, basin_fair xf, add_sub_add_right_eq_sub]

/-!
## Velocity comparison

In the core, master-minus-bass is through; on a smaller
notch, even the whole discrepancy is through. Far from the center,
through arguments on big balls apply after removing any nearby
(tiny) jumps.
-/

section
variable (ht : t ∈ s.tile.dom)
include ht

omit [PagesTheory] in
private theorem compare (r) (lo : notch ≤ r) (hi : r ≤ court)
    {c} (g : Slow c loud) (ok : ∀ x ∈ s.skin.dom, ‖bar x.1.2‖ < r →
      readPair x (c.pair s) = readPair x (cut (d.bass s))) :
    Waft (diff d c s) t (Metric.ball 0 r) r small := by
  have one : 1 ≤ r := le_trans (by tfast) lo
  have hs : Metric.ball 0 r ⊆ fair := Metric.ball_subset_ball (hi.trans (by tfast))
  have hr : ClearRoom (Metric.ball 0 r) (diff d c s) := by
    refine (jumped_room _).clear_sub
      (basin_room (fun i => (h.ready.low i).toGood) hs)
      (Roomy.ball _ one) (fun x hx => ?_)
    have hx' := mem_ball_zero_iff.mp hx.2
    rw [boundary, EmissionCurve.chart_size (by show ‖(0 : 𝓡)‖ < 1; simp)] at hx'
    exact (congrArg _ (cut_send g.tuned)).trans (ok _ hx.1 (max_lt_iff.mp hx').2)
  refine hr.waft ht (M := loud) (fun x hx => ?_) (zero_lt_one.trans_le one)
    ((div_le_div_of_nonneg_left (by tfast) (by tfast) lo).trans (by tfast))
  change ‖(EmissionCurve.sea t x (c.pair s)).1 - ((basin d.low s).well t x).1‖ ≤ _
  rw [basin_fair (hs hx.1)]
  exact um_sub (sea_pot (g.wallet ht) ht hx.2)
    ((TrigonometricField.norm_apply_le ..).trans ((h.ready.low _).deep_le s))

theorem on_court : Waft (diff d (master d) s) t plaza court small :=
  h.compare ht _ (by tfast) le_rfl h.master_slow (fun _ hx hz => master_court _ hx hz.le)

theorem on_notch : Waft (delta d e s) t (Metric.ball 0 notch) notch small :=
  h.compare ht _ le_rfl (by tfast) h.mellow_slow (fun _ hx hz =>
    mellow_notch _ _ hx (not_le.mpr (hz.trans (by tfast))))

omit ht in
theorem air_small {x : Face} (hx : x ∈ s.skin.dom) (hz : ‖bar x.1.2‖ < court)
    {r} (hr : r ∈ Column.heightTile.dom) (i) :
    ‖(readAir x r ((delta d e s).air i)).v‖ ≤ small := by
  have j : Gap.coord (x.1.2, x.2) r ∈ arch plaza := by
    refine ⟨hr, mem_ball_zero_iff.mpr ?_⟩
    rw [EmissionCurve.chart_size (lt_trans hr (by tfast))]
    exact max_lt (by tfast) hz
  rw [delta_split]
  have m := (h.on_court hx.1.1).air j i
  exact um_add m (h.leak_slow.speed hx i hr)

theorem near {x} (hx : x ∈ domain) (hb : ‖x‖ ≤ scalePowerNorm 0.1) :
    ‖(EmissionCurve.sea t x (patch d e s)).2 -
      ((d.total (EmissionCurve.rimSide x)).wavelet s t x).2‖ ≤
      small := by
  rw [← Prod.snd_sub, h.on_fair ht hx (mem_fair.mpr (hb.trans_lt (by tfast))), delta_split]
  exact um_add
    ((h.on_court ht).speed ⟨mem_ball_zero_iff.mpr (hb.trans_lt (by tfast)), hx⟩ (by tfast))
    (sea_tiny (h.leak_slow.wallet ht) ht hx)

variable {x : AsymptoticVector3} (hx : x ∈ domain)
include hx

/-- Off center. When there is rail nearby, split off the nearby part
of the data, which is tiny. The remainder has no jumps on a big ball,
so again interior estimates for through solutions apply. -/
theorem remote (hb : scalePowerNorm 0.097 ≤ ‖x‖) :
    ‖(EmissionCurve.sea t x (patch d e s)).2‖ ≤ small := by
  rw [h.on_remote ht hx (lt_of_lt_of_le (by tfast) hb)]
  by_cases front : (porch s (Metric.ball x buffer)).Nonempty
  · obtain ⟨z, _, hz⟩ := front
    have far : Far z.1.2 := by
      rw [← um_eq_of_near ((mem_ball_iff_norm.mp hz).trans (lt_of_lt_of_le (by tfast) hb))] at hb
      unfold boundary at hb
      rw [EmissionCurve.chart_size (by show ‖(0 : 𝓡)‖ < 1; simp)] at hb
      exact (le_max_iff.mp hb).resolve_left (not_le.mpr (by tfast))
    obtain ⟨a, b, w⟩ := h.bisect_far ht far
    have no (y) (hy : y ∈ porch s (Metric.ball x buffer)) :
        readPair y (b.pair s) = 0 := by
      have near := hy.2
      rw [ball_eq_of_mem hz, Metric.mem_ball, dist_eq_norm] at near
      exact (w.silence y hy.1 ((EmissionCurve.separates _ _).trans_lt near)).pair hy.1
    rw [w.eqn, send_add]
    exact um_add (sea_tiny w.near ht hx) (bypass w.tail w.far ht hx no)
  · exact bypass h.mellow_slow.tuned (h.mellow_slow.wallet ht) ht hx
      (fun y hy => (front ⟨y, hy⟩).elim)

end

/-! ## Global change -/

private theorem wind (s : Segment) (i) : s.WindBound (world d e s i) small := by
  rw [h.world_eq]
  have eh := h.ready.highs_eq_zero i s
  refine Segment.WindBound.add ?_ ⟨hush eh.r, hush eh.z, hush eh.ang⟩
  have eq {x} (hx : x ∈ s.zone Far) : s.farDirs x ×ˢ Column.heightTile.cap = slant s x := by
    rw [slant, arc_far hx.1.1.1 hx.2 x.2]
  constructor <;> intro x hx y hy <;> rw [eq hx]
  · exact (h.sky_far hx i hy).v.r
  · exact (h.sky_far hx i hy).v.z
  · exact (h.sky_far hx i hy).v.a

private theorem pot_bound (s : Segment) (i) : ‖(world d e s i).φ‖ ≤ big := by
  rw [h.world_eq]
  refine le_trans (um_add ?_ ((h.ready.high_winds i).pot s)) (by tfast)
  exact TrigonometricField.norm_le fun _ hx => (h.mellow_slow.sky hx.1 i hx.2).φ.norm

private theorem point_bound {x} (hx : x ∈ s.skin.dom) {y} (hy : y ∈ Column.heightTile.dom) (i) :
    ‖(readAir x y (world d e s i)).v‖ ≤ cost 0.3 := by
  rcases mid_or_ends x.1.2 with hm | he
  · rw [← sub_add_cancel (world d e s i) (d.self i s), h.discrepancy]
    exact um_add
      ((h.air_small hx (lt_of_le_of_lt hm (by tfast)) hy i).trans (by tfast))
      ((sample_bound ..).trans (((self_winds h.ready i).vel s).trans (by tfast)))
  · have w := h.wind s i
    have xf : x ∈ s.zone Far := ⟨hx, he.far⟩
    exact (max_le (w.r x xf y hy).norm (max_le (w.z x xf y hy).norm
      (w.ang x xf y hy).norm)).trans (by tfast)

private theorem vel_bound (s : Segment) (i) : ‖(world d e s i).v‖ ≤ cost 0.3 :=
  max_le (TrigonometricField.norm_le fun _ hx => (norm_fst_le _).trans (h.point_bound hx.1 hx.2 i))
    (max_le
      (TrigonometricField.norm_le fun _ hx =>
        (norm_fst_le _).trans ((norm_snd_le _).trans (h.point_bound hx.1 hx.2 i)))
      (TrigonometricField.norm_le fun _ hx =>
        (norm_snd_le _).trans ((norm_snd_le _).trans (h.point_bound hx.1 hx.2 i))))

/-- Assemble estimates for the global solution requested by `FeedbackAPI`. -/
theorem world_fit : WorldFit d e where
  vac _ i := EmissionCurve.JumpSolver.vacuum i _
  chord := h.twin.rings
  small := h.wind
  blank := rays_blank h.nullPatch
  pot := h.pot_bound
  vel := h.vel_bound
  jumpP s := congrArg Prod.fst (h.twin.recovers s)
  jumpF s := congrArg Prod.snd (h.twin.recovers s)
  real := h.twin.real
  zero s x hx ho :=
    ⟨congrArg Prod.fst (h.nullPatch s x hx ho), congrArg Prod.snd (h.nullPatch s x hx ho)⟩
  remote _ _ ht _ := h.remote ht
  near _ _ ht _ := h.near ht
  rate s t ht x hx hb := by
    refine JetBound.mono ?_ (show loud / min yaw yaw ≤ scalePowerNorm 1 by rw [min_self]; tfast)
    obtain ⟨Y, g⟩ := EmissionCurve.SolveTheory.clear_iff.mpr hx
    have m := (EmissionCurve.JumpSolver.sea_bound (h.mellow_slow.wallet ht) ht g).v
    exact (m.left (fun _ h => ⟨h, norm_zero.trans_le g.pos.le⟩)).congr
      (mem_of_superset (s.tile.isOpen.mem_nhds ht)
        (fun _ hu => congrArg Prod.snd (h.on_remote hu hx (lt_of_lt_of_le (by tfast) hb))))

end Inlet

end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
