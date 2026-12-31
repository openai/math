module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Common
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Lab-frame jet expenses

The estimates for the retarded end solver (and to a large extent also
its comparison theorem with a given cylinder solution) can be made one
point at a time by local jet estimates. We use `Bill p f m` to mean the
jets of a field cost at most `m` at point/rate test `p`, uniformly over
lanes etc. Similar to profiles in the long solver, but the propagation
is much simpler here — no need to track the q localization of mass
(density on the ends stays uniformly tiny). Unlike for long, the estimates
and disc-preservation arguments here will be done separately.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack FastEnds
variable [Scale]

/-- Slow grades used for the evolution. A third, fast grade can also
be used for pointwise estimates (where we don't need long-time control). -/
inductive Grade | sharp | weak | fast

inductive Grade.Slow : Grade → Prop
  | sharp : Slow sharp
  | weak : Slow weak

/-- One test point and choice of rates. -/
structure Pin (s : Segment) where
  x : Face
  hx : x ∈ s.flimsy.dom
  grade : Grade

variable {s : Segment}
section
variable [EmissionCurve]

def Grade.dir : Grade → (s : Segment) → Face → Set Face
  | sharp, s => s.farDirs
  | weak, _ => coarseDirs
  | fast, s => fun _ => s.flimsy.cap

namespace Pin

abbrev dir (p : Pin s) := p.grade.dir s p.x

def time (p : Pin s) := match p.grade with
  | .fast => 1
  | _ => tide p.x

omit [EmissionCurve] in
theorem slow_time {p : Pin s} (h : p.grade.Slow) : p.time = tide p.x := by
  unfold time
  generalize p.grade = g at *
  cases h <;> rfl

abbrev rad (p : Pin s) := ThroughLayer.rad p.x

end Pin

end

/-- A local notion of cost in a complex algebra.
Instances local to the bow solver: base, lane, weak sky fields. -/
class Meter (p : Pin s) (F : Type) [NormedCommRing F] [NormedAlgebra 𝓒 F] where
  fits : F → ℝ → Prop
  closed (m) : IsClosed {f | fits f m}
  nonneg {f m} : fits f m → 0 ≤ m
  mono {f m n} : fits f m → m ≤ n → fits f n
  zero : fits 0 0
  one : fits 1 1
  add {f g m n} : fits f m → fits g n → fits (f + g) (max m n)
  mul {f g m n} : fits f m → fits g n → fits (f * g) (m * n)
  smul {f m} (a : 𝓒) : fits f m → fits (a • f) (‖a‖ * m)

section
variable {F : Type} [NormedCommRing F] [NormedAlgebra 𝓒 F]

/-- The statement that the cost is at most `m`.
See the instances below: this is definitionally a bound on the jet(s). -/
def Bill (p : Pin s) [Meter p F] (f : F) (m : ℝ) := Meter.fits p f m

namespace Bill
variable {p : Pin s} [Meter p F] {f g : F} {m n : ℝ}

theorem closed (n) : IsClosed {f : F | Bill p f n} := Meter.closed n

theorem nonneg (h : Bill p f m) : 0 ≤ m := Meter.nonneg h

theorem mono (h : Bill p f m) (k : m ≤ n) : Bill p f n := Meter.mono h k

theorem zero : Bill p (0 : F) 0 := Meter.zero

theorem one : Bill p (1 : F) 1 := Meter.one

theorem add (h : Bill p f m) (k : Bill p g n) :
    Bill p (f + g) (max m n) := Meter.add h k

theorem add' (h : Bill p f m) (k : Bill p g m) :
    Bill p (f + g) m := (h.add k).mono (max_self _).le

theorem smul (h : Bill p f m) (a : 𝓒) :
    Bill p (a • f) (‖a‖ * m) := Meter.smul a h

theorem neg (h : Bill p f m) : Bill p (-f) m := by simpa using h.smul (-1)

theorem sub (h : Bill p f m) (k : Bill p g n) :
    Bill p (f - g) (max m n) := by rw [sub_eq_add_neg]; exact h.add k.neg

theorem sub' (h : Bill p f m) (k : Bill p g m) :
    Bill p (f - g) m := by rw [sub_eq_add_neg]; exact h.add' k.neg

theorem mul (h : Bill p f m) (k : Bill p g n) :
    Bill p (f * g) (m * n) := Meter.mul h k

theorem act (h : Bill p f 1) (k : Bill p g m) :
    Bill p (f * g) m := (h.mul k).mono (one_mul _).le

theorem pow (h : Bill p f m) (n : ℕ) : Bill p (f ^ n) (m ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem unit (h : Bill p (f - 1) m) (hm : m ≤ 1) : Bill p f 1 := by
  rw [← sub_add_cancel f 1]
  exact (h.mono hm).add' one

theorem two : Bill p (2 : F) 1 := one_add_one_eq_two (R := F) ▸ one.add' one
theorem three : Bill p (3 : F) 1 :=
  (show (2 : F) + 1 = 3 by norm_num) ▸ two.add' one

open Filter

theorem series {f : ℕ → F} (h : ∀ i, Bill p (f i) m) (hg : HasSum f g) : Bill p g m := by
  refine (closed m).mem_of_tendsto hg.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact zero.mono (h 0).nonneg
  | succ n ih => rw [Finset.sum_range_succ]; exact add' ih (h n)

theorem rsmul [NormedAlgebra 𝓡 F] [IsScalarTower 𝓡 𝓒 F]
    (h : Bill p f (m * n)) (a : 𝓡) : Bill p (a • f) (‖a‖ * m * n) := by
  rw [mul_assoc]
  simpa using h.smul (algebraMap 𝓡 𝓒 a)

variable [IsUltrametricDist F] [CompleteSpace F]

theorem cubic {a b c : F} (ha : Bill p a m) (hb : Bill p b 1) (hc : Bill p c 1)
    (na : ‖a‖ < 1) (nb : ‖b‖ ≤ 1) (nc : ‖c‖ ≤ 1) (small : m ≤ 1) :
    Bill p (Cub.root a b c) m :=
  Cub.induction na nb nc (closed m) (zero.mono ha.nonneg) fun _ h =>
    ((ha.add (hb.mul (h.pow 2))).add (hc.mul (h.pow 3))).mono (by trop [ha.nonneg, small])

variable [NormOneClass F]

theorem sqrt (h : Bill p (f - 1) m) (hf : ‖f - 1‖ < 1) (small : m ≤ 1) :
    Bill p (Cub.sqrt f - 1) m := by
  have a : Bill p (Cub.half : F) 1 := by
    rw [Cub.half, Algebra.algebraMap_eq_smul_one]
    exact (one.smul _).mono (by trop [])
  rw [Cub.sqrt, add_sub_cancel_left]
  exact ((a.mul h).mono (one_mul _).le).cubic a.neg (zero.mono zero_le_one)
    (Cub.half_small hf) (by rw [norm_neg, Cub.norm_half]) (by simp) small

omit [NormOneClass F] [IsUltrametricDist F]

theorem inverse (h : Bill p f 1) (hf : ‖f - 1‖ < 1) : Bill p (Ring.inverse f) 1 :=
  series (fun _ => ((one.sub h).pow _).mono (by simp)) (hasSum_inverse hf)

theorem delta_inv (h : Bill p (f - 1) m) (hf : ‖f - 1‖ < 1) (small : m ≤ 1) :
    Bill p (Ring.inverse f - 1) m := by
  have k := (((h.unit small).inverse hf).mul h.neg).mono (one_mul _).le
  rwa [neg_sub, mul_sub, mul_one, Ring.inverse_mul_cancel _ (near_unit hf)] at k

end Bill
end

/-! ## The instances -/

section
variable {V : Type} {V₀ : ℕ → Type} [Model V V₀] [NormedAddCommGroup V]
  [NormedSpace 𝓡 V] {b : Tile V}

theorem closedJet {x} (hx : x ∈ b.dom) (P) (m) :
    IsClosed {f : TrigonometricField b | JetBound P f x m} := by
  by_cases h : 0 ≤ m
  · exact (IsTest.jet hx _ h).closed
  have e : {f : TrigonometricField b | JetBound P f x m} =
    ∅ := eq_empty_of_forall_notMem (fun _ j => h j.nonneg)
  rw [e]; exact isClosed_empty

omit [Scale] in
theorem closedAll {ι : Sort*} {X : Type} [TopologicalSpace X]
    {P : X → ι → Prop} (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [ofPred_forall]; exact isClosed_iInter h

end

abbrev Cloud (s : Segment) := TrigonometricField s.flimsy.sky

section
variable [EmissionCurve]

abbrev Pin.skyDir (p : Pin s) := p.dir ×ˢ Column.heightTile.cap

instance (p : Pin s) : Meter p s.Ground where
  fits f m := JetBound p.dir f p.x m
  closed := closedJet p.hx _
  nonneg h := h.nonneg
  mono h k := h.mono k
  zero := (JetBound.const _).mono norm_zero.le
  one := (JetBound.const _).mono norm_one.le
  add h k := h.add k
  mul h k := h.mul k
  smul _ h := (JetBound.const _).mul h

instance (p : Pin s) : Meter p (Cloud s) where
  fits f m := ∀ h ∈ Column.heightTile.dom, JetBound p.skyDir f (p.x, h) m
  closed _ := closedAll fun h => closedAll fun w =>
    closedJet (b := s.flimsy.sky) (x := (p.x, h)) ⟨p.hx, w⟩ _ _
  nonneg h := Column.heightTile.nonempty.elim fun _ w => (h _ w).nonneg
  mono h k _ w := (h _ w).mono k
  zero _ _ := (JetBound.const _).mono norm_zero.le
  one _ _ := (JetBound.const _).mono norm_one.le
  add h k _ w := (h _ w).add (k _ w)
  mul h k _ w := (h _ w).mul (k _ w)
  smul _ h _ w := (JetBound.const _).mul (h _ w)

instance (p : Pin s) : Meter p s.Bulk where
  fits f m := ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    JetBound (s.laneDirs p.dir) (f b i) ((p.x, y), q) m
  closed m := closedAll fun b => closedAll fun i =>
    closedAll fun y => closedAll fun u => closedAll fun q => closedAll fun v =>
    (closedJet (b := s.flimsy.qSlab) (x := ((p.x, y), q)) ⟨⟨p.hx, u⟩, v⟩
      (s.laneDirs p.dir) m).preimage
      (show Continuous (fun f : s.Bulk => f b i) by fun_prop)
  nonneg h := yBand.tile.nonempty.elim fun _ u => qBand.tile.nonempty.elim fun _ v =>
    (h default default _ u _ v).nonneg
  mono h k b i _ u _ v := (h b i _ u _ v).mono k
  zero _ _ _ _ _ _ := (JetBound.const _).mono norm_zero.le
  one _ _ _ _ _ _ := (JetBound.const _).mono norm_one.le
  add h k b i _ u _ v := (h b i _ u _ v).add (k b i _ u _ v)
  mul h k b i _ u _ v := (h b i _ u _ v).mul (k b i _ u _ v)
  smul _ h b i _ u _ v := (JetBound.const _).mul (h b i _ u _ v)

namespace Bill
variable {p : Pin s} {m : ℝ} {z : Set Face}

theorem jet {f : s.Ground} (h : Bill p f m) : JetBound p.dir f p.x m := h

open Topology

theorem via {f g : s.Ground} (h : Bill p f m)
    (hz : z ∈ 𝓝 p.x) (he : s.page.Base z g f) : Bill p g m :=
  h.jet.congr (Filter.eventually_of_mem hz he)

theorem lane {f : s.Bulk} (h : Bill p f m) (b i) {y q}
    (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    JetBound (s.laneDirs p.dir) (f b i) ((p.x, y), q) m :=
  h b i y hy q hq

theorem viaL {f g : s.Bulk} (h : Bill p f m)
    (hz : z ∈ 𝓝 p.x) (he : s.page.Layer z g f) : Bill p g m := by
  intro b i y hy q hq
  refine (h.lane b i hy hq).congr ?_
  exact Filter.eventually_of_mem
    (prod_mem_nhds (prod_mem_nhds hz (yBand.tile.isOpen.mem_nhds hy))
      (qBand.tile.isOpen.mem_nhds hq))
    fun _ k => he _ k.1.1 b i _ k.1.2 _ k.2

end Bill

lemma Pin.facts [Params] [FarApart] [EmissionCurve.Props] (p : Pin s) :
    1 ≤ p.rad ∧ p.rad ≤ scalePowerNorm 1.1 ∧ 1 ≤ p.time ∧ p.time ≤ cost 1 := by
  refine ⟨EmissionCurve.one_le_r _, (EmissionCurve.r_le _).trans (by trop []), ?_⟩
  unfold Pin.time
  split
  · exact ⟨le_rfl, by trop []⟩
  exact ⟨Segment.floor_one, (Segment.floor_le p.hx.1.1).trans (by trop [])⟩

end

/-!
## Basic lab tariffs

The bill rules for differentiation, including meridional, angular and time
differentiation at their respective prices, and through-layer integration.
-/

section
variable {V : Type} {V₀ : ℕ → Type} [Model V V₀] [NormedAddCommGroup V]
  [NormedSpace 𝓡 V]

/-- Differentiation in `v` costs (at most) a factor `r`. -/
private structure Step (P : Set V) (v : V) (r : ℝ) : Prop where
  pos : 0 < r
  mem : ∀ t : 𝓡, ‖t‖ ≤ r⁻¹ → t • v ∈ P

private theorem Step.pd {b : Tile V} {x} {P} {f : TrigonometricField b} {v m r}
    (h : Step P v r) (hf : JetBound P f x m) (hx : x ∈ b.dom) :
    JetBound P (TrigonometricField.pd v f) x (m * r) :=
  TrigonometricField.jet_pd_of_dirDerivWithin hx
    (hf.dirDerivWithin_of_cost v h.pos fun _ e => h.mem _ e.le)

end

variable [EmissionCurve]

namespace Pin

variable (p : Pin s)

/-- Meridian and time derivative price we can use for all grades. -/
abbrev slow := cost 0.002 / p.time

abbrev swivel := ‖physK‖

theorem cap : s.flimsy.cap ⊆ p.dir := by
  unfold dir
  cases p.grade
  · exact Segment.coarse_cap.trans (Segment.coarse_in_far p.hx)
  · exact Segment.coarse_cap
  · exact Subset.refl _

theorem zero : 0 ∈ p.dir := p.cap s.flimsy.zero_mem_cap

omit [EmissionCurve] in
private theorem swivel_pos : 0 < swivel := by trop []

omit [EmissionCurve] in
private theorem slow_pos : 0 < p.slow := by
  unfold slow time
  split
  · trop []
  exact Segment.coarse_pos.trans_le Segment.coarse_bound

private theorem mem_coarse {t x a : 𝓡} (ht : ‖t‖ ≤ p.slow⁻¹) (hx : ‖x‖ ≤ p.slow⁻¹)
    (ha : ‖a‖ ≤ swivel⁻¹) : ((t, x), a) ∈ p.dir := by
  have k := inv_anti₀ (Segment.coarse_pos (t := p.x.1.1)) Segment.coarse_bound
  unfold slow time at ht hx
  unfold dir
  generalize p.grade = g at *
  cases g
  · exact Segment.coarse_in_far p.hx ⟨ht.trans k, hx.trans k, ha⟩
  · exact ⟨ht.trans k, hx.trans k, ha⟩
  · have e : (cost 0.002 / 1)⁻¹ ≤ swivel⁻¹ := by trop []
    exact s.flimsy_cap.mpr ⟨ht.trans e, hx.trans e, ha⟩

omit [EmissionCurve] in
private theorem rest (t : 𝓡) {m : ℝ} (h : 0 < m) : ‖t • (0 : 𝓡)‖ ≤ m⁻¹ := by simp [h.le]

omit [EmissionCurve] in
private theorem move {t : 𝓡} {m : ℝ} (h : ‖t‖ ≤ m) : ‖t • (1 : 𝓡)‖ ≤ m := by simpa

private theorem step_t : Step p.dir Face.et p.slow := ⟨p.slow_pos, fun t h =>
  p.mem_coarse (move h) (rest t p.slow_pos) (rest t swivel_pos)⟩

private theorem step_x : Step p.dir Face.ex p.slow := ⟨p.slow_pos, fun t h =>
  p.mem_coarse (rest t p.slow_pos) (move h) (rest t swivel_pos)⟩

private theorem step_a : Step p.dir Face.ea swivel := ⟨swivel_pos, fun t h =>
  p.mem_coarse (rest t p.slow_pos) (rest t p.slow_pos) (move h)⟩

abbrev laneDir := s.laneDirs p.dir

theorem lane {v} (h : v ∈ p.dir) : ((v, 0), 0) ∈ p.laneDir :=
  ⟨⟨h, yBand.tile.zero_mem_cap⟩, s.flimsy.qBand.tile.zero_mem_cap⟩

private theorem step_lane {v r} (h : Step p.dir v r) : Step p.laneDir ((v, 0), 0) r :=
  ⟨h.pos, fun t ht => by
    change ((_, t • 0), t • 0) ∈ _
    rw [smul_zero]
    exact p.lane (h.mem t ht)⟩

private theorem step_sky {v r} (h : Step p.dir v r) : Step p.skyDir (v, 0) r :=
  ⟨h.pos, fun t ht =>
    ⟨h.mem t ht, show t • 0 ∈ _ by rw [smul_zero]; exact Column.heightTile.zero_mem_cap⟩⟩

end Pin

namespace Bill
variable {p : Pin s} {m : ℝ}

open Bow.Pin

private theorem across {f : s.Bulk} (h : Bill p f m) {v r} (st : Step p.laneDir v r) :
    Bill p (stripMap (TrigonometricField.pd v) f) (m * r) := by
  intro b i y hy q hq
  rw [stripMap_apply]
  exact st.pd (h.lane b i hy hq) ⟨⟨p.hx, hy⟩, hq⟩

private theorem above {f : Cloud s} (h : Bill p f m) {v r} (st : Step p.skyDir v r) :
    Bill p (TrigonometricField.pd v f) (m * r) :=
  fun _ w => st.pd (h _ w) ⟨p.hx, w⟩

theorem dt {f : s.Ground} (h : Bill p f m) : Bill p (s.page.dt f) (m * p.slow) :=
  p.step_t.pd h.jet p.hx

theorem dtL {f : s.Bulk} (h : Bill p f m) : Bill p (s.page.dtL f) (m * p.slow) :=
  h.across (p.step_lane p.step_t)

theorem dtC {f : Cloud s} (h : Bill p f m) :
    Bill p (s.weakColumn.dt f) (m * p.slow) := h.above (p.step_sky p.step_t)

theorem dx {f : s.Ground} (h : Bill p f m) : Bill p (s.page.dx f) (m * p.slow) :=
  p.step_x.pd h.jet p.hx

theorem dxL {f : s.Bulk} (h : Bill p f m) : Bill p (s.page.dxL f) (m * p.slow) :=
  h.across (p.step_lane p.step_x)

theorem da {f : s.Ground} (h : Bill p f m) : Bill p (s.page.da f) (m * swivel) :=
  p.step_a.pd h.jet p.hx

theorem daL {f : s.Bulk} (h : Bill p f m) : Bill p (s.page.daL f) (m * swivel) :=
  h.across (p.step_lane p.step_a)

open Column Filter Topology

theorem dh {f : Cloud s} (h : Bill p f m) :
    Bill p (s.weakColumn.dh f) (m * reach⁻¹) := by
  intro u hu
  -- Height cap is open; take a limit of slightly higher prices.
  refine ⟨((s.weakColumn.dh f).jet ⟨p.hx, hu⟩).reg, fun vs hv => ?_⟩
  refine ge_of_tendsto ((show Tendsto id (𝓝[>] reach⁻¹) (𝓝 reach⁻¹) from
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul m)
    (eventually_nhdsWithin_of_forall ?_)
  intro r hr
  change reach⁻¹ < r at hr
  have st : Step p.skyDir (0, 1) r := by
    refine ⟨(inv_pos.mpr reach_pos).trans hr, fun t ht => ?_⟩
    change (t • 0, t * 1) ∈ _
    rw [smul_zero, mul_one]
    exact ⟨p.zero, ht.trans_lt (by trop [hr, reach_pos])⟩
  exact (h.above st u hu).bound vs hv

theorem lift {f : s.Ground} (h : Bill p f m) :
    Bill p (s.page.lift f) m := by
  intro b i y hy q hq
  rw [show s.page.lift f b i = _ from liftF_apply ..]
  exact TrigonometricField.jet_fst ⟨⟨p.hx, hy⟩, hq⟩
    (TrigonometricField.jet_fst ⟨p.hx, hy⟩ h.jet
      (R := p.dir ×ˢ yBand.tile.cap) fun _ v => v.1) fun _ v => v.1

theorem liftC {f : s.Ground} (h : Bill p f m) :
    Bill p (s.weakColumn.lift f) m :=
  fun _ hu => TrigonometricField.jet_fst ⟨p.hx, hu⟩ h.jet fun _ v => v.1

theorem tr {f : Cloud s} (h : Bill p f m) :
    Bill p (s.weakColumn.tr f) m :=
  TrigonometricField.jet_slice p.hx height_zero
    (h _ height_zero) fun _ v => ⟨v, heightTile.zero_mem_cap⟩

end Bill

/-! ## Primitive through the layer -/

open TrigonometricField

/- Horizontal derivatives commute through the primitive. To accommodate
mixed derivatives of the mounted value, induct externally on order.
For outer vertical derivatives use interpolation: their rate is already
in the cap; pay at the sharpened bound from the rest of the jet
since we have it uniformly over all vertical parameters. -/

namespace Bill
variable {p : Pin s} {f : s.Bulk} {m : ℝ}

private theorem horizontal (h : Bill p f m) {v} (hv : v ∈ p.dir) :
    Bill p (fun b i => TrigonometricField.pd ((v, 0), 0) (f b i)) m := by
  intro b i y hy q hq
  exact TrigonometricField.jet_pd ⟨⟨p.hx, hy⟩, hq⟩ (h.lane b i hy hq) (p.lane hv)

theorem total (h : Bill p f m) : Bill p (s.page.total f) m := by
  change JetBound _ (totalF f) _ _
  refine ⟨((totalF f).jet p.hx).reg, fun vs hv => ?_⟩
  rw [← pds_apply _ _ p.hx]
  induction vs generalizing f with
  | nil => exact point_totalF _ p.hx (fun b i _ hy _ hq => (h.lane b i hy hq).norm)
  | cons _ _ ih =>
    rw [List.forall_mem_cons] at hv
    rw [TrigonometricField.pds, ContinuousLinearMap.comp_apply, pd_through, pd_totalF]
    exact ih (h.horizontal hv.1) hv.2

private def fiber (p : Pin s) := {x : Lane | x ∈ s.flimsy.qSlab.dom ∧ x.1.1 = p.x}

omit [EmissionCurve] in
private theorem vertical (g : TrigonometricField s.flimsy.qSlab) {y q}
    (hy : y ∈ yBand.tile.cap) (hq : q ∈ s.flimsy.qBand.tile.cap) :
    SafeDir (fiber p) g ((0, y), q) :=
  .cap (fun _ h => h.1) ⟨⟨s.flimsy.zero_mem_cap, hy⟩, hq⟩ fun _ h t _ hx =>
    ⟨hx, show _ + t • 0 = p.x by rw [h.2, smul_zero, add_zero]⟩

private theorem mixed (h : Bill p f m) (b i) (vs) (hv : ∀ v ∈ vs, v ∈ p.laneDir) :
    ∀ x ∈ fiber p, ‖TrigonometricField.pds vs (mountF f b i) x‖ ≤ m := by
  induction vs generalizing f with
  | nil =>
    rintro ⟨⟨_, _⟩, _⟩ ⟨hd, rfl⟩
    exact point_mountF _ p.hx (fun b i _ hy _ hq => (h.lane b i hy hq).norm) b i hd.1.2 hd.2
  | cons d ds ih =>
    rw [List.forall_mem_cons] at hv
    obtain ⟨⟨v, y⟩, q⟩ := d
    intro x hx
    rw [TrigonometricField.pds, ContinuousLinearMap.comp_apply,
      show ((v, y), q) = ((v, 0), 0) + ((0, y), q) by simp, pd_add_dir, TrigonometricField.add_apply]
    refine um_add ?_ ?_
    · rw [pd_through, pd_mountF]
      exact ih (h.horizontal hv.1.1.1) hv.2 x hx
    · exact vertical _ hv.1.1.2 hv.1.2 ds m (ih h hv.2) x hx

theorem mount (h : Bill p f m) : Bill p (s.page.mount f) m := by
  intro b i y hy q hq
  have hx : ((p.x, y), q) ∈ s.flimsy.qSlab.dom := ⟨⟨p.hx, hy⟩, hq⟩
  refine ⟨((mountF f b i).jet hx).reg, fun vs hv => ?_⟩
  rw [← pds_apply _ _ hx]
  exact mixed h b i vs hv _ ⟨hx, rfl⟩

end Bill
end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
