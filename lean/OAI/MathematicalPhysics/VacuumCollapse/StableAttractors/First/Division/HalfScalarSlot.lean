module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfProjection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

/-!
# From matrix slots to scalar modulation

On triple-root supports. Given the slot relation, the symbol inverse
identities on the chart give the corresponding relation for each scalar
gap. Then their sum admits a subprincipal cancellation, under a tangency
hypothesis on the fast test.

Results of main interest:

* `Cone.free_slip`: each root discrepancy is free.
* `Cone.Tangent.delta_ok`: the *actual-size* root frequency sum
  costs nothing extra on the given class of fast tests.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division

set_option autoImplicit false

open Semi Parametrix Tay.Component
open Filter Topology Function Gauge
open Torus hiding Slow D
open scoped Accelerate
attribute [local instance] Run.curr
set_option synthInstance.maxSize 512 -- for the finite product spaces
-- for subsequent formulas involving slips and height

scoped notation "τ" => axis (X 4) 0
local notation "I" => Complex.I

variable [Run]

open Root
variable {b : Board}

namespace Cone
open scoped Est
variable (c : Cone b)

/-- The sign reversing slot i to its future orientation. -/
def σ (i : Port) := sign (c.signs i)

/-- The discrepancy in the **original** orientation. -/
def slip [Cur] (i : Port) (z : Desk) := c.σ i * gap (b.metric z) (c.ζ i z)

/-- Total actual root frequency. -/
def delta [Cur] (z : Desk) := ∑ i, (b.t i * c.σ i) • c.w i z

lemma σ_sq (i : Port) : c.σ i * c.σ i = 1 := by
  unfold σ; cases c.signs i <;> simp [sign]

lemma root_slip [Cur] (i : Port) (z : Desk) :
    c.σ i • c.w i z = freqAt i z.2 - c.slip i z • τ := by
  rw [eq_sub_iff_add_eq, slip, mul_smul, ← smul_add, w, root_gap]
  change c.σ i • c.σ i • _ = _
  rw [smul_smul, c.σ_sq, one_smul]

lemma eastern {z : ℋ Desk} (hz : Live z c.mask) (i : Port) :
    East z b.metric (c.ζ i) := c.east z hz i

lemma terrain {z : ℋ Desk} (hz : Live z c.mask) : Terrain True z := by
  have t := c.window.terrain z hz
  refine ⟨t.here, t.belt, fun _ i => ?_⟩
  have h := (c.east z hz i).hard
  cases he : c.signs i
  · simp only [orient, he, sign, neg_smul, one_smul] at h
    change N.Mag 0 (-(freqAt i z.2).tail) at h
    simpa only [neg_neg] using h.neg
  · simpa [orient, he, sign] using h

/-- Neighborhood conditions for differentiating chart identities. -/
structure Lit [Cur] (z : Desk) : Prop where
  chart (i : Port) : Chart (b.metric z) (c.ζ i z)
  div (i : Port) : divisor (b.metric z) (c.ζ i z) ≠ 0
  rad : radiusSq z ≠ 0
  cell : Beam.torCell z.1 = z.1
  cut : DSS.χBig z.1 = 1

lemma region {z : ℋ Desk} (hz : Live z c.mask) : Ev (∀ᶠ y in 𝓝 z, c.Lit y) := by
  have hs : Ev (∀ i, ∀ᶠ y in 𝓝 z, (c.ζ i y).tail ≠ 0 ∧
      divisor (b.metric y) (c.ζ i y) ≠ 0) := by
    refine eventually_all.mpr fun i => ?_
    have e := c.eastern hz i
    evt [e.chart, e.cov.tail.cont, e.lo.ne_zero, e.divisor_f.cont] with hc ht hn hd
    exact (ht.eventually (eventually_ne_nhds hc.tail)).and
      (hd.eventually (eventually_ne_nhds hn))
  evt [hs, (c.terrain hz).here, b.climate.temporal] with hs hx ht
  filter_upwards [eventually_all.mpr hs, ann_region hx] with y h hh
  exact ⟨fun i => ⟨(ht _ hh.1).1, (h i).1⟩, fun i => (h i).2, hh.2.1,
    hh.2.2.1, hh.2.2.2⟩

lemma lit {z : ℋ Desk} (hz : Live z c.mask) : Ev (c.Lit z) :=
  (c.region hz).mono (fun h => h.self_of_nhds)

/-! ### Matrix denominator -/

/-- Pole-cleared inverse: numerator times suitable scalar so that
right multiplication by ℓ gives slip times identity. -/
def pole [Cur] (i : Port) (z : Desk) : Op :=
  fun k l => ((radiusSq z)⁻¹ * c.σ i * (divisor (b.metric z) (c.ζ i z))⁻¹ *
    res (b.metric z) (c.ζ i z) (unit l) k.1 k.2 : ℝ)

lemma slip_f (i : Port) : c.Paint (c.slip i) :=
  fun _ hz => (Fresh.fixed _).mul (c.eastern hz i).gap_f

lemma pole_f (i : Port) : c.Paint (c.pole i) := by
  intro z hz
  have t := c.terrain hz
  have e := c.eastern hz i
  unfold pole
  est [t.radius_f, e.divisor_f, e.lo, t.radius_mag.2]
  exact e.res_f (.fixed _)

lemma ell_f (i : Port) : c.Paint (ell b.g i) := by
  intro z hz
  have t := c.terrain hz
  refine Fresh.pi _ (fun k => Fresh.pi _ fun l => ?_)
  apply ((t.radius_f.mul ((((fresh_lsym (t.banked b) (t.metric_f b)
    (t.freq_f i) (.fixed (unit l))).apply k.1).apply k.2))).ofReal).congr
  evt [c.region hz] with h
  exact h.mono fun _ hy => ell_eq hy.cell hy.cut ..

lemma pole_entry [Cur] {z : Desk} (hz : c.Lit z) (i : Port) (k l : Key) :
    ∑ j, c.pole i z k j * ell b.g i z j l =
      c.slip i z • (if k = l then (1:ℂ) else 0) := by
  have hr := (expand_unit ⟨res_spec.add (b.metric z) (c.ζ i z), res_spec.smul _ _⟩
    (Tay.lsym (b.metric z) (c.ζ i z) (unit l)) k).symm
  rw [res_spec.left (hz.chart i).temp (hz.chart i).ne, (hz.chart i).q_eq] at hr
  simp only [Pi.smul_apply, smul_eq_mul] at hr
  simp only [pole, ell_eq hz.cell hz.cut, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [show (if k=l then 1 else 0) = Complex.ofReal (unit l k.1 k.2)
      from by simp [unit, apply_ite Complex.ofReal],
    Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have he : Tay.lsym (b.g z.1) (freqAt i z.2) (unit l) =
      Tay.lsym (b.metric z) (c.ζ i z) (unit l) :=
    (lsym_orient (hz.chart i).temp (c.signs i) ..).symm
  rw [he]
  simp only [mul_mul_mul_comm (_ * _ * _) _ (radiusSq z), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun _ _ => mul_comm _ _), hr, slip]
  field_simp [hz.div i, hz.rad]

lemma twice [Cur] {z : Desk} (hz : c.Lit z) (i : Port) (s : Sheet) :
    put i (put i s (c.pole i z)) (ell b.g i z) = c.slip i z • s := by
  funext p
  simp only [put, update_idem, update_self, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, c.pole_entry hz]
  simp [mul_comm]

lemma free_slip (i : Port) : c.Free 0 (c.slip i) := by
  intro a ha
  have hp : c.Paint (fun z => put i (a z) (c.pole i z)) :=
    fun z hz => fresh_put i (ha z hz) (c.pole_f i z hz)
  apply (c.window.put b hp i).congr
  intro z
  refine Ev.mono (Ev.imp_iff.mpr (fun hn => c.lit (z := z) (live_of_nz hn))) ?_
  intro _ h
  by_cases hn : c.mask z = 0
  · simp [hn]
  · rw [c.twice (h hn)]

/-- For differentiating: put as a continuous real bilinear map. -/
private def arm (i : Port) : Sheet →L[ℝ] Op →L[ℝ] Sheet :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((hook i).restrictScalars₁₂ ℝ ℝ)).toContinuousLinearMap

/-- Use the pole identity and its differentiated version. -/
lemma pair_rule (i : Port) {z : ℋ Desk} (hz : Live z c.mask) :
    Ev (∀ s : Sheet, put i (put i s (c.pole i z)) (ell b.g i z) = c.slip i z • s ∧
      ∀ n : D,
      put i (put i s (c.pole i z)) (pd (.inl n) (ell b.g i) z) +
        put i (put i s (pd (.inl n) (c.pole i) z)) (ell b.g i z) =
        pd (.inl n) (c.slip i) z • s) := by
  evt [c.region hz, (c.pole_f i z hz).uc.diff le_top, (c.ell_f i z hz).uc.diff le_top,
    (c.slip_f i z hz).uc.diff le_top] with h hp he hs
  refine fun s => ⟨c.twice h.self_of_nhds i s, fun n => ?_⟩
  have ht := (arm i).hasFDerivAt_of_bilinear
    (((arm i) s).hasFDerivAt.comp _ hp.hasFDerivAt) he.hasFDerivAt
  let ht' := ht.congr_of_eventuallyEq (h.mono fun _ hy => (c.twice hy i s).symm)
  let L : ℝ →L[ℝ] Sheet := (ContinuousLinearMap.id ℝ ℝ).smulRight s
  exact DFunLike.congr_fun
    (ht'.unique (L.hasFDerivAt.comp _ hs.hasFDerivAt)) (axis Desk (.inl n))

/-! ### Lifted amplitudes supported on the cone chart -/

abbrev Lifted := Lift → Sheet

abbrev Surface (q : ℋ Lift) := Over c.mask q

/-- Lifted amplitude living softly over the mask. -/
abbrev Fan (a : ℋ Lifted) := Wide c.Surface a

variable {c} {a : ℋ Lifted}

namespace Surface
variable {q : ℋ Lift} (h : c.Surface q)
include h

lemma lower : Base True q := ⟨c.terrain h.base, h.mild⟩

lemma soft : Soft q := h.lower.soft

lemma paint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℋ (Desk → E)} (ha : c.Paint a) :
    Fresh q (fun y => a y.1) :=
  (Fresh.id h.soft).fst.thenDo (ha _ h.base)

end Surface

lemma Fan.toWide (ha : c.Fan a) : Wide (Base True) a :=
  ha.mono fun _ h => h.lower

def feed (a : Lifted) (i : Port) (E : Desk → Op) : Lifted :=
  fun q => put i (a q) (E q.1)

/-- Correction part of the baton before division by θ. -/
def jitter (F : Desk → X 3) (a : Lifted) (i : Port) (E : Desk → Op) : Lifted :=
  fun q => (-I) • ∑ n, put i (wind F a i n q) (pd (.inl n) E q.1)

lemma Fan.feed_rule (ha : c.Fan a) (i : Port) {E : ℋ (Desk → Op)} (he : c.Paint E) :
    c.Fan (feed a i E) := by
  refine ha.maps (Ev.all fun q hq => by simp [feed, image_eq_zero_of_notMem_tsupport hq]) ?_
  intro q _ h
  exact fresh_put i (ha.fresh q) (h.paint he)

variable (c)

/-- Tangential vector that appears in the summed relation. -/
def shear [Cur] (F : Desk → X 3) (z : Desk) : X 3 :=
  ∑ i, ∑ n, pd (.inl n) (c.slip i) z •
    fderiv ℝ F z (shove i (axis (X 4) n))

/-- Condition: the vector divided by θ has a fresh lift in the
same auxiliary variable as the test. -/
structure Tangent (F : ℋ (Desk → X 3)) (θ : ℋ ℝ) : Prop extends Look b True F θ where
  lifts : ∃ v : ℋ (Lift → X 3),
    (∀ q : ℋ Lift, c.Surface q → Fresh q v) ∧
    ∀ z : ℋ Desk, c.Surface (z, θ⁻¹ • F z) →
      Ev (θ⁻¹ • c.shear F z = v (z, θ⁻¹ • F z))

namespace Tangent
variable {c} {F : ℋ (Desk → X 3)} {θ : ℋ ℝ}
  (h : c.Tangent F θ)

include h

lemma jitter_rule (ha : c.Fan a) (i : Port) {E : ℋ (Desk → Op)} (he : c.Paint E) :
    c.Fan (jitter F a i E) := by
  refine ha.maps (Ev.all fun q hq => by simp [jitter, wind, probe_zero _ _ _ hq]) ?_
  intro q _ hq
  exact (Fresh.fixed _).csmul (Fresh.sum _ fun n =>
    fresh_put i (h.fresh_wind ha.toWide i hq.lower n)
      (hq.paint fun y hy => (he y hy).word [.inl n]))

/-- Without correcting, the put still gains enough to pay 1/θ. -/
lemma pure_slot (ha : c.Fan a) (i : Port) :
    b.ok (fee b.p) (θ⁻¹ • run F θ (feed a i (ell b.g i))) := by
  obtain ⟨_, h₁, h₂⟩ := h.room i
  apply (((h.slot ha.toWide i).soft h₁).sub
    ((h.ok (h.jitter_rule ha i (c.ell_f i)).toWide).soft h₂)).congr
  intro z
  evt [(b.ht i).2.ne_zero] with hn
  simp only [Pi.smul_apply, run, baton, feed, jitter]
  rw [smul_add, smul_smul, smul_smul, add_sub_cancel_right,
    inv_mul_cancel_right₀ hn]

omit h [Run] in
private lemma feed_wind {a : Lifted} (i : Port) (G : Desk → X 3)
    {E : Desk → Op} {q : Lift} (ha : DifferentiableAt ℝ a q)
    (hf : DifferentiableAt ℝ (feed a i E) q) (n : D) :
    wind G (feed a i E) i n q = put i (wind G a i n q) (E q.1) := by
  obtain ⟨z, w⟩ := q
  rw [wind, probe, wind, probe, ← fderiv_right hf, ← fderiv_right ha]
  let L := (arm i).flip (E z)
  have hd := ha.comp w
    ((differentiableAt_const z).prodMk differentiableAt_id)
  exact fderiv_clm L hd _

/-- Scalar-slot expression with derivative term. -/
def strand (c : Cone b) [Cur] (F : Desk → X 3) (θ : ℝ)
    (a : Lifted) (i : Port) (q : Lift) :=
  (b.t i * c.slip i q.1) • a q +
    θ⁻¹ • (-I) • ∑ n, pd (.inl n) (c.slip i) q.1 • wind F a i n q

omit h in
private lemma strand_split (ha : c.Fan a) (i : Port) (q : ℋ Lift) :
    Ev (
      baton F θ (b.t i) i (feed a i (c.pole i)) (ell b.g i) q +
        θ⁻¹ • put i (jitter F a i (c.pole i) q) (ell b.g i q.1) =
      strand c F θ a i q) := by
  have hf := ha.feed_rule i (c.pole_f i)
  evt [(ha.fresh q).uc.diff le_top, (hf.fresh q).uc.diff le_top,
    Ev.imp_iff.mpr fun hq => c.pair_rule i (ha.here (q := q) hq).base] with ha hf hp
  simp only [baton, feed_wind i F ha hf, feed, jitter, strand]
  by_cases hq : q ∈ tsupport a
  swap
  · simp [wind, probe_zero _ _ _ hq, image_eq_zero_of_notMem_tsupport hq]
  rw [(hp hq _).1, mul_smul, add_assoc, ← smul_add]
  congr 2
  rw [put_right i ((-I) • _), map_smul, map_sum, ← smul_add,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun n _ => (hp hq _).2 n)

lemma scalar_slot (ha : c.Fan a) (i : Port) :
    b.ok (fee b.p) (run F θ (strand c F θ a i)) := by
  apply ((h.slot (ha.feed_rule i (c.pole_f i)).toWide i).add
    (h.pure_slot (h.jitter_rule ha i (c.pole_f i)) i)).congr
  intro z
  exact strand_split ha i (z, θ⁻¹ • F z)

/-! ### Summing the scalar-slot relations -/

def edge (a : Lifted) (q : Lift) : X 3 →ₗ[ℝ] Sheet :=
  (-I) • ((fderiv ℝ a q).toLinearMap.comp (LinearMap.inr ℝ Desk (X 3)))

omit h in
private lemma total_strand (c : Cone b) [Cur] (G : Desk → X 3)
    (r : ℝ) (a : Lifted) (q : Lift) :
    ∑ i, strand c G r a i q =
      (∑ i, b.t i * c.slip i q.1) • a q + edge a q (r⁻¹ • c.shear G q.1) := by
  simp only [strand, Finset.sum_add_distrib, Finset.sum_smul]
  congr 1
  rw [← Finset.smul_sum, map_smul, shear, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_comm, map_smul]
  rfl

lemma sum_slip (ha : c.Fan a) :
    b.ok (fee b.p) (fun z => (∑ i, b.t i * c.slip i z) • run F θ a z) := by
  obtain ⟨v, hv, he⟩ := h.lifts
  have hw : c.Fan (fun q => edge a q (v q)) := by
    refine ha.maps (Ev.all fun q hq => by simp [edge, fderiv_of_notMem_tsupport _ hq]) ?_
    intro q _ hq
    exact (Fresh.fixed _).csmul (fresh_df (ha.fresh _)
      ((Fresh.fixed _).pair (hv q hq)))
  apply ((Board.ok.sum (h.scalar_slot ha)).sub (h.ok hw.toWide)).congr
  intro z
  evt [Ev.imp_iff.mpr fun hq => he z (ha.here hq)] with he
  simp only [run, total_strand]
  rw [sub_eq_iff_eq_add, add_right_inj]
  by_cases hq : (z, θ⁻¹ • F z) ∈ tsupport a
  · rw [he hq]
  · simp [edge, fderiv_of_notMem_tsupport _ hq]

lemma delta_ok (ha : c.Fan a) (n : D) :
    b.ok (fee b.p) (fun z => c.delta z n • run F θ a z) := by
  apply ((h.total_ok ha.toWide n).sub ((h.sum_slip ha).soft (Dom.const (τ n)))).congr
  intro z
  evt []
  simp only [total, Pi.smul_apply, delta, Finset.sum_apply, mul_smul, c.root_slip,
    Pi.sub_apply, smul_eq_mul, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  module

omit h in
lemma trivial (c : Cone b) : c.Tangent (fun _ => 0) 1 := by
  refine ⟨Look.trivial .., (fun _ => 0), fun _ _ => .fixed _, ?_⟩
  simp [shear]

end Tangent

end Cone

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division
