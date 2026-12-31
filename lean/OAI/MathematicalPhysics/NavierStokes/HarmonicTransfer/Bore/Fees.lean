module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Canvas

/-!
# Local prices after first averaging

`Canvas.fees`: bound field values and first derivatives, both upper
and (axial velocity) lower. Here directions are *not* equal: a nearly
vertical shear has a big derivative which we afford for short times in
an anisotropic norm; we also exploit its structure over long times.

`cuts_hot`: for each high value of the plate heat, choose short-pass
budgets for inner regions and show that the outer region is clear.
-/

open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

open Classical

variable {p : BX}

/-- Price paid by the non-shear part of the flow (not including K slip). -/
def air (p : BX) := if Away p then je (-30000) else je 1.02

@[scoped trop_rule]
theorem air_bounds (p : BX) :
    Trop.Trigger (air p) (je (-30000) ≤ air p ∧ air p ≤ je 1.02) := by
  unfold Trop.Trigger air
  split <;> constructor <;> trop

abbrev sideFee (p) := max (air p) (kPrice p)
abbrev flankFee (p) := max (air p) (‖K‖ * kPrice p)

variable [Cap.Modulation]

namespace Design

variable (d : Design)

/-- Positive axial baseline. -/
def axle (p) := d.headway p + d.shade p ^ 2 * d.plate p.2

abbrev tower (p) :=
  max (max (air p) (‖K‖ ^ 2 * kPrice p)) (dRate * d.heat p.2)

theorem axle_nonneg (hp : p.2 ∈ bore) : 0 ≤ d.axle p :=
  add_nonneg (d.headway_nonneg p) (mul_nonneg (sq_nonneg _) (d.plate_nonneg hp))

theorem axle_norm (hp : p.2 ∈ bore) :
    ‖d.axle p‖ = max ‖d.headway p‖ (‖d.shade p‖ ^ 2 * d.heat p.2) := by
  rw [heat_eq, ← norm_pow, ← norm_mul]
  exact um_add_nonneg (d.headway_nonneg _) (mul_nonneg (sq_nonneg _) (d.plate_nonneg hp))

theorem axle_bounds (hp : p.2 ∈ bore) :
    je 1.005 ≤ ‖d.axle p‖ ∧ d.heat p.2 / ‖kd‖ ≤ ‖d.axle p‖ ∧ ‖d.axle p‖ ≤ peak := by
  rw [d.axle_norm hp]
  have hk := d.heat_le hp
  refine ⟨by trop, ?_, by trop [hk]⟩
  rcases lt_or_ge ‖d.headway p‖ ‖Bd‖ with h | h
  · trop [d.headway_low h]
  · trop [h, hk]

/-- At wall, the plate heat is `peak`; even the lower speed bound
`peak / ‖kd‖` wins because of the exponent gain `b/4` over `K`. -/
theorem axle_gust (hp : p.2 ∈ bore) : ‖K‖ * kPrice p < ‖d.axle p‖ := by
  have h := d.axle_bounds hp
  by_cases hw : wall p.2
  · trop [h, d.heat_wall hp hw]
  · trop [h, gain_out hw]

private theorem cap_surplus (hp : p.2 ∈ bore)
    (hx : Away p ∨ ¬d.cold p.2) : air p < ‖d.axle p‖ := by
  have h := d.axle_bounds hp
  rcases hx with ha | hot
  · rw [air, ite_eq_left ha]
    trop [h]
  · trop [h, show boiling ≤ d.heat p.2 from le_of_not_gt hot]

theorem axle_jet (hp : p.2 ∈ bore) : JetBound (box dRate) d.axle p ‖d.axle p‖ := by
  have inc : box dRate ⊆ box widthRate := box_sub (by trop) (by trop)
  rw [d.axle_norm hp]
  exact ((d.headway_jet p).mono_set inc).add
    ((((d.shade_latch p).rel.pow 2).mono_set inc).mul (d.plate_jet_at hp _))

theorem axle_dx (hp : p.2 ∈ bore) (j) :
    ‖dx j d.axle p‖ ≤ max (air p) (dRate * d.heat p.2) ∧
      (j = 2 → ‖dx j d.axle p‖ ≤ air p) := by
  let H := d.headway
  let R := fun q => d.shade q ^ 2
  let S := fun q : BX => d.plate q.2
  have hH := d.headway_jet p
  have hR : JetBound (box widthRate) R p 1 := (d.shade_latch p).square.jet
  have hS : JetBound (box dRate) S p (d.heat p.2) := d.plate_jet_at hp _
  have h1 : ‖dx j H p‖ ≤ air p :=
    (Asymptotic.CJet.box_dx hH (by trop) j).norm.trans (by trop)
  have h2 : ‖dx j R p * S p‖ ≤ air p := by
    trop [(Asymptotic.CJet.box_dx hR (by trop) j).norm, hS.norm, d.heat_le hp]
  have he : dx j d.axle p = dx j H p + (dx j R p * S p + R p * dx j S p) :=
    ((hH.reg.cdat _).add ((hR.reg.cdat _).mul (hS.reg.cdat _))).eqn
  rw [he]
  constructor
  · trop [h1, h2, hR.norm, (Asymptotic.CJet.box_dx hS (by trop) j).norm]
  · rintro rfl
    rw [show dx 2 S p = 0 from (d.plate_axial hp).eqn, mul_zero, add_zero]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h1 h2)

end Design

open Design

/-- The pointwise bounds used for fast walls.

* `side`: transverse motion.
* `forward`: axial speed where it needs to be positive.
* Derivatives are most expensive in horizontal-to-vertical (tower),
  cheapest in vertical-to-horizontal (side).
-/
structure Fees (d : Design) (U : Flow) (p : BX) : Prop where
  speed : ‖U p‖ ≤ max ‖d.axle p‖ (air p)
  side : tradius (U p) ≤ sideFee p
  forward : Away p ∨ ¬d.cold p.2 → 0 < U p 2 ∧ ‖U p 2‖ = ‖d.axle p‖
  column (j : Fin 3) :
    ‖dx j U p‖ ≤ d.tower p ∧ tradius (dx j U p) ≤ flankFee p
  axial : ‖dx 2 U p‖ ≤ flankFee p ∧ tradius (dx 2 U p) ≤ sideFee p
  temporal :
    ‖ds U p‖ ≤ je 100 * max ‖d.axle p‖ (air p) ∧
    tradius (ds U p) ≤ je 100 * sideFee p

namespace Canvas

variable {d : Design} {U : Flow} (c : Canvas d U)

/-! ### Main speed and remainder

Peel off the foam (actual cap approaching exterior wind, plus averaging
remainder) and wall flow (K slip). All remaining terms are axial and
have a simple speed estimate and triangular derivative estimates.
-/

private def main (p : BX) : 𝓡 :=
  d.axle p + (c.f p - power p.1 * d.pedestal)

private theorem main_jet (hp : p ∈ near) :
    JetBound (box dRate) c.main p ‖d.axle p‖ := by
  unfold main
  jets [d.axle_jet hp.1.2,
    (c.flank.size hp).mono_set (box_sub (r := dRate) (by trop) zero_lt_one),
    power_jet p dRate]
  trop [d.axle_bounds hp.1.2]

private theorem main_diff (hp : p ∈ near) :
    ‖c.main p - d.axle p‖ < ‖d.axle p‖ := by
  rw [main, add_sub_cancel_left]
  trop [d.axle_bounds hp.1.2, (c.flank.size hp).norm, (power_latch p.1).norm]

private theorem main_dx (hp : p ∈ near) (j) :
    ‖dx j c.main p‖ ≤ d.tower p ∧
      (j = 2 → ‖dx j c.main p‖ ≤ air p) := by
  have he : dx j c.main p = dx j d.axle p + dx j c.f p := by
    have ht : HasRegularDerivAlongAt p (0, asymptoticUnitVec j) (fun q => power q.1) 0 :=
      (HasRegularDerivAlongAt.id.fst.after _ (power_regular.regAt univ_mem)).of_eq
        (dirDerivWithin_zero_dir ..)
    refine HasRegularDerivAlongAt.eqn ?_
    unfold main
    jets [ht, (d.axle_jet hp.1.2).reg.cdat (0, asymptoticUnitVec j),
      (c.flank.size hp).reg.cdat (0, asymptoticUnitVec j)]
    simp [dx]
  rw [he]
  have hf := (c.flank.grad hp j).norm
  have ha := d.axle_dx hp.1.2 j
  exact ⟨by trop [hf, ha.1], fun hj => by trop [hf, ha.2 hj]⟩

private def foam (p : BX) :=
  power p.1 • (cap d.crown p - wind p.1 • asymptoticUnitVec 2) + c.rem p

private theorem foam_jet (hp : p ∈ near) :
    JetBound (box dRate) c.foam p (air p / dRate) := by
  unfold air foam
  split
  · rename_i ha
    refine ((c.away hp ha).mono (by trop)).congr ?_
    rcases ha with ha | ha
    · filter_upwards [cap_exterior d.crown hp.1 ha] with q hq
      rw [hq, sub_self, smul_zero, zero_add]
    · filter_upwards [power_early ha] with q hq
      rw [hq, zero_smul, zero_add]
  · have inc : box dRate ⊆ box 1 := box_sub (by trop) zero_lt_one
    jets [power_jet p dRate, (cap_jet d.crown hp.1).mono_set inc,
      Asymptotic.CJet.box_time (wind_jet p.1) dRate, c.size hp]
    trop

private theorem form (hp : p ∈ near) :
    U p = c.main p • asymptoticUnitVec 2 + c.foam p + c.wallFlow p := by
  rw [c.split hp]
  unfold Design.back Design.signal Design.express Design.bias Design.gap main
    Design.axle Design.headway foam
  module

private theorem form_dirDerivWithin (hp : p ∈ near) (v) :
    dirDerivWithin univ v U p =
      dirDerivWithin univ v c.main p • asymptoticUnitVec 2 +
        dirDerivWithin univ v c.foam p + dirDerivWithin univ v c.wallFlow p := by
  have hm := (c.main_jet hp).reg.cdat v
  have hf := (c.foam_jet hp).reg.cdat v
  have hw := (c.gust hp).full.reg.cdat v
  refine (dirDerivWithin_congr_near ?_ _).trans (((hm.smul_const _).add hf).add hw).eqn
  filter_upwards [op_near.mem_nhds hp] with q hq using c.form hq

/-! ### Collect bounds -/

omit [Cap.Modulation] in
private theorem collect {R r : ℝ} {a : 𝓡} {u v w : AsymptoticVector3}
    (he : u = a • asymptoticUnitVec 2 + v + w)
    (ha : ‖a‖ ≤ R) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ R)
    (hl : ∀ i, i ≠ 2 → ‖w i‖ ≤ r)
    (hr : r ≤ R) :
    ‖u‖ ≤ R ∧ tradius u ≤ r := by
  rw [he]
  have h (i) (hi : i ≠ 2) : ‖(a • (asymptoticUnitVec 2 : AsymptoticVector3) + v + w) i‖ ≤ r := by
    simp [asymptoticUnitVec, hi]
    trop [hv, hl i hi, norm_le_pi_norm v i]
  exact ⟨by trop [ha, hv, hw, hr], max_le (h _ (by decide)) (h _ (by decide))⟩

private theorem collect_dirDerivWithin (hp : p ∈ near) {R r : ℝ} (v)
    (ha : ‖dirDerivWithin univ v c.main p‖ ≤ R)
    (hv : ‖dirDerivWithin univ v c.foam p‖ ≤ r)
    (hw : ‖dirDerivWithin univ v c.wallFlow p‖ ≤ R)
    (hl : ∀ i, i ≠ 2 → ‖dirDerivWithin univ v (fun q => c.wallFlow q i) p‖ ≤ r)
    (hr : r ≤ R) :
    ‖dirDerivWithin univ v U p‖ ≤ R ∧ tradius (dirDerivWithin univ v U p) ≤ r :=
  collect (c.form_dirDerivWithin hp v) ha hv hw (fun i hi => by
    rw [← (c.gust hp).full.reg.cdr.dirDerivWithin_apply]
    exact hl i hi) hr

include c

private theorem col (hp : p ∈ near) (j) :
    ‖dx j U p‖ ≤ d.tower p ∧ tradius (dx j U p) ≤ flankFee p :=
  c.collect_dirDerivWithin hp _ (c.main_dx hp j).1
    ((Asymptotic.CJet.box_dx (c.foam_jet hp) (by trop) j).norm.trans (by trop))
    ((Asymptotic.CJet.k_dx (c.gust hp).full j).norm.trans (by trop))
    (fun i hi => (Asymptotic.CJet.k_dx ((c.gust hp).perp i hi) j).norm.trans (by trop))
    (by trop)

private theorem vert (hp : p ∈ near) :
    ‖dx 2 U p‖ ≤ flankFee p ∧ tradius (dx 2 U p) ≤ sideFee p :=
  c.collect_dirDerivWithin hp _ (((c.main_dx hp 2).2 rfl).trans (by trop))
    ((Asymptotic.CJet.box_dx (c.foam_jet hp) (by trop) 2).norm.trans (by trop))
    (((c.gust hp).full.cd k_vertical).norm.trans (by trop))
    (fun i hi => (((c.gust hp).perp i hi).cd k_vertical).norm.trans (by trop))
    (by trop)

private theorem clock (hp : p ∈ near) :
    ‖ds U p‖ ≤ je 100 * max ‖d.axle p‖ (air p) ∧
      tradius (ds U p) ≤ je 100 * sideFee p := by
  have hg := d.axle_gust hp.1.2
  have hw := c.gust hp
  exact c.collect_dirDerivWithin hp _
    ((Asymptotic.CJet.box_ds (c.main_jet hp) (by trop)).norm.trans (by trop))
    ((Asymptotic.CJet.box_ds (c.foam_jet hp) (by trop)).norm.trans (by trop))
    ((Asymptotic.CJet.box_ds (hw.full.mono_set k_box) (by trop)).norm.trans (by trop [hg]))
    (fun i hi => (Asymptotic.CJet.box_ds ((hw.perp i hi).mono_set k_box)
      (by trop)).norm.trans (by trop))
    (by trop [hg])

theorem fees (hp : p ∈ near) : Fees d U p := by
  have hg := d.axle_gust hp.1.2
  have hw := c.gust hp
  obtain ⟨hs, ht⟩ := collect (R := max ‖d.axle p‖ (air p)) (r := sideFee p)
    (c.form hp)
    ((c.main_jet hp).norm.trans (le_max_left ..))
    ((c.foam_jet hp).norm.trans (by trop))
    (hw.full.norm.trans (by trop [hg]))
    (fun i hi => (hw.perp i hi).norm.trans (by trop))
    (by trop [hg])
  refine ⟨hs, ht, fun hx => ?_, c.col hp, c.vert hp, c.clock hp⟩
  have h : ‖U p 2 - d.axle p‖ < ‖d.axle p‖ := by
    rw [c.form hp]
    simp only [Pi.add_apply, Pi.smul_apply, asymptoticUnitVec,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [add_sub_right_comm, add_sub_right_comm (c.main p)]
    trop [hg, d.cap_surplus hp.1.2 hx, c.main_diff hp, (c.foam_jet hp).norm, hw.full.norm,
      norm_le_pi_norm (c.foam p) 2, norm_le_pi_norm (c.wallFlow p) 2]
  have hh : d.axle p - U p 2 < d.axle p :=
    col_lt (d.axle_nonneg hp.1.2) (by rwa [norm_sub_rev])
  exact ⟨(sub_lt_self_iff _).mp hh, by trop [h]⟩

end Canvas

/-! ### Fees applied to general directions -/

section
omit [Cap.Modulation]

@[scoped trop_rule]
theorem tradius_add (x y : AsymptoticVector3) :
    tradius (x + y) ≤ max (tradius x) (tradius y) := by
  rw [tradius, Pi.add_apply, Pi.add_apply]
  trop

@[scoped trop_rule]
theorem tradius_sub (x y : AsymptoticVector3) :
    tradius (x - y) ≤ max (tradius x) (tradius y) := by
  rw [tradius, Pi.sub_apply, Pi.sub_apply]
  trop

@[scoped trop_rule]
theorem tradius_smul (c : 𝓡) (x : AsymptoticVector3) :
    tradius (c • x) = ‖c‖ * tradius x := by
  rw [tradius, Pi.smul_apply, Pi.smul_apply]
  trop

theorem side_le {x : AsymptoticVector3} {i} (hi : i ≠ 2) : ‖x i‖ ≤ tradius x := by
  fin_cases i
  · exact le_max_left ..
  · exact le_max_right ..
  · contradiction

end

variable {d : Design} {U : Flow}

theorem Fees.pd_fee (h : Fees d U p) (v : AsymptoticVector3) :
    ‖pd U p v‖ ≤ max (d.tower p * tradius v) (flankFee p * ‖v 2‖) ∧
    tradius (pd U p v) ≤ max (flankFee p * tradius v) (sideFee p * ‖v 2‖) := by
  rw [pd_eq, Fin.sum_univ_three]
  constructor
  · trop [(h.column 0).1, (h.column 1).1, h.axial.1]
  · trop [(h.column 0).2, (h.column 1).2, h.axial.2]

/-! ## Budgets over short passes -/

section
omit [Cap.Modulation]

/-- First-coordinate errors through one derivative. -/
def mist (p : BX) : ℝ := if wall p.2 then Real.exp (-0.001) else Real.exp (-0.2)

@[scoped trop_rule]
theorem mist_bounds (p : BX) :
    Trop.Trigger (mist p) (Real.exp (-0.2) ≤ mist p ∧ mist p ≤ Real.exp (-0.001)) := by
  unfold Trop.Trigger mist
  split <;> constructor <;> trop

theorem mist_clear (ho : ¬wall p.2) : mist p = Real.exp (-0.2) := ite_eq_right ho

abbrev grain := je (-0.002)

end

/-- Pointwise price budget for a short pass. `σ` is duration scale;
`w` the weight of the axial direction. `mist` is already
smaller than `sideFee`. -/
def Short (d : Design) (p : BX) (σ w : ℝ) : Prop :=
  1 ≤ w ∧ w ≤ ‖emissionTimescale‖ ∧ 0 < σ ∧
  flankFee p ≤ grain / σ ∧ d.tower p ≤ grain / σ * w ∧
  sideFee p * w ≤ grain / σ

section
omit [Cap.Modulation]

theorem short_cold (hp : p.2 ∈ bore) (hc : d.cold p.2) :
    Short d p (je (-10)) 1 := by
  have hg := gain_out (d.cold_nonwall hp hc)
  refine ⟨le_rfl, by trop, Real.exp_pos _, ?_, ?_, ?_⟩ <;>
    trop [show d.heat p.2 < boiling from hc, hg]

/-- Valuation speed floor on a hot path of heat `b`. -/
abbrev floorRate (b : ℝ) := b / ‖kd‖

/-- Ordinary exterior: away from the cap, no wall packet. -/
def Clear (p : BX) := Away p ∧ ¬wall p.2

@[scoped trop_rule]
theorem sideFee_le_flank (p) : sideFee p ≤ flankFee p := by trop

theorem Clear.fees (h : Clear p) :
    flankFee p ≤ je (-30000) ∧ mist p = Real.exp (-0.2) := by
  have ha : air p = _ := ite_eq_left h.1
  exact ⟨by trop [gain_out h.2, ha], mist_clear h.2⟩

/-- The two cut levels for short passes followed or preceded by ordinary
exterior. We'll split at the levels in both signs. -/
structure Cuts (d : Design) (b : ℝ) where
  lo : ℝ
  hi : ℝ
  lowWeight : ℝ
  midWeight : ℝ
  low {p : BX} : p.2 ∈ bore → d.heat p.2 = b →
    Short d p (lo / floorRate b) lowWeight
  mid {p : BX} : p.2 ∈ bore → d.heat p.2 = b → lo ≤ ‖p.2 2‖ →
    Short d p (hi / floorRate b) midWeight
  high {p : BX} : p.2 ∈ bore → d.heat p.2 = b → hi ≤ ‖p.2 2‖ → Clear p

-- On the shorter pass (axial window just beyond the inner wall core),
-- weight `‖K‖` handles even worst-case K slip by the gain `b/4`.
-- On the longer pass (window just beyond the whole wall), we are
-- assuming we stay out of the inner core; there's plenty of decay in
-- K slip. Here we have to reduce the weight so transverse speed errors
-- times weight are still affordable, even with crude cap bounds.
private theorem cuts_peak (d : Design) : Nonempty (Cuts d peak) := by
  let a := Real.exp (0.11 * Ex.b)
  let b := Real.exp (0.76 * Ex.b)
  refine ⟨⟨a, b, ‖K‖, ‖K‖ * Real.exp (-Ex.b), ?_, ?_, ?_⟩⟩
  · intro p _ h
    exact ⟨by trop, by trop, by trop, by trop, by trop [h], by trop⟩
  · intro p _ h hz
    have hg := gain_outer (x := p.2) (by trop [hz])
    exact ⟨by trop, by trop, by trop, by trop [hg], by trop [h, hg], by trop [hg]⟩
  · intro p _ _ hz
    exact ⟨.inl (by trop [hz]), fun hw => by trop [hz, hw.2]⟩

-- With smaller heat than the peak there's no wall issue; a single budget
-- for a pass up to just beyond the cap width is enough.
theorem cuts_hot (d : Design) {b : ℝ} (hb : boiling ≤ b) : Nonempty (Cuts d b) := by
  by_cases h : b = peak
  · exact h.symm ▸ cuts_peak d
  have hnowall (p : BX) (hp : p.2 ∈ bore) (he : d.heat p.2 = b) : ¬wall p.2 :=
    fun hw => h (he.symm.trans (d.heat_wall hp hw))
  let j := je 0.00002
  let w := je 0.01
  have low : ∀ {p : BX}, p.2 ∈ bore → d.heat p.2 = b →
      Short d p (j / floorRate b) w := by
    intro p hp he
    have hg := gain_out (hnowall p hp he)
    exact ⟨by trop, by trop, by trop [hb], by trop [hb, hg],
      by trop [hb, hg, he], by trop [hb, hg]⟩
  refine ⟨⟨j, j, w, w, low, fun hp he _ => low hp he, ?_⟩⟩
  intro p hp he hz
  exact ⟨.inl (by trop [hz]), hnowall p hp he⟩

end

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
