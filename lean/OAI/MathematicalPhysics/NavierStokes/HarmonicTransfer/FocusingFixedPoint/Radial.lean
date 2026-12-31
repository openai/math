module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Radius

/-! # The radial coefficient and charge -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub

/-!
## The pressure-density radial coefficient

Write V for the maximum lane speed allowance and H for the extra
early-time allowance (swell). Nominal radial acceleration costs
two time rates times H² and gains thinness. Taking the change, one
term with two speeds is specially visible in fast lanes:
the design speed squared times the axial second derivative of the
area change, divided by nominal squared radius. After subtracting
this term we reduce the cost V² to V H.
-/

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

section

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal]

namespace ProfileData

abbrev liftSpeed (p : ProfileData) (b i) := p.D b i (p.Y b i)
abbrev liftAcc (p : ProfileData) (b i) := p.D b i (p.liftSpeed b i)

omit [Layout] [LayoutBounds] [Nominal] in
private theorem D_sub (p : ProfileData) (b i) (f g) :
    p.D b i (f - g) = p.D b i f - p.D b i g := by
  simp only [D, c_sub, mul_sub, add_sub_add_comm]

omit [Nominal] in
private theorem D_rest (p : ProfileData) (b i) (f) :
    p.D b i (rest b i * f) = rest b i * p.D b i f := by
  simp only [D, pd_mul, da_mul, dt_rest, dz_rest, da_rest, zero_mul, zero_add, mul_add]
  rw [mul_left_comm (p.u b i), mul_left_comm (p.v b i)]

/-- Leading two-speed change of acceleration. -/
def whirl (p : ProfileData) (b i) :=
  rest b i ^ 2 * dz (dz (p.Y b i - nominal.Y b i))

end ProfileData

abbrev refSpeed (b i) := nominal.D b i (nominal.Y b i)
abbrev refAcc (b i) := nominal.D b i (refSpeed b i)

variable [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]
    {w : Wind} {p : ProfileData} (z : Bond w p) (b : Block) (i : Strip) {x} (hx : x ∈ tileQ.dom)

local macro "τ" : term => `(chart.τ x.1.1.1)
local macro "M" : term => `(μ x.1.1.1)
local macro "V" : term => `(spanSpeed b i)
local macro "H" : term => `(swell b i x.1.1.1)

namespace Ref

include hx

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] [Theory] in
theorem slope :
    Pays (chart.boxQ x) (dz (nominal.Y b i)) (thin * (τ * H / V)) := by
  have h := NomFacts.baseline.fluid b i hx
  by_cases ha : Absent x.1.1.1
  · have h' := h.Y.dz_boxQ
    rw [pd_err] at h'
    budget undouble h'
    trop [swell_big (b := b) (i := i) ha]
  · pay h.clear_slope ha

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] [Theory] in
theorem curvature :
    Pays (chart.boxQ x) (dz (dz (nominal.Y b i))) (thin * (τ * H / V) ^ 2) := by
  by_cases ha : Absent x.1.1.1
  · budget (slope b i hx).dz_boxQ
    trop [swell_big (b := b) (i := i) ha]
  · pay (NomFacts.baseline.fluid b i hx).clear_curvature ha

section

omit [Theory]

theorem speed :
    Pays (chart.boxQ x) (refSpeed b i) (thin * H * τ) := by
  have h := (NomFacts.baseline.fluid b i hx).Y.dt_boxQ
  rw [pd_err] at h
  rw [refSpeed, AxisymmetricTransport.Sheet.D]
  pay (undouble h).add ((paid_u0 b i hx).mul (slope b i hx))

theorem speed_z :
    Pays (chart.boxQ x) (dz (refSpeed b i)) (thin * H ^ 2 / V * τ ^ 2) := by
  rw [refSpeed, AxisymmetricTransport.Sheet.D, c_add, pd_comm, pd_mul]
  pay (slope b i hx).dt_boxQ.add
    (((paid_dz_u0 b i hx).mul (slope b i hx)).add ((paid_u0 b i hx).mul (curvature b i hx)))

theorem acc :
    Pays (chart.boxQ x) (refAcc b i) (thin * H ^ 2 * τ ^ 2) := by
  rw [refAcc, AxisymmetricTransport.Sheet.D]
  pay (speed b i hx).dt_boxQ.add ((paid_u0 b i hx).mul (speed_z b i hx))

theorem W :
    Pays (chart.boxQ x) (nominal.W b i) (thin * H * τ) := by
  change Pays _ (refSpeed b i * inv₀ b i) _
  pay (speed b i hx).mul (inv b i hx)

theorem rr :
    Pays (chart.boxQ x) (nominal.rr b i) (thin * H ^ 2 * τ ^ 2) := by
  change Pays _ (refAcc b i * inv₀ b i - nominal.W b i ^ 2) _
  pay ((acc b i hx).mul (inv b i hx)).sub ((W b i hx).pow 2)

end

omit hx [LayoutBounds] [WideOnly] [NomFacts] [Theory] in
theorem sole_speed : Sole (refSpeed b i) :=
  (NominalLaw.law.single_D (NominalLaw.law.single_Y b i) b i).sole

end Ref

namespace Bond

include z

include hx in
theorem adv {f : Lanelet} {a} (h : Pays (memBox b i x) f a) :
    Pays (memBox b i x) (p.adv b i f) (Real.exp (-10) / duration x.1.1.1 * a) := by
  rw [ProfileData.adv]
  budget ((z.ferry b i hx).mul h.dz_mem).add ((z.v b i hx).mul h.da)
  trop [h.nonneg]

variable {a : ℝ} {f : Lanelet}

/-- Even with memory, a material derivative costs at most V × time rate. -/
theorem D (hf : Pays (memBox b i x) f a) :
    Pays (memBox b i x) (p.D b i f) (V * τ * a) := by
  have hx : x ∈ tileQ.dom := hf.mem
  rw [← p.free_plus]
  budget hf.free.add (z.adv b i hx hf)
  trop [hf.nonneg, atlas_speed b i hx.2]

theorem slow (hf : SmoothPrice b i x f a) :
    Pays (memBox b i x) (p.D b i f - rest b i * dz f) (τ * a) := by
  have hx : x ∈ tileQ.dom := hf.val.mem
  simp only [← p.free_plus, free_eq, add_sub_right_comm, sub_add_cancel]
  budget hf.dt.add (z.adv b i hx hf.val)
  trop [hf.val.nonneg]

omit z [Layout] [LayoutBounds] [Challenge] [WideOnly] [KPop]
  [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] in
private theorem D_diff {g} (hg : Sole g) :
    p.D b i f - nominal.D b i g = p.D b i (f - g) + (p.u b i - nominal.u b i) * dz g := by
  rw [p.D_sub]
  simp only [ProfileData.D, AxisymmetricTransport.Sheet.D, hg.da_eq, mul_zero, add_zero, sub_mul]
  abel

include hx

theorem d_speed_main :
    Pays (memBox b i x)
      (p.liftSpeed b i - refSpeed b i - rest b i * dz (p.Y b i - nominal.Y b i))
      (M * τ) := by
  rw [ProfileData.liftSpeed, refSpeed, D_diff b i (NominalLaw.law.single_Y b i).sole,
    add_sub_right_comm]
  pay (z.slow b i (z.dY b i hx).toSmoothPrice).add
    ((z.du_due b i hx).mul ((Ref.slope b i hx).to_mem _))

theorem d_speed :
    Pays (memBox b i x) (p.liftSpeed b i - refSpeed b i) (M * V * τ) := by
  pay recover (z.d_speed_main b i hx) (((paid_rest b i hx).to_mem _).mul (z.dY b i hx).dz)

/-- Apply D to the first-order expansion. This costs V × time rate on its
remainder, by `D`. On the explicit leading term extract a second fast derivative,
using `slow` again (and constancy of the design speed). -/
theorem d_acc_main :
    Pays (memBox b i x)
      (p.liftAcc b i - refAcc b i - p.whirl b i)
      (M * V * τ ^ 2) := by
  have h1 := z.D b i (z.d_speed_main b i hx)
  have h2 := z.slow b i (z.dY b i hx).slope
  have hs := h1.add (((paid_rest b i hx).to_mem _).mul h2)
  simp only [p.D_sub _ _ _ (rest b i * _), p.D_rest, mul_sub, sub_add_sub_cancel,
    ← mul_assoc] at hs
  rw [ProfileData.liftAcc, refAcc, D_diff b i (Ref.sole_speed b i),
    add_sub_right_comm, ProfileData.whirl, sq]
  pay hs.add ((z.du_due b i hx).mul ((Ref.speed_z b i hx).to_mem _))

theorem whirl :
    Pays (memBox b i x) (p.whirl b i) (M * V ^ 2 * τ ^ 2) := by
  unfold ProfileData.whirl
  pay (((paid_rest b i hx).to_mem _).pow 2).mul (z.dY b i hx).slope.dz

private theorem dW :
    Pays (memBox b i x) (p.liftSpeed b i * p.inv b i - nominal.W b i) (M * V * τ) := by
  change Pays _ (_ - refSpeed b i * inv₀ b i) _
  have ds := z.d_speed b i hx
  have s := recover ds ((Ref.speed b i hx).to_mem _)
  rw [delta_mul]
  pay (s.mul (z.d_inv b i hx)).add (ds.mul ((Ref.inv b i hx).to_mem _))

private theorem dW_sq :
    Pays (memBox b i x) ((p.liftSpeed b i * p.inv b i) ^ 2 - nominal.W b i ^ 2)
      (M * V * H * τ ^ 2) := by
  have hw := (Ref.W b i hx).to_mem (atlas b i)
  have hs := recover (z.dW b i hx) hw
  rw [sq_sub_sq]
  pay (hs.add hw).mul (z.dW b i hx)

omit hx z [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] in
private theorem split_net (ac ac0 iv iv0 ww ww0 vv ff ll : Lanelet) :
    ac * iv - ww - vv - ff - (ac0 * iv0 - ww0) - ll * iv0 =
    (ac - ac0 - ll) * iv + (ac0 + ll) * (iv - iv0) - (ww - ww0) - vv - ff := by
  simp only [sub_mul, add_mul, mul_sub]
  abel

/-- Approximation after the principal two-speed cost is subtracted. -/
theorem d_net_main :
    Pays (memBox b i x) (p.net b i - nominal.rr b i - p.whirl b i * inv₀ b i)
      (M * V * H * τ ^ 2) := by
  change Pays _
    (p.liftAcc b i * p.inv b i - (p.liftSpeed b i * p.inv b i) ^ 2 - p.v b i ^ 2 - p.forceR b i -
      (refAcc b i * inv₀ b i - nominal.W b i ^ 2) - _) _
  rw [split_net]
  have a := ((Ref.acc b i hx).to_mem (atlas b i)).add (z.whirl b i hx)
  have h := ((z.d_acc_main b i hx).mul (z.inv b i hx)).add (a.mul (z.d_inv b i hx))
  budget ((h.sub (z.dW_sq b i hx)).sub ((z.v b i hx).pow 2)).sub (z.forceR b i hx)
  trop [duration_le hx.1.1.1]

theorem d_net :
    Pays (memBox b i x) (p.net b i - nominal.rr b i) (M * V ^ 2 * τ ^ 2) := by
  pay recover (z.d_net_main b i hx) ((z.whirl b i hx).mul ((Ref.inv b i hx).to_mem _))

theorem net :
    Pays (memBox b i x) (p.net b i) (thin * H ^ 2 * τ ^ 2) := by
  pay recover (z.d_net b i hx) ((Ref.rr b i hx).to_mem _)

end Bond

end

/-!
## The pressure charge in each strip before reduction

From Radial and density bounds the only dangerous contribution
comes from varying the area with two powers of design speed.
This requires special treatment only in the padding; we can then
replace the height change by the common displacement (use the
singular depth profile).

Here we estimate raw pressure changes on completed strips, modulo the
leading term with true local nominal mass coefficient. Comparing that
coefficient to the model stiffness will require reduction.
-/

open Real (exp)
open AxisymmetricTransport (banked padded)

section

theorem base_vacuum {b i} (hb : ¬banked b i) (hp : ¬padded b i) (x q) :
    baseWeight b i x q = 0 := by
  simp [baseWeight, hb, hp]

theorem base_padded {b i} (hp : padded b i) (x q) :
    baseWeight b i x q ≤ ‖S‖ / ‖P‖ ^ 2 := by
  rw [baseWeight, ite_eq_right (fun h => AxisymmetricTransport.not_banked hp h.1)]
  split <;> trop []

abbrev chargeFee (t : 𝓡) :=
  μ t * exp (-0.38) * chart.τ t ^ 2

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

def coefLane (b : Block) (i : Strip) : Lanelet :=
  nominal.m b i * rest b i ^ 2 * inv₀ b i

def coef (b : Block) (i : Strip) : Belt :=
  if padded b i then intQ (coefLane b i) else 0

variable {b : Block} {i : Strip}

section

omit [WideOnly]

private theorem coefLane_of_mass {x : TZYQ} {a : ℝ}
    (hm : Pays (memBox b i x) (nominal.m b i) a) :
    Pays (memBox b i x) (coefLane b i) (a * spanSpeed b i ^ 2) := by
  have hx : x ∈ tileQ.dom := hm.mem
  unfold coefLane
  budget (hm.mul (((paid_rest b i hx).to_mem _).pow 2)).mul ((Ref.inv b i hx).to_mem _)
  rw [mul_one]

theorem coefLane_cost (hp : padded b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (coefLane b i) ‖S‖ := by
  budget coefLane_of_mass (NomFacts.baseline.mass b i hx)
  trop [base_padded hp x.1.1 x.2]

theorem coefLane_spent (hp : padded b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (coefLane b i) (exp (-0.38) / scar b x.1.2) := by
  by_cases hs : scar b x.1.2 ≤ exp (-0.8 * Ex.P)
  · budget coefLane_cost hp hx
    trop [scar_floor b x.1.2, hs]
  unfold scar at hs ⊢
  split at hs
  · rename_i hb
    have hm := (NomFacts.baseline.heavy hp hx).shade hb
    rw [ite_eq_left hb]
    budget coefLane_of_mass hm
    trop [hs, depth_pos x.1.2]
  · exact (hs le_rfl).elim

end

variable {w : Wind} {p : ProfileData}

def Wind.danger (w : Wind) (p : ProfileData) (b : Block) (i : Strip) :=
  w.ground b i * (p.whirl b i * inv₀ b i)

namespace Bond

variable (z : Bond w p)
include z

private theorem to_danger (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (intQ (p.g b i) - intQ (nominal.g b i) + intQ (w.danger p b i))
      (chargeFee x.1.1) := by
  have hb : intQ (w.boost b i * nominal.rr b i) = 0 := by
    refine boost_zero z.good b i (NominalLaw.law.single_rr b i).sole (fun hx => ?_)
    pay (Ref.rr b i hx).to_mem _
  have hd :
      p.g b i - nominal.g b i + w.danger p b i + w.boost b i * nominal.rr b i =
        -((p.m b i - w.ground b i) * p.net b i +
          w.ground b i * (p.net b i - nominal.rr b i -
            p.whirl b i * inv₀ b i)) := by
    simp only [ProfileData.g, AxisymmetricTransport.Sheet.g, Wind.danger, Wind.ground, Pi.add_apply,
      mul_sub, sub_mul, add_mul]
    abel
  rw [← add_zero (_ + intQ (w.danger p b i)), ← hb]
  simp only [← c_sub, ← c_add, hd]
  refine on_stripe b i hx (by trop []) fun q hq => ?_
  have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
  pay (((z.dm b i hy).mul (z.net b i hy)).add
    ((z.ground b i hy).mul (z.d_net_main b i hy))).neg

private theorem from_danger (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (intQ (w.danger p b i) - coef b i * liftY (dz (dz (red p.X))))
      (chargeFee x.1.1) := by
  by_cases hp : padded b i
  · have hd : w.danger p b i =
        coefLane b i * dz (dz (p.Y b i - nominal.Y b i)) := by
      simp only [Wind.danger, Wind.ground, Pi.add_apply, z.good.boost_pad b i hp, add_zero,
        ProfileData.whirl, coefLane, mul_assoc]
      rw [mul_comm _ (inv₀ b i)]
    simp only [coef, ite_eq_left hp, hd]
    rw [← intQ_mul_liftQ]
    simp only [← c_sub, ← mul_sub, vert_liftY.dz, vert_liftQ.dz]
    refine Pays.intQ (a := atlas b i) (FocusingFixedPoint.good hx.1.1) (fun q hq => ?_)
    have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
    have hc := (coefLane_spent hp hy).mul (z.common hp hy).slope.dz
    rw [inject, ContinuousLinearMap.comp_apply] at hc
    budget hc
    trop [scar_floor b x.2]
  simp only [coef, ite_eq_right hp, zero_mul, sub_zero]
  refine on_stripe b i hx (by trop []) (fun q hq => ?_)
  have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
  rw [Wind.danger]
  budget (z.ground b i hy).mul ((z.whirl b i hy).mul ((Ref.inv b i hy).to_mem _))
  by_cases hb : banked b i
  · trop [span_banked hb]
  · trop [base_vacuum hb hp x.1 q]

theorem charge (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (intQ (p.g b i) - intQ (nominal.g b i) + coef b i * liftY (dz (dz (red p.X))))
      (chargeFee x.1.1) := by
  have h := (z.to_danger b i hx).add_same (z.from_danger b i hx).neg
  rw [neg_sub, ← add_sub_assoc, add_sub_right_comm, add_sub_cancel_right] at h
  exact h

end Bond

end

/-!
## Fast coefficient versus stiffness

Focus region comparison. The nominal shape information and exact pad
moment give a relative approximation in values (plus a small absolute
error); then promote to plain rates by horizontal interpolation.
For the axial derivative itself, use the quietness of nominal mass
and nominal slope.
-/

/-- Model stiffness, assigned to a single strip. -/
def token (b : Block) (i : Strip) : Sea :=
  if b = .cap ∧ i = .pad then stiffness else 0

theorem token_paid (b i) {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (token b i) ‖stiff x.1‖ := by
  rw [token]
  split
  · exact stiff_profile.pays hx
  · exact (Pays.zero hx).mono (norm_nonneg _)

theorem single_stiffness : Single stiffness :=
  ⟨stiff_profile.real, Sole.single_zero _⟩

theorem single_token (b i) : Single (token b i) := by
  rw [token]
  split
  · exact single_stiffness
  · exact Single.zero

variable {b : Block} {i : Strip}

private def piece (b : Block) (t : 𝓡) :=
  if b = .cap then stiff t else 0

private theorem token_eval (hp : padded b i) {x} (hx : x ∈ win.slab.dom) :
    token b i 0 x = piece b x.1 := by
  have hi := (AxisymmetricTransport.padded_iff.mp hp).2
  by_cases hb : b = .cap
  · rw [token, ite_eq_left ⟨hb, hi⟩, stiffness_apply hx, piece, ite_eq_left hb]
  · rw [token, ite_eq_right (fun h => hb h.1), piece, ite_eq_right hb]
    exact (map_zero (algebraMap 𝓡 𝓒)).symm

theorem token_off (hp : ¬padded b i) : token b i = 0 :=
  ite_eq_right (fun h => hp (AxisymmetricTransport.padded_iff.mpr ⟨Or.inr h.1, h.2⟩))

abbrev loss (t : 𝓡) := max (exp (-5)) (exp (-0.010) * ‖stiff t‖)

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [KPop] [DPop] [PadPop] [Vacuum]
    [NominalLaw]

theorem single_coefLane (b i) : Single (coefLane b i) :=
  let sp : Single (rest b i) := ⟨(atlas b i).star_proto, sole_rest b i⟩
  let si : Single (inv₀ b i) :=
    ((Single.ofNat 2).mul (NominalLaw.law.single_Y b i)).inverse
  ((NominalLaw.law.single_m b i).mul (sp.pow 2)).mul si

theorem single_coef (b i) : Single (coef b i) := by
  rw [coef]
  split
  · exact vert_intQ.preservesSingle (single_coefLane b i)
  · exact Single.zero

variable [NomFacts] [Theory]

theorem coef_cost (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x) (coef b i) ‖S‖ := by
  rw [coef]
  split
  · rename_i hp
    exact Pays.intQ (good hx.1.1) (a := atlas b i)
      (fun q hq => coefLane_cost hp (x := (x, q)) ⟨hx, hq⟩)
  · exact (Pays.zero hx).mono (norm_nonneg _)

omit [NomFacts] [Theory] in
private theorem eval_coefLane (hp : padded b i) {x} (hx : x ∈ tileQ.dom) :
    coefLane b i 0 x =
      nominal.m b i 0 x * ((P * x.2 : 𝓡) : 𝓒) ^ 2 * inv₀ b i 0 x := by
  have hm := (NominalLaw.law.single_m b i).sole
  simp only [coefLane, sq, (hm.mul ((sole_rest b i).mul (sole_rest b i))).mul_apply,
    hm.mul_apply, (sole_rest b i).mul_apply, TrigonometricField.mul_apply, rest_apply b i hx,
    LayoutBounds.design_padded hp]

omit [Layout] [LayoutBounds] [Nominal] [Challenge] [KPop] [DPop] [PadPop] [Vacuum]
    [NominalLaw] [NomFacts] [Theory] in
private theorem piece_cost (b t) : ‖piece b t‖ ≤ ‖stiff t‖ := by
  rw [piece]
  split
  · exact le_rfl
  · rw [norm_zero]; positivity

omit [Challenge] [KPop] [DPop] [Vacuum] [NominalLaw] [Theory] in
private theorem scaled_mass (hp : padded b i) {x} (hx : x ∈ tileQ.dom)
    (hf : Focus x.1.1) :
    ‖nominal.m b i 0 x * ((P * x.2 : 𝓡) : 𝓒) ^ 2 -
        ((piece b x.1.1.1 * (x.2 ^ 2 * qPad x.2) : 𝓡) : 𝓒)‖ ≤ loss x.1.1.1 := by
  have hm := (NomFacts.baseline.heavy hp hx).shape hf
  have e :
      piece b x.1.1.1 * (x.2 ^ 2 * qPad x.2) =
      ((if b = .cap then stiff x.1.1.1 * qPad x.2 else 0) / P ^ 2) * (P * x.2) ^ 2 := by
    have hp0 : P ≠ 0 := (cpowN_pos _).ne'
    rw [mul_pow, ← mul_assoc (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ hp0), piece]
    split
    · rw [mul_comm (_ ^ 2), mul_assoc]
    · simp only [zero_mul]
  rw [e, map_mul _ (_ / _), map_pow, ← sub_mul]
  trop [hm, qBand.norm_le hx.2]

variable [PadPopBounds]

omit [Theory] in
private theorem approx_point (hp : padded b i) {x} (hx : x ∈ tileQ.dom)
    (hf : Focus x.1.1) :
    ‖coefLane b i 0 x - ((piece b x.1.1.1 * (x.2 ^ 2 * qPad x.2) : 𝓡) : 𝓒)‖ ≤
      loss x.1.1.1 := by
  have hi : ‖inv₀ b i 0 x - 1‖ ≤ thin := by
    have h := (Ref.inv_sub b i hx).norm 0
    rwa [Pack.sub_apply, TrigonometricField.sub_apply, Pack.one_apply] at h
  have hid : ‖inv₀ b i 0 x‖ ≤ 1 := (Ref.inv b i hx).norm 0
  have e (u v w : 𝓒) : u * w - v = (u - v) * w + v * (w - 1) := by
    rw [sub_mul, mul_sub_one, sub_add_sub_cancel]
  rw [eval_coefLane hp hx, e]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  trop [hi, hid, scaled_mass hp hx hf, PadPopBounds.qPad_le x.2, piece_cost b x.1.1.1,
    qBand.norm_le hx.2]

open Set

omit [Theory] in
private theorem approx_cell (hp : padded b i) {x} (hx : x ∈ tileY.dom)
    (hf : Focus x.1) :
    ‖coef b i 0 x - (piece b x.1.1 : 𝓒)‖ ≤ loss x.1.1 := by
  let d := win.slab.qBand
  have ni := d.ni_interval (coefLane b i 0) hx d.lo_mem d.hi_mem
  have nq : NearlyInternalOn (fun q => q ^ 2 * qPad q) (uIcc d.lo d.hi) :=
    ((RegularOn.id.pow 2).mul (PadPopBounds.qPad_regular.mono (subset_univ _))).ni
  have nq1 : intervalIntegral d.lo d.hi (fun q => q ^ 2 * qPad q) = 1 := PadPopBounds.qPad_moment
  have np := (NearlyInternalOn.const (piece b x.1.1)).mul nq
  have he := intervalIntegral_ofReal np
  rw [intervalIntegral_const_mul nq, nq1, mul_one] at he
  rw [coef, ite_eq_left hp, intQ_apply _ _ hx, ← he, ← intervalIntegral_sub ni np.ofReal]
  apply le_trans _ (mul_le_of_le_one_left (by trop []) d.norm_len : _ ≤ loss x.1.1)
  exact norm_intervalIntegral_le (ni.sub np.ofReal) fun q hq =>
    approx_point hp ⟨hx, d.uIcc_dom hq⟩ hf

theorem coef_focus (hp : padded b i) {x} (hx : x ∈ tileY.dom)
    (hf : Focus x.1) :
    Pays (chart.boxY x) (coef b i - liftY (token b i)) (loss x.1.1) := by
  have s := (single_coef b i).sub (vert_liftY.preservesSingle (single_token b i))
  refine Rectangle.promoteY s.real (a := ‖S‖) (fun y hy => ?_) hx ?_
  · have ht := (token_paid b i hy.1).liftY hy.2
    budget (coef_cost b i hy).sub ht
    exact max_le le_rfl (norm_stiff_le hy.1.1)
  intro y hy ht hz
  rw [s.sole.norm_ev, Pack.sub_apply, TrigonometricField.sub_apply,
    liftY_apply _ _ hy, token_eval hp hy.1]
  refine (approx_cell hp hy (Rectangle.focus hx.1 hy.1 hf ht hz)).trans ?_
  rw [loss, loss, norm_stiff hx.1.1, norm_stiff hy.1.1, Rectangle.near_norm hx.1.1 hy.1.1 ht]

/-! ### Derivative at focus; and large-time decay -/

omit [LayoutBounds] [NomFacts] [Theory] [PadPopBounds] in
private theorem dz_inv (b i) :
    dz (inv₀ b i) =
      -(inv₀ b i * (2 * dz (nominal.Y b i)) * inv₀ b i) := by
  have h := NominalLaw.law.unit_Y b i
  have hh : inv₀ b i * (2 * nominal.Y b i) = 1 := Ring.inverse_mul_cancel _ h
  apply h.mul_right_cancel
  rw [neg_mul, mul_assoc, hh, mul_one]
  have hu := congrArg dz hh
  simp only [two_mul, pd_one, pd_mul, c_add] at hu
  simpa only [two_mul] using eq_neg_of_add_eq_zero_left hu

omit [PadPopBounds] in
theorem coef_focus_dz (hp : padded b i) {x} (hx : x ∈ tileY.dom)
    (hf : Focus x.1) :
    Pays (chart.boxY x) (dz (coef b i)) (exp (-0.4 * Ex.P)) := by
  simp only [coef, ite_eq_left hp, ← vert_intQ.dz]
  refine Pays.intQ (a := atlas b i) (good hx.1.1) (fun q hq => ?_)
  have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
  have hr : dz (rest b i ^ 2) = 0 := by
    simp only [sq, pd_mul, dz_rest, mul_zero, zero_mul, add_zero]
  simp only [coefLane, pd_mul, hr, mul_zero, add_zero, dz_inv]
  have hi := (Ref.inv b i hy).to_mem (atlas b i)
  have hsi := ((hi.mul ((Pays.ofNat hi.mem 2).mul
    ((NomFacts.baseline.fluid b i hy).slope.to_mem _))).mul hi).neg
  have hrp := ((paid_rest b i hy).to_mem (atlas b i)).pow 2
  have hd := (NomFacts.baseline.heavy hp hy).quiet hf
  pay ((hd.mul hrp).mul hi).add (((NomFacts.baseline.mass b i hy).mul hrp).mul hsi)

omit [PadPopBounds] in
theorem coef_large (hp : padded b i) {x} (hx : x ∈ tileY.dom)
    (ht : exp (0.01 * Ex.P) ≤ duration x.1.1) :
    Pays (chart.boxY x) (coef b i) (exp (-0.004 * Ex.P)) := by
  rw [coef, ite_eq_left hp]
  refine on_stripe b i hx (by trop []) (fun q hq => ?_)
  have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
  budget coefLane_of_mass (NomFacts.baseline.mass b i hy)
  trop [load_early (AxisymmetricTransport.not_banked hp) ht]

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
