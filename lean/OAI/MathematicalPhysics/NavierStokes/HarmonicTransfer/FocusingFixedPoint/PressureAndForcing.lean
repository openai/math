module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Radial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.VacuumTraceComparison

/-!
# Pressure and forcing

Bound the trial forcing using the vacuum trace estimate.
Main lemmas `Bond.pressure_total`, `Bond.gradients`, `Bond.fire_paid`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub,
  map_zero → c_zero

/-!
## Pressure estimates relative to nominal

Evaluate the main term from `Radial`. In the focus region use both
the shape comparison and the extra wall estimate for the stiffness
term; an extra derivative of the coefficient (from reduction on
means) also enjoys the sharper estimate here. Outside that region
either the coefficient or the axial rate is small.

This gives bounds for changes in completed strips after reduction,
and we assemble:
* a leading-term formula in total;
* a bound for the corresponding axial/angular pressure gradient
  effects at each lane.
-/

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

open Real (exp)
open AxisymmetricTransport (padded)

namespace ProfileData

/-- Spatial oscillation term, multiplied by stiffness in the wall equation. -/
def bend (p : ProfileData) := dz (dz (red (red p.X)))

end ProfileData

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

variable [PadPopBounds]

namespace Bond

variable {w : Wind} {p : ProfileData} (z : Bond w p)
include z

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum]
  [NominalLaw] [NomFacts] [Theory] [PadPopBounds] in
theorem bend {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) p.bend
      (min (μ x.1 * chart.ζ x ^ 2) (level x.1 / ‖stiff x.1‖)) := by
  rw [ProfileData.bend]
  rcases le_total (μ x.1 * chart.ζ x ^ 2) (level x.1 / ‖stiff x.1‖) with h | h
  · rw [min_eq_left h]
    pay (red_box (red_box (z.X hx))).dz_box.dz_box
  · rw [min_eq_right h, level, μ, duration, chart_S hx.1]
    exact (z.wall hx).space

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum]
  [NominalLaw] [NomFacts] [Theory] [PadPopBounds] in
theorem strip_lead (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x) (liftY (token b i) * liftY p.bend) (level x.1.1) := by
  have h := ((token_paid b i hx.1).liftY hx.2).mul ((z.bend hx.1).liftY hx.2)
  budget h
  trop [norm_stiff_pos hx.1.1]

omit [WideOnly] in
/-- Replace the true `coef` stiffness by the model stiffness *after reduction*.
Cheap by rates alone outside the focus. -/
private theorem model (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (red (coef b i * liftY (dz (dz (red p.X)))) - liftY (token b i) * liftY p.bend)
      (strict x.1.1) := by
  have hu := (red_box (z.X hx.1)).dz_box.dz_box.liftY hx.2
  have ht := (token_paid b i hx.1).liftY hx.2
  have hb := (z.bend hx.1).liftY hx.2
  by_cases ho : ¬padded b i
  · simp only [coef, ite_eq_right ho, token_off ho, c_zero, zero_mul, sub_zero]
    exact (Pays.zero hx).mono (by trop [])
  have hp := not_not.mp ho
  have hs := norm_stiff_pos hx.1.1
  by_cases hl : exp (0.01 * Ex.P) ≤ ‖x.1.1‖
  · have hc := coef_large hp hx (hl.trans (chart_S hx.1.1).ge)
    budget (red_boxY (hc.mul hu)).sub (ht.mul hb)
    trop [hl, hs, norm_stiff hx.1.1]
  by_cases hz : exp (0.03 * Ex.P) ≤ ‖x.1.2‖
  · budget (red_boxY ((coef_cost b i hx).mul hu)).sub (ht.mul hb)
    have h : min ‖P‖ ‖x.1.2‖ ≤ chart.Z x.1 := (le_max_right ..).trans_eq (chart_Z x.1).symm
    trop [hz, hl, h, (duration_bounds hx.1.1).1, Rectangle.ζ x.1, hs, norm_stiff_le hx.1.1]
  have hf : Focus x.1 := ⟨le_of_not_ge hl, le_of_not_ge hz⟩
  have he : red (liftY (dz (dz (red p.X)))) = liftY p.bend := by
    simp only [← vert_liftY.red, ProfileData.bend, pd_red]
  rw [red_scalar (single_coef b i).sole, he, add_sub_right_comm, ← sub_mul]
  budget ((coef_focus hp hx hf).mul hb).add
    ((coef_focus_dz hp hx hf).mul (plain_relax hu.mean))
  trop [hs]

theorem compare (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (red (intQ (p.g b i) - intQ (nominal.g b i)) +
        liftY (token b i) * liftY p.bend)
      (strict x.1.1) := by
  have h := (red_boxY (z.charge b i hx)).sub (z.model b i hx)
  simp only [c_add, add_sub_assoc, sub_sub_cancel] at h
  pay h

section

omit [PadPopBounds]

theorem g (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.g b i) thin := by
  rw [ProfileData.g]
  pay ((z.m b i hx).mul (z.net b i hx)).neg

theorem crude_g : Crude p.g := by
  intro b i x hx
  pay z.g b i hx

theorem G {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) p.G thin := by
  exact totalV_bound hx (by trop []) fun b i y hy =>
    Pays.intQ (a := atlas b i) (FocusingFixedPoint.good hx.1)
      (fun q hq => z.g b i (x := ((x, y), q)) ⟨⟨hx, hy⟩, hq⟩)

end

private def frame (p : ProfileData) : Grid :=
  fun b => ∑ i, liftY (token b i) * liftY p.bend

omit z [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly] [KPop] [DPop]
  [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] [PadPopBounds] in
private theorem frame_total : totalY (frame p) = stiffness * p.bend := by
  have he (b) : frame p b = if b = .cap then liftY (stiffness * p.bend) else 0 := by
    simp [frame, token, apply_ite liftY, c_zero, ite_mul, liftY_mul, @and_comm (b = .cap),
      ite_and]
  simp [totalY_apply, he, apply_ite (intY _), c_zero, intY_lift_one .cap rfl]

private abbrev dCell (p : ProfileData) : Grid :=
  fun b => red (deltaCells p.g nominal.g b)

private theorem tight {x} (hx : x ∈ win.slab.dom) :
    Covers x (dCell p + frame p) (strict x.1) := by
  intro b y hy
  have h : (x, y) ∈ tileY.dom := ⟨hx, hy⟩
  simp only [Pi.add_apply, dCell, frame, deltaCells_apply, c_add, map_sum, add_assoc,
    ← Finset.sum_add_distrib]
  with_reducible refine Pays.add_same ?_ (Pays.sum h (by trop []) _ (fun i _ => z.compare b i h))
  budget red_boxY (z.crude_g.corr b h)
  trop [duration_le hx.1]

private theorem cover {x} (hx : x ∈ win.slab.dom) :
    Covers x (dCell p) (level x.1) := by
  intro b y hy
  have h : (x, y) ∈ tileY.dom := ⟨hx, hy⟩
  have hf : Pays (chart.boxY (x, y)) (frame p b) (level x.1) :=
    Pays.sum h (by trop []) _ (fun i _ => z.strip_lead b i h)
  have hd := (z.tight hx b hy).sub hf
  rw [Pi.add_apply, add_sub_cancel_right] at hd
  pay hd

/-- Total pressure drop has leading change minus stiffness times bend. -/
theorem pressure_total {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (red (p.G - nominal.G) + stiffness * p.bend)
      (strict x.1) := by
  simp only [ProfileData.G, AxisymmetricTransport.Sheet.G,
    delta_total, ← vert_totalY.red, ← frame_total, ← c_add]
  with_reducible exact (z.tight hx).total

private theorem pressure_prefix (b) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x) (red (startY b (deltaCells p.g nominal.g)))
      (level x.1.1) := by
  rw [← (vert_startY b).red]
  have h := (z.cover hx.1).start b hx.2
  with_reducible exact h

end Bond

/-!
## Trial forcing estimates

All that remains is the vacuum part. We receive this via a per-point
estimate in `Trace`.

For each residual the same gain suffices. The proof for axial drift
compares against exact nominal momentum; the other drifts are
simpler.
-/

namespace Ref

def adv (b i) := (nominal.u b i - rest b i) * dz (nominal.u b i)

omit [WideOnly] [NomFacts] [Theory] [PadPopBounds] in
theorem axial (b i) :
    free b i (nominal.u b i) =
      -(adv b i + nominal.p b i + nominal.rr b i * dz (nominal.Y b i)) := by
  rw [← add_eq_zero_iff_eq_neg]
  simp only [← add_assoc, adv, free_add]
  exact NominalLaw.law.axial b i

end Ref

namespace Bond

variable {w : Wind} {p : ProfileData} (z : Bond w p)
include z

variable [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

theorem wall_force {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (elastic p.X - p.gap) (strict x.1) := by
  have e : elastic p.X - p.gap =
      -((p.pressure .inner - nominal.ip) - (p.pressure .outer - nominal.op) -
        inertia (dt (dt p.X)) +
        (red (p.G - nominal.G) + stiffness * p.bend)) := by
    simp only [elastic_apply, ProfileData.gap, ← NominalLaw.law.compat, ProfileData.bend, c_sub]
    abel
  rw [e]
  exact ((z.pressure_pair hx).add_same (z.pressure_total hx)).neg

variable (b : Block) (i : Strip) {x} (hx : x ∈ tileQ.dom)
include hx

/-- Axial and angular pressure gradient errors. The complete part
of reduced pressure change here has plain estimates, while the tiny
incomplete term, though not plain, is safe after differentiating. -/
private theorem gradients :
    Pays (memBox b i x) (p.pz b i - nominal.p b i) (level x.1.1.1) ∧
    Pays (memBox b i x) (p.pa b i) (level x.1.1.1) := by
  let d := liftY (p.pressure .inner - nominal.ip) + red (startY b (deltaCells p.g nominal.g))
  have pdiff : liftQ (liftY (p.pressure .inner)) + red (mount p.g b i) - nominal.p b i =
      liftQ d + red (crumb p.g b i) := by
    simp only [d, NominalLaw.law.p_eq, liftV_apply, add_sub_add_comm, ← c_sub, delta_start,
      c_add, vert_liftQ.red, add_assoc]
  have hd := ((z.pressure_change hx.1.1).liftY hx.1.2).add_same (z.pressure_prefix b hx.1)
  have hc := z.crude_g.crumbs b i hx
  have hs := (NominalLaw.law.single_p b i).sole
  have hq := hx.2
  constructor
  · have h := congrArg gz pdiff
    simp only [c_add, c_sub, gz_red, ← vert_liftQ.gz, ← vert_liftY.gz, hs.gz_eq] at h
    simp only [ProfileData.pz, inject, ContinuousLinearMap.comp_apply, h]
    budget (((gz_boxY hd).liftQ hq).to_mem _).add hc.dz_mem
    trop [duration_le hx.1.1.1]
  · have h := congrArg da pdiff
    simp only [c_add, c_sub, da_red, ← vert_liftQ.da, ← vert_liftY.da, hs.da_eq, sub_zero] at h
    simp only [ProfileData.pa, inject, ContinuousLinearMap.comp_apply, h]
    budget ((hd.da.liftQ hq).to_mem _).add hc.da
    trop [duration_le hx.1.1.1]

private abbrev trackLevel (b : Block) (i : Strip) (t : 𝓡) :=
  trackUnit b i t / duration t ^ 2

section

omit [PadPopBounds] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

private theorem radial_z :
    Pays (memBox b i x)
      (p.net b i * dz (p.Y b i) - nominal.rr b i * dz (nominal.Y b i))
      (trackLevel b i x.1.1.1) := by
  rw [delta_mul, ← c_sub]
  pay ((z.net b i hx).mul (z.dY b i hx).dz).add
    ((z.d_net b i hx).mul ((NomFacts.baseline.fluid b i hx).slope.to_mem _))

private theorem radial_a :
    Pays (memBox b i x) (p.net b i * da (p.Y b i)) (trackLevel b i x.1.1.1) := by
  have h := (z.dY b i hx).val.da
  simp only [c_sub, (NominalLaw.law.single_Y b i).sole.da_eq, sub_zero] at h
  pay (z.net b i hx).mul h

private theorem adv_u :
    Pays (memBox b i x) (p.adv b i (p.u b i) - Ref.adv b i) (trackLevel b i x.1.1.1) := by
  have e : p.adv b i (p.u b i) - Ref.adv b i =
      p.adv b i (p.u b i - nominal.u b i) + (p.u b i - nominal.u b i) * dz (nominal.u b i) := by
    simp only [ProfileData.adv, Ref.adv, add_sub_right_comm]
    rw [delta_mul]
    simp only [c_sub, (NominalLaw.law.single_u b i).sole.da_eq, sub_zero,
      sub_sub_sub_cancel_right]
    abel
  rw [e]
  pay (z.adv b i hx (z.du_due b i hx)).add
    ((z.du_due b i hx).mul ((paid_dz_u0 b i hx).to_mem _))

private theorem along_u :
    Pays (memBox b i x) (p.along b i (p.u b i)) (velDue b i x.1.1.1) := by
  have e : p.along b i (p.u b i) =
      p.along b i (p.u b i - nominal.u b i) + p.wx b i * dz (nominal.u b i) := by
    simp only [ProfileData.along, c_sub,
      (NominalLaw.law.single_u b i).sole.da_eq, sub_zero, mul_sub]
    abel
  rw [e]
  pay (z.along b i (z.du_due b i hx)).add
    ((z.wx b i hx).mul ((paid_dz_u0 b i hx).to_mem _))

end

private theorem force_u :
    Pays (memBox b i x) (p.kickU b i - free b i (nominal.u b i))
      (gain * (velDue b i x.1.1.1 / duration x.1.1.1)) := by
  rw [ProfileData.kickU, Ref.axial, sub_sub, ← sub_eq_add_neg]
  rw [add_sub_add_comm, add_sub_add_comm]
  budget (z.forceZ b i hx).sub
    (((z.adv_u b i hx).add (z.gradients b i hx).1).add (z.radial_z b i hx))
  trop [duration_le hx.1.1.1]

private theorem force_l :
    Pays (memBox b i x) (p.kickL b i)
      (gain * (velDue b i x.1.1.1 / duration x.1.1.1)) := by
  rw [ProfileData.kickL]
  budget (z.forceA b i hx).sub
    (((z.adv b i hx (z.l b i hx)).add (z.gradients b i hx).2).add (z.radial_a b i hx))
  trop [duration_le hx.1.1.1]

section

omit [PadPopBounds] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

private theorem force_wx :
    Pays (memBox b i x) (p.kickX b i)
      (gain * (threadDue b i x.1.1.1 / duration x.1.1.1)) := by
  rw [ProfileData.kickX]
  pay (z.along_u b i hx).sub (z.adv b i hx (z.wx b i hx))

private theorem force_wa :
    Pays (memBox b i x) (p.kickA b i)
      (gain * (threadDue b i x.1.1.1 / duration x.1.1.1)) := by
  have e : p.adv b i (p.wa b i - 1) = p.adv b i (p.wa b i) := by
    simp only [ProfileData.adv, c_sub, pd_one, Sole.one.da_eq, sub_zero]
  rw [ProfileData.kickA, ← e]
  pay (z.along b i (z.v b i hx)).sub (z.adv b i hx (z.dwa b i hx))

private theorem drift :
    Pays (memBox b i x) (w.drift p b i)
      (gain * (fluxDue b i x.1.1 x.2 / duration x.1.1.1)) := by
  rw [Wind.drift, delta_mul, sub_sub_sub_cancel_right]
  pay ((z.m b i hx).mul (z.du_due b i hx)).add
    ((z.dm b i hx).mul ((paid_u0_sub b i hx).to_mem _))

private theorem cross :
    Pays (memBox b i x) (p.m b i * p.v b i)
      (gain * (fluxDue b i x.1.1 x.2 / duration x.1.1.1)) := by
  pay (z.m b i hx).mul (z.v b i hx)

end

omit hx in
theorem fire_paid :
    (w.fire p).Paid gain where
  wall hx := z.wall_force hx
  lane := by
    intro j b i x hx
    cases j
    · exact z.force_u b i hx
    · exact z.force_l b i hx
    · exact z.force_wx b i hx
    · exact z.force_wa b i hx
    · exact z.drift b i hx
    · exact z.cross b i hx

end Bond

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
