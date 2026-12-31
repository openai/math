module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.BasicToolsAndLaneEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packet.Pays.CostAlgebraAboutOne
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution

/-!
# Through-stack moments and lane radii

For any trial:

* gain in mass/current errors, particularly their angular means
* control of height outside and inside; common displacement at leading order
  for the remote padded lanes
* inverse-radius and stress-thread estimates

See particularly `Test`, `Bond.dY`, `Bond.common`. This feeds two branches:
vacuum traces (`Trace`) and the radial coefficient (`Radial`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub

/-!
## Through-stack mass and current

We must get quite small errors despite the rough memory bounds
(on the divergence terms in density). For complete integrals the
derivative falls at plain cost; in addition, in the angular mean,
the angular divergence disappears.

Here we estimate the two moments and the partial vertical densities
that determine heights.
-/

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

open Real (exp)

section
open Trop (Trigger)

/-- Effective mass error coefficient per block. Above spin there is no
compact population; all errors enjoy at least this much gain. -/
def badge (b : Block) :=
  if Block.spin < b then exp (-0.8 * Ex.P) else exp (-0.38)

omit [Scale] in
theorem badge_rule (b) :
    Trop.Trigger (badge b) (exp (-0.8 * Ex.P) ≤ badge b ∧ badge b ≤ exp (-0.38)) := by
  unfold Trop.Trigger badge
  split <;> constructor <;> trop []

attribute [scoped trop_rule] badge_rule

theorem badge_load (b i t) :
    spanSpeed b i * load b i t * swell b i t ^ 4 ≤ badge b * exp (-0.03) := by
  unfold badge
  split
  · rename_i hb
    have h : ¬ AxisymmetricTransport.banked b i := by
      intro k
      obtain ⟨rfl | rfl, _⟩ := AxisymmetricTransport.banked_iff.mp k
      · exact (by decide : ¬ Block.spin < Block.core) hb
      · exact lt_irrefl _ hb
    trop [load_high h t]
  trop []

variable [Layout] [LayoutBounds] [Nominal]
variable {w : Wind} {p : ProfileData}

/-- Test moments: mass itself, or axial flux. -/
structure Test (z : Bond w p) (f g : Bulk) : Prop where
  sole (b i) : Sole (g b i)
  ref (b i) {x} : x ∈ tileQ.dom →
    Pays (chart.boxQ x) (g b i) (spanSpeed b i)
  shift (b i) {x} : x ∈ tileQ.dom →
    Pays (memBox b i x) (f b i - g b i)
      (velCost (z.fund x.1.1.1) b i x.1.1.1)

-- Standard data for using the nominal laws on trials
variable [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

namespace Test

variable {z : Bond w p} {f g : Bulk}

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] in
theorem one (z : Bond w p) : Test z 1 1 where
  sole _ _ := Sole.one
  ref b i _ hx := (Pays.one hx).mono (spanSpeed_rule b i).1
  shift _ _ _ hx := by
    rw [sub_self]
    exact (Pays.zero hx).mono (by trop [])

omit [Theory] in
theorem flux (z : Bond w p) : Test z p.u nominal.u where
  sole b i := (NominalLaw.law.single_u b i).sole
  ref := paid_u0
  shift := z.du

variable (h : Test z f g)
include h

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] in
theorem f_pay (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (f b i) (spanSpeed b i) := by
  pay recover (h.shift b i hx) ((h.ref b i hx).to_mem _)

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem crude : Crude (p.m * f) := by
  intro b i _ hx
  rw [Pi.mul_apply, Pi.mul_apply]
  pay (z.m b i hx).mul (h.f_pay b i hx)

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] in
/-- Integration by parts. Move divergence outside the lane integral;
when derivatives hit the reference test instead, that too has plain cost.
Single-label nature is essential for the boost cancellation. -/
private theorem identity (b i) :
    intQ (p.m b i * f b i) - intQ (nominal.m b i * g b i) +
      da (intQ (z.fluxA b i * g b i)) =
    intQ (p.m b i * (f b i - g b i) + z.fluxZ b i * dz (g b i)) +
      intQ (z.start b i * g b i) - dz (intQ (z.fluxZ b i * g b i)) := by
  have hb : intQ (w.boost b i * g b i) = 0 := by
    refine boost_zero z.good b i (h.sole b i) (fun hx => ?_)
    pay (h.ref b i hx).to_mem _
  rw [← sub_zero (intQ (p.m b i * f b i)), ← hb]
  simp only [← vert_intQ.da, ← vert_intQ.dz, ← c_sub, ← c_add]
  refine congrArg intQ ?_
  simp only [da_mul, (h.sole b i).da_eq, pd_mul, z.mass, Wind.ground, Pi.add_apply]
  ring

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] in
private theorem woven (b i) {x} (hx : x ∈ tileY.dom)
    {a : Lanelet} (ha : ∀ q ∈ qBand.dom,
      Pays (memBox b i (x, q)) a (fluxCost (z.fund x.1.1) b i x.1 q)) :
    Pays (chart.boxY x) (intQ (a * g b i)) (z.fund x.1.1 * badge b) := by
  refine on_stripe b i hx (by trop []) (fun q hq => ?_)
  have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
  budget (ha q hq).mul ((h.ref b i hy).to_mem _)
  trop [badge_load b i x.1.1]

section

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw]

/-- Increment modulo an angular divergence costs an extra time rate. -/
private theorem fast (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (intQ (p.m b i * f b i) - intQ (nominal.m b i * g b i) +
        da (intQ (z.fluxA b i * g b i)))
      (z.fund x.1.1 * badge b * chart.τ x.1.1) := by
  rw [h.identity, sub_eq_add_neg]
  refine Pays.add_same (Pays.add_same ?_ ?_) (Pays.neg ?_)
  · refine on_stripe b i hx (by trop []) (fun q hq => ?_)
    have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
    budget ((z.m b i hy).mul (h.shift b i hy)).add
      ((z.paid_fluxZ b i hy).mul ((h.ref b i hy).dz_boxQ.to_mem _))
    trop [badge_load b i x.1.1]
  · refine spend b i hx (launch_budget b i hx.1) (by trop []) (by trop []) (fun q hq => ?_)
    have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
    pay (z.paid_start b i hy).mul ((h.ref b i hy).to_mem _)
  · have hz := h.woven b i hx (fun q hq => z.paid_fluxZ b i (x := (x, q)) ⟨hx, hq⟩)
    pay hz.dz_boxY

theorem strip (b i) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (intQ (p.m b i * f b i) - intQ (nominal.m b i * g b i))
      (z.fund x.1.1 * badge b) := by
  have ha := h.woven b i hx (fun q hq => z.paid_fluxA b i (x := (x, q)) ⟨hx, hq⟩)
  have hs := (h.fast b i hx).sub ha.da
  rw [add_sub_cancel_right] at hs
  pay hs

theorem cells (b) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (deltaCells (p.m * f) (nominal.m * g) b) (z.fund x.1.1 * badge b) := by
  simp only [deltaCells_apply, Pi.mul_apply]
  refine Pays.add_same ?_ (Pays.sum hx (by trop []) _ (fun i _ => h.strip b i hx))
  pay h.crude.corr b hx

theorem mean_cells (b) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (mean (deltaCells (p.m * f) (nominal.m * g) b))
      (z.fund x.1.1 * exp (-0.38) * chart.τ x.1.1) := by
  simp only [deltaCells_apply, c_add, map_sum, Pi.mul_apply]
  refine Pays.add_same ?_ (Pays.sum hx (by trop []) _ (fun i _ => ?_))
  · budget (h.crude.corr b hx).mean
    trop [duration_le hx.1.1]
  · have h' := (h.fast b i hx).mean
    simp only [c_add, mean_da, add_zero] at h'
    pay h'

theorem covers {x} (hx : x ∈ win.slab.dom) :
    Covers x (deltaCells (p.m * f) (nominal.m * g)) (z.fund x.1 * exp (-0.38)) := by
  intro b y hy
  have hxy : (x, y) ∈ tileY.dom := ⟨hx, hy⟩
  pay h.cells b hxy

end

omit [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem total {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x)
      (totalV (p.m * f) - AxisymmetricTransport.total (nominal.m * g))
        (z.fund x.1 * exp (-0.38)) := by
  rw [delta_total]
  exact (h.covers hx).total

omit [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem mean_total {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (mean (totalV (p.m * f) - AxisymmetricTransport.total (nominal.m * g)))
      (z.fund x.1 * exp (-0.38) * chart.τ x.1) := by
  rw [delta_total, ← vert_totalY.mean]
  refine Covers.total fun b y hy => ?_
  have hxy : (x, y) ∈ tileY.dom := ⟨hx, hy⟩
  exact h.mean_cells b hxy

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] in
/-- Size of the actual moment itself. -/
theorem size {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (totalV (p.m * f)) thin := by
  refine totalV_bound hx (by trop []) fun b i y hy => ?_
  have hxy : (x, y) ∈ tileY.dom := ⟨hx, hy⟩
  rw [Pi.mul_apply, Pi.mul_apply]
  refine on_stripe b i hxy (by trop []) (fun q hq => ?_)
  have ht : ((x, y), q) ∈ tileQ.dom := ⟨hxy, hq⟩
  pay (z.m b i ht).mul (h.f_pay b i ht)

end Test

namespace Bond

variable (z : Bond w p)
include z

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem cells_m (b) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x)
      (deltaCells p.m nominal.m b) (z.fund x.1.1 * badge b) := by
  simpa only [mul_one] using (Test.one z).cells b hx

section
variable {x} (hx : x ∈ win.slab.dom)
include hx

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem covers_m :
    Covers x (deltaCells p.m nominal.m) (z.fund x.1 * exp (-0.38)) := by
  simpa only [mul_one] using (Test.one z).covers hx

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem N : Pays (chart.box x) p.N thin := by
  simpa only [ProfileData.N, mul_one] using (Test.one z).size hx

theorem J : Pays (chart.box x) p.J thin := (Test.flux z).size hx

omit [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem dN : Pays (chart.box x) (p.N - nominal.N) (z.fund x.1 * exp (-0.38)) := by
  simpa only [ProfileData.N, AxisymmetricTransport.Sheet.N, mul_one] using (Test.one z).total hx

omit [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem mean_dN :
    Pays (chart.box x) (mean (p.N - nominal.N))
      (z.fund x.1 * exp (-0.38) * chart.τ x.1) := by
  simpa only [ProfileData.N, AxisymmetricTransport.Sheet.N, mul_one] using (Test.one z).mean_total hx

theorem mean_dJ :
    Pays (chart.box x) (mean (p.J - nominal.J))
      (z.fund x.1 * exp (-0.38) * chart.τ x.1) :=
  (Test.flux z).mean_total hx

end

end Bond

end

/-!
## Plain bounds for the reduction operators
-/

section

section

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {f : Packet b}

variable {P : Set X} {x : X} {a : ℝ}

private theorem plain_boost (h : Pays (.box P x) f a) :
    Pays (.box P x) (boost f) a := by
  refine ⟨h.mem, fun i => ?_⟩
  refine Key.Test.mono ((h.test i).smul _) ?_
  by_cases hi : Label.low i
  · simp only [hi.cr_eq, norm_one, one_mul, le_rfl]
  · simp [Key.box, LWeight.low, hi]

variable [Frame X]

private theorem plain_red (h : Pays (.box P x) f a)
    (g : Pays (.box P x) (dz f) a) : Pays (.box P x) (red f) a := by
  rw [red_eq, pd_mean]
  exact (plain_relax g.mean).add_same h.pane

private theorem plain_gz (h : Pays (.box P x) f a)
    (g : Pays (.box P x) (dz f) a) : Pays (.box P x) (gz f) a := by
  rw [gz_eq, pd_pane]
  exact (plain_boost h.mean).add_same g.pane

/-- Pulling out a scalar coefficient. -/
theorem red_scalar (h : Sole f) (g : Packet b) :
    red (f * g) = f * red g + dz f * relax (mean g) := by
  refine Pack.ext fun i => ?_
  simp only [red_apply, Pack.add_apply, h.mul_apply, h.dz.mul_apply, relax_apply, mean_apply]
  split
  · rw [TrigonometricField.dz, TrigonometricField.pd_mul, smul_add, ← mul_smul_comm, ← mul_smul_comm,
      add_comm]
    rfl
  · rw [smul_zero, mul_zero, add_zero]

end

variable {c : Chart} {b : Tile TZ} {a : ℝ}

theorem red_box {f : Packet b} {x} (h : Pays (c.box x) f a) :
    Pays (c.box x) (red f) a :=
  plain_red h (h.dz_box.mono (mul_le_of_le_one_left h.nonneg (c.ζ_lt_one x).le))

theorem gz_box {f : Packet b} {x} (h : Pays (c.box x) f a) :
    Pays (c.box x) (gz f) a :=
  plain_gz h (h.dz_box.mono (mul_le_of_le_one_left h.nonneg (c.ζ_lt_one x).le))

theorem red_boxY {f : b.Ypk} {x} (h : Pays (c.boxY x) f a) :
    Pays (c.boxY x) (red f) a :=
  plain_red h (h.dz_boxY.mono (mul_le_of_le_one_left h.nonneg (c.ζ_lt_one x.1).le))

theorem gz_boxY {f : b.Ypk} {x} (h : Pays (c.boxY x) f a) :
    Pays (c.boxY x) (gz f) a :=
  plain_gz h (h.dz_boxY.mono (mul_le_of_le_one_left h.nonneg (c.ζ_lt_one x.1).le))

end

/-!
## Through-current change and edge height estimates
-/

section

namespace Ref

variable [Nominal]

/-- Nominal wall data in the same notation as for actual interfaces. -/
abbrev y : Side → Sea
  | .inner => nominal.iY
  | .outer => nominal.oY

abbrev f : Side → Sea
  | .inner => nominal.iF
  | .outer => nominal.oF

abbrev p : Side → Sea
  | .inner => nominal.ip
  | .outer => nominal.op

end Ref

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

namespace Ref

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] [Theory] in
theorem paid_y (e) {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (2 * y e - 1) thin := by
  cases e
  · exact (NomFacts.baseline.edge hx).iY
  · exact (NomFacts.baseline.edge hx).oY

section

omit [LayoutBounds] [WideOnly] [NomFacts] [Theory]

theorem single_y (e) : Single (y e) := by
  cases e
  · exact NominalLaw.law.single_iY
  · exact NominalLaw.law.single_oY

theorem single_f (e) : Single (f e) := by
  cases e
  · exact NominalLaw.law.single_iF
  · exact NominalLaw.law.single_oF

theorem current :
    ContinuationToEmission.current nominal.N nominal.J = nominal.iF - nominal.oF := by
  have hn := NominalLaw.law.single_N.sole
  have hj := NominalLaw.law.single_J.sole
  rw [ContinuationToEmission.current_single hn (hj.sub (hn.smul U)),
    NominalLaw.law.oF_eq, algebraMap_smul]
  abel

end

end Ref

omit [LayoutBounds] [WideOnly] [NomFacts] [Theory] in
theorem ProfileData.inner_diff (p : ProfileData) :
    p.y .inner - nominal.iY = p.y .outer - nominal.oY - (p.N - nominal.N) := by
  change p.y .outer - p.N - nominal.iY = _
  rw [NominalLaw.law.oY_eq]
  abel

variable {w : Wind} {p : ProfileData}

namespace Bond

variable (z : Bond w p) {x} (hx : x ∈ win.slab.dom)
include z hx

/-- Through-current error with the extra time-rate gain. -/
theorem current :
    Pays (chart.box x)
      (ContinuationToEmission.current p.N p.J - (nominal.iF - nominal.oF))
      (z.fund x.1 * exp (-0.38) * chart.τ x.1) := by
  rw [← Ref.current, ← ContinuationToEmission.current_sub]
  rw [ContinuationToEmission.current, c_sub mean, ContinuousLinearMap.map_smul_of_tower mean]
  pay (gz_box ((z.mean_dJ hx).sub ((z.mean_dN hx).smul_real U))).sub
    ((z.dN hx).dt_box.add ((z.dN hx).dz_box.smul_real U)).pane

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] in
theorem d_outer :
    Pays (chart.box x) (p.y .outer - nominal.oY) (μ x.1) := by
  have he : p.y .outer = p.base.y + red p.X := rfl
  rw [he, add_sub_right_comm]
  pay (z.anchor.fee hx).y.add (red_box (z.X hx))

theorem d_edge (e) :
    Pays (chart.box x) (p.y e - Ref.y e) (μ x.1) := by
  cases e
  · change Pays _ (_ - nominal.iY) _
    rw [p.inner_diff]
    pay (z.d_outer hx).sub (z.dN hx)
  · exact z.d_outer hx

theorem edge (e) :
    Pays (chart.box x) (2 * p.y e - 1) thin := by
  rw [← sub_add_cancel (p.y e) (Ref.y e), mul_add, add_sub_assoc]
  pay ((Pays.ofNat hx 2).mul (z.d_edge hx e)).add (Ref.paid_y e hx)

end Bond

end

/-!
## Lane height errors

The complete integrals contributing to height have plain rates.
Only a tiny end piece lacks this; we simply pay for a couple of derivatives.

We price not only the height error, but also a residual on padded
lanes: to leading order the error there is just the common wall
displacement. We pick up depth toward the outside end of spin by
working with suffix integrals.
-/

section

/-- Cost of error in displacement relative to common shift, in wall units,
in blocks with padding. -/
def scar (b : Block) (y : 𝓡) :=
  if b = .spin then max (exp (-0.8 * Ex.P)) (exp (-0.38) * depth y)
  else exp (-0.8 * Ex.P)

theorem scar_floor (b y) : exp (-0.8 * Ex.P) ≤ scar b y := by
  unfold scar
  split
  · exact le_max_left ..
  · exact le_rfl

theorem depth_pos (y) : 0 < depth y :=
  yBand.radius_pos.trans_le (le_max_right ..)

variable [Layout] [LayoutBounds]

/-- Pays also for a time and space derivative, charging both at the (larger)
plain time rate rather than the rough memory rate. -/
structure SmoothPrice (b : Block) (i : Strip) (x : TZYQ) (f : Lanelet) (a : ℝ) : Prop where
  val : Pays (memBox b i x) f a
  dt : Pays (memBox b i x) (dt f) (chart.τ x.1.1.1 * a)
  dz : Pays (memBox b i x) (dz f) (chart.τ x.1.1.1 * a)

structure DoublePrice (b : Block) (i : Strip) (x : TZYQ) (f : Lanelet) (a : ℝ) : Prop
    extends SmoothPrice b i x f a where
  slope : SmoothPrice b i x (Packet.dz f) (chart.τ x.1.1.1 * a)

section
variable {b : Block} {i : Strip} {x : TZYQ} {f g : Lanelet} {a e : ℝ}
  [Differential]

private theorem smoothPrice
    (h : Pays (chart.boxQ x) f a) (k : Pays (memBox b i x) g e)
    (he : ‖K‖ * e ≤ chart.τ x.1.1.1 * a) :
    SmoothPrice b i x (f + g) a where
  val := by
    budget (h.to_mem _).add k
    trop [he, h.nonneg, k.nonneg]
  dt := by
    simp only [c_add]
    exact (h.dt_boxQ.to_mem _).add_same (k.dt_mem.mono he)
  dz := by
    simp only [c_add]
    budget (h.dz_boxQ.to_mem _).add k.dz_mem
    trop [he, h.nonneg, k.nonneg]

private theorem doublePrice
    (h : Pays (chart.boxQ x) f a) (ha : scalePowerNorm (-1) ≤ a)
    (k : Pays (memBox b i x) g crumbFee) :
    DoublePrice b i x (f + g) a := by
  have hx : x ∈ tileQ.dom := k.mem
  have hd := duration_le hx.1.1.1
  refine ⟨smoothPrice h k (by trop [ha, hd]), ?_⟩
  simp only [c_add]
  exact smoothPrice (h.dz_boxQ.mono (by trop [ha])) k.dz_mem (by trop [ha, hd])

end

-- Standard data for using the nominal laws on trials
variable [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

namespace ProfileData

omit [LayoutBounds] [NomFacts] [Theory] in
private theorem tail_diff (p : ProfileData) (b i) :
    p.Y b i - nominal.Y b i =
      liftQ (liftY (p.y .outer - nominal.oY) - tailY b (deltaCells p.m nominal.m)) +
        crumb p.m b i := by
  simp only [Y, NominalLaw.law.Y_eq, Pi.add_apply, liftV_apply,
    add_sub_add_comm, ← c_sub, delta_start, inner_diff, N, AxisymmetricTransport.Sheet.N, delta_total]
  simp only [c_sub, ← start_tail b, c_add]
  abel

end ProfileData

variable {w : Wind} {p : ProfileData}

namespace Bond

variable (z : Bond w p)
include z

theorem dY (b i) {x} (hx : x ∈ tileQ.dom) :
    DoublePrice b i x (p.Y b i - nominal.Y b i) (μ x.1.1.1) := by
  rw [ProfileData.tail_diff]
  refine doublePrice (Pays.liftQ ?_ hx.2) (by trop []) (z.crude_m.crumbs b i hx)
  have hf := (z.d_outer hx.1.1).liftY hx.1.2
  have hg := (z.covers_m hx.1.1).tail b hx.1.2
  pay hf.sub hg

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] in
private theorem outer_tail {b} (hb : Block.spin ≤ b) {x} (hx : x ∈ tileY.dom) :
    Pays (chart.boxY x) (tailY b (deltaCells p.m nominal.m)) (μ x.1.1 * scar b x.2) := by
  have off (c) (hc : Block.spin < c) (y) (hy : y ∈ yBand.dom) :
      Pays (chart.boxY (x.1, y)) (deltaCells p.m nominal.m c) (μ x.1.1 * exp (-0.8 * Ex.P)) := by
    have h := z.cells_m c (x := (x.1, y)) ⟨hx.1, hy⟩
    rw [badge, ite_eq_left hc] at h
    pay h
  have hu : Pays (chart.boxY x) (uppY b (deltaCells p.m nominal.m b)) (μ x.1.1 * scar b x.2) := by
    rcases hb.eq_or_lt with rfl | h
    · have hp := Pays.uppY_tail (fun _ hy => z.covers_m hx.1 .spin hy)
        (e := .spin) rfl hx.2
      rw [scar, ite_eq_left rfl]
      budget hp
      change depth x.2 * _ ≤ _
      trop [depth_pos x.2]
    · have ht := Pays.uppY (off b h) b hx.2
      budget ht
      trop [len_le b, scar_floor b x.2]
  have h := (z.covers_m hx.1).outer_tail b hx.2 (r := μ x.1.1 * exp (-0.8 * Ex.P))
    (by trop []) (fun c hc => off c (hb.trans_lt hc)) hu
  budget h
  trop [scar_floor b x.2]

theorem common {b i} (hb : AxisymmetricTransport.padded b i) {x} (hx : x ∈ tileQ.dom) :
    DoublePrice b i x (p.Y b i - nominal.Y b i - inject (red p.X))
      (μ x.1.1.1 * scar b x.1.2) := by
  have hh : Block.spin ≤ b := by
    obtain ⟨rfl | rfl, _⟩ := AxisymmetricTransport.padded_iff.mp hb <;> decide
  have hy : p.y .outer - nominal.oY = p.base.y - nominal.oY + red p.X :=
    add_sub_right_comm ..
  simp only [p.tail_diff, hy, inject, ContinuousLinearMap.comp_apply, c_add,
    add_sub_right_comm, sub_add_cancel]
  have hs := scar_floor b x.1.2
  refine doublePrice (Pays.liftQ ?_ hx.2) (by trop [hs]) (z.crude_m.crumbs b i hx)
  have hf := (z.anchor.fee hx.1.1).y.liftY hx.1.2
  have hg := z.outer_tail hh hx.1
  budget hf.sub hg
  trop [hs]

theorem Y (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (2 * p.Y b i - 1) thin := by
  rw [← sub_add_cancel (p.Y b i) (nominal.Y b i), mul_add, add_sub_assoc]
  have hg := (NomFacts.baseline.fluid b i hx).Y
  pay ((Pays.ofNat hx 2).mul (z.dY b i hx).val).add (hg.to_mem _)

end Bond

end

/-!
## Radius factors and thread source bounds

The stress thread has a very small weight and its momentum source
contributions stay tiny even with full memory derivative costs.
-/

section

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {k : Key X} {f : Packet b} {a : ℝ}

theorem at_one (h : Pays k (f - 1) a) (ha : a ≤ 1) :
    Pays k f 1 := by
  rw [← sub_add_cancel f 1]
  exact (h.mono ha).add_same (Pays.one h.mem)

theorem undouble (h : Pays k (2 * f) a) :
    Pays k f a := by
  have he : (Cub.half : Packet b) * (2 * f) = f := by
    rw [← mul_assoc, mul_comm Cub.half, Cub.two_mul_half, one_mul]
  rw [← he]
  exact ((Pays.half h.mem).mul h).mono (one_mul _).le

theorem pd_err (v : X) :
    pd v (2 * f - 1) = 2 * pd v f := by
  simp only [two_mul, c_sub, c_add, pd_one, sub_zero]

end

omit [Scale] in
theorem thin_lt : thin < 1 := by trop []

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

/-- Nominal inverse squared radius. -/
def inv₀ (b i) := Ring.inverse (2 * nominal.Y b i)

namespace Ref

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] [Theory] in
theorem Y2 (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (chart.boxQ x) (2 * nominal.Y b i) 1 :=
  at_one (NomFacts.baseline.fluid b i hx).Y thin_lt.le

omit [WideOnly] [Theory] in
theorem inv (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (chart.boxQ x) (inv₀ b i) 1 :=
  (Y2 b i hx).inverse (NominalLaw.law.norm_Y b i)

omit [WideOnly] [Theory] in
theorem inv_sub (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (chart.boxQ x) (inv₀ b i - 1) thin :=
  (NomFacts.baseline.fluid b i hx).Y.inverse_sub_one (NominalLaw.law.norm_Y b i) thin_lt.le

end Ref

namespace Bond

variable {w : Wind} {p : ProfileData} (z : Bond w p)
include z

theorem Y2 (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (2 * p.Y b i) 1 :=
  at_one (z.Y b i hx) thin_lt.le

theorem Y_norm (b i) : ‖2 * p.Y b i - 1‖ < 1 :=
  (Packet.norm_le (fun j _ hx => (z.Y b i hx).norm j)).trans_lt thin_lt

theorem inv (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.inv b i) 1 :=
  (z.Y2 b i hx).inverse (z.Y_norm b i)

theorem d_inv (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.inv b i - inv₀ b i) (μ x.1.1.1) := by
  refine Pays.inverse_sub ?_ (z.Y2 b i hx) ((Ref.Y2 b i hx).to_mem _)
    (z.Y_norm b i) (NominalLaw.law.norm_Y b i)
  rw [← mul_sub]
  pay (Pays.ofNat hx 2).mul (z.dY b i hx).val

theorem v (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.v b i) (velDue b i x.1.1.1) := by
  rw [ProfileData.v]
  pay (z.l b i hx).mul (z.inv b i hx)

/-! ### Threads -/

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] in
theorem wa (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.wa b i) 1 :=
  at_one (z.dwa b i hx) (by trop [])

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] in
/-- The cost of the thread derivative is essentially one; this bound
doesn't exploit axisymmetry. -/
theorem along (b i) {x} {f : Lanelet} {a : ℝ}
    (h : Pays (memBox b i x) f a) :
    Pays (memBox b i x) (p.along b i f) a := by
  have hx : x ∈ tileQ.dom := h.mem
  rw [ProfileData.along]
  budget ((z.wx b i hx).mul h.dz_mem).add ((z.wa b i hx).mul h.da)
  trop [h.nonneg]

theorem slope (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.slope b i) thin := by
  have h := z.along b i (z.Y b i hx)
  apply undouble
  simp only [ProfileData.along, two_mul, c_sub, c_add,
    pd_one, Sole.one.da_eq, sub_zero, mul_add] at h
  rw [add_add_add_comm] at h
  rw [two_mul]
  exact h

theorem square (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.square b i - 1) thin := by
  have hw : Pays (memBox b i x) (p.wa b i ^ 2 - 1) thin := by
    rw [← one_pow 2, sq_sub_sq]
    pay ((z.wa b i hx).add (Pays.one (z.wa b i hx).mem)).mul (z.dwa b i hx)
  have hy : Pays (memBox b i x) (2 * p.Y b i * p.wa b i ^ 2 - 1) thin := by
    rw [← sub_add_sub_cancel (2 * _ * _) (2 * p.Y b i) 1, ← mul_sub_one]
    pay ((z.Y2 b i hx).mul hw).add (z.Y b i hx)
  rw [ProfileData.square, add_sub_assoc]
  pay ((((z.slope b i hx).pow 2).mul (z.inv b i hx)).add ((z.wx b i hx).pow 2)).add hy

theorem square_norm (b i) : ‖p.square b i - 1‖ < 1 :=
  (Packet.norm_le (fun j _ hx => (z.square b i hx).norm j)).trans_lt thin_lt

theorem inv_square_norm (b i) : ‖Ring.inverse (p.square b i) - 1‖ < 1 :=
  (norm_inverse_sub_one_le (z.square_norm b i)).trans_lt (z.square_norm b i)

theorem k_unit (b i) : p.square b i * p.k b i ^ 2 = 1 := by
  rw [ProfileData.k, Cub.sq_sqrt (z.inv_square_norm b i),
    Ring.mul_inverse_cancel _ (near_unit (z.square_norm b i))]

theorem k_sub (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.k b i - 1) thin :=
  ((z.square b i hx).inverse_sub_one (z.square_norm b i) thin_lt.le).sqrt_sub_one
    (z.inv_square_norm b i) thin_lt.le

theorem k (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.k b i) 1 :=
  at_one (z.k_sub b i hx) thin_lt.le

theorem forceZ (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.forceZ b i) (scalePowerNorm (-2)) := by
  rw [ProfileData.forceZ]
  pay (z.anchor.weight b i hx).mul (z.along b i ((z.k b i hx).mul (z.wx b i hx)))

theorem forceA (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.forceA b i) (scalePowerNorm (-2)) := by
  rw [ProfileData.forceA]
  have h := ((z.Y2 b i hx).mul (z.k b i hx)).mul (z.wa b i hx)
  pay (z.anchor.weight b i hx).mul (z.along b i h)

theorem forceR (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.forceR b i) (scalePowerNorm (-2)) := by
  unfold ProfileData.forceR
  have h := (z.slope b i hx).mul (z.inv b i hx)
  have k := z.k b i hx
  pay (z.anchor.weight b i hx).mul
    (((z.along b i (k.mul h)).add (k.mul (h.pow 2))).sub (k.mul ((z.wa b i hx).pow 2)))

end Bond

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
