module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.FocusingSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Fault
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseMemoryOperations

/-!
# The Pre solver

Final assembly: verification of the trial estimates and application
of the disc fixed point argument. We prove the solver laws.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open ContinuousLinearMap renaming map_zero → c_zero

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack

section

variable [Scale]

/-!
## The box of trial drives

Paper II A13 variant. See especially Driver (`Drive.Fits`, `launch`)
and below (trial construction).

This is a closed bounded module over the valuation ring of 𝓡.
Also construct the wall displacement using the focusing Green
law. It produces exactly the four estimates in `WallPaid`, including
the elastic term with stiffness times two space derivatives.
-/

section
open Filter Topology
open scoped Pointwise

theorem sync_lim
    {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
    {u : ℕ → Packet b} {f : Packet b} (ht : Tendsto u atTop (𝓝 f))
    (h : ∀ n, Sync seam (u n) (0 : Packet b)) :
    Sync seam f (0 : Packet b) :=
  .of_ev fun x hx hx' hs =>
    tendsto_nhds_unique_of_eventuallyEq
      (((continuous_ev x).tendsto _).comp ht) tendsto_const_nhds
      (Eventually.of_forall fun n => (h n).ev_eq x hx hx' hs)

/-- Coarse bound, to show boundedness in the box argument. -/
theorem due_bounds (b i x j) : 0 ≤ due b i x j ∧ due b i x j ≤ 1 := by
  cases j <;> rw [due] <;> constructor <;> trop []

variable [Layout] [LayoutBounds]

abbrev box : Set Drive := {d | d.Fits 1}

namespace Drive.Fits

variable {d e : Drive}

theorem limit {u : ℕ → Drive} (h : ∀ n, (u n).Fits 1) (ht : Tendsto u atTop (𝓝 d)) :
    d.Fits 1 := by
  have ht₁ := (continuous_fst.tendsto d).comp ht
  have ht₂ := (continuous_snd.tendsto d).comp ht
  have hl (j b i) : Tendsto (fun n => (u n).2 j b i) atTop (𝓝 (d.2 j b i)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht₂ _) _) _
  exact {
    real := tendsto_nhds_unique ht.star
      (ht.congr' (.of_forall fun n => (h n).real.symm))
    wall := fun hx => Pays.limit ht₁ (.of_forall fun n => (h n).wall hx)
    lane := fun j b i {_} hx => Pays.limit (hl ..) (.of_forall fun n => (h n).lane j b i hx)
    wall_zero := sync_lim ht₁ fun n => (h n).wall_zero
    lane_zero := fun j b i => sync_lim (hl ..) fun n => (h n).lane_zero j b i
  }

theorem coarse (h : d.Fits 1) {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) d.1 1 := (h.wall hx).mono (by trop [])

theorem norm (h : d.Fits 1) : ‖d‖ ≤ 1 := by
  refine max_le (Packet.norm_le (fun i _ hx => (h.coarse hx).norm i)) ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        Packet.norm_le fun l x hx =>
          ((h.lane j b i hx).norm l).trans (by trop [due_bounds b i x j])

theorem zero : (0 : Drive).Fits 1 where
  wall hx := (Pays.zero hx).mono (by trop [])
  lane j b i {x} hx := (Pays.zero hx).mono (by trop [due_bounds b i x j])
  real := star_zero _
  wall_zero := Sync.zero
  lane_zero _ _ _ := Sync.zero

theorem add (h : d.Fits 1) (k : e.Fits 1) : (d + e).Fits 1 where
  wall hx := (h.wall hx).add_same (k.wall hx)
  lane j b i {_} hx := (h.lane j b i hx).add_same (k.lane j b i hx)
  real := by rw [star_add, h.real, k.real]
  wall_zero := by simpa only [add_zero] using! h.wall_zero.add k.wall_zero
  lane_zero j b i := by
    simpa only [add_zero] using! (h.lane_zero j b i).add (k.lane_zero j b i)

theorem scale {a : ℝ} (h : d.Fits a) (c : 𝓡) (hc : ‖c‖ * a ≤ 1) (ha : 0 ≤ a) :
    (c • d).Fits 1 where
  wall hx := ((h.wall hx).smul_real c).mono (by trop [hc, ha])
  lane j b i {x} hx :=
    ((h.lane j b i hx).smul_real c).mono (by trop [hc, ha, due_bounds b i x j])
  real := by rw [star_smul, h.real, star_trivial]
  wall_zero := by simpa only [smul_zero] using! h.wall_zero.smul c
  lane_zero j b i := by simpa only [smul_zero] using! (h.lane_zero j b i).smul c

theorem gain_box {c : 𝓡} (hc : ‖c‖ = gain) (h : d.Fits gain) : d ∈ c • box := by
  have hn : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; positivity)
  exact ⟨_, h.scale c⁻¹ (by trop [hc]) (by positivity), smul_inv_smul₀ hn _⟩

end Drive.Fits

theorem box_isBox : IsBox box where
  zero := Drive.Fits.zero
  add _ _ := Drive.Fits.add
  smul c _ hc h := Drive.Fits.scale h c (by simpa using hc) zero_le_one
  isClosed := IsSeqClosed.isClosed fun _ _ => Drive.Fits.limit
  isBounded := isBounded_iff_forall_norm_le.mpr ⟨1, fun _ => Drive.Fits.norm⟩

/-! ### Focusing wall -/

namespace Drive.Fits

variable {d : Drive}

theorem flat (h : d.Fits 1) : FlatWall d.1 where
  horizontal := (chart.horizontal_iff Rectangle.wallOK _).mpr
    ⟨congrArg Prod.fst h.real, 1, fun _ hx => h.coarse hx⟩
  zero x hx hs i := h.wall_zero i x hx hx hs

variable [Green] [GreenLaw]

theorem displacement (h : d.Fits 1) {x} (hx : x ∈ win.slab.dom) :
    WallPaid target (green d.1) x := by
  refine GreenLaw.paid target_antitone h.flat (fun y hy i => ?_) x hx
  have hy' := (h.wall hy).norm i
  rwa [one_mul, μ, duration, chart_S hy.1] at hy'

theorem green_real (h : d.Fits 1) : star (green d.1) = green d.1 :=
  (GreenLaw.flat h.flat).horizontal.real

theorem green_sync (h : d.Fits 1) : Sync seam (green d.1) (0 : Sea) :=
  fun i x hx _ hs => (GreenLaw.flat h.flat).zero x hx hs i

theorem elastic_green (h : d.Fits 1) : elastic (green d.1) = d.1 :=
  GreenLaw.solve h.flat

end Drive.Fits

end

section

/-!
## Starting the lanes

Free transport of seam data (`launch`) and of drive corrections
(`ride`). Use Memory's retarded propagation estimate along each
ray, for both terms.

The only weight argument needed is that the price due at the end of
the transport covers each prior price. Concentration weights are
*invariant* along each ray.

-/

open ThroughLayer Set

/-! ### Ray geometry -/

theorem small : win.Small := by
  change ‖ns (-0.002)‖ * ‖P‖ * _ ≤ _
  trop [norm_length]

theorem ok : chart.TimeOK win := ⟨fun _ => good, chart_S_le⟩

section
variable [Layout] [LayoutBounds] (b : Block) (i : Strip) {x : TZYQ}

theorem path_launch (x s) :
    launchWeight b i ((atlas b i).ray x s).1.1 x.2 = launchWeight b i x.1.1 x.2 ∧
    baseWeight b i ((atlas b i).ray x s).1.1 x.2 = baseWeight b i x.1.1 x.2 := by
  have h (v) (hv : design b i x.2 = v) :
      ((atlas b i).ray x s).1.1.2 - ((atlas b i).ray x s).1.1.1 * v = x.1.1.2 - x.1.1.1 * v := by
    change x.1.1.2 + (s - x.1.1.1) * design b i x.2 - s * v = _
    rw [hv]; ring
  have hn (hb : AxisymmetricTransport.banked b i) := h _ (LayoutBounds.design_banked hb _)
  have hp (hp : AxisymmetricTransport.padded b i) := h _ (LayoutBounds.design_padded hp _)
  classical
  unfold launchWeight baseWeight
  constructor
  · apply if_congr _ rfl rfl
    exact or_congr (and_congr_right fun hb => by rw [hn hb])
      (and_congr_right fun hp' => by rw [hp hp'])
  · exact if_congr (and_congr_right fun hb => by rw [hn hb]) rfl
      (if_congr (and_congr_right fun hp' => by rw [hp hp']) rfl rfl)

theorem path_stripe (x s) :
    stripe b i ((atlas b i).ray x s).1.1 ((atlas b i).ray x s).2 = stripe b i x.1.1 x.2 := by
  change stripe _ _ _ x.2 = _
  rw [stripe, (path_launch b i x s).1, (path_launch b i x s).2]
  rfl

theorem path_due (hx : x ∈ tileQ.dom) {s} (hs : s ∈ uIcc win.lo x.1.1.1) (j) :
    due b i ((atlas b i).ray x s) j ≤ due b i x j := by
  have hd : duration x.1.1.1 ≤ duration ((atlas b i).ray x s).1.1.1 := ok.earlier hx.1.1.1 hs
  have hu := trackUnit_anti (b := b) (i := i) hd
  cases j <;> rw [due, due] <;> trop [hd, hu, path_stripe b i x s]

end

/-! ### Algebraic coherence -/

theorem ramp_agrees : Sync seamᶜ win.ramp (1 : Sea) := by
  refine Sync.of_ev fun x hx _ hs => ?_
  have hf : win.fade x.1 = 1 := win.fade_one (Segment.pre.pad_over hs)
  rw [Span.ramp, ev_single, win.rampFld_apply hx, hf, map_one, map_one]
  rfl

theorem from_column {s : Set 𝓡} {f : Sea} (h : Sync s f (1 : Sea)) :
    Sync s (inject f) (1 : Lanelet) := by
  rw [← liftQ_one, ← liftY_one]
  exact h.liftY.liftQ

theorem mask_one : Sync seam mask (1 : Lanelet) :=
  from_column cut_one

theorem maskDot_zero (f : Lanelet) : Sync seam (maskDot * f) (0 : Lanelet) := by
  have h : Sync seam maskDot (inject 0) := dt_cut_zero.liftY.liftQ
  simpa only [ContinuousLinearMap.map_zero, zero_mul] using h.mul (Sync.refl (f := f))

theorem dt_mask : dt mask = maskDot :=
  (vert_inject.dt cut).symm

theorem mask_real : star mask = mask := by
  rw [mask, ← vert_inject.star, cut_real]

variable [Layout] [LayoutBounds] [Theory] (b : Block) (i : Strip)

section
variable {f : Lanelet}

theorem free_roll (h : Sync seam f (0 : Lanelet)) :
    free b i (roll b i f) = f := by
  rw [free, roll, win.free_rollQ small]
  change inject win.ramp * f = f
  have hin : Sync seam (inject win.ramp * f) f :=
    Sync.right (by simpa using (Sync.refl (f := inject win.ramp)).mul h) h.symm
  have hout : Sync seamᶜ (inject win.ramp * f) f := by
    simpa using (from_column ramp_agrees).mul (Sync.refl (f := f))
  exact Sync.eq_of_univ (by simpa using hin.union hout)

theorem roll_sync (h : Sync seam f (0 : Lanelet)) : Sync seam (roll b i f) (0 : Lanelet) := by
  intro l x hx _ ht
  rw [roll, win.rollQ_apply small _ _ _ hx]
  apply intervalIntegral_eq_zero_of_uIcc
  intro s hs
  have hp := Span.rayQ_mem (atlas b i) hx hs
  change _ • f l ((atlas b i).ray x s) = _
  rw [h l _ hp hp (Overlap.back ht hs)]
  simp

theorem roll_real (h : star f = f) : star (roll b i f) = roll b i f := by
  rw [roll, win.star_rollQ small, h]

theorem free_launch (f) : free b i (launch b i f) = mask * free b i f := by
  simp only [launch, ContinuousLinearMap.map_sub, free_roll b i (maskDot_zero _)]
  simp only [free_eq, pd_mul, dt_mask, dz_mask, zero_mul, zero_add, mul_left_comm (rest b i),
    ← mul_add, add_assoc, add_sub_cancel_left]

theorem launch_sync (f) : Sync seam (launch b i f) f := by
  simpa [launch] using (mask_one.mul (Sync.refl (f := f))).sub (roll_sync b i (maskDot_zero f))

theorem launch_real (h : star f = f) : star (launch b i f) = launch b i f := by
  have k : star (maskDot * f) = maskDot * f := by
    simp only [star_mul', h, ← dt_mask, ← pd_star, mask_real]
  simp only [launch, star_sub, star_mul', h, mask_real, roll_real _ _ k]

end

/-! ### The estimates -/

theorem mask_pays {x} (hx : x ∈ tileQ.dom) : Pays (memBox b i x) mask 1 :=
  (((cut_pays hx.1.1).liftY hx.1.2).liftQ hx.2).to_mem _

theorem maskDot_pays {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) maskDot ‖Dawn‖⁻¹ :=
  (((dt_cut_pays hx.1.1).liftY hx.1.2).liftQ hx.2).to_mem _

theorem roll_pays {x} {f} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ s ∈ uIcc win.lo x.1.1.1, Pays (memBox b i ((atlas b i).ray x s)) f (w / duration s)) :
    Pays (memBox b i x) (roll b i f) w := by
  refine win.pays_rollQ small ok h (Budget.decay 0 ‖emissionTimescale‖ (by trop []) hw fun s _ => ?_)
  rw [sub_zero, max_comm]
  change duration s * _ ≤ w
  trop [hw]

theorem launch_pays {x} (hx : x ∈ tileQ.dom) {f} {w : ℝ}
    (h : Pays (memBox b i x) f w)
    (hf : ∀ s ∈ uIcc win.lo x.1.1.1, Pays (memBox b i ((atlas b i).ray x s)) f w) :
    Pays (memBox b i x) (launch b i f) w := by
  have k : Pays (memBox b i x) (roll b i (maskDot * f)) w := by
    refine roll_pays b i h.nonneg fun s hs => ?_
    have hp := Span.rayQ_mem (atlas b i) hx hs
    have hs' : s ∈ win.tile.dom := hp.1.1.1
    budget (maskDot_pays b i hp).mul (hf s hs)
    trop [h.nonneg, duration_le hs']
  unfold launch
  budget ((mask_pays b i hx).mul h).sub k
  simp

theorem ride_pays {d : Drive} (h : d.Fits 1) (j) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (d.ride j b i) (due b i x j) := by
  unfold Drive.ride
  refine roll_pays b i (due_bounds b i x j).1 fun s hs => ?_
  budget h.lane j b i (Span.rayQ_mem (atlas b i) hx hs)
  rw [one_mul]
  exact div_le_div_of_nonneg_right (path_due b i hx hs j) (by trop [])

theorem launch_const {f} {w : ℝ}
    (hf : ∀ x ∈ tileQ.dom, Pays (memBox b i x) f w)
    {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (launch b i f) w :=
  launch_pays b i hx (hf x hx) (fun _ hs => hf _ (Span.rayQ_mem (atlas b i) hx hs))

theorem launch_mass [Nominal] {w : Wind} (h : w.Good) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (w.startSeed .m b i) (launchWeight b i x.1.1 x.2) := by
  refine launch_pays b i hx (h.fee b i hx).m fun s hs => ?_
  rw [← (path_launch b i x s).1]
  exact (h.fee b i (Span.rayQ_mem (atlas b i) hx hs)).m

end

/-! ## Comparing discs -/

section
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
  {f g : Bool → 𝓡 → Packet b}

theorem Stable.like (h : Stable f)
    (left : ∀ t, f false t = g false t) (right : ∀ t, f true t = g true t) : Stable g :=
  (show f = g from funext fun | false => funext left | true => funext right) ▸ h

/-- New-disc force minus the tapered old-disc force vanishes on the seam. -/
theorem Stable.taper (h : Stable f)
    {m : Packet b} (real : IsSelfAdjoint m) (hm : Sync seam m (1 : Packet b)) :
    Stable (fun k t => cond k (f true t - m * f false t) 0) where
  disc
    | false => .const 0
    | true => (h.disc true).sub ((Disc.const m).mul (h.disc false))
  real k {_} ht := by
    cases k
    · exact star_zero _
    · exact (h.real true ht).sub (real.mul (h.real false ht))
  sync {t} ht := by
    have s := (Sync.refl (f := f true t)).sub (hm.mul (h.sync ht))
    rw [one_mul, sub_self] at s
    exact s.symm

end

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]
variable [PadPopBounds] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

variable [Green] [GreenLaw] [ExteriorPotential.SliceAPI]

/-- Input disc in box. -/
structure Input (w : 𝓡 → Wind) (d : 𝓡 → Drive) : Prop where
  wind : Disc w
  drive : Disc d
  good (t) : ‖t‖ < 1 → (w t).Good
  fit (t) : ‖t‖ < 1 → (d t).Fits 1

/-- Old and preview trials. -/
def both (w : 𝓡 → Wind) (d : 𝓡 → Drive) (k : Bool) (t : 𝓡) : ProfileData :=
  cond k ((w t).preview (d t)) (w t).old

namespace Input

variable {w : 𝓡 → Wind} {d : 𝓡 → Drive} (z : Input w d) (b : Block) (i : Strip)
include z

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts]
  [PadPopBounds] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [ExteriorPotential.LowSize] [Green] [GreenLaw] [ExteriorPotential.SliceAPI] in
theorem start (j) :
    Stable (fun k t => cond k ((w t).startSeed j b i) ((w t).β j b i)) where
  disc k := by
    have p := (z.wind.snd.snd.snd.apply j).apply₂ b i
    cases k
    · exact p
    · exact ((Disc.const mask).mul p).sub (((Disc.const maskDot).mul p).cmap (roll b i))
  real k {t} ht := by
    have p := congrArg (fun s : Seed => s j b i) (z.good _ ht).real_β
    cases k
    · exact p
    · exact launch_real b i p
  sync _ := (launch_sync _ _ _).symm

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts]
  [PadPopBounds] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [ExteriorPotential.LowSize] [Green] [GreenLaw] [ExteriorPotential.SliceAPI] in
theorem ride (j) :
    Stable (fun k t => cond k ((d t).ride j b i) 0) where
  disc
    | false => .const 0
    | true => ((z.drive.snd.apply j).apply₂ b i).cmap (roll b i)
  real k {_} ht := by
    cases k
    · exact star_zero _
    · exact roll_real b i (congrArg (fun e : Drive => e.2 j b i) (z.fit _ ht).real)
  sync ht := (roll_sync b i ((z.fit _ ht).lane_zero j b i)).symm

omit [WideOnly] [NomFacts] [PadPopBounds] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] [GreenLaw] [ExteriorPotential.SliceAPI] in
/-- Coherence of input values under the substitution
`β → launch β` and addition of rides. -/
theorem seed (j) :
    Stable (fun k t => (both w d k t).seed j b i) := by
  have x := z.start b i
  have r := z.ride b i
  cases j
  · refine ((stable_ground z.wind z.good b i).add
      (((x .m).sub (r .fluxZ).dz).sub (r .fluxA).da)).like (fun _ => ?_) (fun _ => rfl)
    simp only [Bool.cond_false, c_zero, sub_zero]
    rfl
  · refine ((Stable.nominal_u b i).add ((x .u).add (r .u))).like
      (fun _ => ?_) (fun _ => rfl)
    simp only [Bool.cond_false, add_zero]
    rfl
  · exact ((x .l).add (r .l)).like (fun _ => add_comm _ 0) (fun _ => rfl)
  · exact ((x .wx).add (r .wx)).like (fun _ => add_comm _ 0) (fun _ => rfl)
  · refine ((Stable.const (x := 1) (star_one _)).add ((x .wa).add (r .wa))).like
      (fun _ => ?_) (fun _ => rfl)
    simp only [Bool.cond_false, add_zero]
    rfl

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts]
  [Theory] [PadPopBounds] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [ExteriorPotential.LowSize] [GreenLaw] [ExteriorPotential.SliceAPI] in
theorem anchor (k) {t} (ht : ‖t‖ < 1) : IsSelfAdjoint (both w d k t).anchor := by
  cases k
  · exact (z.good _ ht).back.real
  · exact (z.good _ ht).front.real

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts]
  [Theory] [PadPopBounds] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [ExteriorPotential.LowSize] [GreenLaw] [ExteriorPotential.SliceAPI] in
theorem anchor_disc (k) : Disc (fun t => (both w d k t).anchor) := by
  cases k
  · exact z.wind.fst
  · exact z.wind.snd.fst

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw]
  [NomFacts] [Theory] [PadPopBounds] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] [ExteriorPotential.SliceAPI] in
theorem wall : Stable (fun k t => (both w d k t).X) where
  disc
    | false => .const 0
    | true => GreenLaw.rig z.drive.fst (fun _ ht => (z.fit _ ht).flat)
  real k {_} ht := by
    cases k
    · exact star_zero _
    · exact (z.fit _ ht).green_real
  sync ht := (z.fit _ ht).green_sync.symm

omit [WideOnly] [NomFacts] [PadPopBounds] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] [ExteriorPotential.SliceAPI] in
theorem both_real (k) {t} (ht : ‖t‖ < 1) : star (both w d k t) = both w d k t :=
  Prod.ext (z.anchor k ht) <| Prod.ext (z.wall.real k ht) <|
    funext fun j => Stable.real_bulk (fun b i => z.seed b i j) k ht

end Input

section Estimates
variable {w : Wind} {d : Drive}

/-! ## The input estimates for both trials -/

omit [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly] [KPop]
  [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] [PadPopBounds]
  [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [ExteriorPotential.LowSize] [Green] [GreenLaw] [ExteriorPotential.SliceAPI] in
theorem old_wall {x} (hx : x ∈ win.slab.dom) :
    WallPaid target (0 : Sea) x := by
  constructor <;> (repeat rw [c_zero]) <;>
    exact (Pays.zero hx).mono (by trop [])

/-- Take advantage of a smaller input velocity error to cover
through-current matching on the seam. -/
def backBond (hw : w.Good) (hr : star w.old = w.old) :
    Bond w w.old where
  start := w.β .m
  fluxZ := 0
  fluxA := 0
  good := hw
  anchor := hw.back
  real := hr
  mass b i := by simp only [Pi.zero_apply, c_zero, sub_zero]; rfl
  wall hx := old_wall hx
  paid_start b i {_} hx := (hw.fee b i hx).m
  fund := fun _ => scalePowerNorm (-0.00024)
  room _ := ⟨le_rfl, by trop []⟩
  paid_fluxZ _ _ {_} hx := (Pays.zero hx).mono (by trop [])
  paid_fluxA _ _ {_} hx := (Pays.zero hx).mono (by trop [])
  du b i {_} hx := by
    change Pays _ (nominal.u b i + w.β .u b i - _) _
    rw [add_sub_cancel_left]
    exact (hw.fee b i hx).u.mono (by trop [duration_le hx.1.1.1])
  l b i {_} hx := by
    change Pays _ (0 + w.β .l b i) _
    rw [zero_add]
    exact (hw.fee b i hx).l.mono (by trop [duration_le hx.1.1.1])
  wx b i {_} hx := by
    change Pays _ (0 + w.β .wx b i) _
    rw [zero_add]
    exact (hw.fee b i hx).wx.mono (by trop [])
  dwa b i {_} hx := by
    change Pays _ (1 + w.β .wa b i - 1) _
    rw [add_sub_cancel_left]
    exact (hw.fee b i hx).wa.mono (by trop [])

def frontBond (hw : w.Good) (hd : d.Fits 1) (hr : star (w.preview d) = w.preview d) :
    Bond w (w.preview d) where
  start := w.startSeed .m
  fluxZ := d.ride .fluxZ
  fluxA := d.ride .fluxA
  good := hw
  anchor := hw.front
  real := hr
  mass _ _ := rfl
  wall hx := hd.displacement hx
  paid_start b i {_} hx := launch_mass b i hw hx
  fund := μ
  room _ := ⟨by trop [], le_rfl⟩
  paid_fluxZ b i {_} hx := ride_pays b i hd .fluxZ hx
  paid_fluxA b i {_} hx := ride_pays b i hd .fluxA hx
  du b i {_} hx := by
    change Pays _ (nominal.u b i + (w.startSeed .u b i + d.ride .u b i) - _) _
    rw [add_sub_cancel_left]
    have hs := launch_const b i (fun _ hy => (hw.fee b i hy).u) hx
    exact (hs.mono (by trop [duration_le hx.1.1.1])).add_same (ride_pays b i hd .u hx)
  l b i {_} hx := by
    have hs := launch_const b i (fun _ hy => (hw.fee b i hy).l) hx
    exact (hs.mono (by trop [duration_le hx.1.1.1])).add_same (ride_pays b i hd .l hx)
  wx b i {_} hx := by
    have hs := launch_const b i (fun _ hy => (hw.fee b i hy).wx) hx
    exact (hs.mono (by trop [])).add_same (ride_pays b i hd .wx hx)
  dwa b i {_} hx := by
    change Pays _ (1 + (w.startSeed .wa b i + d.ride .wa b i) - _) _
    rw [add_sub_cancel_left]
    have hs := launch_const b i (fun _ hy => (hw.fee b i hy).wa) hx
    exact (hs.mono (by trop [])).add_same (ride_pays b i hd .wa hx)

end Estimates

/-! ## Update maps box strictly inside -/

namespace Input
variable {w : 𝓡 → Wind} {d : 𝓡 → Drive} (z : Input w d)
include z

def pair : Pair w (both w d) where
  ground := stable_ground z.wind z.good
  X := z.wall
  seed j b i := z.seed b i j
  base j :=
    ⟨fun k => (z.anchor_disc k).fst.apply j,
     fun k {_} ht => congrArg (fun a : Anchor => a.base j) (z.anchor k ht),
     fun ht => (z.good _ ht).sync j⟩
  weight b i :=
    ⟨fun k => (z.anchor_disc k).snd.apply₂ b i,
     fun k {_} ht => congrArg (fun a : Anchor => a.weight b i) (z.anchor k ht),
     fun ht => (z.good _ ht).weight b i⟩
  bond
    | false, _, ht => backBond (z.good _ ht) (z.both_real false ht)
    | true, _, ht => frontBond (z.good _ ht) (z.fit _ ht) (z.both_real true ht)

theorem update :
    Disc (fun t => (w t).update (d t)) ∧ ∀ t, ‖t‖ < 1 → ((w t).update (d t)).Fits gain := by
  -- This applies equally well to constant discs.
  have c := z.pair.fire_wall.taper cut_real cut_one
  have v := fun j b i => (z.pair.fire_lane b i j).taper mask_real mask_one
  refine ⟨(c.disc true).prodMk (.pi fun j => Stable.disc_bulk (v j) true), fun t ht => ?_⟩
  have hp := (z.pair.bond false t ht).fire_paid
  have hq := (z.pair.bond true t ht).fire_paid
  exact {
    real := Prod.ext (c.real true ht)
      (funext fun j => Stable.real_bulk (v j) true ht)
    wall_zero := (c.sync ht).symm
    lane_zero := fun j b i => ((v j b i).sync ht).symm
    wall := fun hx => ((hq.wall hx).sub ((cut_pays hx).mul (hp.wall hx))).mono (by simp)
    lane := fun j b i {_} hx =>
      ((hq.lane j b i hx).sub ((mask_pays b i hx).mul (hp.lane j b i hx))).mono (by simp)
  }

end Input

/-! ## Fixed point -/

theorem rig_update :
    RigOn (Function.uncurry Wind.update) ({w | w.Good} ×ˢ box) :=
  fun _ h g => (Input.mk h.fst h.snd (fun _ hx => (g _ hx).1) (fun _ hx => (g _ hx).2)).update.1

omit [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly] [KPop]
  [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] [PadPopBounds]
  [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [ExteriorPotential.LowSize] [Green] [GreenLaw] [ExteriorPotential.SliceAPI] in
theorem tiny : ‖(0 : 𝓡)‖ < 1 := by simp

theorem advance {w : Wind} {d : Drive} (hw : w.Good) (hd : d.Fits 1) :
    (w.update d).Fits gain :=
  (Input.mk (.const w) (.const d) (fun _ _ => hw) (fun _ _ => hd)).update.2 _ tiny

theorem drive_solution :
    ∃ root : Wind → Drive, RigOn root {w | w.Good} ∧
      ∀ w : Wind, w.Good → (root w).Fits 1 ∧ Fired w (root w) := by
  let c := cpowN (-0.001)
  have hc : ‖c‖ = gain := norm_cpowN _
  have hg : ‖c‖ < 1 := by trop [hc]
  obtain ⟨root, hr, h⟩ := box_isBox.solve _ rig_update hg
    (fun _ hw _ hd => (advance hw hd).gain_box hc)
  refine ⟨root, hr, fun w hw => ?_⟩
  have hd : (root w).Fits 1 := h.1 hw
  exact ⟨hd, {
    fixed := h.2 _ hw
    column := hd.elastic_green
    start := fun _ b i => free_launch b i _
    lane := fun j b i => free_roll b i (hd.lane_zero j b i)
  }⟩

omit [PadPopBounds] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [ExteriorPotential.LowSize] [Green] [GreenLaw] [ExteriorPotential.SliceAPI] in
theorem current {w} (z : Bond w w.old) (hf : ∀ t, z.fund t = scalePowerNorm (-0.00024))
    {x} (hx : x ∈ win.slab.dom) (h : ‖x.1‖ = ‖Dawn‖) :
    Pays (chart.box x) (nominal.oF + ContinuationToEmission.current w.old.N w.old.J)
      (scalePowerNorm (-0.00122)) := by
  have hdiff := z.current hx
  rw [show nominal.oF + ContinuationToEmission.current w.old.N w.old.J =
    nominal.iF + (ContinuationToEmission.current w.old.N w.old.J - (nominal.iF - nominal.oF)) by abel]
  refine ((NomFacts.baseline.edge hx).iF_seam h).add_same (hdiff.mono ?_)
  trop [hf x.1, h, duration_bounds hx.1]

theorem complete : ∃ _ : Solver, IsFocusingSolution := by
  obtain ⟨root, hr, h⟩ := drive_solution
  let sol : Solver := ⟨fun w => (w.preview (root w)).2⟩
  let fam {w : 𝓡 → Wind} (hw : Disc w) (g : ∀ t, ‖t‖ < 1 → (w t).Good) :=
    (Input.mk hw (hr hw g) g (fun _ ht => (h _ (g _ ht)).1)).pair
  let point {w : Wind} (hw : w.Good) := fam (.const w) (fun _ _ => hw)
  let old {w : Wind} (hw : w.Good) : Bond w w.old := (point hw).bond false _ tiny
  let new {w : Wind} (hw : w.Good) : Bond w w.new := (point hw).bond true _ tiny
  have law : IsFocusingSolution := {
    rig := fun _ hw g => ((fam hw g).disc true).snd
    old := fun hw => (old hw).mark
    new := fun hw => (new hw).mark
    current := fun hw => current (old hw) (fun _ => rfl)
    transfer := fun {w} hw R =>
      have z : FittedPair w.old w.new := {
        toShadows := (h _ hw).2.shadows hw
        unit_old := (old hw).unit_Y
        unit_new := (new hw).unit_Y
        fit := (new hw).mark.toFit
      }
      ⟨(point hw).cut_state tiny R, z.conforms R, fun _ => z.region R, z.exact_new R⟩
    plays_old := fun hw g => (fam hw g).plays false
    plays_new := fun hw g => (fam hw g).plays true
  }
  exact ⟨sol, law⟩

end

public theorem makeSolver [Theory] : WStep
    (WideOnly GreenLaw NominalLaw NomFacts PadPopBounds ExteriorPotential.Global
      ExteriorPotential.LowQual ExteriorPotential.LowSize
      ExteriorPotential.SliceAPI)
    (Solver : IsFocusingSolution) := by
  filter_upwards with p
  intros
  exact complete

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
