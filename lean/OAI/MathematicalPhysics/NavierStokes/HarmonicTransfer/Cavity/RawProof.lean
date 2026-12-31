module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Signal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.UniformLayerEstimate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.Continuation

/-!
# Solving the raw reference problem

Take the Newtonian layer solution for our jumps (`LayerPotential`),
obtain jet estimates, Taylor continue from the exterior
to wide collars, and verify trace and symmetry conditions there.
Result: `release`.

## Estimates for the physical exterior in the reference problem

Use the layer jet estimate. For velocity we have a choice:
potential gradient, or current formula with better densities
in disk (because of asking for decay on the arclength derivative
of the potential jump). Under the enhanced flux hypothesis,
the current formula gives the full velocity bound everywhere.
Without, near the neck we need the good estimate for the axial
component separately, from differentiating potential.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop LayerPotential Gap
open scoped Matrix FastCol
section Offshore

variable [Scale] [MovingLoop]

/-- Off-surface solution by layer potentials. -/
def Signal.physical (σ : Signal) (t : 𝓡) : Pool :=
  fun x => (LayerPotential.potential periods (surface t) σ.J (σ.D t) x,
            LayerPotential.velocity periods (surface t) σ.J (σ.D t) x)

abbrev offshore (σ : Sheet → Signal) : Water :=
  fun s => (σ s.1).physical s.1.1 s.2

namespace Ready

variable {b : Batch} {σ : Sheet → Signal} {p : Sheet}

-- Project to meridian data and read off potential, flux and derivative jumps.
private abbrev tag (w : Link) : Tag := (w.1.1, w.2.1)

open Source

private abbrev J (σ : Sheet → Signal) (w : Link) := (σ w.1.1).J w.2
private abbrev D (σ : Sheet → Signal) (w : Link) := (σ w.1.1).D w.1.1.1 w.2
private abbrev C (σ : Sheet → Signal) (w : Link) := (σ w.1.1).c w.2.1

private theorem loop {f A} (hf : Spool b f A) {S : Set Spot}
    (hs : MapsTo Prod.fst S b.base) :
    Looping S (fun w => f (tag w)) where
  reg := hf.reg.comp (by unfold tag; fun_prop) fun _ hw => ⟨hs hw.1, trivial⟩
  per {s} h d hd z := by
    rcases hd with rfl | rfl
    · exact hf.period (hs h) z.1
    · simp [tag]

private theorem loopJ (h : Ready b σ) {S} (hs : MapsTo Prod.fst S b.base) :
    Looping S (J σ) := loop h.j hs

private theorem loopD (h : Ready b σ) {S} (hs : MapsTo Prod.fst S b.base) :
    Looping S (D σ) := loop_g.mul (loop h.f hs)

theorem good (h : Ready b σ) (hp : p ∈ b.base) :
    LayerPotential.Good periods (surface p.1) (σ p).J ((σ p).D p.1) := by
  have hs : MapsTo Prod.fst (Prod.fst ⁻¹' b.base : Set Spot) b.base := fun _ => id
  have ht : (p, 0) ∈ (Prod.fst ⁻¹' b.base : Set Spot) := hp
  exact ⟨⟨zero_lt_one, mul_pos (by norm_num) cpi_pos⟩, loop_point.slice ht,
    (h.loopJ hs).slice ht, (h.loopD hs).slice ht, surface_per _,
    (h.loopJ hs).per ht, (h.loopD hs).per ht⟩

theorem dirDerivWithin_J (h : Ready b σ) (hp : p ∈ b.base) (z d) :
    dirDerivWithin univ d (σ p).J z = d.1 * (g (p.1, z.1) * (σ p).c z.1) := by
  have hj : Regular (σ p).j := h.j.reg.comp (f := fun x => (p, x)) (by fun_prop)
    fun _ _ => ⟨hp, trivial⟩
  rw [← h.deriv hp]
  refine ((hj.atPoint.cdat _).comp HasRegularDerivAlongAt.id.fst).eqn.trans ?_
  simp [dirDerivWithin, ← smul_eq_mul]

private theorem sub : MapsTo Prod.fst (sea b.base) b.base := fun _ => And.left

theorem fluid [Wind] [Params] [Room] (h : Ready b σ) :
    Fluid Prod.snd (sea b.base) (offshore σ) where
  harm hs := (h.good hs.1).harmonic (exterior_iff.mp hs.2)
  reg := by
    let X := fun s : Spot => surface s.1.1
    let j := fun s : Spot => (σ s.1).J
    let d := fun s : Spot => (σ s.1).D s.1.1
    have he : RegularOn Prod.snd (sea b.base) := by fun_prop
    have hv : ∀ s ∈ sea b.base, s.2 ∈ vacuum (X s) := fun _ hs => exterior_iff.mp hs.2
    have ho := open_sea b.isOpen
    exact reg_param (X := X) (j := j) (d := d) loop_point.reg
      (h.loopJ sub).reg (h.loopD sub).reg he hv ho _

private theorem tagJet {w : Link} {W} (hc : Focus (b.physical w.1 W) w.1 W) :
    PositiveOrderJetBound (jointCap (b.physical w.1 W) w) tag w (b.cap (tag w)) :=
  affJet tag (fun _ _ => HasRegularDerivAlongAt.id.fst.fst.prod HasRegularDerivAlongAt.id.snd.fst)
    (.inl hc.zero')
    fun _ hd => ⟨hd.1.1, hd.2.1⟩

/-- Layer coefficients for scalar potential. -/
private def pc (σ : Sheet → Signal) : Coeff :=
  (D σ, fun w => J σ w • ((scaleG w * scaleR w) • nVec w))

variable {s : Spot} {W : ℝ}

private theorem fee_g [Params] [Wind] [Room] (p) :
    fee * ‖g p‖ * ‖r p‖ ^ 2 ≤ phiCost p.1 := by
  unfold phiCost
  split
  next hn => rw [mul_assoc, Room.neck_product hn, mul_one]
  next hn =>
    have hd : p.1 ≤ ChargingGeometry.join := le_of_not_ge hn
    trop [Room.g_disk hd, Room.r_upper p]

private theorem packed_pc [Params] [Wind] [Room] (h : Ready b σ) {w : Link}
    (hp : w.1.1 ∈ b.base) (hc : Focus (b.physical w.1 W) w.1 W) :
    Packed (b.physical w.1 W) (pc σ) w (rangeFee w.1) (phiCost w.1.1.1 / rangeFee w.1) := by
  have hg := fee_g (loc w)
  have hr := r_norm_pos (loc w)
  have hd : 1 ≤ rangeFee w.1 := le_max_left ..
  constructor
  · refine (hc.scale_g.mul ((h.f.jet (u := tag w) hp).comp (tagJet hc))).mono ?_
    change ‖g (loc w)‖ * (weight (loc w) * fee) ≤ phiCost (loc w).1 / _ * _ / _
    trop [hg, hr, hd, MovingLoop.weight_le (loc w)]
  · refine (((h.j.jet (u := tag w) hp).comp (tagJet hc)).smul
      ((hc.scale_g.mul hc.scale_r).smul hc.face)).mono ?_
    change fee * (‖g (loc w)‖ * ‖r (loc w)‖ * _) ≤ phiCost (loc w).1 / _ * _ / _
    trop [hg, hr, hd]

private theorem pc_layer (y : Spot) : (offshore σ y).1 = mass⁻¹ • layer (pc σ) y := by
  change LayerPotential.potential .. = _
  unfold LayerPotential.potential pf
  simp_rw [surface_normal]
  rfl

theorem physical_phi [Params] [Wind] [Room]
    (h : Ready b σ) (hs : s ∈ sea b.base) (hc : Focus (b.physical s W) s W) :
    JetBound (b.physical s W) (fun y => (offshore σ y).1) s (phiCost s.1.1 / rangeFee s) := by
  simp_rw [pc_layer]
  have hl : JetBound (b.physical s W) (layer (pc σ)) s (phiCost s.1.1 / rangeFee s) := by
    refine layer_estimate (clear_sea b.isOpen) hs hc (h.loopD sub) ?_
      (fun z => h.packed_pc (w := (s, z)) hs.1 hc)
    exact (h.loopJ sub).smul ((loop_g.mul loop_r).smul (loop_face (open_sea b.isOpen)))
  exact ((JetBound.const mass⁻¹).smul hl).mono (by simp [norm_mass])

/-- Layer coefficients for component of velocity. No monopole. -/
private def vc (σ : Sheet → Signal) (a : AsymptoticVector3) : Coeff :=
  (fun _ => 0, fun w => D σ w • a +
    ((scaleG w * C σ w) • (scaleR w • aVec w)) ⨯₃ a)

private theorem vf_dot (h : Ready b σ) (a) (hp : s.1 ∈ b.base) (z) :
    integrand (vc σ a) (s, z) =
      vf (surface s.1.1) (σ s.1).J ((σ s.1).D s.1.1) s.2 z ⬝ᵥ a := by
  unfold vf
  rw [add_dotProduct, smul_dotProduct, dotProduct_comm (_ ⨯₃ _), triple_product_permutation a]
  unfold current
  rw [h.dirDerivWithin_J hp, h.dirDerivWithin_J hp, surface_angle]
  simp only [Xdir, Adir, one_mul, zero_mul, zero_smul, sub_zero, integrand, vc, zero_add,
    dotProduct_add, dotProduct_smul]
  rfl

private theorem velocity_eq (h : Ready b σ) (a) (hs : s ∈ sea b.base) :
    (offshore σ s).2 ⬝ᵥ a = mass⁻¹ • layer (vc σ a) s := by
  change LayerPotential.velocity _ _ _ _ _ ⬝ᵥ a = _
  unfold LayerPotential.velocity layer
  simp_rw [smul_dotProduct, h.vf_dot a hs.1]
  exact congrArg (mass⁻¹ • ·) (((IntEq.self periods
    ((h.good hs.1).vf_regular (exterior_iff.mp hs.2)).ni).dot a).eq.symm)

variable [Params] [Wind] [Room] {A : ℝ}

private theorem packed_vc (h : Ready b σ) {a : AsymptoticVector3} (ha : ‖a‖ ≤ 1) {w : Link}
    (hp : w.1.1 ∈ b.base) (hc : Focus (b.physical w.1 W) w.1 W) (hf : Funded b σ w.1.1 A) :
    Packed (b.physical w.1 W) (vc σ a) w (rangeFee w.1) (A / rangeFee w.1 ^ 2) := by
  have hr := r_norm_pos (loc w)
  have hd : 1 ≤ rangeFee w.1 := le_max_left ..
  constructor
  · exact (JetBound.const 0).mono (by trop [hf.le, hr, hd])
  · have hd' := hc.scale_g.mul ((hf.jet w.2.1).comp (f := tag) (tagJet hc))
    have hc' := hc.scale_g.mul ((h.c.jet (u := tag w) hp).comp (tagJet hc))
    refine ((hd'.smul (.const a)).add
      ((hc'.smul (hc.scale_r.smul hc.angle)).cross (.const a))).mono ?_
    change max (‖g (loc w)‖ * (weight (loc w) * ‖r (loc w)‖ * A) * ‖a‖)
      (‖g (loc w)‖ * (weight (loc w) * fee) * (‖r (loc w)‖ * 1) * ‖a‖) ≤ _
    rw [weight_eq]
    trop [hf.le, hr, hd, one_le_g (loc w), ha]

theorem physical_funded (h : Ready b σ) (hs : s ∈ sea b.base)
    (hc : Focus (b.physical s W) s W) (hf : Funded b σ s.1 A) :
    JetBound (b.physical s W) (fun y => (offshore σ y).2) s (A / rangeFee s ^ 2) := by
  refine JetBound.pi (div_nonneg (fee_pos.le.trans hf.le) (sq_nonneg _)) fun i => ?_
  let a : AsymptoticVector3 := Pi.single i 1
  have ha : ‖a‖ ≤ 1 := by simp [a, Pi.norm_single]
  have hl : JetBound (b.physical s W) (layer (vc σ a)) s (A / rangeFee s ^ 2) := by
    refine layer_estimate (clear_sea b.isOpen) hs hc (.const 0) ?_
      (fun z => h.packed_vc ha (w := (s, z)) hs.1 hc hf)
    have hC : Looping (sea b.base) (C σ) := loop h.c sub
    exact ((h.loopD sub).smul (.const a)).add
      (((loop_g.mul hC).smul (loop_r.smul loop_az)).cross (.const a))
  refine (((JetBound.const mass⁻¹).smul hl).mono (by simp [norm_mass])).congr ?_
  filter_upwards [(open_sea b.isOpen).mem_nhds hs] with y hy
  exact (dotProduct_single_one _ i).symm.trans (h.velocity_eq a hy)

/-- Velocity also via potential gradient. -/
private theorem component (h : Ready b σ) (hs : s ∈ sea b.base) (i : Fin 3) :
    (fun y => (offshore σ y).2 i) =ᶠ[nhds s]
    dirDerivWithin univ (0, Pi.single i 1) (fun y => (offshore σ y).1) := by
  have ho := open_sea b.isOpen
  filter_upwards [ho.mem_nhds hs] with y hy
  refine (dotProduct_single_one _ i).symm.trans ?_
  exact ((h.good hy.1).grad (exterior_iff.mp hy.2) _).symm.trans <|
    (h.fluid.reg.fst.regAt (ho.mem_nhds hy)).dirDerivWithin_right _

theorem fresh (h : Ready b σ) : Fresh b σ (offshore σ) where
  fluid := h.fluid
  phi := h.physical_phi
  funded := h.physical_funded
  vel {s W} hs hc hW := by
    -- On the disk we always have funding. On the neck take a gradient
    -- at scale W; separately, unit scale always works for axial gradient.
    have hd : 1 ≤ rangeFee s := le_max_left ..
    rcases le_total s.1.1 ChargingGeometry.join with hdisk | hn
    · exact (h.physical_funded hs hc (h.disk hs.1 hdisk)).mono (by trop [hd, hW, hc.one])
    refine JetBound.pi (div_nonneg fee_pos.le hW.le) fun i => ?_
    let a : AsymptoticVector3 := Pi.single i 1
    obtain ⟨z, hz0, hz⟩ := exists_col_pos hW
    have hu : ‖z • a‖ ≤ W := by simp [norm_smul, hz, a, Pi.norm_single]
    have hv : z • ((0, a) : Spot) ∈ b.physical s W := by
      rw [Prod.smul_mk, smul_zero]
      exact ⟨hc.zero.1, hu.trans hc.one, (norm_le_pi_norm ..).trans hu,
        (norm_le_pi_norm ..).trans hu⟩
    refine (((h.physical_phi hs hc).dirDerivWithin_of_smul_mem hz0.ne' hv).congr
      (h.component hs i)).mono ?_
    rw [phiCost, ite_eq_left hn]
    trop [hz, hd]
  axial {s W} hs hc := by
    have hd : 1 ≤ rangeFee s := le_max_left ..
    rcases le_total s.1.1 ChargingGeometry.join with hdisk | hn
    · exact ((h.physical_funded hs hc (h.disk hs.1 hdisk)).apply 2).mono (by trop [hd])
    have hw : 0 ≤ W := (norm_nonneg _).trans hc.zero.2.2.1
    have hv : (0, Pi.single 2 1) ∈ b.physical s W :=
      ⟨hc.zero.1, by simp [Pi.norm_single], by simp [hw]⟩
    refine (((h.physical_phi hs hc).cd hv).congr (h.component hs 2)).mono ?_
    rw [phiCost, ite_eq_left hn]
    trop [hd]

end Ready
end Offshore

/-!
## Continuation geometry

Apply Taylor translation in collar height from a fixed signed height
in the isolated strip.
-/

section Geometry

variable [Scale]

/-- Fixed level (by side) to place Taylor center. -/
def baseH : Side → 𝓡
  | .inner => -cpowN (Ex.N * (-9))
  | .outer => cpowN (Ex.N * (-9))

theorem side_ne {i} {h} (hs : onSide i 0 h) : h ≠ 0 := by
  cases i
  · exact ne_of_lt hs
  · exact ne_of_gt hs

private theorem base_side (i) : onSide i 0 (baseH i) := by
  cases i
  · exact neg_lt_zero.mpr (cpowN_pos _)
  · exact cpowN_pos _

private theorem side_mid {i a b} (ha : onSide i 0 a) (hb : onSide i 0 b) {x}
    (hx : x ∈ uIcc a b) : onSide i 0 x := by
  cases i
  · exact hx.2.trans_lt (max_lt ha hb)
  · exact (lt_min ha hb).trans_le hx.1

theorem abs_mid {a b R : 𝓡} (ha : |a| < R) (hb : |b| < R) {x}
    (hx : x ∈ uIcc a b) : |x| < R :=
  abs_lt.mpr (ordConnected_Ioo.uIcc_subset (abs_lt.mp ha) (abs_lt.mp hb) hx)

variable [MovingLoop]

/-- Isolated strip on the chosen side. -/
def Batch.src (b : Batch) (i : Side) : Set Spot :=
  {s | s.1 ∈ b.base ∧ Thin s.1.1 s.2 ∧ onSide i 0 (s.2 2)}

abbrev Batch.liftCap (b : Batch) (x : Sheet × Coord) := tubeCap b.slow b.R x.1.1 x.2.1

namespace Batch
variable [Wind] [Params] [Room] {b : Batch} {i : Side}

theorem src_open : IsOpen (b.src i) := by
  refine (b.isOpen.preimage continuous_fst).inter (open_thin.inter ?_)
  have hc : Continuous (fun s : Spot => s.2 2) := by fun_prop
  cases i
  · exact isOpen_Iio.preimage hc
  · exact isOpen_Ioi.preimage hc

theorem src_maps : MapsTo reach (b.src i) (sea b.base) :=
  fun _ hs => ⟨hs.1, hs.2.1.exterior (side_ne hs.2.2)⟩

theorem src_sub : b.src i ⊆ Gap.wide b.base := fun _ hs => ⟨hs.1, hs.2.1.wide⟩

variable [FarApart]

theorem src_base (i) {s} (hs : s.1 ∈ b.base) : level (baseH i) s ∈ b.src i := by
  refine ⟨hs, ?_, base_side i⟩
  change |baseH i| < width (center s)
  refine col_abs_lt (Gap.width_pos _).le ?_
  rw [Gap.norm_width]
  have he : ‖baseH i‖ = scalePowerNorm (-9) := by
    cases i <;> simp [baseH, norm_cpowN, scalePowerNorm]
  trop [he, r_lo (center s), weight_lo (center s)]

/-- Tube caps have a uniform inner radius. -/
private theorem ball :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Gap.wide b.base, Metric.closedBall 0 r ⊆ b.tube s := by
  obtain ⟨T, hT⟩ := b.upper
  refine ⟨min (min (scalePowerNorm (-2.1)) b.R) (max 1 T)⁻¹, lt_min (lt_min (Real.exp_pos _) b.pos)
    (by positivity), ?_⟩
  intro s hs d hd
  rw [Metric.mem_closedBall, dist_zero_right] at hd
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · trop [hd, hT _ hs.1, b.one hs.1]
  · trop [hd]
  · change ‖d.2 0‖ ≤ ‖g (center s)‖⁻¹
    trop [hd, norm_le_pi_norm d.2 0, Room.g_upper (center s), one_le_g (center s)]
  · trop [hd, norm_le_pi_norm d.2 1]
  · change ‖d.2 2‖ ≤ ‖r (center s)‖
    trop [hd, norm_le_pi_norm d.2 2, r_lo (center s)]

/-- Distance to Taylor center strictly affordable. -/
private theorem far (i) {s} (hs : s ∈ Gap.wide b.base) :
    (cpowN (-0.05))⁻¹ • (s - level (baseH i) s) ∈ b.tube s := by
  have hb := src_sub (src_base (s := s) i hs.1)
  have h : |baseH i| < cpowN (-0.05) * r (s.1.1, s.2 0) := hb.2
  have he := hs.2
  unfold Wide Gap.broad at he
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Prod.smul_fst, Prod.fst_sub, level, sub_self, smul_zero] using zero hs.1
  · change ‖_ * (s.2 0 - s.2 0)‖ ≤ _
    simp
  · change ‖_ * (s.2 1 - s.2 1)‖ ≤ _
    simp
  change ‖_ * (s.2 2 - baseH i)‖ ≤ _
  trop [norm_mono (abs_nonneg _) he.le, norm_mono (abs_nonneg _) h.le]

theorem zone (b : Batch) (i) :
    Zone (baseH i) (cpowN (-0.05)) (b.src i) (Gap.wide b.base) b.liftCap where
  small := ⟨(cpowN_pos _).ne', by trop []⟩
  source := src_open
  target := Gap.isOpen_wide b.isOpen
  sub := src_sub
  base _ hs := src_base i hs.1
  thick s hs x hx := by
    have hb := src_base (s := s) i hs.1
    exact ⟨hs.1, abs_mid hb.2.1 hs.2.1 hx, side_mid (base_side i) hs.2.2 hx⟩
  wide s hs x hx := by
    have hb := src_sub (src_base (s := s) i hs.1)
    exact ⟨hs.1, abs_mid hb.2 hs.2 hx⟩
  ball := ball
  far _ hs := far i hs

end Batch
end Geometry

/-!
## Branches

Application of continuation to physical-side estimates. The extension
is canonical and instantaneous.
-/

section Branches

variable [Scale] [MovingLoop] [Wind]

/-- Instantaneous continuation to both branches. -/
def launch (t : 𝓡) (v : Pool) : Site :=
  (v, fun i x => (extend (baseH i) (fun y => (v (world t y)).1) x,
                  extend (baseH i) (fun y => (v (world t y)).2) x))

/-- Apply continuation in families. -/
def float (v : Water) : Vacuum :=
  waterSet fun p => launch p.1 (slice v p)

-- Pullback to chart.
abbrev deck (v : Water) (s : Spot) := v (reach s)
abbrev scalar (v : Water) (s : Spot) := (deck v s).1
abbrev vector (v : Water) (s : Spot) := (deck v s).2

namespace Fresh

variable [Params] [Room] {b : Batch} {σ : Sheet → Signal}
  {v : Water} (h : Fresh b σ v)
  {i : Side} {s : Spot}

include h

private theorem deck_reg (i) : RegularOn (deck v) (b.src i) :=
  h.fluid.reg.comp
    (RegularOn.id.fst.prod Gap.regular_chart.onSet)
    Batch.src_maps

private theorem scalar_jet (hs : s ∈ b.src i) :
    JetBound (b.tube s) (scalar v) s (phiCost s.1.1) := by
  have hw := Batch.src_sub hs
  exact ((h.phi (Batch.src_maps hs) (Batch.focus_world hw)).comp (Batch.reach_jet hw)).mono
    (div_le_self (fee_pos.le.trans (fee_phi _)) (le_max_left ..))

private theorem vector_jet (hs : s ∈ b.src i) :
    JetBound (b.tube s) (vector v) s (fee / sliceR s) :=
  have hw := Batch.src_sub hs
  (h.vel (Batch.src_maps hs) (Batch.focus_world hw) (r_norm_pos _)).comp (Batch.reach_jet hw)

theorem fits_scalar (i) : Fits b.liftCap (b.src i) (scalar v) :=
  ⟨(h.deck_reg i).fst, scalePowerNorm 1, fun _ hs => (h.scalar_jet hs).mono (phi_one _)⟩

private theorem deck_harm (i) : HarmonicOn Gap.chart (scalar v) (vector v) (b.src i) := by
  intro s hs
  have ht := Batch.src_maps hs
  have hv : RegularAt (slice v s.1) (reach s).2 :=
    reg_slice (h.fluid.reg.regAt ((open_sea b.isOpen).mem_nhds ht))
  exact (h.fluid.harm ht).comp (.id) hv.fst hv.snd
    (regular_world s.1.1).atPoint

variable [FarApart]

theorem fits_vector (i) : Fits b.liftCap (b.src i) (vector v) :=
  ⟨(h.deck_reg i).snd, fee / scalePowerNorm (-1), fun _ hs => (h.vector_jet hs).mono
    (div_le_div_of_nonneg_left fee_pos.le (Real.exp_pos _) (r_lo _))⟩

theorem tube_phi (i) (hs : s ∈ Gap.wide b.base) :
    JetBound (b.tube s) (fun y => ((float v).2 i y).1) s (phiCost s.1.1) :=
  (b.zone i).cjet (h.fits_scalar i) hs ((b.zone i).far s hs)
    (h.scalar_jet ((b.zone i).base hs))

theorem tube_vel (i) (hs : s ∈ Gap.wide b.base) :
    JetBound (b.tube s) (fun y => ((float v).2 i y).2) s (fee / sliceR s) :=
  (b.zone i).cjet (h.fits_vector i) hs ((b.zone i).far s hs)
    (h.vector_jet ((b.zone i).base hs))

theorem tube_funded (i) {A} (hs : s ∈ Gap.wide b.base) (hf : Funded b σ s.1 A) :
    JetBound (b.tube s) (fun y => ((float v).2 i y).2) s A := by
  refine (b.zone i).cjet (h.fits_vector i) hs ((b.zone i).far s hs) ?_
  have ht := (b.zone i).base hs
  have hw := Batch.src_sub ht
  exact ((h.funded (Batch.src_maps ht) (Batch.focus_world hw) hf).comp (Batch.reach_jet hw)).mono
    (div_le_self (fee_pos.le.trans hf.le) (one_le_pow₀ (le_max_left ..)))

theorem tube_axial (i) (hs : s ∈ Gap.wide b.base) : ‖((float v).2 i s).2 2‖ ≤ fee := by
  let a := fun y => vector v y 2
  have hj {t} (ht : t ∈ b.src i) : JetBound (b.tube t) a t fee :=
    have hw := Batch.src_sub ht
    (h.axial (Batch.src_maps ht) (Batch.focus_world hw)).comp (Batch.reach_jet hw)
  have hf : Fits b.liftCap (b.src i) a :=
    ⟨(h.deck_reg i).snd.apply 2, fee, fun _ ht => hj ht⟩
  have he : spread (baseH i) a s = ((float v).2 i s).2 2 :=
    (b.zone i).extend_map (h.fits_vector i) hs rfl (ContinuousLinearMap.proj 2)
      (g := slice a s.1) (Filter.Eventually.of_forall fun _ => rfl)
  rw [← he]
  exact ((b.zone i).cjet hf hs ((b.zone i).far s hs) (hj ((b.zone i).base hs))).norm

private theorem tube_fluid (i) :
    Fluid Gap.chart (Gap.wide b.base) ((float v).2 i) := by
  have z := b.zone i
  have hc : Fits b.liftCap (Gap.wide b.base) Gap.chart :=
    ⟨Gap.regular_chart.onSet, 1, fun _ => Batch.world_jet⟩
  exact ⟨(z.fits (h.fits_scalar i)).1.prod (z.fits (h.fits_vector i)).1, fun {p x} =>
    z.harm_spread hc (h.fits_scalar i) (h.fits_vector i) (h.deck_harm i) (p, x)⟩

private theorem tube_agree (hs : s ∈ b.src i) : (float v).2 i s = deck v s :=
  Prod.ext ((b.zone i).agree (h.fits_scalar i) hs) ((b.zone i).agree (h.fits_vector i) hs)

end Fresh

variable [Params] [Room] [FarApart] {b : Batch}

theorem Batch.near_src (i) {s} (hs : s.1 ∈ b.base) :
    ∀ᶠ a in nhds (baseH i), level a s ∈ b.src i :=
  (regular_level s).atPoint.diff.continuousAt.eventually
    (Batch.src_open.mem_nhds (Batch.src_base i hs))

/-- To prove a symmetry on extended branches, it suffices to check
in the isolated strip (on the source side). -/
theorem Fresh.equivariant {σ v} (h : Fresh b σ v) (i : Side) {p x y}
    (hp : p ∈ b.base) (hy : Wide p.1 y) (he : x 2 = y 2)
      (L : AsymptoticVector3 →L[𝓡] AsymptoticVector3)
    (hL : ∀ a, level a (p, x) ∈ b.src i → level a (p, y) ∈ b.src i →
      deck v (level a (p, x)) = ((deck v (level a (p, y))).1, L (deck v (level a (p, y))).2)) :
    (float v).2 i (p, x) = (((float v).2 i (p, y)).1, L ((float v).2 i (p, y)).2) := by
  have hx := Batch.near_src i (s := (p, x)) hp
  have hy' := Batch.near_src i (s := (p, y)) hp
  simp only [float, waterSet, launch, Prod.mk.injEq]
  constructor
  · refine extend_congr he ?_
    filter_upwards [hx, hy'] with a hx hy
    have := congrArg Prod.fst (hL a hx hy)
    exact this
  · refine (b.zone i).extend_map (h.fits_vector i) (x := (p, y)) ⟨hp, hy⟩ he L ?_
    filter_upwards [hx, hy'] with a hx hy
    have := congrArg Prod.snd (hL a hx hy)
    exact this

theorem Fresh.brine {σ v} (h : Fresh b σ v) :
    Brine b.base (float v) where
  physical := h.fluid
  branch := h.tube_fluid
  agree {i p x} hp ht hs := (h.tube_agree (s := (p, x)) (i := i) ⟨hp, ht, hs⟩).symm
  per i {p x y} hp _ hy hl he := by
    refine h.equivariant i hp hy he (ContinuousLinearMap.id _ _) ?_
    intro a hx hy
    have hx' := thin_iff.mp hx.2.1
    have hy' := thin_iff.mp hy.2.1
    refine congrArg v (Prod.ext rfl
      (((Gap.valid OpenRep.univ).chart_eq_iff hx' hy').mpr ⟨?_, rfl⟩))
    simpa only [level, label_coord, reference] using hl

end Branches

/-!
## Crossing the reference surface
-/

section Crossing

variable [Scale] [MovingLoop] [Wind]

/-- Raw solve (instantaneous, based on jumps alone). -/
def Signal.pool (σ : Signal) (t : 𝓡) : Site := launch t (σ.physical t)

abbrev pourPool (σ : Sheet → Signal) (p : Sheet) : Site := (σ p).pool p.1

variable [Params] [Room]

theorem embedded (t z) : EmbeddedAt periods (surface t) z where
  flat := by
    rw [surface_angle, surface_x]
    constructor
    · refine smul_ne_zero (g_pos _).ne' fun he => ?_
      simpa [he] using along_dot (t, z.1) z.2
    · refine smul_ne_zero (Room.r_pos _).ne' fun he => ?_
      simpa [he] using az_dot z.2
    · simp [along_dot_az]
  inj := by
    intro w hw he
    rw [← world_zero, ← world_zero] at he
    have ht y := (thin_iff (s := ((t, 0), coord y 0))).mp (thin_zero t y)
    have h := (((Gap.valid OpenRep.univ).chart_eq_iff (ht _) (ht _)).mp he.symm).1
    simp only [label_coord, Like, Prod.fst_add, Prod.snd_add, add_sub_cancel_left] at h
    have sep {p x : 𝓡} (hp : 0 < p) (hx : x ∈ uIcc (-(p / 2)) (p / 2))
        (hi : x / p ∈ cInt) : x = 0 := by
      rw [uIcc_of_le (neg_le_self (half_pos hp).le)] at hx
      refine (div_eq_zero_iff.mp (cInt_eq_zero hi ?_)).resolve_right hp.ne'
      rw [abs_div, abs_of_pos hp, div_lt_one hp]
      exact (abs_le.mpr hx).trans_lt (half_lt_self hp)
    exact Prod.ext (sep one_pos hw.1 h.1) (sep two_mul_cpi_pos hw.2 h.2)

private theorem oriented (t z) :
    0 < dirDerivWithin univ (coord 0 1) (world t) (coord z 0) ⬝ᵥ normal (surface t) z := by
  rw [world_height, surface_normal, dotProduct_smul, face_eq]
  refine mul_pos (mul_pos (g_pos _) (Room.r_pos _)) ?_
  simp [coord, rev_dot, Meridian.dot, ← sub_eq_add_neg]
  exact sub_pos.mp (lt_of_lt_of_le (by norm_num : (0 : 𝓡) < 1 / 2) (Room.det_nu (t, z.1)))

namespace Ready
variable {b : Batch} {σ : Sheet → Signal} (h : Ready b σ)
  (hb : Brine b.base (waterSet (pourPool σ))) {p : Sheet}
include h hb

/-- Apply trace jump theorem. -/
private theorem crossing (hp : p ∈ b.base) (z : Coord) :
    let v := (pourPool σ p).2
    let x := coord z 0
    (v .outer x).1 - (v .inner x).1 = (σ p).J z ∧
    (v .outer x).2 ⬝ᵥ normal (surface p.1) z -
      (v .inner x).2 ⬝ᵥ normal (surface p.1) z = (σ p).D p.1 z := by
  have hz := thin_zero p.1 z
  refine Trace.crossing (b := (pourPool σ p).2) (h.good hp) (embedded _ _)
    (world_zero p.1) (regular_world _).atPoint
    ((Gap.valid OpenRep.univ).nonsing (p := p) (thin_iff.mp hz)).2
    (oriented _ _) (fun i => (hb.reg b.isOpen hp i hz.wide).diff.continuousAt) ?_
  have hopen : IsOpen {x | Thin p.1 x} :=
    open_thin.preimage (continuous_const (y := p) |>.prodMk continuous_id)
  filter_upwards [hopen.mem_nhds hz] with x hx
  change Thin p.1 x at hx
  exact fun i hs => ⟨exterior_iff.mp (hx.exterior (side_ne hs)), (hb.agree hp hx hs).symm⟩

/-- Also tangential velocity jump by differentiating potential jump. -/
theorem jumps : JumpsAt b σ (pourPool σ) := by
  intro p hp z
  let v := (pourPool σ p).2
  let x := coord z 0
  obtain ⟨h1, h2⟩ := h.crossing hb hp z
  refine ⟨h1, (sub_dotProduct ..).trans h2, ?_⟩
  have hz := (thin_zero p.1 z).wide
  have hd (i) : HasRegularDerivAlongAt z Xdir (fun y => (v i (coord y 0)).1)
      ((v i x).2 ⬝ᵥ dirDerivWithin univ Xdir (surface p.1) z) := by
    have hr : RegularAt (v i) x := hb.reg b.isOpen hp i hz
    refine ((hr.fst.cdat (coord Xdir 0)).comp (cd_coord .id (.const 0))).of_eq ?_
    rw [← Trace.coord_tangent (world_zero p.1) (regular_world _).atPoint]
    exact (hb.harm hp i hz).grad _
  have he := ((hd .outer).sub (hd .inner)).eqn
  rw [show (fun y => (v .outer (coord y 0)).1 - (v .inner (coord y 0)).1) = (σ p).J from
    funext fun y => (h.crossing hb hp y).1, h.dirDerivWithin_J hp] at he
  exact (sub_dotProduct ..).trans (he.symm.trans (one_mul _))

end Ready
end Crossing

/-!
## Axisymmetry and conclusion for the raw reference problem
Rotational equivariance comes from layers, preserved by continuation.
Swirl is zero by taking angular derivative of potential.
-/

variable [Scale]

theorem rot_rev (a θ x) : rot a (rev θ x) = rev (θ + a) x := by
  ext i; fin_cases i <;> simp [rev, rot_apply, csin_add, ccos_add] <;> ring

private theorem rolling (f : 𝓡 → 𝓡 × AsymptoticVector3)
    (hf : ∀ θ, f θ = ((f 0).1, rot θ (f 0).2)) (hz : (f 0).2 ⬝ᵥ az 0 = 0) :
    ∃ (φ : 𝓡) (v : 𝓡 × 𝓡), ∀ θ, f θ = (φ, rev θ v) := by
  refine ⟨(f 0).1, ((f 0).2 0, (f 0).2 2), fun θ => ?_⟩
  simp [az, dotProduct, Fin.sum_univ_succ] at hz
  rw [hf θ]
  congr 1
  ext i; fin_cases i <;> simp [rev, rot_apply, hz, mul_comm]

/-- Azimuthal velocity is zero since it differentiates a constant potential. -/
private theorem no_swirl {f : 𝓡 → 𝓡 × AsymptoticVector3} (hf : ∀ θ, f θ = ((f 0).1, rot θ (f 0).2))
    {r : 𝓡} (hr : r ≠ 0)
    (hd : HasRegularDerivAlongAt 0 1 (fun θ => (f θ).1) ((f 0).2 ⬝ᵥ (r • az 0))) :
    (f 0).2 ⬝ᵥ az 0 = 0 := by
  have hc : (fun θ => (f θ).1) = fun _ => (f 0).1 := funext fun θ => by rw [hf θ]
  have he := hd.eqn
  rw [hc, dirDerivWithin_const, dotProduct_smul] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hr

variable [MovingLoop]

theorem rot_surface (t a z) : surface t (z + (0, a)) = rot a (surface t z) := by
  simp [surface, rot_rev]

theorem exterior_rot {t x} (hx : exterior t x) (a) : exterior t (rot a x) :=
  exterior_iff.mpr (rot_mem (rot_surface t a) (exterior_iff.mp hx))

namespace Ready
variable {b : Batch} {σ : Sheet → Signal} (h : Ready b σ) {p : Sheet} (hp : p ∈ b.base)
include h hp

theorem physical_rot {x} (hx : exterior p.1 x) (a) :
    offshore σ (p, rot a x) = ((offshore σ (p, x)).1, rot a (offshore σ (p, x)).2) := by
  have g := h.good hp
  obtain ⟨h1, h2⟩ := g.rot_invariant (rot_surface p.1 a) (fun z => by simp [Signal.J])
    (fun z => by simp [Signal.D]) (exterior_iff.mp hx)
  exact Prod.ext h1 h2

theorem spins_free : SpinsFree (slice (offshore σ) p) p.1 := by
  intro x θ hx
  let v := slice (offshore σ) p
  have hx0 : exterior p.1 (rev 0 x) := by
    simpa only [rot_rev, add_neg_cancel] using exterior_rot hx (-θ)
  have hf (a) : v (rev a x) = ((v (rev 0 x)).1, rot a (v (rev 0 x)).2) := by
    have := h.physical_rot hp hx0 a
    rw [rot_rev, zero_add] at this
    exact this
  refine rolling (fun a => v (rev a x)) hf ?_
  by_cases hz : x.1 = 0
  · have he : rev cpi x = rev 0 x := by simp [rev, hz]
    have he' := hf cpi
    rw [he] at he'
    have h2 := congrArg (fun y => y.2 1) he'
    simp [rot_apply] at h2
    simp [az, dotProduct, Fin.sum_univ_succ]
    linarith only [h2]
  have hx' := exterior_iff.mp hx0
  have g := h.good hp
  have hr : RegularAt (fun y => (v y).1) (rev 0 x) :=
    g.reg_potential.regAt (g.isOpen.mem_nhds hx')
  exact no_swirl hf hz
    (((hr.cdat _).comp (f := fun a => rev a x) (cd_revolve 0 x)).of_eq (g.grad hx' _))

variable [Wind]
  [Params] [Room] [FarApart]

private theorem tube_rot (i) (x k : 𝓡) (hw : Wide p.1 (coord (x, 0) k)) (a) :
    let v := (pourPool σ p).2 i
    v (coord (x, a) k) = ((v (coord (x, 0) k)).1, rot a (v (coord (x, 0) k)).2) := by
  refine h.fresh.equivariant i (x := coord (x, a) k) hp hw rfl (rot a) ?_
  intro t _ ht
  have hr : reach (level t (p, coord (x, a) k)) =
      (p, rot a (reach (level t (p, coord (x, 0) k))).2) := by
    simp [reach, world, Gap.chart, level, coord, Gap.label, rot_rev]
  unfold deck
  rw [hr]
  exact h.physical_rot hp (Batch.src_maps ht).2 a

theorem spins : Spins (pourPool σ p) p.1 := by
  intro i x k hw
  let c (a) := coord (x, a) k
  let v := (pourPool σ p).2 i
  have hf := h.tube_rot hp i x k hw
  refine rolling (fun a => v (c a)) hf ?_
  have hb : Brine b.base (waterSet (pourPool σ)) := h.fresh.brine
  have hr : RegularAt v (c 0) := hb.reg b.isOpen hp i hw
  have hd : HasRegularDerivAlongAt 0 1 c (coord Adir 0) :=
    cd_coord ((HasRegularDerivAlongAt.const x).prod .id) (.const k)
  refine no_swirl hf hw.r_positive.ne' (((hr.fst.cdat _).comp hd).of_eq ?_)
  exact ((hb.harm hp i hw).grad _).trans (by rw [world_angle]; rfl)

omit hp in
theorem raw : Raw b σ (pourPool σ) where
  ready := h
  brine := h.fresh.brine
  jumps := h.jumps h.fresh.brine
  spins hp := h.spins hp
  spinsFree := h.spins_free
  fresh := h.fresh
  phi i {_} hs := h.fresh.tube_phi i hs
  vel i {_} hs := h.fresh.tube_vel i hs
  axial i {_} hs := h.fresh.tube_axial i hs
  funded i {_ _} hs := h.fresh.tube_funded i hs

end Ready

/-- Encapsulate the solve to prevent costly kernel reduction through projections. -/
public opaque release [Wind] :
    { f : 𝓡 → Signal → Site // ∀ [Params] [Room] [FarApart] {b σ},
      Ready b σ → Raw b σ (fun p => f p.1 (σ p)) } :=
  ⟨fun t signal => signal.pool t, fun h => Ready.raw h⟩

end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
