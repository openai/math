module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Resolve
import OAI.Analysis.AsymptoticField.BoxI.BoxFlux
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.CoreScaleGeometry
import OAI.Analysis.AsymptoticField.Piola
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Mean radial flux

Integrate divergence in polar coordinates (without division at the
axis). The axial primitive of mean radial surface velocity is
an endpoint difference of axial currents. In particular it need
not lose an axial length.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

open Set Filter Topology EmissionCurve.Shoal

/-!
## Reaching through the disk

Real branch through a disk even for the tiny leakage term:
move the jump cut just outside.
-/

section Shaft

open EmissionCurve

/-- Disk in station coordinates, truncated by axial reach. -/
abbrev shaft := {x ∈ plaza | area x ≤ 1 / 2}

private abbrev lift : Gap.Height := fun _ => width / 2

private theorem lift_cut (B : Set Gap.Panel) [EmissionCurve] : (collar B).Cut lift where
  ni := .const _
  per _ _ := rfl
  near _ _ := by
    change |width / 2 - 0| < width
    rw [sub_zero, abs_of_pos (half_pos (cpowN_pos _))]
    exact half_lt_self (cpowN_pos _)

variable {s : Segment} {t : 𝓡} [EmissionCurve] [Params] [Props]

private theorem below {y} (hy : inReach y) (g : chart y ∈ shaft) :
    y 2 < width / 2 := by
  have hx := EmissionCurve.core_of_chart (hy.trans Column.reach_lt_one)
    ((mem_ball_zero_iff.mp g.1).le.trans (by tfast))
  have a := g.2
  rw [EmissionCurve.chart_core hx (hy.trans Column.reach_lt_one),
    area_polar _ _ (by positivity)] at a
  have m : y 2 ≤ 1 - r (y 0) := by
    nlinarith
  exact m.trans_lt (PhysicalExtension.lt_of_norm_lt (half_pos (cpowN_pos _)).le
    (hx.offset.trans_lt (by tfast)))

private theorem shaft_off {B : Set Gap.Panel} {p x} (hp : p ∈ B) (hx : x ∈ shaft) :
    (p, x) ∈ (collar B).outside lift := by
  refine ⟨hp, fun z he => ?_⟩
  change chart (Gap.coord z (width / 2)) = x at he
  subst x
  exact (lt_irrefl _ (below (show ‖width / 2‖ < Column.reach by tfast) hx))

abbrev inTube (y : AsymptoticVector3) := |y 2 - 0| < width

/-- The inner branch continues through the disk with small velocity. -/
def Routed (a : s.Sky) (t : 𝓡) : Prop :=
  ∀ u ∈ parts, ∃ S w, IsOpen S ∧ shaft ⊆ S ∧ Still S w ∧
    (∀ x ∈ shaft, ‖velocity w x‖ ≤ small) ∧
    (∀ y, inTube y → chart y ∈ shaft → w (chart y) = branch a t u y)

local instance : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist

omit [Params] [Props] in
private theorem Routed.add {a b : s.Sky} (h : Routed a t) (k : Routed b t) :
    Routed (a + b) t := by
  intro u hu
  obtain ⟨S, v, o, e, hv, bv, ev⟩ := h u hu
  obtain ⟨T, w, o', e', hw, bw, ew⟩ := k u hu
  refine ⟨S ∩ T, v + w, o.inter o', fun _ hx => ⟨e hx, e' hx⟩, ?_,
    fun x hx => um_add (bv x hx) (bw x hx), ?_⟩
  · rw [show v + w = v - (0 - w) by abel]
    exact (hv.mono inter_subset_left).sub
      ((Still.zero.sub hw o').mono inter_subset_right) (o.inter o')
  · intro y ht hx
    rw [Pi.add_apply, ev y ht hx, ew y ht hx]
    rw [← eq_sub_iff_add_eq, branch, branch, branch, ← turn_sub]
    exact congrArg _ (add_sub_cancel_right (readAir (face t y) (y 2) a)
      (readAir (face t y) (y 2) b)).symm

variable [FarApart]

/-- For a leak. Refill beyond the disk; still tiny. -/
private theorem send_routed {c} (g : Slow c tiny) (ht : t ∈ s.tile.dom) :
    Routed ((send c s).air .inner) t := by
  intro u hu
  let V := pool u (c.pair s)
  let p : Gap.Panel := (t, 0)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ((s.tile.isOpen.prod isOpen_univ).mem_nhds
    (show p ∈ s.tile.dom ×ˢ univ from ⟨ht, trivial⟩))
  let B := Metric.ball p r
  let C := collar B
  have hp : p ∈ B := Metric.mem_ball_self hr
  have cg : C.Good V := (JumpSolver.pool_good _ hu).restrict hb
  have v : C.Valid := Track.valid (.ball ..)
  obtain ⟨w, hw⟩ := v.refill cg (lift_cut _)
  have agree (y) (hy : (p, y) ∈ C.tube) (hx : chart y ∈ shaft) :
      w (p, chart y) = branch ((send c s).air .inner) t u y :=
    hw.good.agree (i := .inner) hy (below (JumpSolver.low_tube hy.2) hx)
  refine ⟨(p, ·) ⁻¹' C.outside lift, Gap.slice w p,
    (v.open_outside (lift_cut _)).isOpen.preimage
      (continuous_const.prodMk continuous_id'),
    fun _ hx => shaft_off hp hx, Still.of_fluid hw.good.physical (fun _ => id),
    ?_, fun y hy hx => agree y ⟨hp, hy⟩ hx⟩
  intro x hx
  change ‖(w (p, x)).2‖ ≤ _
  by_cases m : (p, x) ∈ C.move '' C.tube
  · obtain ⟨⟨q, y⟩, hy, e⟩ := m
    change (q, chart y) = _ at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [agree y hy hx]
    exact (turn_le hu ..).trans
      (g.speed (s.skin_mem.mpr ht) _ (JumpSolver.low_tube hy.2))
  · have d : x ∈ domain := by
      rintro ⟨z, rfl⟩
      exact m ⟨(p, Gap.coord z 0), v.center.mem_tube hp _, rfl⟩
    rw [hw.far m]
    have k := sea_tiny (g.wallet ht) ht d
    exact (pi_norm_le_iff_of_nonneg (by tfast)).mpr fun j =>
      (part_norm hu _).trans ((norm_le_pi_norm _ j).trans k)

variable [PagesTheory] [NearlyInternal.ColKernelTheory]
  [ExRad] [Inflator] [InflateAPI]

/-- Combine with through filling of master-minus-bass on the court. -/
theorem Inlet.routed {d e} (h : Inlet d e) (ht : t ∈ s.tile.dom) :
    Routed ((delta d e s).air .inner) t := by
  rw [delta_split]
  refine Routed.add ?_ (send_routed h.leak_slow ht)
  intro u hu
  obtain ⟨w, hw, k⟩ := (h.on_court ht).fills u hu
  refine ⟨plaza, w, Metric.isOpen_ball, fun _ hx => hx.1, hw.toStill,
    fun x hx => (k x hx.1).norm, ?_⟩
  intro y hy hx
  exact hw.air _ ⟨JumpSolver.low_tube hy, hx.1⟩

end Shaft

/-! ## Divergence identity and disk estimate -/

namespace Fuse

abbrev I := uIcc (0 : 𝓡) 1
abbrev p := 2 * cpi
abbrev c (a : 𝓡) := ccos (p * a)
abbrev s (a : 𝓡) := csin (p * a)

def x (d z r a : 𝓡) : AsymptoticVector3 := ![r * c a, r * s a, z - d]

variable (d : 𝓡) (v : AsymptoticVector3 → AsymptoticVector3)

/-- Radial velocity on the tube of fixed radius. -/
def radial (z r a) := c a * v (x d z r a) 0 + s a * v (x d z r a) 1

/-! Pull back by cylindrical coordinates (axial, angular, radial).
Use the adjugate to avoid division even at the axis;
divide density by $-2\pi$ (orientation-reversing chart,
angles measured in turns). -/

open scoped Matrix Matrix.Norms.Elementwise
open BoxI

def Y (q : AsymptoticVector3) : AsymptoticVector3 := x d (q 0) (q 2) (q 1)

def flux (q : AsymptoticVector3) : AsymptoticVector3 :=
  (-p)⁻¹ • ((jacobianWithin univ (Y d) q).adjugate *ᵥ v (Y d q))

private theorem regY : Regular (Y d) := by
  have a := (RegularOn.const p (S := (univ : Set AsymptoticVector3))).mul
    (RegularOn.id.apply (1 : Fin 3))
  refine RegularOn.pi fun i => ?_
  fin_cases i
  exacts [(RegularOn.id.apply 2).mul a.ccos, (RegularOn.id.apply 2).mul a.csin,
    (RegularOn.id.apply 0).sub (.const d)]

private theorem dir (q w) : dirDerivWithin univ w (Y d) q =
    ![w 2 * c (q 1) + q 2 * (-s (q 1) * (p * w 1)),
      w 2 * s (q 1) + q 2 * (c (q 1) * (p * w 1)),
      w 0] :=
  let h (i : Fin 3) := (HasRegularDerivAlongAt.id (x := q) (v := w)).apply i
  let a := (h 1).const_mul p
  (((h 2).mul a.ccos).vecCons (((h 2).mul a.csin).vecCons
    (((h 0).sub (.const d)).of_eq (sub_zero _) |>.vecCons .vecEmpty))).eqn

private theorem row (q i) : flux d v q i =
    ((dirDerivWithin univ (asymptoticUnitVec (i+1)) (Y d) q ⨯₃ dirDerivWithin univ
      (asymptoticUnitVec (i+2)) (Y d) q) ⬝ᵥ v (Y d q)) / -p := by
  rw [flux, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, adjugate_eq_cross, div_eq_inv_mul]
  rfl

private theorem seam (x z) :
    flux d v ![x, 1, z] 1 = flux d v ![x, 0, z] 1 := by
  have e : c 1 = c 0 := by simpa [c, p] using ccos_periodic 0
  have e' : s 1 = s 0 := by simpa [s, p] using csin_periodic 0
  rw [row, row, dir, dir, dir, dir]
  simp only [Y, Fuse.x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, e, e']

private theorem side (q) :
    flux d v q 2 = q 2 * radial d v (q 0) (q 2) (q 1) := by
  rw [row, dir, dir, div_eq_iff (by simp [p])]
  simp [dotProduct, Fin.sum_univ_three, cross_apply, asymptoticUnitVec, radial, Y]
  ring

private theorem cap (q) :
    flux d v q 0 = q 2 * v (Y d q) 2 := by
  rw [row, dir, dir, div_eq_iff (by simp [p])]
  simp [dotProduct, Fin.sum_univ_three, cross_apply, asymptoticUnitVec]
  linear_combination -q 2 * p * v (Y d q) 2 * csin_sq_add_ccos_sq (p * q 1)

variable {d v}

/-- Regularity, incompressibility and a velocity bound throughout
the disk tube. No jet estimates required. -/
structure Test (d : 𝓡) (v : AsymptoticVector3 → AsymptoticVector3)
    (S : Set AsymptoticVector3) (b : 𝓡) (M : ℝ) : Prop where
  op : IsOpen S
  reg : RegularOn v S
  div : EqOn (cdiv univ v) (fun _ => 0) S
  maps {z r : 𝓡} : z ∈ uIcc 0 b → r ∈ I → ∀ a,
    x d z r a ∈ S ∧ ‖v (x d z r a)‖ ≤ M

namespace Test

variable {S : Set AsymptoticVector3} {b : 𝓡} {M : ℝ}
variable (h : Test d v S b M)
include h


/-- Integrated mean radial velocity on the outer tube wall:
a difference of cap fluxes, bounded without losing length. -/
theorem estimate : ‖intervalIntegral 0 b (fun z => intervalIntegral 0 1 (radial d v z 1))‖ ≤ M := by
  let T := (Y d) ⁻¹' S
  have m {q} (hq : q ∈ prism b 1 1) : Y d q ∈ S ∧ ‖v (Y d q)‖ ≤ M :=
    h.maps hq.1 hq.2.2 _
  have e : prism b 1 1 ⊆ T := fun _ hq => (m hq).1
  have ot : IsOpen T := h.op.preimage (continuousOn_univ.mp (regY d).continuousOn)
  have r := (regY d).mono (subset_univ T)
  have g : RegularOn (flux d v) T :=
    (RegularOn.const _).smul ((r.jacobianWithin_univ ot).adjugate.mulVec (h.reg.comp r (fun _ => id)))
  have zero : EqOn (cdiv univ (flux d v)) 0 (prism b 1 1) := by
    intro q hq
    unfold flux
    rw [cdiv_smul_post,
      cdiv_pull ((regY d).regAt univ_mem) (h.reg.regAt (h.op.mem_nhds (m hq).1)), h.div (m hq).1,
      mul_zero, smul_zero]
    rfl
  have lo (q) (hq : q ∈ prism b 1 1) : ‖flux d v q 0‖ ≤ M := by
    rw [cap]
    exact um_mul_left ((dc_norm_step hq.2.2).trans_eq norm_one)
      ((norm_le_pi_norm ..).trans (m hq).2)
  simpa [side] using price ot e g zero (fun _ _ _ _ => seam ..) lo

/-- Apply to a complex radial trace, one part at a time. -/
theorem complex {u : Part} {f : 𝓡 → 𝓡 → 𝓒}
    (hf : NearlyInternalOn (fun q => f q.1 q.2) (uIcc 0 b ×ˢ I))
    (e : ∀ z ∈ uIcc 0 b, ∀ a, u (f z a) = radial d v z 1 a) :
    ‖u (intervalIntegral 0 b (fun z => intervalIntegral 0 1 (f z)))‖ ≤ M := by
  rw [← intervalIntegral_clm (NearlyInternalOn.intervalIntegral_const hf) u]
  refine le_trans (le_of_eq (congrArg norm (intervalIntegral_congr ?_))) h.estimate
  exact fun z hz => (intervalIntegral_clm (hf.holdLeft hz) u).symm.trans
    (intervalIntegral_congr fun a _ => e z hz a)

end Test
end Fuse

/-! ## Apply at the unit ring -/

abbrev booth := scalePowerNorm 0.104

variable {s : Segment} {t b z : 𝓡}

private theorem place (ht : t ∈ s.tile.dom) (hz : ‖z‖ ≤ booth)
    {r} (hr : r ∈ Fuse.I) (a) : Fuse.x (U * t) z r a ∈ shaft := by
  have rn : ‖r‖ ≤ 1 := (dc_norm_step hr).trans_eq norm_one
  have area_eq : area (Fuse.x (U * t) z r a) = r ^ 2 / 2 := by
    simp only [Fuse.x, Fuse.c, Fuse.s, area, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination r ^ 2 / 2 * csin_sq_add_ccos_sq (Fuse.p * a)
  refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
  · rw [norm_asymptoticVector3_max]
    exact max_lt
      ((max_le (um_mul_left rn (norm_ccos_le_one _)) (um_mul_left rn (norm_csin_le_one _))).trans_lt
        (by tfast))
      ((um_sub hz ((drift ht).trans (by tfast))).trans_lt (by tfast))
  · rw [area_eq]
    rw [Fuse.I, uIcc_of_le zero_le_one] at hr
    nlinarith [hr.1, hr.2]

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

private def seat (t z θ : 𝓡) :=
  Gap.coord (locate t z, θ) (ringH (locate t z))

omit [FarApart] in
private theorem seat_spec (ht : t ∈ s.tile.dom) (hz : ‖z‖ ≤ booth) (a) :
    inTube (seat t z (Fuse.p * a)) ∧ EmissionCurve.chart
      (seat t z (Fuse.p * a)) = Fuse.x (U * t) z 1 a := by
  have hb := hz.trans (show booth ≤ scalePowerNorm 0.105 by tfast)
  have hx := locate_core ht hb
  have he : EmissionCurve.meridian (locate t z) (ringH (locate t z)) = (1, z - U * t) := by
    rw [EmissionCurve.m_core hx, ringH, add_sub_cancel]
    exact congrArg _ (eq_sub_of_add_eq (boost_locate ht hb))
  constructor
  · change |ringH (locate t z) - 0| < _
    rw [sub_zero]
    exact col_abs_lt (cpowN_pos _).le (hx.offset.trans_lt (by tfast))
  · simp [EmissionCurve.chart, seat, Gap.coord, he, Fuse.x, Fuse.c, Fuse.s]

/-- Primitive bound for routed collars. -/
theorem Routed.mean {a : s.Sky} (h : Routed a t) (ht : t ∈ s.tile.dom)
    (hb : ‖b‖ ≤ booth) :
    ‖intervalIntegral 0 b
      (fun z => intervalIntegral 0 1 fun w => (atEye a t z (2 * cpi * w)).v.r)‖ ≤ small := by
  let f z w := (atEye a t z (2 * cpi * w)).v.r

  have l {y} (hy : y ∈ uIcc 0 b) := (dc_norm_step hy).trans hb
  have hf : NearlyInternalOn (fun p => f p.1 p.2) (uIcc 0 b ×ˢ Fuse.I) := by
    refine (((Eye.scan a.v.r).reg.comp
      (((RegularOn.const t).prod RegularOn.id.fst).prod
        ((RegularOn.const (2 * cpi)).mul RegularOn.id.snd))
      (fun _ _ => s.skin_mem.mpr ht)).congr ?_).ni
    intro p hp
    exact ((Eye.scan_eye a.v.r (x := (t, p.1)) ⟨ht, trivial⟩
      ((l hp.1).trans (by tfast)) _).self_of_nhds).symm
  refine of_parts_le fun u hu => ?_
  obtain ⟨S, w, op, e, g, hv, j⟩ := h u hu
  have test : Fuse.Test (U * t) (velocity w) S b small :=
    ⟨op, g.reg.snd, g.div, fun hz hr p =>
      let m := place ht (l hz) hr p
      ⟨e m, hv _ m⟩⟩
  refine test.complex hf (fun z hz p => ?_)
  obtain ⟨hp, he⟩ := seat_spec ht (l hz) p
  have q : w (Fuse.x (U * t) z 1 p) = turn u (2 * cpi * p) (atEye a t z (2 * cpi * p)) := by
    rw [← he]
    exact j _ hp (by rw [he]; exact place ht (l hz) right_mem_uIcc p)
  rw [Fuse.radial, velocity, q]
  exact congrArg (·.1) (Trip.cyl_cart (2 * cpi * p) ((atEye a t z (2 * cpi * p)).v.via u)).symm

end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
