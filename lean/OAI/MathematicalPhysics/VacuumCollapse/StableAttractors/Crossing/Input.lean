module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Input geometry

`Lab` geometry: echo-periodic functions (`_add` lemmas), the lifted radial set,
transport (`wt`, generator `gen`), and the physical model (`move`, `U`).
In particular:

* `traj_Z`, `of_trapped`: `Z` parametrizes the invariant trapped set.
* `jet_vel`, `p_vel`, `gen_Z`: on this set our physical model motion agrees
  to first order as a symbol, with the correct transport generator.
* `u_Z`, `vec_Z`: evaluation of reconstruction coefficients on the set.

In the first half `x` often stands for a radial-set **parameter** or angle representative
(a punctured-space vector); in the second half it may instead be an ordinary spatial position.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped EO Est Price
open Set Filter Topology Cyl ER Wave Wave.HF
open Ray (Phase)
open scoped Matrix.Norms.Elementwise Accelerate

section
variable {c : Source.Config} [ready : c.Ready] {T : Render.Trial c}

lemma wave_reg (h : T.Good) : COn 10000 T.wave univ := by
  apply h.wave.lower
  have l := ready.large
  have c₀ := ready.count
  have n := ready.late
  have d := ready.many
  unfold Source.Config.W
  enat_omega

lemma wave_like (h : T.Good) :
    T.wave.OpticLike (T.frozen.eWave T.metric) where
  reg := fun x _ => (wave_reg h x (mem_univ _)).lower (by decide)
  prin := fun x hx => congrArg Prod.fst (h.wave_eq hx)
  b _ hx := by rw [h.wave_eq hx]

end

namespace Lab
open StableAttractors.Extensions

variable (m : Lab)

lemma opt : StationOpt m.c.M m.c.α m.L m.T.G m.T.H m.T.mark :=
  m.good.opt

lemma pos : 0 < m.L := m.opt.pos

lemma kpos : 0 < m.κ := m.red.pos
lemma small : m.κ < 0.001 := by exact m.red.small

lemma gap : 0.4 < m.d ∧ m.d < 0.6 := by
  unfold d
  price only [m.good.rates]

lemma alpha : 0 < m.c.α ∧ m.c.α < 0.0001 := by
  unfold Source.Config.α
  price only [m.good.source.many]

lemma high : 10000 ≤ m.c.r := by
  price only [m.ready.high, m.good.source.many, m.good.source.deep]

lemma waveLike : m.T.wave.OpticLike (m.T.frozen.eWave m.T.metric) :=
  @wave_like _ m.ready _ m.good

lemma waveReg : COn 10000 m.T.wave univ :=
  @wave_reg _ m.ready _ m.good

lemma horizon : IsHorizon 5000 .inner m.g univ m.H := by
  have := m.ready.large
  exact (m.opt.horizon .inner).of_le (by enat_omega)

lemma hor : IsHorizon 2 .inner m.g univ m.H :=
  m.horizon.of_le (by decide)

lemma side5 : GoodSide 5000 .inner m.g := by
  have := m.ready.large
  exact (m.opt.good.side _).of_le (by exact_mod_cast (show 5000 ≤ 4 * m.c.M by omega))

lemma side : GoodSide 2 .inner m.g :=
  m.side5.of_le (by decide)

lemma Hper : Periodic m.H m.L := m.opt.horPeriodic _
lemma gper : Periodic m.g m.L := m.opt.periodic _

variable (e : Bool) (s t v : ℝ) {x y : X 3} {c : ℝ}

lemma shell_ne (hx : x ∈ shell 3) : x ≠ 0 :=
  len_pos.mp (by rw [show len x = 1 from hx]; norm_num)

lemma ang_ne (hx : x ≠ 0) : ang x ≠ 0 := shell_ne (ang_mem hx)

/-! ## Lift -/

def radH (x : X 3) : ℝ := m.H (X.cons t x)

lemma radH_mem (x) : m.radH t x ∈ Ioo 0.24 0.26 := m.hor.range _ (mem_univ _)
lemma radH_pos (x) : 0 < m.radH t x := lt_trans (by norm_num) (m.radH_mem t x).1

lemma radH_ang (x) : m.radH t (ang x) = m.radH t x :=
  m.hor.radial_ang t x

lemma radH_smul (x) (hc : 0 < c) : m.radH t (c • x) = m.radH t x :=
  m.hor.radial_smul t x hc

lemma radH_add (x) : m.radH (t + m.L) x = m.radH t x := m.Hper.cons _ _

lemma lift_reg (hx : x ≠ 0) :
    CAt 4000 (fun p : ℝ × X 3 => m.lift p.1 p.2) (t, x) :=
  m.horizon.reg_lift (by decide) (mem_univ _) hx

lemma lift_ang (x) : m.lift t (ang x) = m.lift t x := m.hor.lift_ang t x

lemma lift_smul (x) (hc : 0 < c) : m.lift t (c • x) = m.lift t x :=
  m.hor.lift_smul t x hc

lemma lift_add : m.lift (t + m.L) = m.lift t := m.Hper.lift _ _

lemma lift_fst (x) : (m.lift t x).1 = m.radH t x • ang x := rfl

lemma len_lift (hx : x ≠ 0) : len (m.lift t x).1 = m.radH t x :=
  m.hor.len_pos_eq (mem_univ _) hx

lemma ang_lift (hx : x ≠ 0) : ang (m.lift t x).1 = ang x :=
  m.hor.ang_lift (mem_univ _) hx

lemma pos_ne (hx : x ≠ 0) : (m.lift t x).1 ≠ 0 := m.hor.pos_ne (mem_univ _) hx

lemma freq_lift (hx : x ≠ 0) : Ray.freq (m.lift t x) = 1 :=
  m.hor.freq_lift (by decide) (mem_univ _) hx

lemma lift_ne (hx : x ≠ 0) : (m.lift t x).2 ≠ 0 :=
  shell_ne (m.freq_lift t hx)

lemma lift_neg (hx : x ≠ 0) : (m.lift t x).2 ⬝ᵥ x < 0 := by
  have h : 0 < (-1) * ((m.lift t x).2 ⬝ᵥ x) :=
    m.hor.lift_sign (by decide) (mem_univ _) hx
  price

/-! Smoothness lemmas below often take regular plots and are tagged
`est`, so that we can check smoothness of larger expressions. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞} {w : E} {σ τ : E → ℝ} {χ : E → X 3} {ζ : E → Phase 3}

@[est] lemma lift_C (hk : k ≤ 4000) (ht : CAt k τ w) (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.lift (τ p) (χ p)) w :=
  CAt.chain (f := fun p => (τ p, χ p)) ((m.lift_reg _ hne).lower hk) (by est)

@[est] lemma radH_C (hk : k ≤ 4000) (ht : CAt k τ w) (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.radH (τ p) (χ p)) w := by
  unfold radH
  have hp : 0 < rad (X.cons (τ w) (χ w)) := by simpa [rad, len_pos] using hne
  est [m.horizon.reg _ (mem_univ _) hp]

@[est] lemma radial_C (hk : k ≤ 4000) (ht : CAt k τ w) (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.radial (τ p) (χ p)) w := by
  unfold radial
  est

lemma lift_pos (x) : m.lift t (m.lift s x).1 = m.lift t x := by
  rw [m.lift_fst, m.lift_smul _ _ (m.radH_pos s x), m.lift_ang]

lemma radial_pos (hx : x ≠ 0) : 0 < m.radial t x := by
  have h := m.lift_neg t (m.pos_ne t hx)
  rw [m.lift_pos, dotProduct_comm] at h
  exact neg_pos.mpr h

lemma radial_ang (x) : m.radial t (ang x) = m.radial t x := by
  rw [radial, radial, m.lift_ang]

lemma radial_smul (x) (hc : 0 < c) : m.radial t (c • x) = m.radial t x := by
  rw [radial, radial, m.lift_smul _ _ hc]

lemma radial_add : m.radial (t + m.L) = m.radial t := by
  funext x; rw [radial, radial, m.lift_add]

/-! ## The two signs -/

@[est] lemma unit_C (hk : k ≤ 4000) (ht : CAt k τ w) (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.unit e (τ p) (χ p)) w := by
  unfold unit Ray.dil
  est

lemma unit_true (x) : m.unit true t x = m.lift t x := by
  simp [unit, sign, Ray.dil]

lemma unit_ang (x) : m.unit e t (ang x) = m.unit e t x := by
  rw [unit, unit, m.lift_ang]

lemma unit_smul (x) (hc : 0 < c) : m.unit e t (c • x) = m.unit e t x := by
  rw [unit, unit, m.lift_smul _ _ hc]

lemma unit_fst (x) : (m.unit e t x).1 = (m.lift t x).1 := rfl

lemma unit_snd (x) : (m.unit e t x).2 = sign e • (m.lift t x).2 := rfl

lemma freq_unit (hx : x ≠ 0) : Ray.freq (m.unit e t x) = 1 := by
  have h := m.freq_lift t hx
  unfold Ray.freq at *
  rw [m.unit_snd, len_smul, h]
  cases e <;> norm_num [sign]

lemma unit_ne (hx : x ≠ 0) : (m.unit e t x).2 ≠ 0 :=
  shell_ne (m.freq_unit e t hx)

lemma unit_add : m.unit e (t + m.L) = m.unit e t := by
  funext; rw [unit, unit, m.lift_add]

lemma dot_unit_ne (hx : x ≠ 0) : (m.unit e t x).2 ⬝ᵥ x ≠ 0 := by
  rw [m.unit_snd, smul_dotProduct, smul_eq_mul]
  exact mul_ne_zero (by cases e <;> norm_num [sign]) (m.lift_neg t hx).ne

@[est] lemma Z_C (hk : k ≤ 4000) (ht : CAt k τ w) (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.Z e (τ p) (χ p)) w := by
  unfold Z Ray.dil
  est

lemma Z_fst (x) : (m.Z e t x).1 = (m.lift t x).1 := rfl

lemma Z_snd (x) : (m.Z e t x).2 = len x • (m.unit e t x).2 := rfl

lemma Z_smul (x) (hc : 0 < c) : m.Z e t (c • x) = Ray.dil c (m.Z e t x) := by
  simp only [Z, m.unit_smul _ _ _ hc, len_smul, abs_of_pos hc, Ray.dil, mul_smul]

lemma freq_Z (hx : x ≠ 0) : Ray.freq (m.Z e t x) = len x := by
  rw [Z, Ray.freq_dil (len_pos.mpr hx).le, m.freq_unit _ _ hx, mul_one]

lemma Z_ne (hx : x ≠ 0) : (m.Z e t x).2 ≠ 0 := by
  rw [m.Z_snd]
  exact smul_ne_zero (len_pos.mpr hx).ne' (m.unit_ne e t hx)

lemma Z_add : m.Z e (t + m.L) = m.Z e t := by
  funext; rw [Z, Z, m.unit_add]

lemma Z_ang (hx : x ≠ 0) : m.Z e t (ang x) = m.unit e t x := by
  simp [Z, len_ang hx, m.unit_ang, Ray.dil]

lemma dot_Z_ne (hx : x ≠ 0) : (m.Z e t x).1 ⬝ᵥ (m.Z e t x).2 ≠ 0 := by
  rw [m.Z_fst, m.Z_snd, dotProduct_comm, smul_dotProduct, smul_eq_mul]
  refine mul_ne_zero (len_pos.mpr hx).ne' ?_
  simpa only [unit, m.lift_pos] using m.dot_unit_ne e t (m.pos_ne t hx)

/-! ## Angular motion -/

@[est] lemma turn_C (hk : k ≤ 4000) (hs : CAt k σ w) (ht : CAt k τ w)
    (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.turn (σ p) (τ p) (χ p)) w :=
  CAt.chain (f := fun p => (σ p, τ p, χ p))
    (m.horizon.reg_flow_high m.side5 (by decide) (by enat_omega) _ _ hne) (by est)

lemma turn_mem (hx : x ≠ 0) : m.turn s t x ∈ shell 3 := m.hor.flow_mem m.side s t hx

lemma turn_ne (hx : x ≠ 0) : m.turn s t x ≠ 0 := shell_ne (m.turn_mem s t hx)

lemma turn_ang (x) : m.turn s t (ang x) = m.turn s t x := m.hor.flow_ang s t x

lemma turn_smul (x) (hc : 0 < c) : m.turn s t (c • x) = m.turn s t x :=
  m.hor.flow_smul s t x hc

lemma turn_self (hx : x ≠ 0) : m.turn t t x = ang x :=
  m.hor.flow_self (mem_univ _) hx

lemma turn_trans (hx : x ≠ 0) : m.turn t v (m.turn s t x) = m.turn s v x :=
  m.hor.flow_trans m.side s t v hx

lemma turn_add : m.turn (s + m.L) (t + m.L) = m.turn s t :=
  m.Hper.hor_flow m.gper .inner s t

/-! ## Wave extension and rays -/

variable {z : Phase 3}

lemma backdrop : m.T.wave.Backdrop 10000 univ :=
  ⟨fun x _ => m.waveReg x (mem_univ _), fun t _ => m.good.wave_space t,
   fun x _ => m.good.wave_hyp x⟩

lemma track (hz : z.2 ≠ 0) : Track m.T.wave e s t z :=
  m.backdrop.track (by decide) (subset_univ _) hz e

lemma path (hz : z.2 ≠ 0) : RayPath m.q e s t z := (m.track e s t hz).toRayPath

@[est] lemma q_reg (p : X 4) : CAt 10000 m.q p := (m.waveReg p (mem_univ _)).fst

lemma q_good (p) : (m.q p).Good := m.good.wave_hyp p

lemma q_per : Periodic m.q m.L :=
  fun p => congrArg Prod.fst (m.good.wave_time p)

lemma q_eq : EqOn m.q (wpOf ∘ m.g) (tube 1) :=
  fun _ hp => congrArg Prod.fst (m.good.wave_eq hp)

lemma wp_match (p) (hp : p ∈ tube 1) : MatchesWP m.q m.g p := by
  have ha : CAt 2 m.q p := (m.q_reg p).lower (by decide)
  have hb := m.side.good p hp
  refine ⟨ha, hb, m.q_eq hp, ?_⟩
  have hd := (MatchesWP.of_eq hb (EventuallyEq.refl _ _)).c2
  exact (tube_uniqueDiffOn zero_lt_one p hp).eq
    ((ha.diff (by decide)).hasFDerivAt.hasFDerivWithinAt)
    (((hd.diff (by decide)).hasFDerivAt.hasFDerivWithinAt).congr m.q_eq (m.q_eq hp))

lemma traj_eq (hg : Ray.Segment m.g s t z (tube 1)) :
    traj m.q true s t z = Ray.flow m.g 0 s t z :=
  (RayPath.of_ray hg.flows (fun u hu => m.wp_match _ (hg.stays u hu))).2 t right_mem_uIcc

lemma transport_add (hz : z.2 ≠ 0) :
    traj m.q e (s + m.L) (t + m.L) z = traj m.q e s t z ∧
    ∀ j, weightedTransport m.T.wave e j (s + m.L) (t + m.L) z =
      weightedTransport m.T.wave e j s t z :=
  ((m.track e s t hz).period m.good.wave_time).2

lemma traj_reg (hz : z.2 ≠ 0) :
    CAt 4000 (fun p : ℝ × ℝ × Phase 3 => traj m.q e p.1 p.2.1 p.2.2) (s, t, z) :=
  (m.path e s t hz).cAt (fun _ _ => (m.q_reg _).lower (by decide))

/-! ## Phase radial set -/

lemma seg (hx : x ≠ 0) : Ray.Segment m.g s t (m.lift s x) (tube 1) :=
  m.hor.segment_lift m.side s t hx

@[est] lemma ratio_C (hk : k ≤ 4000) (hs : CAt k σ w) (ht : CAt k τ w)
    (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.ratio (σ p) (τ p) (χ p)) w := by
  have hne' := m.lift_ne (σ w) hne
  have hr := CAt.chain (f := fun p => (σ p, τ p, m.lift (σ p) (χ p)))
    ((m.traj_reg true _ _ hne').lower hk) (by est)
  unfold ratio Ray.freq
  est
  exact (m.path true (σ w) (τ w) hne').end_ne

lemma ratio_pos (hx : x ≠ 0) : 0 < m.ratio s t x :=
  Ray.freq_pos.mpr (m.path true s t (m.lift_ne s hx)).end_ne

lemma ratio_ang (x) : m.ratio s t (ang x) = m.ratio s t x := by
  rw [ratio, ratio, m.lift_ang]

lemma ratio_smul (x) (hc : 0 < c) : m.ratio s t (c • x) = m.ratio s t x := by
  rw [ratio, ratio, m.lift_smul _ _ hc]

lemma ratio_add (hx : x ≠ 0) : m.ratio (s + m.L) (t + m.L) x = m.ratio s t x := by
  rw [ratio, ratio, m.lift_add, (m.transport_add true s t (m.lift_ne s hx)).1]

lemma ratio_self (hx : x ≠ 0) : m.ratio t t x = 1 := by
  rw [ratio, traj_self, m.freq_lift _ hx]

lemma traj_lift (hx : x ≠ 0) :
    traj m.q true s t (m.lift s x) =
      Ray.dil (m.ratio s t x) (m.lift t (m.turn s t x)) := by
  have h : Ray.dflow m.g s t (m.lift s x) = m.lift t (m.turn s t x) :=
    m.hor.dflow_lift m.side s t hx
  rw [← h, ratio, m.traj_eq s t (m.seg s t hx), Ray.dflow, Ray.dil_dir]

lemma ratio_trans (hx : x ≠ 0) :
    m.ratio s t x * m.ratio t v (m.turn s t x) = m.ratio s v x := by
  have hn := m.lift_ne s hx
  conv_rhs => rw [ratio]
  rw [← (m.path true s t hn).traj_change (m.path true s v hn),
    m.traj_lift s t hx,
    (m.path true t v (m.lift_ne t (m.turn_ne s t hx))).traj_dil (m.ratio_pos s t hx),
    Ray.freq_dil (m.ratio_pos s t hx).le]
  rfl

lemma traj_signed (hz : z.2 ≠ 0) :
    traj m.q e s t (Ray.dil (sign e) z) =
      Ray.dil (sign e) (traj m.q true s t z) := by
  cases e
  · simpa [sign, Ray.dil] using (m.path true s t hz).traj_flip
  · simp [sign, Ray.dil]

lemma traj_unit (hx : x ≠ 0) :
    traj m.q e s t (m.unit e s x) =
      Ray.dil (m.ratio s t x) (m.unit e t (m.turn s t x)) := by
  rw [unit, m.traj_signed e s t (m.lift_ne s hx), m.traj_lift s t hx, unit]
  exact Prod.ext rfl (smul_comm _ _ _)

@[est] lemma slide_C (hk : k ≤ 4000) (hs : CAt k σ w) (ht : CAt k τ w)
    (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.slide (σ p) (τ p) (χ p)) w := by
  unfold slide
  est

lemma len_slide (hx : x ≠ 0) : len (m.slide s t x) = len x * m.ratio s t x := by
  rw [slide, len_smul, abs_of_pos (mul_pos (len_pos.mpr hx) (m.ratio_pos s t hx)),
    show len (m.turn s t x) = 1 from m.turn_mem s t hx, mul_one]

lemma slide_ne (hx : x ≠ 0) : m.slide s t x ≠ 0 := by
  rw [← len_pos, m.len_slide s t hx]
  exact mul_pos (len_pos.mpr hx) (m.ratio_pos s t hx)

lemma slide_self (hx : x ≠ 0) : m.slide t t x = x := by
  rw [slide, m.ratio_self t hx, mul_one, m.turn_self t hx, len_smul_ang]

lemma slide_smul (x) (hc : 0 < c) : m.slide s t (c • x) = c • m.slide s t x := by
  rw [slide, slide, m.ratio_smul s t x hc, m.turn_smul s t x hc,
    len_smul, abs_of_pos hc, mul_assoc, mul_smul]

lemma slide_trans (hx : x ≠ 0) : m.slide t v (m.slide s t x) = m.slide s v x := by
  have hp := mul_pos (len_pos.mpr hx) (m.ratio_pos s t hx)
  rw [slide, m.len_slide s t hx, slide, m.ratio_smul _ _ _ hp,
    m.turn_smul _ _ _ hp, m.turn_trans s t v hx, mul_assoc, m.ratio_trans s t v hx]
  rfl

lemma traj_Z (hx : x ≠ 0) : traj m.q e s t (m.Z e s x) = m.Z e t (m.slide s t x) := by
  rw [Z, (m.path e s t (m.unit_ne e s hx)).traj_dil (len_pos.mpr hx), m.traj_unit e s t hx,
    Z, m.len_slide s t hx, slide, m.unit_smul _ _ _ (mul_pos (len_pos.mpr hx) (m.ratio_pos s t hx))]
  exact Prod.ext rfl (mul_smul _ _ _).symm

lemma factor_lift (hx : x ≠ 0) :
    Ray.factor m.g s t (m.lift s x) = m.ratio s t x := by
  rw [Ray.factor, m.freq_lift _ hx, div_one, ratio, m.traj_eq s t (m.seg s t hx)]

lemma pos_mem (hx : x ≠ 0) : (m.lift t x).1 ∈ ball 1 := by
  change len _ ≤ 1
  rw [m.len_lift t hx]
  exact (m.radH_mem t x).2.le.trans (by norm_num)

lemma trapped_Z (hx : x ≠ 0) : Trapped m.q e s (m.Z e s x) :=
  ⟨m.Z_ne _ _ hx, fun t => (m.path e s t (m.Z_ne _ _ hx)).flows, fun t => by
    rw [m.traj_Z e s t hx, m.Z_fst]; exact m.pos_mem _ (m.slide_ne s t hx)⟩

lemma trapped_lift (hx : x ≠ 0) : Trapped m.q true s (m.lift s x) := by
  rw [← m.unit_true, ← m.Z_ang true s hx]
  exact m.trapped_Z true s (ang_ne hx)

/-- All rays trapped in the unit ball are here. -/
lemma of_trapped (hz : z.2 ≠ 0)
    (ht : ∀ t, (traj m.q e s t z).1 ∈ ball 1) :
    ∃ x, x ≠ 0 ∧ z = m.Z e s x := by
  let w := Ray.dil (sign e) z
  have he : Ray.dil (sign e) w = z := by
    cases e <;> simp [w, Ray.dil, sign]
  have hn : w.2 ≠ 0 := smul_ne_zero (by cases e <;> norm_num [sign]) hz
  obtain ⟨x, hx, heq⟩ : (s, Ray.dir w) ∈ horSet .inner m.H := by
    refine (m.opt.attracts .inner).mem_of_trapped m.hor (fun t _ => ?_)
    refine (segment_iff m.wp_match).mpr ⟨hn, (m.path true s t hn).flows, fun r _ => ?_⟩
    have h := ht r
    rw [← he, m.traj_signed _ _ _ hn] at h
    change rad _ ≤ 1
    simpa [rad, Ray.event] using (show len (traj m.q true s r w).1 ≤ 1 from h)
  change Ray.dir w = m.lift s x at heq
  have hp := Ray.freq_pos.mpr hn
  refine ⟨Ray.freq w • x, smul_ne_zero hp.ne' (shell_ne hx), ?_⟩
  rw [m.Z_smul _ _ _ hp, Z, unit, ← heq, show len x = 1 from hx]
  calc
    z = Ray.dil (sign e) (Ray.dil (Ray.freq w) (Ray.dir w)) := by rw [Ray.dil_dir, he]
    _ = _ := by simp [Ray.dil, smul_comm (sign e) (Ray.freq w)]

/-! ## Phase transport -/

lemma flowReg : (flow m.T.wave e).Reg 9999 univ :=
  flow_reg isOpen_univ m.backdrop e

lemma p_tc : TCos univ 10000 1 (m.p e) := (m.flowReg e).p

@[est] lemma p_C (hk : k ≤ 10000) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : (ζ w).2 ≠ 0) :
    CAt k (fun p => m.p e (τ p) (ζ p)) w :=
  CAt.chain (f := fun p => (τ p, ζ p))
    (((m.p_tc e).cat _ (mem_univ _) _ hne).lower hk) (by est)

lemma p_add : m.p e (t + m.L) = m.p e t := by
  funext z
  unfold p ham
  simp [Ray.event, m.q_per.cons]

abbrev wt : ℝ → ℝ → Phase 3 → EndR := weightedTransport m.T.wave e m.c.r

@[est] lemma wt_C (hk : k ≤ 9999) (hs : CAt k σ w) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : (ζ w).2 ≠ 0) :
    CAt k (fun p => m.wt e (σ p) (τ p) (ζ p)) w :=
  CAt.chain (f := fun p => (σ p, τ p, ζ p))
    ((m.track e _ _ hne).weight_cAt
      (fun _ _ => (m.q_reg _).lower (by enat_omega))
      (fun _ _ => (m.waveReg _ (mem_univ _)).lower (by enat_omega)) _) (by est)

@[est] lemma gen_C (hk : k ≤ 9999) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : (ζ w).2 ≠ 0) :
    CAt k (fun p => m.gen e (τ p) (ζ p)) w := by
  have h : CAt k (fun p => (τ p, ζ p)) w := by est
  have hb : CAt k (fun p => bmat m.T.wave e (τ p) (ζ p)) w :=
    CAt.chain (f := fun p => (τ p, ζ p))
      (cAt_bmat (k := k) (t := τ w) (z := ζ w)
      ((m.waveReg _ (mem_univ _)).lower (by enat_omega))
      ((m.q_reg _).lower (by enat_omega)) ((m.q_good _).2 _ hne) e) h
  have hf : CAt k (fun p => freqRate (m.p e (τ p)) (ζ p)) w :=
    CAt.chain (f := fun p => (τ p, ζ p))
      (((tc_freqRate (k := 9999) (m.p_tc e)).cat _ (mem_univ _) _ hne).lower hk) h
  unfold gen
  est

lemma wt_deriv (hz : z.2 ≠ 0) :
    HasDerivAt (fun u => m.wt e s u z)
      (m.gen e t (traj m.q e s t z) * m.wt e s t z) t :=
  (m.track e s t hz).weight_deriv _

lemma wt_initial (hz : z.2 ≠ 0) :
    HasDerivAt (fun u => m.wt e t u z) (m.gen e t z) t := by
  simpa only [traj_self, wt, weight_self _ _ _ _ hz, mul_one] using m.wt_deriv e t t hz

lemma gen_add : m.gen e (t + m.L) = m.gen e t := by
  have h (i) : Periodic (ellDer m.T.wave.prin i) m.L := by
    have h : Periodic (fun p => (m.T.wave.prin p).ell) m.L :=
      fun p => congrArg _ (m.q_per p)
    intro p
    unfold ellDer pd
    rw [Function.Periodic.fderiv_real h p]
  have hp : Periodic m.T.wave.prin m.L := m.q_per
  funext z
  simp only [gen, m.p_add, bmat, Ray.event, Wave.gen, speedDer, m.good.wave_time.cons,
    hp.cons, (h _).cons]

lemma gen_dil (hz : z.2 ≠ 0) (hc : 0 < c) :
    m.gen e t (Ray.dil c z) = m.gen e t z := by
  have hd : (Ray.dil c z).2 ≠ 0 := smul_ne_zero hc.ne' hz
  refine (m.wt_initial e t hd).unique ?_
  refine (m.wt_initial e t hz).congr_of_eventuallyEq (Eventually.of_forall (fun u => ?_))
  exact (m.track e t u hz).weight_dil hc _

lemma gen_signed (hz : z.2 ≠ 0) :
    m.gen e t (Ray.dil (sign e) z) = m.gen true t z := by
  cases e
  · simp only [Ray.dil, sign, neg_smul, one_smul, Bool.false_eq_true, ↓reduceIte]
    have hd : (z.1, -z.2).2 ≠ 0 := neg_ne_zero.mpr hz
    refine (m.wt_initial false t hd).unique ?_
    refine (m.wt_initial true t hz).congr_of_eventuallyEq (Eventually.of_forall (fun u => ?_))
    exact (m.track true t u hz).weight_flip _
  · simp [Ray.dil, sign]

/-! ## Transport on the radial set -/

@[est] lemma B_C (hk : k ≤ 4000) (ht : CAt k τ w) (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.B (τ p) (χ p)) w := by
  unfold B
  est
  exact m.lift_ne _ hne

lemma B_add : m.B (t + m.L) = m.B t := by
  funext x; rw [B, B, m.lift_add, m.gen_add]

lemma B_ang (x) : m.B t (ang x) = m.B t x := by
  rw [B, B, m.lift_ang]

lemma gen_Z (hx : x ≠ 0) : m.gen e t (m.Z e t x) = m.B t (m.Z e t x).1 := by
  rw [m.Z_fst, Z, m.gen_dil _ _ (m.unit_ne _ _ hx) (len_pos.mpr hx), unit,
    m.gen_signed e t (m.lift_ne _ hx), B, m.lift_pos]

@[est] lemma U_C (hk : k ≤ 4000) (hs : CAt k σ w) (ht : CAt k τ w)
    (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.U (σ p) (τ p) (χ p)) w := by
  change CAt _ (fun p => m.wt true _ _ _) w
  est
  exact m.lift_ne _ hne

lemma U_self (hx : x ≠ 0) : m.U t t x = 1 := weight_self _ _ _ _ (m.lift_ne t hx)

lemma U_ang (x) : m.U s t (ang x) = m.U s t x := by
  rw [U, U, m.lift_ang]

lemma U_smul (x) (hc : 0 < c) : m.U s t (c • x) = m.U s t x := by
  rw [U, U, m.lift_smul _ _ hc]

lemma U_trans (hx : x ≠ 0) : m.U t v (m.turn s t x) * m.U s t x = m.U s v x := by
  have hn := m.lift_ne s hx
  have hp := m.track true t v (m.lift_ne t (m.turn_ne s t hx))
  unfold U
  rw [← hp.weight_dil (m.ratio_pos s t hx), ← m.traj_lift s t hx]
  exact (m.track true s t hn).weight_change (m.track true s v hn) _

lemma U_add (hx : x ≠ 0) : m.U (s + m.L) (t + m.L) x = m.U s t x := by
  rw [U, U, m.lift_add, (m.transport_add _ _ _ (m.lift_ne s hx)).2]

lemma U_deriv (hx : x ≠ 0) :
    HasDerivAt (fun u => m.U s u x) (m.B t (m.turn s t x) * m.U s t x) t := by
  have h := m.wt_deriv true s t (m.lift_ne s hx)
  rw [m.traj_lift s t hx, m.gen_dil _ _ (m.lift_ne t (m.turn_ne s t hx))
    (m.ratio_pos s t hx)] at h
  exact h

end Lab

/-! ## Differentiating -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ∞} {x : E}

namespace DiffRules

@[scoped est 20] lemma tangent {f : E → F} (hf : CAt 1 f x) (v : E) :
    Moves f x v (f x) (fderiv ℝ f x v) :=
  Moves.of_diff hf.diff1

@[scoped est 60] lemma param_fd {f : E → F → G} {g : E → F}
    (hf : CAt (k+1) (fun p : E × F => f p.1 p.2) (x, g x))
    (hg : CAt k g x) :
    CAt k (fun p => fderiv ℝ (f p) (g p)) x :=
  ContDiffAt.fderiv (f := f) hf hg (by simp)

@[scoped est] lemma param_der {f : E → ℝ → G} {g : E → ℝ}
    (hf : CAt (k+1) (fun p : E × ℝ => f p.1 p.2) (x, g x))
    (hg : CAt k g x) :
    CAt k (fun p => deriv (f p) (g p)) x := by
  unfold deriv
  exact (param_fd hf hg).clm_apply contDiffAt_const

@[scoped est] lemma exp {f : E → ℝ} {v : E} {y w : ℝ} (h : Moves f x v y w) :
    Moves (fun p => Real.exp (f p)) x v (Real.exp y) (Real.exp y * w) :=
  h.trans (by exact ⟨by fun_prop, rfl, by simp [mul_comm]⟩)

end DiffRules

open scoped DiffRules

/-- Time derivative of a spatial derivative. -/
lemma mixed (f : ℝ → E → F) (t : ℝ) (x v : E)
    (hf : CAt 2 (fun p : ℝ × E => f p.1 p.2) (t, x) := by est) :
    HasDerivAt (fun s => fderiv ℝ (f s) x v)
      (fderiv ℝ (fun y => deriv (fun s => f s y) t) x v) t := by
  have h : CAt 1 (fun s => fderiv ℝ (f s) x v) t := by est
  unfold deriv
  rw [← fderiv_interchange f hf]
  exact h.diff1.hasDerivAt

end

open scoped DiffRules

namespace Lab

variable (m : Lab) (e : Bool) (s t v : ℝ) {x y : X 3} {c : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞} {w : E} {σ τ : E → ℝ} {χ : E → X 3}

/-! ## Physical model -/

@[est] lemma scale_C (hk : k ≤ 4000) (hs : CAt k σ w) (ht : CAt k τ w)
    (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.scale (σ p) (τ p) (χ p)) w := by
  have hn := m.turn_ne (σ w) (τ w) hne
  unfold scale
  est
  exact (mul_pos (m.ratio_pos _ _ hne) (m.radial_pos _ hn)).ne'
  exact hn

lemma scale_pos (hx : x ≠ 0) : 0 < m.scale s t x :=
  div_pos (m.radial_pos _ hx)
    (mul_pos (m.ratio_pos _ _ hx) (m.radial_pos _ (m.turn_ne s t hx)))

lemma scale_ang (x) : m.scale s t (ang x) = m.scale s t x := by
  rw [scale, scale, m.radial_ang, m.turn_ang, m.ratio_ang]

lemma scale_smul (x) (hc : 0 < c) : m.scale s t (c • x) = m.scale s t x := by
  rw [← m.scale_ang, ang_smul hc, m.scale_ang]

lemma scale_self (hx : x ≠ 0) : m.scale t t x = 1 := by
  rw [scale, m.ratio_self t hx, one_mul, m.turn_self t hx, m.radial_ang,
    div_self (m.radial_pos t hx).ne']

lemma scale_trans (hx : x ≠ 0) :
    m.scale t v (m.turn s t x) * m.scale s t x = m.scale s v x := by
  rw [scale, scale, scale, m.turn_trans s t v hx, ← m.ratio_trans s t v hx]
  price +ideal only [m.radial_pos t (m.turn_ne s t hx)]

lemma scale_add (hx : x ≠ 0) : m.scale (s + m.L) (t + m.L) x = m.scale s t x := by
  rw [scale, scale, m.turn_add, m.ratio_add _ _ hx, m.radial_add, m.radial_add]

lemma b_eq (x) : m.b t x = Real.log (len x / m.radH t x) := rfl

@[est] lemma b_C (hk : k ≤ 4000) (ht : CAt k τ w) (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.b (τ p) (χ p)) w := by
  simp only [m.b_eq]
  est <;> price only [m.radH_pos (τ w) (χ w), len_pos.mpr hne]

lemma b_add (x) : m.b (t + m.L) x = m.b t x := by
  rw [m.b_eq, m.b_eq, m.radH_add]

lemma b_lift (hx : x ≠ 0) : m.b t (m.lift t x).1 = 0 := by
  rw [m.b_eq, m.len_lift t hx, m.lift_fst,
    m.radH_smul _ _ (m.radH_pos t x), m.radH_ang,
    div_self (m.radH_pos t x).ne', Real.log_one]

lemma b_smul (d : ℝ) (hx : x ≠ 0) : m.b t (Real.exp d • x) = d + m.b t x := by
  rw [m.b_eq, m.b_eq, len_smul, abs_of_pos (Real.exp_pos _),
    m.radH_smul _ _ (Real.exp_pos _), mul_div_assoc,
    Real.log_mul (Real.exp_pos _).ne'
      (div_pos (len_pos.mpr hx) (m.radH_pos _ _)).ne', Real.log_exp]

lemma exp_b (hx : x ≠ 0) : Real.exp (m.b t x) • (m.lift t x).1 = x := by
  rw [m.lift_fst, m.b_eq, Real.exp_log (div_pos (len_pos.mpr hx) (m.radH_pos _ _)),
    smul_smul, div_mul_cancel₀ _ (m.radH_pos _ _).ne', len_smul_ang]

@[est] lemma move_C (hk : k ≤ 4000) (hs : CAt k σ w) (ht : CAt k τ w)
    (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.move (σ p) (τ p) (χ p)) w := by
  unfold move
  est
  exact m.turn_ne _ _ hne

lemma move_ne (hx : x ≠ 0) : m.move s t x ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (m.pos_ne t (m.turn_ne s t hx))

lemma move_self (hx : x ≠ 0) : m.move t t x = x := by
  rw [move, m.scale_self t hx, one_mul, m.turn_self t hx, m.lift_ang, m.exp_b t hx]

lemma move_ang (hx : x ≠ 0) : ang (m.move s t x) = m.turn s t x := by
  rw [move, ang_smul (Real.exp_pos _), m.ang_lift t (m.turn_ne s t hx),
    ang_of_mem (m.turn_mem s t hx)]

lemma b_move (hx : x ≠ 0) : m.b t (m.move s t x) = m.scale s t x * m.b s x := by
  rw [move, m.b_smul _ _ (m.pos_ne t (m.turn_ne s t hx)),
    m.b_lift t (m.turn_ne s t hx), add_zero]

lemma move_trans (hx : x ≠ 0) : m.move t v (m.move s t x) = m.move s v x := by
  rw [move, ← m.scale_ang, ← m.turn_ang, m.move_ang s t hx,
    m.b_move s t hx, ← mul_assoc, m.scale_trans s t v hx, m.turn_trans s t v hx]
  rfl

lemma move_inv (hx : x ≠ 0) : m.move t s (m.move s t x) = x := by
  rw [m.move_trans s t s hx, m.move_self s hx]

lemma move_add (hx : x ≠ 0) : m.move (s + m.L) (t + m.L) x = m.move s t x := by
  rw [move, move, m.scale_add _ _ hx, m.b_add, m.turn_add, m.lift_add]

lemma move_smul (d : ℝ) (hx : x ≠ 0) :
    m.move s t (Real.exp d • x) =
      Real.exp (m.scale s t x * d) • m.move s t x := by
  rw [move, move, m.scale_smul _ _ _ (Real.exp_pos _), m.turn_smul _ _ _ (Real.exp_pos _),
    m.b_smul _ _ hx, mul_add, Real.exp_add, mul_smul]

lemma vel_reg (hx : x ≠ 0) :
    CAt 3000 (fun p : ℝ × X 3 => m.vel p.1 p.2) (t, x) := by
  unfold vel
  est

@[est] lemma vel_C (hk : k ≤ 3000) (ht : CAt k τ w) (hx : CAt k χ w) (hne : χ w ≠ 0) :
    CAt k (fun p => m.vel (τ p) (χ p)) w :=
  CAt.chain (f := fun p => (τ p, χ p)) ((m.vel_reg _ hne).lower hk) (by est)

lemma vel_deriv (hx : x ≠ 0) :
    HasDerivAt (fun u => m.move t u x) (m.vel t x) t := by
  exact (show CAt 1 (fun u => m.move t u x) t by est).diff1.hasDerivAt

lemma vel_add (hx : x ≠ 0) : m.vel (t + m.L) x = m.vel t x := by
  refine (HasDerivAt.comp_add_const _ _ (m.vel_deriv (t + m.L) hx)).unique ?_
  exact (m.vel_deriv t hx).congr_of_eventuallyEq
    (Eventually.of_forall (fun u => m.move_add t u hx))

lemma fderiv_move_self (hx : x ≠ 0) (a : X 3) :
    fderiv ℝ (m.move t t) x a = a := by
  have he : m.move t t =ᶠ[𝓝 x] id := by
    filter_upwards [eventually_ne_nhds hx] with y hy using m.move_self t hy
  rw [he.fderiv_eq, fderiv_id]; rfl

lemma move_lift (hx : x ≠ 0) :
    m.move s t (m.lift s x).1 = (m.lift t (m.turn s t x)).1 := by
  rw [move, m.b_lift s hx, mul_zero, Real.exp_zero, one_smul,
    ← m.turn_ang, m.ang_lift s hx, m.turn_ang]

/-! ## First-order agreement

On the radial set, phase motion is the cotangent lift of model motion.
For the momentum identity, differentiate `move` in the initial position.
Angular differentiation of horizon position doesn't pair with momentum.
We are left with radial variation, which scales by design. -/

lemma paired (hx : x ≠ 0) (hb : m.b s x = 0) (a : X 3) :
    (traj m.q true s t (m.lift s x)).2 ⬝ᵥ fderiv ℝ (m.move s t) x a =
      -m.radial s x * (fderiv ℝ (m.b s) x a) := by
  have hn := m.turn_ne s t hx
  unfold move
  rw [m.traj_lift s t hx, (variation _ x a).velocity]
  have hz (v : X 3) : (m.lift t (m.turn s t x)).2 ⬝ᵥ
      (fderiv ℝ (m.lift t) (m.turn s t x) v).1 = 0 :=
    m.hor.taut_lift le_rfl (mem_univ _) hn v
  have hr : (m.lift t (m.turn s t x)).2 ⬝ᵥ (m.lift t (m.turn s t x)).1 =
      -m.radial t (m.turn s t x) := by rw [radial, neg_neg, dotProduct_comm]
  simp only [hb, mul_zero, add_zero, Real.exp_zero, one_smul, one_mul, Ray.dil,
    smul_dotProduct, dotProduct_add, dotProduct_smul, hz, hr, smul_eq_mul, scale]
  rw [zero_add, mul_neg, mul_neg, mul_right_comm,
    div_mul_cancel₀ _ (mul_pos (m.ratio_pos s t hx) (m.radial_pos t hn)).ne', neg_mul]

lemma paired_lift (hx : x ≠ 0) (a : X 3) :
    (traj m.q true s t (m.lift s x)).2 ⬝ᵥ fderiv ℝ (m.move s t) (m.lift s x).1 a =
      (m.lift s x).2 ⬝ᵥ a := by
  have h (u) := m.paired s u (m.pos_ne s hx) (m.b_lift s hx) a
  simpa only [m.lift_pos, traj_self, m.fderiv_move_self s (m.pos_ne s hx)]
    using (h t).trans (h s).symm

lemma cotangent_position (hx : x ≠ 0) :
    (traj m.q e s t (m.Z e s x)).1 = m.move s t (m.Z e s x).1 := by
  rw [m.Z_fst, m.move_lift s t hx, Z,
    (m.path e s t (m.unit_ne e s hx)).traj_dil (len_pos.mpr hx),
    m.traj_unit e s t hx]; rfl

lemma cotangent_momentum (hx : x ≠ 0) (a : X 3) :
    (traj m.q e s t (m.Z e s x)).2 ⬝ᵥ fderiv ℝ (m.move s t) (m.Z e s x).1 a =
      (m.Z e s x).2 ⬝ᵥ a := by
  rw [m.Z_fst, Z, (m.path e s t (m.unit_ne e s hx)).traj_dil (len_pos.mpr hx),
    unit, m.traj_signed e s t (m.lift_ne s hx)]
  simp only [Ray.dil, smul_dotProduct, m.paired_lift s t hx]

lemma initial {z : Phase 3} (hz : z.2 ≠ 0) :
    HasDerivAt (fun u => traj m.q e t u z) (Ray.hamil (m.p e t) z) t := by
  simpa only [traj_self] using (m.path e t t hz).deriv

lemma hamil_fst (hx : x ≠ 0) :
    (Ray.hamil (m.p e t) (m.Z e t x)).1 = m.vel t (m.Z e t x).1 := by
  have hn : (m.Z e t x).1 ≠ 0 := m.pos_ne t hx
  refine (Moves.of_deriv (m.initial e t (m.Z_ne e t hx))).fst.eq
    (Moves.of_deriv (m.vel_deriv t hn)) ?_
  exact Eventually.of_forall fun u => m.cotangent_position e t u hx

lemma hamil_snd (hx : x ≠ 0) (a : X 3) :
    (Ray.hamil (m.p e t) (m.Z e t x)).2 ⬝ᵥ a =
      - ((m.Z e t x).2 ⬝ᵥ fderiv ℝ (m.vel t) (m.Z e t x).1 a) := by
  have hn : (m.Z e t x).1 ≠ 0 := m.pos_ne t hx
  have h := ((Moves.of_deriv (m.initial e t (m.Z_ne e t hx))).snd.dot
      (Moves.of_deriv (mixed (m.move t) t (m.Z e t x).1 a))).eq
    (Moves.const t 1 _) (Eventually.of_forall fun u => m.cotangent_momentum e t u hx a)
  rw [traj_self, m.fderiv_move_self t hn] at h
  exact eq_neg_of_add_eq_zero_right h

lemma jet_vel (hx : x ≠ 0) :
    fderiv ℝ (m.p e t) (m.Z e t x) =
      fderiv ℝ (fun z : Phase 3 => z.2 ⬝ᵥ m.vel t z.1) (m.Z e t x) := by
  have hn : (m.Z e t x).1 ≠ 0 := m.pos_ne t hx
  refine ContinuousLinearMap.ext fun a => ?_
  rw [← Ray.omega_hamil, Ray.omega, Ray.taut, Ray.taut, m.hamil_fst e t hx, m.hamil_snd e t hx,
    (variation (fun z : Phase 3 => z.2 ⬝ᵥ m.vel t z.1) (m.Z e t x) a).velocity]
  ring

lemma p_euler {z : Phase 3} (hz : z.2 ≠ 0) :
    m.p e t z = z.2 ⬝ᵥ (Ray.hamil (m.p e t) z).1 := by
  have h : (fun c : ℝ => m.p e t (Ray.dil c z)) =ᶠ[𝓝 1] fun c => c * m.p e t z := by
    filter_upwards [lt_mem_nhds zero_lt_one] with c hc
    rw [((m.p_tc e).hom t (mem_univ _)).dil c hc _ hz, Real.rpow_one, smul_eq_mul]
  have hd : Moves (fun c => Ray.dil c z) 1 1 z (0, z.2) := by
    unfold Ray.dil
    est <;> simp
  have he := variation_eq h 1
  rw [← Ray.omega_hamil] at he
  simpa [Ray.omega, Ray.taut] using he.symm

lemma p_vel (hx : x ≠ 0) :
    m.p e t (m.Z e t x) = (m.Z e t x).2 ⬝ᵥ m.vel t (m.Z e t x).1 := by
  rw [m.p_euler e t (m.Z_ne e t hx), m.hamil_fst e t hx]

/-! ## Localizer and reconstruction coefficients -/

def Collar : Set (X 3) := {x | len x ∈ Icc (1/8) (3/8)}

def Band : Set (X 3) := {x | len x ∈ Ioo 0.21 0.29}

lemma collar_closed : IsClosed Collar := isClosed_Icc.preimage continuous_len

lemma collar_ne (hx : x ∈ Collar) : x ≠ 0 :=
  len_pos.mp (lt_of_lt_of_le (by norm_num) hx.1)

lemma collar_ball : Collar ⊆ ball 1 :=
  fun _ hx => hx.2.trans (by norm_num)

lemma band_open : IsOpen Band := isOpen_Ioo.preimage continuous_len

lemma pos_band (hx : x ≠ 0) : (m.lift t x).1 ∈ Band := by
  change len (m.lift t x).1 ∈ Ioo 0.21 0.29
  rw [m.len_lift t hx]
  exact Ioo_subset_Ioo (by norm_num) (by norm_num) (m.radH_mem t x)

lemma cuff_one (hx : x ∈ Band) : cuff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  price only [hx.1, hx.2]

lemma cuff_zero (hx : x ∉ Collar) : cuff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  change ¬ (_ ≤ len x ∧ len x ≤ _) at hx
  price

@[est] lemma cuff_C (x) : CAt k cuff x := by
  by_cases hx : x ∈ Collar
  · unfold cuff
    refine CAt.chain Real.smoothTransition.contDiff.contDiffAt ?_
    est
    exact collar_ne hx
  · refine CAt.congr (f := fun _ => 0) (by est) ?_
    filter_upwards [collar_closed.isOpen_compl.mem_nhds hx] with y using cuff_zero

lemma collar_compact : IsCompact Collar :=
  (ball_compact 1).of_isClosed_subset collar_closed collar_ball

def disc (z : Phase 3) : ℝ :=
  2 * Real.sqrt ((m.q (Ray.event t z)).quad z.2)

lemma disc_eq (z) : m.disc t z = m.p true t z - m.p false t z := by
  simp only [disc, p, ham, root, sign, ↓reduceIte, Bool.false_eq_true]
  ring

lemma disc_pos {z : Phase 3} (hz : z.2 ≠ 0) : 0 < m.disc t z :=
  mul_pos (by norm_num) (Real.sqrt_pos_of_pos ((m.q_good _).2 _ hz))

lemma disc_tc : TCos univ 10000 1 m.disc := by
  rw [show m.disc = _ from funext fun t => funext (m.disc_eq t)]
  exact (m.p_tc true).sub (m.p_tc false)

lemma disc_signed (z) : m.disc t (Ray.dil (sign e) z) = m.disc t z := by
  cases e <;>
    simp only [disc, WP.quad, Ray.event, Ray.dil, sign, Bool.false_eq_true, ↓reduceIte, neg_smul,
      one_smul, Pi.neg_apply, mul_neg, neg_mul, neg_neg, Prod.mk.eta]

lemma u_eq (x) : m.u t x = cuff x / m.disc t (x, (m.lift t x).2) := rfl

lemma u_zero (hx : x ∉ Collar) : m.u t x = 0 := by rw [u, cuff_zero hx, zero_div]

lemma vec_zero (hx : x ∉ Collar) : m.vec t x = 0 := by
  rw [vec, m.u_zero t hx, neg_zero, zero_smul]

lemma u_add : m.u (t + m.L) = m.u t := by
  funext x
  rw [u, m.lift_add, m.q_per.cons]
  rfl

lemma vec_add : m.vec (t + m.L) = m.vec t := by
  funext x
  by_cases hx : x ∈ Collar
  · rw [vec, m.vel_add t (collar_ne hx), m.u_add, m.q_per.cons]
    rfl
  rw [m.vec_zero _ hx, m.vec_zero _ hx]

@[est] lemma u_C (hk : k ≤ 3000) (ht : CAt k τ w) (hx : CAt k χ w) :
    CAt k (fun p => m.u (τ p) (χ p)) w := by
  by_cases hn : χ w ∈ Collar
  · have he := collar_ne hn
    have hl := m.lift_ne (τ w) he
    have hd := (m.disc_pos (τ w) (z := (χ w, (m.lift (τ w) (χ w)).2)) hl).ne'
    simp only [m.u_eq, m.disc_eq] at hd ⊢
    est <;> assumption
  · refine CAt.congr (f := fun _ => 0) (by est) ?_
    filter_upwards [hx.continuousAt.eventually (collar_closed.isOpen_compl.mem_nhds hn)] with p hp
    exact m.u_zero _ hp

@[est] lemma vec_C (hk : k ≤ 3000) (ht : CAt k τ w) (hx : CAt k χ w) :
    CAt k (fun p => m.vec (τ p) (χ p)) w := by
  by_cases hn : χ w ∈ Collar
  · unfold vec WP.d
    est
    exact collar_ne hn
  · refine CAt.congr (f := fun _ => 0) (by est) ?_
    filter_upwards [hx.continuousAt.eventually (collar_closed.isOpen_compl.mem_nhds hn)] with p hp
    exact m.vec_zero _ hp

lemma u_Z (hx : x ≠ 0) :
    m.u t (m.Z e t x).1 = Ray.freq (m.Z e t x) / m.disc t (m.Z e t x) := by
  have hn := len_pos.mpr hx
  rw [m.freq_Z _ _ hx, m.Z_fst, m.u_eq, cuff_one (m.pos_band t hx), m.lift_pos,
    Prod.mk.eta, Z,
    (m.disc_tc.hom _ (mem_univ _)).dil _ hn _ (m.unit_ne _ _ hx),
    unit, m.disc_signed, Real.rpow_one, smul_eq_mul]
  rw [← div_div, div_self hn.ne']

lemma p_flip (z) : m.p (!e) t z = -m.p e t z - 2 * ((m.q (Ray.event t z)).d ⬝ᵥ z.2) := by
  cases e <;>
    simp only [p, ham, root, sign, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    ring

lemma vec_Z (hx : x ≠ 0) :
    m.vec t (m.Z e t x).1 ⬝ᵥ (m.Z e t x).2 =
      m.u t (m.Z e t x).1 * m.p (!e) t (m.Z e t x) := by
  rw [m.p_flip, m.p_vel e t hx, dotProduct_comm (m.Z e t x).2,
    vec, smul_dotProduct, add_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul, Ray.event]
  ring

end Lab

lemma into_cube_nhds {x : X 3} (hx : x ∈ ball 1) : Torus.cube 3 ∈ 𝓝 x := by
  rw [← mem_interior_iff_mem_nhds, Torus.interior_cube, mem_ball_zero_iff]
  exact ((norm_le_len x).trans hx).trans_lt (lt_of_lt_of_le (by norm_num) Real.two_le_pi)

lemma into_cube : ball 1 ⊆ Torus.cube 3 := fun _ hx =>
  mem_of_mem_nhds (into_cube_nhds hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
