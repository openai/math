module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI

/-! # Profiles of the axial carriers

ADS hgeo. Specializing to the primary. Work here with the axial carrier
sector of the primary test space, with packets of bounded normalized
L² norm.

We first decode into single beacons, including for moving poses
(variation of the primary position knobs). For through-delay
movement we exploit that translation of a packet in time has no
effect on through-readings.

Then characterize:

* the flat delay and through-delay along radii: two `Film` profiles;
* radial velocity: a `Ridge`;
* vertical tilt, in particular all derivatives on the equatorial layer.

These estimates are for the natural tier. For a wider tier, we
also compute leading profile with power error: this gives cancellation
between measurements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ext KArith

open Pack Wave.Mem ZoomCalc

open Wave Light

-- Shared contract assumptions.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Book] [Loom]

abbrev scale := 1 - a₀

theorem scale_pos : 0 < scale := Wrap.scale_pos

abbrev Focus := Primary.Nice

abbrev packet (X : Sheaf) (e : Side) := X (poseLabel e)

def mass (X : Sheaf) (e : Side) := waveMass (packet X e)

def lamp (P : Pose) (e : Side) : Beacon :=
  ⟨P.T e.1, Pose.beta e, Pose.f e⟩

def slide (P : Pose) (X : Sheaf) (e : Side) : Screen :=
  (poseLine P e).unpack plume (poseStamp e) (packet X e) 0

abbrev stemWave (P : Pose) (X : Sheaf) (e : Side) :=
  (lamp P e).wave plume (slide P X e)

variable {P : Pose} {X : Sheaf} {w : ℝ}

namespace Focus

theorem lit (h : Focus P w X) : Lit P w X := h.toTest

theorem range (h : Focus P w X) : w ∈ Set.Icc scale 1.1 :=
  ⟨h.width.1, h.width.2.trans (by eprice [])⟩

variable [PoseTheory]

theorem wrap (h : Focus P w X) (e) : (Wrap.atPose P e).Valid :=
  Wrap.pose_valid h.valid e

theorem row (h : Focus P w X) (e) : RowGood w (Wrap.atPose P e).row :=
  (h.wrap e).row h.range

theorem tube (h : Focus P w X) (e) : Tube w (Wrap.atPose P e).row (packet X e) := by
  rw [Wrap.pose_row]
  by_cases hz : packet X e = 0
  · rw [hz]; exact .zero
  exact (h.lit.row hz).2

theorem spin (h : Focus P w X) (e) : (Wrap.atPose P e).Axial (packet X e) :=
  Wrap.pose_axial h.axial P e

theorem beacon (h : Focus P w X) (e) : (lamp P e).Valid plume :=
  let g := h.wrap e
  ⟨g.τ,g.β,g.f,g.pos, by rw [mul_div_assoc]; exact g.ω⟩

theorem rad [TubeTheory] (h : Focus P w X) (e) : RadBand w (packet X e) :=
  (h.tube e).rad (h.row e)

variable [IntegrationTheory]

theorem sum {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] (h : Focus P w X) {f : Word → B}
    (hs : ∀ v, X v = 0 → f v = 0) :
    integralZ gridZ f = ∑ e, f (poseLabel e) := by
  classical
  let g (e : Side) (v : Word) := if v = poseLabel e then f v else 0
  have a (v : Word) : f v = ∑ e, g e v := by
    by_cases hz : X v = 0
    · simp [g,hs v hz]
    obtain ⟨e,k⟩ := h.carrier v hz
    change v = poseLabel e at k
    subst v
    rw [Finset.sum_eq_single e]
    · unfold g; rw [ite_eq_left rfl]
    · exact fun e' _ hn => ite_eq_right (fun t => hn (Wrap.label_injective t.symm))
    · simp
  calc
    _ = ∑ e, integralZ gridZ (g e) := by rw [funext a, integralZ_sum]
    _ = _ := Finset.sum_congr rfl fun e _ => by
      rw [gridZ_eq_single (cartInt_pi.mpr (fun i => cartInt_k.mpr ((Wrap.short e).int i)))
        (fun _ _ hv => ite_eq_right hv)]
      rw [ite_eq_left rfl]

variable [Kinematics]

theorem unpack (h : Focus P w X) (e j ψ) :
    (Wrap.atPose P e).unpack (packet X e) j ψ = fun y => slide P X e y j :=
  (h.wrap e).longitude h.range (h.tube e) (h.spin e) j ψ

theorem wave (h : Focus P w X) (e) : stemWave P X e = packet X e := by
  have eq : (Wrap.atPose P e).line.unpack plume (Wrap.atPose P e).g (packet X e) =
      fun _ => slide P X e := by
    funext ψ y j; exact congrFun (h.unpack e j ψ) y
  have g := ((h.wrap e).tuned h.range).pack_unpack (h.tube e)
  rw [eq] at g; exact g

theorem band (h : Focus P w X) (e) : Band (w-scale) (slide P X e) := by
  have g := (((h.wrap e).tuned h.range).unpack_web (h.tube e)).band 0
  rw [two_mul, add_sub_add_right_eq_sub] at g
  exact g

theorem kip (h : Focus P w X) (e) :
    kip2 (packet X e) (packet X e) = plume^2 • kip2 (slide P X e) (slide P X e) := by
  rw [(h.wrap e).kip h.range (h.tube e) (h.tube e), kip2_pi (slide P X e)]
  simp only [h.unpack, integralZ_const, circleZ_mass, one_smul]

variable [KIPTheory]

theorem soft (h : Focus P w X) (e) : Soft (w-scale) (slide P X e) := by
  have sq : knorm2 (packet X e)^2 = plume^2 * knorm2 (slide P X e)^2 := by
    rw [(h.tube e).ess.1.integrableZ.knorm2_sq, (h.band e).integrableZ.knorm2_sq,
      ← kip2_re, ← kip2_re, h.kip, KC.smul_re]
  have p : Price 0 (knorm2 (slide P X e)) := by
    have q : Price (1-a₀) (knorm2 (packet X e)) := h.norm _
    zprice [q,sq,plume_price]
  have a := (h.band e).price_of_price_knorm2 p
  have d : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card (Σ _ : Fin 2, Unit) = 2
    simp [Nat.card_eq_fintype_card]
  rw [d, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num), zero_sub] at a
  exact ⟨h.band e,a⟩

theorem small (h : Focus P w X) : 10^100*(w-scale) < scale := by
  unfold scale; eprice [h.width.2]

theorem wideRun (h : Focus P w X) (e) :
    Run scale (w-scale) plume (lamp P e) (slide P X e) (slide P X e) :=
  ⟨⟨plume_pos,plume_price,sub_nonneg.mpr h.range.1,by unfold scale; eprice [h.width.2]⟩,
   h.small,h.beacon e,h.soft e,h.soft e⟩

theorem run (h : Focus P scale X) (e) :
    Run scale 0 plume (lamp P e) (slide P X e) (slide P X e) := by
  simpa only [sub_self] using h.wideRun e

end Focus

/-! ## The two pictures -/

inductive Coast
  | land
  | sea

def dial (P : Pose) (b : Coast) (e : Side) : Dial :=
  match b with
  | .land => (lamp P e).day
  | .sea => (lamp P e).sea

theorem dial_down (P : Pose) (b : Coast) (e : Side) :
    (dial P b e).toBeacon = lamp P e := by
  cases b <;> rfl

theorem Run.dial_show {m : ℝ} {e : Side}
    (r : Run scale m plume (lamp P e) (slide P X e) (slide P X e)) (b) :
    Dial.Show scale m plume (dial P b e) (slide P X e) (slide P X e) := by
  cases b
  · exact r.day
  · exact r.sea

theorem flux_eq (x : Rad) : (flux x x).re = waveMass x := by
  unfold flux waveMass kip2 mADens
  simp only [Pi.one_apply, one_smul, kip_real_right]

def rho (x : Rad) : Profile := fun n => (mρ x x n).re

variable [Through]

def picture (X : Sheaf) : Coast → Profile
  | .land => air X
  | .sea => Through.val 0 (budρ 0 X)

def frame (x : Rad) : Coast → Profile
  | .land => fun n => ray x n 0
  | .sea => Through.val 0 (rho x)

theorem compensator_eq (X : Sheaf) :
    compensator X = picture X .sea - picture X .land := rfl

variable [ThroughTheory]

theorem through_sum {ι : Type} {f : ι → Profile} (hf : ∀ i, RegularZ w (f i) Set.univ)
    (s : Finset ι) (n : KS2) :
    Through.val 0 (fun m => ∑ i ∈ s, f i m) n = ∑ i ∈ s, Through.val 0 (f i) n := by
  classical
  have g := Through.smooth_val.good 0
  induction s using Finset.induction with
  | empty =>
    have z := g.smul (RegularZ.const (r:=w) (0 : K)).smoothZ 0
    rw [zero_smul, zero_smul] at z
    simp only [Finset.sum_empty]; exact congrFun z n
  | @insert i s hi h =>
    simp only [Finset.sum_insert hi]
    rw [← h]
    exact congrFun (g.add (hf i).smoothZ (RegularZ.smoothZ (RegularZ.sum (fun j _ => hf j)))) n

variable [PoseTheory] [IntegrationTheory] [TubeTheory] [MomentTheory]
  [OpticTheory]

namespace Focus

theorem read (h : Focus P w X) (n y) :
    afRead X n y = ∑ e, ray (packet X e) n y :=
  h.sum (f:=fun v => ray (X v) n y) (by intro v hv; rw [hv, ray_zero])

theorem rho_even (h : Focus P w X) (e) : EvenZ w (rho (packet X e)) where
  reg := (dens_laws.tube (h.row e) (h.tube e) (h.tube e)).re
  even n := by
    unfold rho
    rw [← (m_transport (h.rad e).nice (h.rad e).nice).ρ_rflip]
    rw [show rflip (packet X e) = _ from h.fits.flip _]

theorem oval (h : Focus P w X) (e) (n) :
    (Through.oval (mρ (packet X e) (packet X e)) n).re = frame (packet X e) .sea n := by
  have k := (h.rad e).nice
  have eq : mρ (packet X e) (packet X e) = fun m => (rho (packet X e) m : KC) := by
    funext m
    have j := congrArg KC.im (congrFun (dens_laws.star_eq k k) m)
    apply KC.ext
    · rw [KC.ofK_re]; rfl
    rw [Pi.star_apply, ← starRingEnd_apply, KC.conj_im] at j
    rw [KC.ofK_im]; karith [j]
  rw [eq, Through.oval_eq (h.rho_even e), KC.ofK_re]
  rfl

theorem map_rho (h : Focus P w X) :
    budρ 0 X = fun n => ∑ e, rho (packet X e) n := by
  funext n
  unfold budρ
  rw [h.sum]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [satDeg, ite_eq_left (Wrap.label_zero e), pow_zero, one_mul]
    rfl
  · intro v hv
    have z : mρ 0 0 = 0 := (dens_laws.lin_left .zero).zero
    rw [hv,z,Pi.zero_apply,KC.zero_re,mul_zero]

theorem assemble (h : Focus P w X) (b n) :
    picture X b n = ∑ e, frame (packet X e) b n := by
  cases b
  · rw [picture, air_eq]; exact h.read ..
  · rw [picture, h.map_rho, through_sum (fun e => (h.rho_even e).reg)]; rfl

end Focus

variable [ArcTheory] [GenericTheory] [ElemTheory] [KGeom] [Pack.PolarTheory]
 [Jensen] [Kinematics] [KIPTheory] [ShutterTheory]

namespace Focus

theorem even (h : Focus P w X) (b) : EvenZ w (picture X b) := by
  cases b
  · exact h.lit.even
  · rw [picture, h.map_rho]
    exact (Through.smooth_val.good _).evenZ h.lit.pos.le (.sum fun e _ => (h.rho_even e).reg)

theorem image {e : Side} {m : ℝ} (h : Focus P w X)
    (r : Run scale m plume (lamp P e) (slide P X e) (slide P X e)) (b n) :
    (r.dial_show b).Image (n.1 2) 0 (frame (packet X e) b n) := by
  cases b
  · rw [← h.wave]; exact r.still n
  · have hw : RadBand w (stemWave P X e) := (h.wave e).symm ▸ h.rad e
    rw [← h.oval, ← h.wave]; exact (r.sea_reply hw hw n).image

theorem top_frame (h : Focus P w X) (e : Side) (b : Coast) (n : KS2) (hn : 0 ≤ n.1 2) :
    Price (scale - 10*(10^50*(w-scale)))
      (frame (packet X e) b n - (dial P b e).plain (n.1 2) 0 * mass X e) := by
  have g := (h.image (h.wideRun e) b n).leading hn
  rw [dial_down, ← stemWave, h.wave, flux_eq] at g
  exact g

end Focus

def level0 (P : Pose) (X : Sheaf) (b : Coast) :=
  ∑ e, (dial P b e).plain 0 0 * mass X e

def grade (P : Pose) (X : Sheaf) (b : Coast) :=
  ∑ e, (dial P b e).cusp * mass X e

namespace Focus

theorem top (h : Focus P w X) (b : Coast) (n : KS2) (hn : 0 ≤ n.1 2) :
    Price (scale - 10*(10^50*(w-scale)))
      (picture X b n - (level0 P X b - grade P X b * n.1 2)) := by
  rw [h.assemble, level0, grade, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Price.sum fun e _ => via (h.top_frame e b n hn) ?_
  rw [((h.wideRun e).dial_show b).plain_zero, ((h.wideRun e).dial_show b).plain_zero]
  karith

theorem cancel {X' : Sheaf} (h : Focus P w X) (k : Focus P w X')
    (hm : ∀ v, waveMass (X v) = waveMass (X' v)) :
    Price 0.7 (compensator X - compensator X') := by
  have m : mass X = mass X' := funext fun _ => hm _
  have t (b : Coast) (n : KS2) (hn : 0 ≤ n.1 2) :
      Price 0.7 (picture X b n - picture X' b n) := by
    apply Price.mono ((h.top b n hn).sub_trans ?_) (by unfold scale; eprice [h.width.2])
    rw [level0, grade, m]
    exact (k.top b n hn).sub_symm
  have g (b : Coast) : Price 0.7 (picture X b - picture X' b) := by
    intro n
    rcases le_total 0 (n.1 2) with hn|hn
    · exact t b n hn
    rw [Pi.sub_apply, ← (h.even b).even n, ← (k.even b).even n]
    exact t b (-n) (neg_nonneg.mpr hn)
  rw [compensator_eq, compensator_eq, sub_sub_sub_comm]
  exact (g _).sub (g _)

end Focus

/-! ## At the natural tier -/

variable [PhaseTheory] [QuadTheory]

def crease (P : Pose) (X : Sheaf) (b : Coast) (x : K) :=
  ∑ e, (dial P b e).cusp * (dial P b e).sway (slide P X e) x

def turn (P : Pose) (X : Sheaf) (b : Coast) (x : K) :=
  ∑ e, (dial P b e).cusp * (dial P b e).hum (slide P X e) x

def cargo (P : Pose) (X : Sheaf) (e : Side) := (lamp P e).load (slide P X e)

namespace Focus

variable (h : Focus P scale X)
include h

theorem dial_ok (b e) :
    Dial.Show scale 0 plume (dial P b e) (slide P X e) (slide P X e) :=
  (h.run e).dial_show b

theorem load_err (e) : Price scale (mass X e - cargo P X e) := by
  rw [mass, ← flux_eq, ← h.wave]; exact (h.run e).load_err

theorem price_mass (e) : Price 0 (mass X e) :=
  via (((h.load_err e).mono scale_pos.le).add (h.run e).load) (sub_add_cancel ..).symm

theorem mer_image {s : K} (hs : |s| ≤ 1) (b e) :
    (h.dial_ok b e).Image s 0 (frame (packet X e) b (mer s)) := by
  simpa only [mer_z hs] using h.image (h.run e) b (mer s)

theorem ridge (b : Coast) :
    Ridge scale (picture X b) (level0 P X b) (grade P X b) where
  scale := scale_pos
  reg := (h.even b).reg
  even := (h.even b).even
  a := Price.sum fun e _ => pml ((h.dial_ok b e).roll_plain Price.zero).1.start (h.price_mass e)
  b := Price.sum fun e _ => pml (h.dial_ok b e).cusp (h.price_mass e)
  top n hn := by simpa only [sub_self,mul_zero,sub_zero] using h.top b n hn

theorem positive (b : Coast) (x : K) :
    0 ≤ difZ (turn P X b) x 1 := by
  have g : HasDifZ (turn P X b) x 1 (∑ e, (dial P b e).cusp *
      (2 * edge ((dial P b e).shroud (slide P X e)) x)) :=
    .sum fun e _ => ((h.dial_ok b e).hum_d x).const_smul _
  rw [g.difZ]
  refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ (mul_nonneg (by norm_num) ?_)
  · rw [Dial.cusp, Dial.N]
    exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · have i := h.dial_ok b e
    exact edge_nonneg i.shroud_band.softZ.integrableZ i.shroud_nn _

theorem film (b : Coast) :
    Film scale plume (picture X b) (level0 P X b) (grade P X b) (crease P X b) (turn P X b) where
  toRidge := h.ridge b
  pos := plume_pos
  size := plume_price
  smooth x := .sum fun e _ => .mul (.const _) ((h.dial_ok b e).sway_hol x)
  hum x := HasDifZ.sum fun e _ => ((h.dial_ok b e).sway_d x).const_smul _
  positive := h.positive b
  axial {m n} g := by
    simp only [h.assemble]
    exact Finset.sum_congr rfl fun e _ =>
      (h.image (h.run e) b m).uniq (by rw [g]; exact h.image (h.run e) b n)
  chord n o := by
    simp only [h.assemble, chord, ← Finset.sum_sub_distrib, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ =>
      (h.image (h.run e) b n).affine o (h.mer_image (by rw [abs_one]) b e)
        (h.mer_image (by norm_num) b e)
  inner {x} hx := by
    simp only [h.assemble, crease, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_add_distrib, ← mul_sub]
    have g := KS2.equator_abs_lt_one ((pmr plume_price.price hx).high scale_pos)
    exact Price.sum fun e _ =>
      (h.mer_image (by norm_num) b e).scaled hx (h.mer_image g.le b e)

theorem wind (n : KS2) (y : Sky) :
    afWind X n ⬝ᵥ y = ∑ e, speed (stemWave P X e) n y := by
  have d : HasDifZ (afRead X n) 0 y (∑ e, -speed (stemWave P X e) n y) := by
    rw [funext (h.read n)]
    refine HasDifZ.sum fun e _ => ?_
    rw [← h.wave]; exact (h.run e).speed_d n y
  rw [h.lit.gradient, d.difZ, Finset.sum_neg_distrib, neg_neg]

theorem price_wind : Price 0 (afWind X) := by
  intro n i
  rw [← dotProduct_single_one (afWind X n), h.wind]
  apply Price.sum
  intro e _
  apply (h.run e).price_speed
  intro j; rw [Pi.single_apply]; split
  · exact .one
  · exact .zero

end Focus

/-! ## Velocity -/

def north (P : Pose) (X : Sheaf) :=
  ∑ e, (lamp P e).day.pole * mass X e

def middle (P : Pose) (X : Sheaf) :=
  ∑ e, (lamp P e).day.equator * mass X e

def rateLine (P : Pose) (X : Sheaf) (s : K) :=
  middle P X + (north P X - middle P X) * s

theorem line_eq (P : Pose) (X : Sheaf) (s : K) :
    rateLine P X s = ∑ e, (lamp P e).day.rate s * mass X e := by
  simp only [rateLine, middle, north, ← Finset.sum_sub_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Dial.rate]; karith

def ratio := (K.real (book.factor * target))⁻¹

theorem ratio_price : Price 0 ratio := by
  rw [ratio, ← map_inv₀]
  zprice []

def flowLine (P : Pose) (X : Sheaf) (t : K) :=
  ratio * ∑ e, (lamp P e).day.wind 0 * (lamp P e).day.hum (slide P X e) t

theorem tilt_eq (X : Sheaf) (n : KS2) :
    aftilt X n = ratio * (afWind X n ⬝ᵥ shift n (-n.1 2, 1)) := by
  have k : up = Pi.single 2 1 := by
    funext i; rw [Pi.single_apply]
    fin_cases i <;> rfl
  simp only [shift, k, aftilt, ratio, one_smul, dotProduct_add, dotProduct_smul,
    smul_dotProduct, dotProduct_single_one, Pi.smul_apply, smul_eq_mul]
  karith

namespace Focus

variable (h : Focus P scale X)
include h

theorem price_rate (e) {s : K} (hs : Price 0 s) : Price 0 ((lamp P e).day.rate s) :=
  let d := (h.run e).day
  d.equator.add (pml (d.pole.sub d.equator) hs)

theorem substitute (e : Side) {x y : K} (hy : Price 0 y)
    (g : Price scale (x - cargo P X e * y)) :
    Price scale (x - y * mass X e) := by
  rw [mul_comm] at g
  exact g.sub_trans (by rw [← mul_sub]; exact pml hy (h.load_err e).sub_symm)

theorem radial :
    Ridge scale (fun n => afWind X n ⬝ᵥ n.1) (middle P X) (middle P X - north P X) := by
  have m : Price 0 (middle P X) := Price.sum fun e _ =>
    pml (h.run e).day.equator (h.price_mass e)
  refine ⟨scale_pos, .sum (fun i _ => (h.lit.reg.apply i).mul (.apply (.ksph_val ⟨.id, fun _ _ => .id⟩) i)),
    ?_, m, m.sub (Price.sum fun e _ => pml (h.run e).day.pole (h.price_mass e)), ?_⟩
  · intro n; rw [h.lit.odd]; exact neg_dotProduct_neg ..
  · intro n hn
    rw [← neg_sub (north ..), neg_mul, sub_neg_eq_add, ← rateLine, line_eq, h.wind,
      ← Finset.sum_sub_distrib]
    exact Price.sum fun e _ =>
      h.substitute e (h.price_rate e (sphere_price n 2)) ((h.run e).rate hn)

theorem rate (n : KS2) : Price scale (afWind X n ⬝ᵥ n.1 - rateLine P X |n.1 2|) := by
  rw [rateLine, ← neg_sub (middle ..), neg_mul, ← sub_eq_add_neg]
  exact h.radial.lead n

theorem tilt_out {n : KS2} (ho : Dial.Outer scale (n.1 2)) (hn : n.1 2 < 1) :
    Price scale (aftilt X n / (1 - n.1 2) - ratio * (north P X + rateLine P X (n.1 2))) := by
  rw [tilt_eq, mul_div_assoc, ← mul_sub, h.wind, Finset.sum_div, north, line_eq,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine pml ratio_price (Price.sum fun e _ => ?_)
  rw [← add_mul]
  exact h.substitute e ((h.run e).day.pole.add (h.price_rate e (sphere_price n 2)))
    ((h.run e).exterior_tilt ho hn)

theorem tilt_in {n : KS2} (hn : Price scale (n.1 2)) :
    Price scale (aftilt X n - flowLine P X (n.1 2 / plume)) := by
  rw [tilt_eq, h.wind, flowLine, ← mul_sub, ← Finset.sum_sub_distrib]
  exact pml ratio_price (Price.sum fun e _ => (h.run e).tilt hn)

theorem tilt_reg : RegularZ scale (aftilt X) Set.univ := by
  have k : RegularZ scale (fun n : KS2 => n) Set.univ := ⟨.id, fun _ _ => .id⟩
  have f := (RegularZ.const ratio).smul h.lit.reg
  exact (f.apply 2).sub ((RegularZ.sum fun i _ =>
    (f.apply i).mul (k.ksph_val.apply i)).mul (k.ksph_val.apply 2))

theorem tilt_iter (k : ℕ) {t : K} (ht : Price 0 t) :
    Price scale (iterZ k (fun x => aftilt X (mer (plume*x))) t 1 -
      iterZ k (flowLine P X) t 1) := by
  have a := mer_zoom scale_pos plume_price.price h.tilt_reg ht
  have b : Hol (flowLine P X) (disc 0 t) :=
    .mul (.const _) (.sum fun e _ => .mul (.const _) ((h.run e).day.hum_hol _))
  refine propagate ht a b (fun x hx => ?_) k
  have p := pmr plume_price.price hx
  have z := mer_z (KS2.equator_abs_lt_one (p.high scale_pos)).le
  have g := h.tilt_in (n:=mer (plume*x)) (by rwa [z])
  rwa [z, mul_div_cancel_left₀ _ plume_pos.ne'] at g

theorem slope :
    Price scale (plume * slopeAt X - difZ (flowLine P X) 0 1) := by
  have a := mer_hol scale_pos.le (z:=plume*0) (by rw [mul_zero]; exact .zero) h.tilt_reg
  have g := h.tilt_iter 1 Price.zero
  rw [zoom_iter (g:=fun x => aftilt X (mer x)) ⟨_,a⟩, mul_zero, iterZ_one, iterZ_one,
    pow_one] at g
  exact g

theorem fine :
    Price 0 (air X) ∧ Price 0 (KS2.grad (air X)) ∧
    Price 0 (compensator X) ∧ Price 0 (KS2.grad (compensator X)) ∧
    Price 0 (afWind X) ∧ Price 0 (KS2.grad (fun n => afWind X n ⬝ᵥ n.val)) :=
  let a := h.ridge .land
  let b := (h.ridge .sea).sub a
  ⟨a.price,a.grad,b.price,b.grad,h.price_wind,h.radial.grad⟩

end Focus

/-! ## Moving pose -/

def freeze (Q P : Pose) (X : Sheaf) (e : Side) :=
  rshift (Q.T e.1 - P.T e.1) (packet X e)

namespace Focus

theorem frozen_tube (h : Focus P w X) (Q : Pose) (e) :
    Tube w (Wrap.atPose Q e).row (freeze Q P X e) := by
  have k := (h.tube e).rshift (h.row e) (Q.T e.1 - P.T e.1)
  have r : (Wrap.atPose Q e).row = (Wrap.atPose P e).row.shift (Q.T e.1 - P.T e.1) := by
    simp only [Wrap.row, Wrap.atPose, RayRow.shift, sub_add_cancel]
  rw [r]; exact k

theorem freeze_rho (h : Focus P w X) (Q : Pose) (e) :
    rho (freeze Q P X e) = rho (packet X e) := by
  have a := (h.rad e).nice
  unfold rho freeze
  rw [(m_transport a a).ρ_rshift]

theorem freeze_unpack (h : Focus P w X) (Q : Pose) (e j ψ) :
    (Wrap.atPose Q e).unpack (freeze Q P X e) j ψ = fun y => slide P X e y j := by
  have k := ((h.wrap e).tuned h.range).relocate j 1 (Q.T e.1 - P.T e.1) zero_lt_one (h.tube e)
  have eq : (Wrap.atPose P e).line.relocate 1 1 (Q.T e.1 - P.T e.1) = (Wrap.atPose Q e).line := by
    simp only [Wrap.line, Wrap.atPose, Line.relocate, one_mul, add_sub_cancel]
  rw [eq, rspin_one, rdil_one] at k
  exact (congrFun k ψ).trans (h.unpack ..)

abbrev fee (w : ℝ) := scale - ↑(Nat.card (Cart.Index Sp)) * w / 2

theorem price_packet (h : Focus P w X) (e) : Price (fee w) (packet X e) :=
  (h.rad e).band.price_of_price_knorm2 (h.norm _)

theorem price_rho (h : Focus P w X) (e) : Price (fee w + fee w - 100*w) (rho (packet X e)) :=
  fun n => (dens_laws.price h.lit.pos.le (h.rad e) (h.rad e)
    (h.price_packet e) (h.price_packet e) n).re

end Focus

theorem toned (P : Pose) (X : Sheaf) (b : Coast) (e j) :
    (dial P b e).toned (slide P X e) j = part P e j X 0 := by
  cases b <;> rfl

structure Moving (P : K → Pose) (X : K → Sheaf) : Prop where
  good (t) : t ∈ delta → Focus (P t) scale (X t)
  arc : Arc P
  high (t) : t ∈ delta → High 0.001 (P t - P 0)
  parts (e j) : Arc (fun t => part (P t) e j (X t))

namespace Moving

variable {P : K → Pose} {X : K → Sheaf} (h : Moving P X)
include h

theorem center : Focus (P 0) scale (X 0) := h.good 0 zero_mem_delta

theorem arc_slide (e) : Arc (fun t => slide (P t) (X t) e) := by
  let d := dial (P 0) .land e
  have ok := h.center.beacon e
  have hf : 0 < K.sqrt d.f := K.sqrt_pos.mpr ok.pos
  have hs : 0 < d.size := K.sqrt_pos.mpr (mul_pos (abs_pos.mpr ok.radius.ne_zero) ok.pos)
  intro y j
  refine ((Arc.const d.size).smul ((Arc.const (K.sqrt d.f)⁻¹).smul
    (h.parts e j 0 (d.size • y)))).congr (fun t _ => ?_)
  change _ • (_ • (K.sqrt d.f • (d.size⁻¹ •
    slide (P t) (X t) e (d.size⁻¹ • (d.size • y)) j))) = _
  rw [inv_smul_smul₀ hf.ne', inv_smul_smul₀ hs.ne', smul_inv_smul₀ hs.ne']

def frozen (P : K → Pose) (X : K → Sheaf) (e : Side) (t : K) :=
  freeze (P 0) (P t) (X t) e

theorem arc_frozen (e) : Arc (frozen P X e) := by
  let r := Wrap.atPose (P 0) e
  have ok := h.center.wrap e
  have u := h.center.range
  have a : TuneArc (fun _ => r.row) scale scale scale
      (fun _ => plume) (fun _ => r.line) (fun _ => r.g) :=
    ⟨fun _ _ => ok.tuned u,.const _,.const _,.const _,by
      intro _ _; simp only [sub_self]; exact .zero⟩
  let f := frozen P X e
  have tube t (ht : t ∈ delta) : Tube scale r.row (f t) := (h.good t ht).frozen_tube _ _
  suffices Arc (fun t => r.render (r.unpack (f t))) from
    this.congr (fun t ht => ok.render_unpack u (tube t ht))
  intro z
  simp only [Wrap.render, Line.render, Finset.sum_apply]
  refine Arc.sum fun j _ => a.arc_packOne j (fun t ht => ok.cut u (tube t ht) j) ?_ z
  intro ψ y
  exact (h.arc_slide e y j).congr fun t ht =>
    (congrFun ((h.good t ht).freeze_unpack (P 0) e j ψ) y).symm

theorem arc_rho (e) : Arc (fun t => rho (packet (X t) e)) := by
  have g t (ht : t ∈ delta) : RadBand scale (frozen P X e t) :=
    ((h.good t ht).frozen_tube (P 0) e).rad (h.center.row e)
  have a : Arc (fun t => rho (frozen P X e t)) :=
    fun n => (dens_laws.arc g g (h.arc_frozen e) (h.arc_frozen e) n).re
  exact a.congr fun t ht => (h.good t ht).freeze_rho ..

theorem arc_sea : Arc (fun t => picture (X t) .sea) := by
  have k (e) : Arc (fun t => frame (packet (X t) e) .sea) :=
    Through.smooth_val.arc scale_pos.le (.const _) (fun _ _ => by rw [sub_self]; exact .zero)
      (h.arc_rho e) (fun t ht => ((h.good t ht).rho_even e).reg)
        (fun t ht => (h.good t ht).price_rho e)
  intro n
  exact (Arc.sum (s:=Finset.univ) fun e _ => k e n).congr fun t ht => ((h.good t ht).assemble ..).symm

theorem arc_ray (e) (n : KS2) {y : Sky} (hy : High scale y) :
    Arc (fun t => ray (packet (X t) e) n y) := by
  let p t := lamp (P t) e
  let U t := slide (P t) (X t) e
  have r := h.center.run e
  suffices a : Arc (fun t => afOpt 0 ((p t).wave plume (U t)) ((p t).wave plume (U t)) (needle n y)) by
    exact a.re.congr fun t ht => by rw [ray, ← (h.good t ht).wave]
  have f := r.free n hy.price
  refine ShutterTheory.pose r.pitch (h.arc_slide e) (h.arc_slide e) (h.arc.fst e.1)
    ?_ .zero ⟨.const _, fun _ _ => by rw [sub_self]; exact .zero⟩
    ⟨zero_lt_one,f.scale,f.price,f.first⟩ f.apart ?_
  · intro t ht
    have k := (h.good t ht).run e
    exact ⟨k.valid,k.ket,k.bra,
      ((h.high t ht).fst.apply e.1).mono (by unfold scale; eprice []),rfl,rfl⟩
  · have j : High scale (needle n y - needle n 0) := by
      obtain ⟨q,b,v⟩ := hy; exact ⟨q,b,needle_step n (by rwa [sub_zero])⟩
    rw [needle_zero] at j
    simpa only [Prod.snd_sub, sub_zero] using j.snd

theorem arc_read (n : KS2) {y : Sky} (hy : High scale y) :
    Arc (fun t => afRead (X t) n y) :=
  (Arc.sum (s:=Finset.univ) fun e _ => h.arc_ray e n hy).congr
    fun t ht => ((h.good t ht).read ..).symm

theorem move :
    Arc (fun t => air (X t)) ∧ Arc (fun t => compensator (X t)) ∧ Arc (fun t => afWind (X t)) := by
  have a : Arc (fun t => air (X t)) := by
    simp only [air_eq]; exact fun n => h.arc_read n .zero
  exact ⟨a, fun n => (h.arc_sea n).sub (a n),
    fun n => Lit.arc_wind_aux (n:=fun _ => n) (fun t ht => (h.good t ht).lit)
      (fun _ hy => h.arc_read n (hy.mono (by karith [scale_pos])))⟩

end Moving

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
