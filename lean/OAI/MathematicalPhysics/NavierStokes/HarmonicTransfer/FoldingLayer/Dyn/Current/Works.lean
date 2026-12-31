module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Current.FluidEstimatesInFold
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Coarse

/-!
# Verifying the folding kinetics

## Tangent and stress in folding

A material vector in the horizontal span can be encoded by evolving
its meridional component and using a material angle. We collect the
instantaneous estimates for this and for our tags.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Current
open Analysis.AsymptoticField Set Filter
open scoped FastCol Matrix

public section

variable [Scale]

/-! ### The angle and the encoded horizontal vector -/

section

variable [Params] [Setup]

lemma regular_geoAngle {s} (hs : Scene.Ready s) : Regular (geoAngle s) :=
  (RegularOn.id.apply 1).add (silk_offset.reg hs)

lemma dirDerivWithin_angle {s} (hs : Scene.Ready s) (x v) :
    dirDerivWithin univ v (geoAngle s) x = v 1 + dirDerivWithin univ v (offset s) x :=
  ((HasRegularDerivAlongAt.id.apply 1).add ((silk_offset.germ hs _).cdat _)).eqn

lemma front_angle {s} (hs : Scene.Ready s) (x) :
    dirDerivWithin univ (T s x) (geoAngle s) x = front offset s x := by
  rw [dirDerivWithin_angle hs, (silk_offset.dc_front hs x).eqn]
  simp [T, leaf]

lemma side_angle {s} (hs : Scene.Ready s) (x) :
    dirDerivWithin univ (asymptoticUnitVec 1) (geoAngle s) x = 1 + around offset s x := by
  rw [dirDerivWithin_angle hs, (silk_offset.dc_around hs x).eqn]
  simp [asymptoticUnitVec]

lemma silk_offset_small : Silk offset aFlip σ :=
  { silk_offset with layer := fun hs => hs.box.con .offset }

variable [FarApart]

section
variable {s} (hs : Scene.Ready s)
include hs

lemma angle_unit (x) : ‖1 + around offset s x‖ = 1 := by
  refine (norm_eq_of_near ?_).trans norm_one
  rw [add_sub_cancel_left, norm_one]
  exact (silk_offset_small.around.le hs x).trans_lt Setup.small

lemma angle_ne (x) : 1 + around offset s x ≠ 0 :=
  norm_pos_iff.mp (by rw [angle_unit hs]; exact one_pos)

lemma side_angle_ne (x) : dirDerivWithin univ (asymptoticUnitVec 1) (geoAngle s) x ≠ 0 := by
  rw [side_angle hs]; exact angle_ne hs x

lemma angle_tangent (x) : dirDerivWithin univ (tangent s x) (geoAngle s) x = 1 := by
  rw [tangent, span, dirDerivWithin_univ, map_add, map_smul,
    map_smul, ← dirDerivWithin_univ, ← dirDerivWithin_univ,
    front_angle hs, side_angle hs, smul_eq_mul, smul_eq_mul, azimuth,
    div_mul_cancel₀ _ (angle_ne hs x), add_sub_cancel]

lemma azimuth_unit (x) : ‖azimuth s x‖ = 1 := by
  rw [azimuth, norm_div, angle_unit hs, div_one]
  refine (norm_eq_of_near ?_).trans norm_one
  rw [sub_sub_cancel_left, norm_neg, norm_one]
  exact (um_mul_left (silk_tilt.le hs x) (silk_offset_small.front.le hs x)).trans_lt Setup.small

end

lemma silk_azimuth : Silk azimuth 0 :=
  (Silk.one.sub (silk_tilt.mul silk_offset.front)).div
    (Silk.one.add silk_offset.around) (fun _ hs x => (angle_unit hs x).ge)

lemma silk_strand : Silk strand aFlip :=
  silk_radian.smul (silk_Z.along aFlip silk_tilt silk_azimuth)

lemma silk_masked : Silk masked aFlip :=
  (silk_pigment .g).smul silk_strand

lemma norm_strand {s} (hs : Scene.Ready s) {x} (hx : 1 ≤ level s x) :
    ‖strand s x‖ = 1 := by
  have h := dot_bound (silk_sideDual.le hs x) (show ‖strand s x‖ ≤ _ from le_rfl)
  have e : strand s x =
      radian • (tilt s x • forward s x + azimuth s x • side s x) := rfl
  refine le_antisymm (silk_strand.le hs x) (le_trans ?_ h)
  rw [e, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
    (pairs hs hx).ju, (pairs hs hx).jv, smul_zero, zero_add, smul_eq_mul, smul_eq_mul,
    mul_one, norm_mul, norm_radian, azimuth_unit hs, mul_one]

lemma strandSq_unit {s} (hs : Scene.Ready s) (x) :
    ‖normSq strand s x‖ = 1 :=
  norm_normSq silk_strand hs (norm_strand hs)

lemma strandSq_pos {s} (hs : Scene.Ready s) (x) :
    0 < normSq strand s x :=
  lt_of_le_of_ne' (add_nonneg (asymptoticVector_dot_self_nonneg _) (sq_nonneg _))
    (norm_pos_iff.mp (by rw [strandSq_unit hs]; exact one_pos))

lemma silk_strandDir : Silk strandDir aFlip :=
  ((silk_strand.normSq.sqrt (fun _ => strandSq_pos)
      (fun _ hs x => (strandSq_unit hs x).ge)).inv (fun _ hs x => by
        rw [norm_csqrt (strandSq_pos hs x).le, strandSq_unit hs, Real.sqrt_one])).smul silk_strand

end

/-! ### Stress -/

section
variable [Params] [Setup]

lemma q_ne {s} (hs : Scene.Ready s) : q s ≠ 0 := hs.data.q_ne

lemma ni_q {P : Type} {P₀ : ℕ → Type} [Model P P₀] {D : Set P} {s} (hs : Scene.Family s D) :
    NearlyInternalOn (fun z => q (s z)) D :=
  routeGood.q_ni.comp hs.step (fun _ h => (hs.ready h).node)

lemma plot_q {s} (hs : Scene.Plot s) {z} (hz : ‖z‖ < 1) : q (s z) = q (s 0) := by
  unfold q; rw [hs.step hz]

variable [FarApart]

lemma silk_tension : Silk (fun s _ => q s ^ 2 * s.τ) 0 quiet where
  layer hs := .const (by
    rw [norm_mul, norm_pow, q]
    trop [norm_q_bound hs.node, hs.tension])
  ni hs := (((ni_q hs).pow _).mul hs.tension).comp NearlyInternalOn.id.fst (fun _ h => h.1)
  disc {s} hs _ :=
    ((Disc.const (q (s 0) ^ 2)).congr (fun _ hz => by rw [plot_q hs hz])).mul hs.tension
  flip := by simp
  rotates _ _ _ h x := by simp [q, h.index, h.tension]

lemma silk_stress_quiet : Silk stress 0 quiet :=
  ((silk_tension.mul_left (silk_pigment .a).square).mul_left silk_radian).smul_left
    (silk_strandDir.along aFlip silk_tilt silk_azimuth)

lemma silk_stress : Silk stress 0 :=
  silk_stress_quiet.mono (by trop)

end

/-! ### The material tag -/

section

lemma circle_eq (t) : circle t = revolve (1 / 2, 0) t := by
  simp [circle, revolve]

lemma circle_turn (g : O2) (t) :
    circle (g.turn + g.sign * t) = g.act (circle t) := by
  rw [circle_eq, circle_eq, revolve_act]

lemma circle_period (t) {k} (hk : k ∈ cInt) : circle (t + k) = circle t := by
  rw [circle_eq, circle_eq]
  exact (revolve_eq_iff one_half_pos one_half_pos).mpr ⟨rfl, by simpa⟩

lemma regular_circle : Regular circle := by
  rw [funext circle_eq]
  exact reg_revolve (.const _) RegularOn.id (fun _ _ => one_half_pos)

lemma jet_circle (t) : JetBound {v | ‖v‖ ≤ 1} circle t 1 := by
  rw [funext circle_eq]
  have h : ‖(1 / 2 : 𝓡)‖ = 1 := by rw [norm_div, norm_one, norm_ofNat_col, div_one]
  exact jet_revolve ((JetBound.const _).mono (max_le h.le (norm_zero.trans_le zero_le_one)))
    (PositiveOrderJetBound.id (by simp) Subset.rfl) one_half_pos h.ge

variable [Params] [Setup]

lemma per_bearing {s} (hs : Scene.Ready s) :
    Per (fun x => circle (geoAngle s x)) := by
  intro x k hk
  dsimp only
  rw [geoAngle, geoAngle, silk_offset.per hs x k hk, Pi.add_apply, add_right_comm,
    circle_period _ hk.2]

lemma silk_bearing : Silk (fun s x => circle (geoAngle s x)) 0 where
  layer {s} hs := con_of_disc hs.frame (regular_circle.after (regular_geoAngle hs))
    (per_bearing hs) (fun _ => (jet_circle _).norm) fun v hv x =>
      (wdisc_unit regular_circle jet_circle
        (((hs.frame.wdisc hv x).map_unit (.proj 1) (fun y => norm_le_pi_norm y 1)).add
          (.of_bdisc (((silk_offset.layer hs).disc hs.frame hv x).bdisc
            (fun _ _ => silk_offset.le hs _)) rfl))).disc
  disc hs x := (wdisc_unit regular_circle jet_circle
    ((WDisc.const (x 1) zero_le_one).add
      (.of_bdisc ((silk_offset.disc hs x).bdisc
        (fun _ hz => silk_offset.le (hs.ready hz) x)) rfl))).disc
  ni hs := regular_circle.ni.comp
    ((NearlyInternalOn.id.snd.apply 1).add (silk_offset.ni hs)) (fun _ _ => trivial)
  flip hs x := by simp [geoAngle, silk_offset.flip hs]
  rotates hs ht g h x := by
    simp [geoAngle, silk_offset.rotates hs ht h, add_assoc, ← mul_add, circle_turn]

lemma silk_tagged : Silk tagged 0 :=
  ((silk_pigment .radius).smul silk_bearing).add
    ((silk_pigment .height).smul (Silk.const (norm_asymptoticUnitVec _).le fun g => by
      ext i
      fin_cases i <;> simp [asymptoticUnitVec, O2.act_apply, O2.act2_zero, O2.act2_one]))

end

/-! ### Supports -/

variable [Params] [Setup] {s} (hs : Scene.Ready s) {x} (hx : level s x < 60)
include hs hx

lemma pigment_zero (p) : pigment p s x = 0 := hs.box.supp_ink hx p

lemma masked_zero : masked s x = 0 := by rw [masked, pigment_zero hs hx, zero_smul]

lemma tagged_zero : tagged s x = 0 := by simp [tagged, pigment_zero hs hx]

lemma stress_zero : stress s x = 0 := by simp [stress, pigment_zero hs hx]

end

/-!
## The rate verification

Build a little calculus for the lower-mass scalars (the primitive
and stress variables). Then verify all bounds on the vector field.

For the state covector, check the Cartan formula by testing on the three
label directions. The vertical test uses our axial gauge correction.
This identity both ensures the vacancy property here and will give
the physical evolution of vorticity later.
-/

open scoped Topology

lemma triple_drift {R : Type} [CommRing R]
    {t e v : Fin 3 → R} (h : t ⬝ᵥ e ⨯₃ v = 1) (a b c d g : R) :
    let w := c • e - d • t + g • v
    let z := (a • t + b • e) ⨯₃ w
    t ⬝ᵥ z = b * g ∧ e ⬝ᵥ z = -a * g ∧ v ⬝ᵥ z = a * c + b * d := by
  intro w z
  have expand x : x ⬝ᵥ z = a * (x ⬝ᵥ t ⨯₃ w) + b * (x ⬝ᵥ e ⨯₃ w) := by
    unfold z
    rw [map_add crossProduct, LinearMap.add_apply, map_smul crossProduct,
      map_smul crossProduct, LinearMap.smul_apply, LinearMap.smul_apply, dotProduct_add,
      dotProduct_smul, dotProduct_smul]
    rfl
  have roll x y : x ⬝ᵥ y ⨯₃ w = w ⬝ᵥ x ⨯₃ y := (triple_product_permutation ..).symm
  have hw x y : w ⬝ᵥ x ⨯₃ y =
      c * (e ⬝ᵥ x ⨯₃ y) - d * (t ⬝ᵥ x ⨯₃ y) + g * (v ⬝ᵥ x ⨯₃ y) := by
    simp only [w, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have h' : e ⬝ᵥ v ⨯₃ t = 1 := (triple_product_permutation ..).symm.trans h
  have h'' : v ⬝ᵥ t ⨯₃ e = 1 := (triple_product_permutation ..).trans h
  rw [expand, expand, expand, dot_self_cross, dot_self_cross,
    roll, roll, roll, roll, ← cross_anticomm t e, ← cross_anticomm e v,
    dotProduct_neg, dotProduct_neg]
  simp [hw, dot_self_cross, dot_cross_self, h, h', h'']

variable [Scale]

lemma prim_turn {f l : Lab → 𝓡} (h : IsPrim f l) (g : O2) :
    IsPrim (fun x => f (turn g x)) (fun x => l (turn g x)) :=
  h.angle (T := fun a => g.turn + g.sign * a)
    (.add (.const _) (.mul (.const _) .id)) (fun a t ht => by
      rw [mul_add, ←add_assoc, add_sub_cancel_left]
      exact mul_mem (by unfold O2.sign; split <;> simp) ht)

variable [Params] [Setup]

structure Light (f : Sheet 𝓡) (p : Parity) : Prop where
  silk : Silk f p
  bound {s} (hs : Scene.Ready s) : mass (f s) ≤ budget s

namespace Light
variable {f g : Sheet 𝓡} {p k : Parity}

lemma add (hf : Light f p) (hg : Light g p) : Light (fun s x => f s x + g s x) p where
  silk := hf.silk.add hg.silk
  bound hs := (mass_add (hf.silk.reg hs).ni (hg.silk.reg hs).ni).trans
    (max_le (hf.bound hs) (hg.bound hs))

lemma sub (hf : Light f p) (hg : Light g p) : Light (fun s x => f s x - g s x) p where
  silk := hf.silk.sub hg.silk
  bound hs := (mass_sub (hf.silk.reg hs).ni (hg.silk.reg hs).ni).trans
    (max_le (hf.bound hs) (hg.bound hs))

lemma mul (hf : Light f p) (hg : Silk g k) : Light (fun s x => f s x * g s x) (p + k) where
  silk := hf.silk.mul hg
  bound hs := (mass_mul' (hf.silk.reg hs).ni (hg.reg hs).ni (hg.le hs)).trans
    ((one_mul _).trans_le (hf.bound hs))

lemma mul' (hf : Light f p) (hg : Silk g k) : Light (fun s x => g s x * f s x) (k + p) where
  silk := hg.mul hf.silk
  bound hs := (mass_mul (hg.reg hs).ni (hf.silk.reg hs).ni (hg.le hs)).trans
    ((one_mul _).trans_le (hf.bound hs))

variable [FarApart]

lemma front (hf : Light f p) : Light (Current.front f) (mFlip + p) where
  silk := hf.silk.front
  bound hs := (Con.mass_cv hs.frame (hf.silk.layer hs) leaf_mem).trans (hf.bound hs)

lemma around (hf : Light f p) : Light (Current.around f) (aFlip + p) where
  silk := hf.silk.around
  bound hs := (Con.mass_cv hs.frame (hf.silk.layer hs) angle_mem).trans (hf.bound hs)

variable (hf : Light f mFlip)
include hf

lemma profile {s} (hs : Scene.Ready s) : Coarse rough⁻¹ (f s) 1 :=
  ⟨inv_pos.mpr rough_pos, hf.silk.reg hs, hf.silk.per hs, hf.silk.jet hs⟩

lemma spec {s} (hs : Scene.Ready s) : IsPrim (f s) (prim (f s)) :=
  Coarse.spec (hf.profile hs)

lemma vv_eq {s} (hs : Scene.Ready s) : vv (prim (f s)) = f s :=
  (hf.spec hs).vv_odd (hf.silk.reg hs).ni (hf.silk.per hs) (fun x => by simp [hf.silk.flip hs])

lemma primitive : Light (fun s => prim (f s)) 0 where
  bound hs := (Con.mass_prim hs.frame (hf.silk.layer hs)).trans (hf.bound hs)
  silk := {
    layer := fun hs => Con.prim hs.frame (hf.silk.layer hs)
    ni := fun hs => prim_ni (fun _ h => hf.profile (hs.ready h)) (hf.silk.ni hs)
    disc := fun hs => prim_disc (fun _ h => hf.profile (hs.ready h)) (hf.silk.disc hs)
    flip := fun hs x => by
      rw [Parity.m_zero, one_smul]
      exact (hf.spec hs).even (hf.silk.reg hs).ni (hf.silk.per hs)
        (fun y => by simp [hf.silk.flip hs]) x
    rotates := fun {_ _} hs ht {g} h x => by
      have e := prim_turn (hf.spec ht) g
      simp only [hf.silk.rotates hs ht h, Parity.a_mer, rotate_scalar, one_smul] at e
      rw [Parity.a_zero, one_smul, rotate_scalar]
      exact congrFun (e.unique (hf.spec hs)) x
  }

end Light

/-! ### Estimates -/

lemma light_mer : Light mer mFlip := ⟨silk_mer, fun hs => hs.box.mass_mer⟩
lemma light_ang : Light ang aFlip := ⟨silk_ang, fun hs => hs.box.mass_ang⟩

variable [FarApart]

lemma light_shear : Light shear (mFlip + aFlip) :=
  light_ang.front.sub light_mer.around

lemma light_stress {f : Sheet AsymptoticVector3} {p} (hf : Silk f p) :
    Light (fun s x => f s x ⬝ᵥ stress s x) (p + 0) where
  silk := hf.dot silk_stress
  bound hs := (mass_le ((hf.dot silk_stress).reg hs).ni
    (fun x => dot_bound (hf.le hs x) (silk_stress_quiet.le hs x))).trans
      (le_mul_of_one_le_left quiet_pos.le hs.data.norm_q_lb)

variable [NearlyInternal.ColKernelTheory]

def integrand (s : Scene) (x : Lab) := residual s x - vert Z s x ⬝ᵥ stress s x

lemma light_integrand : Light integrand mFlip :=
  Light.sub ⟨silk_residual, fun hs => mass_residual hs⟩ (light_stress silk_vert_Z)

lemma light_gauge : Light gauge 0 :=
  (Light.sub ⟨silk_energy, fun hs => mass_energy hs⟩
    ((light_mer.mul silk_speedX).add (light_ang.mul silk_speedY))).add light_integrand.primitive

lemma light_mer_rate : Light (fun s x => rhs s x .mer) mFlip :=
  ((light_shear.mul' silk_speedY).add light_gauge.front).add (light_stress silk_forward)

lemma light_ang_rate : Light (fun s x => rhs s x .ang) aFlip :=
  ((light_shear.mul' silk_speedX.neg).add light_gauge.around).add (light_stress silk_side)

lemma silk_rate (k) : Silk (fun s x => rhs s x k) (parity k) :=
  match k with
  | .mer => light_mer_rate.silk
  | .ang => light_ang_rate.silk
  | .eta => silk_rise
  | .ink p => ((silk_pigment p).along 0 silk_speedX silk_speedY).neg
  | .offset => (silk_offset.along 0 silk_speedX silk_speedY).neg.sub silk_speedY
  | .tilt => (silk_tilt.along 0 silk_speedX silk_speedY).neg.add
      (silk_speedX.along aFlip silk_tilt silk_azimuth)

/-! ### Cartan identity -/

lemma vert_gauge {s} (hs : Scene.Ready s) (x) :
    vert gauge s x = -(speedX s x * vert mer s x + speedY s x * vert ang s x) -
      vert Z s x ⬝ᵥ stress s x := by
  have hm := (silk_mer.dc_vert hs x).mul (silk_speedX.dc_vert hs x)
  have ha := (silk_ang.dc_vert hs x).mul (silk_speedY.dc_vert hs x)
  have hp := cd_vv (light_integrand.primitive.silk.reg hs) x
  refine (vert_eq (((silk_energy.dc_vert hs x).sub (hm.add ha)).add hp)).trans ?_
  rw [light_integrand.vv_eq hs, integrand, residual]
  ring

variable {s} (hs : Scene.Ready s)
include hs

public lemma regular_gauge : Regular (gauge s) := light_gauge.silk.reg hs

/-- Evolution of the covector: curl of both sides determines evolution
of the vorticity two-form. -/
public lemma cartan (x) :
    (rhs s).alpha x = drift s x ⨯₃ curl s x +
      cgrad univ (gauge s) x + (DZ s x)ᵀ *ᵥ stress s x := by
  obtain ⟨hf, he, hv⟩ := triple_drift (triple_T s x) (speedX s x) (speedY s x)
    (vert mer s x) (vert ang s x) (shear s x)
  let u : Scene := { s with u := rhs s }
  change alpha u x = _
  apply test_frame s x <;>
    rw [dotProduct_comm (_ + _) _, dotProduct_add, dotProduct_add, dotProduct_cgrad,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, curl_eq hs, drift, span]
  · rw [hf, DZ_front, (light_gauge.silk.dc_front hs x).eqn]
    exact alpha_T u x
  · rw [he, DZ_side, (light_gauge.silk.dc_around hs x).eqn]
    exact alpha_angle u x
  · rw [alpha_vert, hv, DZ_vert, (light_gauge.silk.dc_vert hs x).eqn, vert_gauge hs]
    abel

/-! ### Vacancy and rate box -/

lemma vacancy_rate {x} (hx : level s x < 60) : ccurl univ (rhs s).alpha x = 0 := by
  have e : (rhs s).alpha =ᶠ[𝓝 x] cgrad univ (gauge s) :=
    (near_lt hs hx).mono fun y hy => by
      rw [cartan hs, curl_zero hs hy, stress_zero hs hy, map_zero, Matrix.mulVec_zero, zero_add,
        add_zero]
  exact (ccurl_congr e).trans (light_gauge.silk.germ hs x).ccurl_cgrad

lemma rate_box : Wide s.i (rhs s) where
  con k := (silk_rate k).layer hs
  eta_v := silk_vert_rise.layer hs
  blink x k := (silk_rate k).flip hs x
  supp_eta hx := by
    rw [rhs, rise, cut_zero (hx.le.trans (by norm_num)), zero_mul]
  supp_ink {x} hx p := by
    have e : pigment p s =ᶠ[𝓝 x] (fun _ => 0) :=
      (near_lt hs hx).mono fun _ hy => pigment_zero hs hy p
    rw [rhs, ← ((silk_pigment p).dc_along hs speedX speedY x).eqn,
      dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ, dirDerivWithin_const, neg_zero]
  vacancy := vacancy_rate hs
  mass_mer := light_mer_rate.bound hs
  mass_ang := light_ang_rate.bound hs

/-! ### Retaining the support relation -/

lemma defect_rate {A} (hA : ∀ x, ‖s.u.defect x‖ ≤ A) (x) :
    ‖rhs s x (.ink .a) * (s.u x (.ink .g) - 1) + s.u x (.ink .a) * rhs s x (.ink .g)‖ ≤ A := by
  have ha := silk_pigment .a
  have hg := silk_pigment .g
  let f (s : Scene) := s.u.defect
  have hf : Silk f 0 := ha.mul (hg.sub Silk.one)
  have hc := (hf.layer hs).interp hs.frame hA
  have hb : ‖along speedX speedY f s x‖ ≤ A :=
    um_add (um_smul_left (silk_speedX.le hs x) ((hc.cv hs.frame leaf_mem).le x))
      (um_smul_left (silk_speedY.le hs x) (hc.angle.le x))
  have e := (ha.dc_along hs speedX speedY x).mul
    ((hg.dc_along hs speedX speedY x).sub (.const 1))
  have e' := (hf.dc_along hs speedX speedY x).eqn.symm.trans e.eqn
  rw [e', sub_zero] at hb
  rw [rhs, rhs, neg_mul, mul_neg, ← neg_add, norm_neg]
  exact hb

omit hs

public lemma rhs_works : Works rhs where
  rate hs := rate_box hs
  marker hs := defect_rate hs
  plot hs x := .pi fun k => (silk_rate k).disc hs x
  ni hs := .pi fun k => (silk_rate k).ni hs
  rotates hs ht g h := by
    funext x k
    have e := (silk_rate k).rotates hs ht h (turn g⁻¹ x)
    rw [turn_inv] at e
    exact e

end HarmonicTransfer.FoldingLayer.Dyn.Current

end

end OAI.MathematicalPhysics.NavierStokes
