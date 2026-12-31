module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.Analysis.AsymptoticField.IncidentVelocity
public import OAI.Analysis.AsymptoticField.DifferentiatedBounds
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.Analysis.AsymptoticField.MatrixCD


open OAI.Analysis AsymptoticField.SmoothRepresentative
open AsymptoticField.SpatialIntegral AsymptoticField.Tropical
open PotentialTheory.BiotSavart
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Geo

open AsymptoticField MovingDomain Set Filter Function
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology FastMatrix

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "PathY" => ST → AsymptoticVector3

/-! ## Loan on an open ball

On an open sharp ball and for a regular field: equivalence of
having CJet rates to radius and having Loan for strict interior
directions (each uniformly priced). In this analytic regime,
value bounds, CJet prices and Loan prices agree.
-/

section
open Metric

variable {X : Type} [NormedAddCommGroup X]

structure Orb (X : Type) where
  t : X
  r : ℝ
  rad : 0 < r

namespace Orb
variable (o : Orb X)

abbrev ball := Metric.ball o.t o.r
abbrev cap := {v : X | ‖v‖ ≤ o.r}
abbrev sheet := plate o.ball {v | ‖v‖ < o.r}

omit [Scale] in
lemma mem : o.t ∈ o.ball := mem_ball_self o.rad

variable [IsUltrametricDist X] {x y : X}

omit [Scale] in
lemma centered (hx : x ∈ o.ball) : y ∈ o.ball ↔ ‖y - x‖ < o.r := by
  rw [← dist_eq_norm, ← mem_ball]
  exact Set.ext_iff.mp (IsUltrametricDist.ball_eq_of_mem hx) y

omit [Scale] in
lemma step (hx : x ∈ o.ball) {v : X} (hv : ‖v‖ < o.r) : x + v ∈ o.ball := by
  rwa [o.centered hx, add_sub_cancel_left]

variable [NormedSpace 𝓡 X]

lemma ray (hx : x ∈ o.ball) {v : X} (hv : ‖v‖ < o.r) {t : 𝓡} (ht : ‖t‖ ≤ 1) :
    x + t • v ∈ o.ball :=
  o.step hx (by rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg v) ht).trans_lt hv)

lemma ok : o.sheet.OK := by
  refine plate_ok ((continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simpa using o.rad)))
    (fun _ hx _ hv _ ht => o.ray hx hv (norm_le_of_slit ht))

omit [IsUltrametricDist X] in
lemma dilates : Dilates {v : X | ‖v‖ < o.r} {v | ‖v‖ < o.r} := by
  intro v hv
  obtain ⟨c, hc, p⟩ := exists_dilator (show ‖v‖ < o.r from hv)
  exact ⟨c, hc, (norm_smul c v).trans_lt p⟩

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] {A : ℝ}
section
variable {X₀ : ℕ → Type} [Model X X₀] [ModelVectorSpace X X₀] {f : X → Y}

lemma loan (hf : RegularOn f o.ball) (hb : ∀ x ∈ o.ball, JetBound o.cap f x A) :
    LineExtensionBound o.sheet f A := by
  refine lineExtensionBound_plate_of_cjet o.ok ?_ (hb _ o.mem).nonneg hf hb
  intro v hv
  obtain ⟨c, hc, p⟩ := o.dilates v hv
  exact ⟨c, hc, (show ‖c • v‖ < o.r from p).le⟩

variable [FiniteDimensional 𝓡 X]

lemma improve (hf : HasLineExtensionBound o.sheet f) (hb : ∀ x ∈ o.ball, ‖f x‖ ≤ A) :
    LineExtensionBound o.sheet f A :=
  hf.improve_plate o.ok o.dilates ((norm_nonneg _).trans (hb _ o.mem)) hb

lemma cd (hf : LineExtensionBound o.sheet f A) (v : X) :
    LineExtensionBound o.sheet (AsymptoticField.dirDerivWithin univ v f) (A * (‖v‖ / o.r)) :=
  hf.dirDerivWithin_price o.ok (div_nonneg (norm_nonneg _) o.rad.le) fun c hc _ _ =>
    (norm_smul c v).trans_lt ((div_lt_one o.rad).mp (by rwa [mul_div_assoc]))

lemma jet (hf : LineExtensionBound o.sheet f A) (hx : x ∈ o.ball) : JetBound o.cap f x A :=
  hf.cjet_of o.ok hx fun _ hg v hv =>
    (o.cd hg v).mono (mul_le_of_le_one_right hg.nonneg ((div_le_one o.rad).mpr hv))

lemma lip (hf : LineExtensionBound o.sheet f A) (hx : x ∈ o.ball) (hy : y ∈ o.ball) :
    ‖f x - f y‖ ≤ (A / o.r) * ‖x - y‖ := by
  rw [mul_comm]
  refine (hf.reg o.ok).lip_of_cjet isOpen_ball (fun _ => seg_ball' hy hx) o.rad ?_
  rw [← um_box_eq]
  exact fun _ hz => o.jet hf hz

omit [FiniteDimensional 𝓡 X] in
lemma displacement : LineExtensionBound o.sheet (fun x => x - o.t) o.r := by
  refine LineExtensionBound.mk' o.rad.le (by fun_prop) fun x v hr => ?_
  have hv : ‖v‖ < o.r := hr.mem_dir o.ok
  refine (((LineExtensionBound.const _ _).mono ((o.centered o.mem).mp hr.mem).le).add_same
    ((LineExtensionBound.fare_id.smul (LineExtensionBound.const _ v)).mono
      (by simpa using hv.le))).congr ?_
  intro t _
  beta_reduce
  rw [add_sub_right_comm]
end

variable (o : Orb 𝓡)

lemma ord : OrdConnected o.ball := by
  refine ⟨fun x hx y hy z hz => (o.centered hx).mpr ?_⟩
  exact (norm_mono (sub_nonneg.mpr hz.1)
    (sub_le_sub_right hz.2 _)).trans_lt ((o.centered hx).mp hy)

lemma primitive {f g : 𝓡 → Y} (hf : LineExtensionBound o.sheet f A) (hn : NearlyInternalOn g o.ball)
    (hd : ∀ s ∈ o.ball, HasDerivAt g (f s) s)
    {B : ℝ} (hb : ∀ s ∈ o.ball, ‖g s‖ ≤ B) (hp : o.r * A ≤ B) :
    LineExtensionBound o.sheet g B := by
  refine LineExtensionBound.mk' ((norm_nonneg _).trans (hb _ o.mem)) hn fun x v hr => ?_
  have hv : ‖v‖ < o.r := hr.mem_dir o.ok
  exact ((hf.fare hr).fare_prim_width hn hd hr.stays).mono
    (max_le (hb _ hr.mem) ((mul_le_mul_of_nonneg_right hv.le hf.nonneg).trans hp))

end Orb

end

/-! ## Linearizing a pair estimate

Use `secant_jacobian` at each order: from pair estimates on
temporal jets, recover temporal jet prices for the relative Jacobian.
At each order of differentiation in time, commute in a spatial
direction and then use the pair estimate at that order.
-/

lemma cds_frame {p : ST} {Y : PathY} (h : RegularAt Y p) (vs : List ST) :
    cds univ vs (frame Y) p = frame (cds univ vs Y) p := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    rw [cds_cons, cds_cons, ← dirDerivWithin_frame (h.cds _)]
    exact MovingDomain.dirDerivWithin_congr (h.eventually.mono (fun _ => ih)) v

lemma jet_jac_of_pair {x : AsymptoticVector3}
    {f : AsymptoticVector3 → AsymptoticVector3} {Y : PathY} {t : 𝓡} {A : ℝ} {Q}
    (hf : RegularAt f x) (hd : IsUnit (jacobianWithin univ f x).det)
    (hg : RegularAt Y (t, x))
    (hp : ∀ᶠ y in 𝓝 x, JetBound Q (fun s => Y (s, y) - Y (s, x)) t (A * ‖f y - f x‖)) :
    JetBound Q (fun s => jacAt f (freeze Y s) x) t A := by
  have h := hg.frame.comp (f := (·, x)) (by fun_prop)
  let L : AsymptoticMatrix3 →L[𝓡] AsymptoticMatrix3 :=
    (LinearMap.mulRight 𝓡 (jacobianWithin univ f x)⁻¹).toContinuousLinearMap
  change JetBound Q (fun s => L (frame Y (s, x))) t A
  refine ⟨h.clm L, fun vs hv => ?_⟩
  erw [h.cdr.cds_clm L, hg.frame.cds_left, cds_frame hg]
  refine secant_jacobian (hg.cds _).freeze.diff hf.diff hd ?_
  filter_upwards [hp, (continuous_const.prodMk continuous_id' |>.tendsto x).eventually hg.eventually]
    with y hy hY
  have s := hy.bound vs hv
  rw [(hY.comp (f := (·, y)) (by fun_prop)).cdr.cds_sub (hg.comp (f := (·, x)) (by fun_prop)).cdr,
    hg.cds_left, hY.cds_left] at s
  exact s

/-! ## Setup for recovery -/

local notation "Spatial" => AsymptoticVector3 → AsymptoticVector3

/-- Reboot problem data. `Y` true motion; Euler predicate with
incidence `h` and no forcing. Work on the product of time ball
and label set Ω. The tube doesn't leave the Euler domain `S`,
and we have whole time slices (BS). -/
structure Recovery where
  o : Orb 𝓡
  K : ℝ
  Ω : Set AsymptoticVector3
  S : Set ST
  W : Set ST
  Y : PathY
  h : PathY
  H : PathY
  large : 1 < K
  small : o.r ≤ (K ^ 64)⁻¹
  euler : Euler S W Y h 0
  slice : ∀ s ∈ o.ball, fibre S s = Ω
  atmos : Atmos (along Y '' (o.ball ×ˢ Ω)) H o.r K
  incident : EqOn h (H ∘ along Y) (o.ball ×ˢ Ω)
  posn : ∀ p ∈ o.ball ×ˢ Ω, ‖Y p‖ ≤ K
  vort : ∀ p ∈ o.ball ×ˢ Ω, ‖curlY Y (MovingDomain.dot Y) p‖ ≤ K

namespace Recovery
variable (c : Recovery)

abbrev D := c.o.ball ×ˢ c.Ω

/-- Reference placement. -/
abbrev y : Spatial := freeze c.Y c.o.t

/-- Allowance (size + Lipschitz) for velocity. -/
abbrev fee := c.K ^ 2
abbrev slack := c.fee⁻¹

lemma pos : 0 < c.K := zero_lt_one.trans c.large
lemma cheap : c.K < c.fee := lt_self_pow₀ c.large (by decide)
lemma fee_pos : 0 < c.fee := c.pos.trans c.cheap

lemma slack_pos : 0 < c.slack := inv_pos.mpr c.fee_pos
lemma slack_less : c.slack < c.K⁻¹ := (inv_lt_inv₀ c.fee_pos c.pos).mpr c.cheap
lemma slack_one : c.slack < 1 := c.slack_less.trans (inv_lt_one_of_one_lt₀ c.large)

/-- Picard contraction. -/
lemma contraction : c.o.r * (c.fee * c.fee) < 1 := by
  trop [c.small, c.large, c.o.rad]

lemma inset : c.o.r * c.fee < c.slack := by
  rw [slack, ← one_div, lt_div_iff₀ c.fee_pos, mul_assoc]; exact c.contraction

lemma sub : c.D ⊆ c.S :=
  fun p hp => show p.2 ∈ fibre c.S p.1 from c.slice _ hp.1 ▸ hp.2

lemma velocity {s} (hs : s ∈ c.o.ball) :
    Velocity c.Ω (fibre c.W s) (freeze c.Y s) (freeze (MovingDomain.dot c.Y) s) (freeze c.h s) :=
  c.slice _ hs ▸ c.euler.velocity s

lemma place : Place c.Ω c.y := (c.velocity c.o.mem).place

lemma op : OpenRep c.D := (OpenRep.ball ..).prod c.place.op
lemma opened : IsOpen c.Ω := c.place.op.isOpen

lemma det {a} (ha : a ∈ c.Ω) : IsUnit (jacobianWithin univ c.y a).det :=
  isUnit_iff_ne_zero.mpr (c.place.det a ha)

lemma freeze_reg {Z : PathY} (hz : RegularOn Z c.D) {s} (hs : s ∈ c.o.ball) :
    RegularOn (freeze Z s) c.Ω := fibre_prod_of_mem hs c.Ω ▸ hz.freeze s

lemma line_reg {E : Type} {E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {Z : ST → E} (hz : RegularOn Z c.D) {a} (ha : a ∈ c.Ω) :
    RegularOn (fun s => Z (s, a)) c.o.ball :=
  hz.comp (f := (·, a)) (by fun_prop) fun _ hs => ⟨hs, ha⟩

/-- Size and pair norm of a label field relative to `u`. -/
structure Bound (u f : Spatial) (A : ℝ) : Prop where
  single : ∀ a ∈ c.Ω, ‖f a‖ ≤ A
  pair : ∀ ⦃a b⦄, a ∈ c.Ω → b ∈ c.Ω → ‖f a - f b‖ ≤ A * ‖u a - u b‖

namespace Bound
variable {c} {u f g : Spatial} {A B : ℝ}

lemma mono (hf : c.Bound u f A) (hle : A ≤ B) : c.Bound u f B :=
  ⟨fun _ ha => (hf.single _ ha).trans hle,
   fun _ _ ha hb => (hf.pair ha hb).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

lemma congr (hf : c.Bound u f A) (he : EqOn g f c.Ω) : c.Bound u g A :=
  ⟨fun a ha => (he ha).symm ▸ hf.single _ ha,
   fun _ _ ha hb => by rw [he ha, he hb]; exact hf.pair ha hb⟩

lemma zero (hn : 0 ≤ A) : c.Bound u (fun _ => 0) A :=
  ⟨fun _ _ => norm_zero.trans_le hn,
   fun _ _ _ _ => by simpa using mul_nonneg hn (norm_nonneg _)⟩

lemma add (hf : c.Bound u f A) (hg : c.Bound u g A) : c.Bound u (fun a => f a + g a) A := by
  refine ⟨fun _ ha => um_add (hf.single _ ha) (hg.single _ ha), fun _ _ ha hb => ?_⟩
  rw [add_sub_add_comm]
  exact um_add (hf.pair ha hb) (hg.pair ha hb)

lemma smul (hf : c.Bound u f A) (d : 𝓡) : c.Bound u (fun a => d • f a) (‖d‖ * A) := by
  refine ⟨fun _ ha => (norm_smul ..).trans_le
    (mul_le_mul_of_nonneg_left (hf.single _ ha) (norm_nonneg _)), fun _ _ ha hb => ?_⟩
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.pair ha hb) (norm_nonneg _)

lemma base (hf : c.Bound u f A) {v : Spatial}
    (he : ∀ ⦃a b⦄, a ∈ c.Ω → b ∈ c.Ω → ‖u a - u b‖ = ‖v a - v b‖) :
    c.Bound v f A :=
  ⟨hf.single, fun _ _ ha hb => he ha hb ▸ hf.pair ha hb⟩

lemma trans {h : Spatial} (hf : c.Bound u (fun a => f a - g a) A)
    (hg : c.Bound u (fun a => g a - h a) A) : c.Bound u (fun a => f a - h a) A :=
  (hf.add hg).congr (fun _ _ => (sub_add_sub_cancel ..).symm)

end Bound

/-- Timewise analytic. No uniform price required. -/
def Clear (Z : PathY) := ∀ a ∈ c.Ω, HasLineExtensionBound c.o.sheet (fun s => Z (s, a))

namespace Clear
variable {c} {Z : PathY} {A : ℝ} {a b : AsymptoticVector3}

lemma sub_fixed (hz : c.Clear Z) (g : Spatial) :
    c.Clear (fun p => Z p - g p.2) :=
  fun a ha => ((hz _ ha).loan.sub (.const _ (g a))).filed

lemma loan (hz : c.Clear Z) (hc : ∀ s ∈ c.o.ball, c.Bound c.y (freeze Z s) A)
    (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => Z (s, a)) A :=
  c.o.improve (hz _ ha) fun _ hs => (hc _ hs).single a ha

lemma pair (hz : c.Clear Z) (hc : ∀ s ∈ c.o.ball, c.Bound c.y (freeze Z s) A)
    (ha : a ∈ c.Ω) (hb : b ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => Z (s, a) - Z (s, b)) (A * ‖c.y a - c.y b‖) :=
  c.o.improve ((hz _ ha).loan.sub (hz _ hb).loan).filed fun _ hs => (hc _ hs).pair ha hb

lemma jac (hz : c.Clear Z) (hr : RegularOn Z c.D)
    (hc : ∀ s ∈ c.o.ball, ∀ b ∈ c.Ω, ‖Z (s, b) - Z (s, a)‖ ≤ A * ‖c.y b - c.y a‖)
    (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => jacAt c.y (freeze Z s) a) A := by
  refine c.o.loan (?_) (fun s hs =>
    jet_jac_of_pair (c.place.regAt ha) (c.det ha)
      (hr.regAt (c.op.isOpen.mem_nhds ⟨hs, ha⟩)) ?_)
  · exact (c.line_reg (hr.frame c.op.isOpen) ha).matMul (.const _)
  · filter_upwards [c.opened.mem_nhds ha] with b hb
    exact c.o.jet (c.o.improve ((hz _ hb).loan.sub (hz _ ha).loan).filed fun _ ht => hc _ ht _ hb) hs

lemma variation (hz : c.Clear Z) (hc : ∀ s ∈ c.o.ball, c.Bound c.y (freeze Z s) A)
    {s} (hs : s ∈ c.o.ball) :
    c.Bound c.y (fun a => Z (s, a) - Z (c.o.t, a)) (A / c.o.r * ‖s - c.o.t‖) := by
  refine ⟨fun _ ha => c.o.lip (hz.loan hc ha) hs c.o.mem, fun a b ha hb => ?_⟩
  rw [sub_sub_sub_comm, mul_right_comm, div_mul_eq_mul_div]
  exact c.o.lip (hz.pair hc ha hb) hs c.o.mem

end Clear

/-! ## Trial placements for reboot
-/

/-- Near enough in the pair norm. -/
structure Trial (z : Spatial) : Prop where
  reg : RegularOn z c.Ω
  near : c.Bound c.y (fun a => z a - c.y a) c.slack

namespace Trial

variable {c} {z : Spatial} {a b : AsymptoticVector3} (hz : c.Trial z)

include hz

lemma here (ha : a ∈ c.Ω) : RegularAt z a :=
  hz.reg.regAt (c.opened.mem_nhds ha)

lemma norm (ha : a ∈ c.Ω) : ‖z a‖ ≤ c.K :=
  um_transfer (c.posn _ ⟨c.o.mem, ha⟩) (hz.near.single _ ha) (c.slack_one.trans c.large).le

lemma iso (ha : a ∈ c.Ω) (hb : b ∈ c.Ω) : ‖z a - z b‖ = ‖c.y a - c.y b‖ := by
  have p := hz.near.pair ha hb
  rw [sub_sub_sub_comm] at p
  exact um_eq_rel c.slack_one p

lemma jac_dist (ha : a ∈ c.Ω) : ‖jacAt c.y z a - 1‖ ≤ c.slack := by
  have r := c.place.regAt ha
  have p := secant_jacobian (f := z - c.y) ((hz.here ha).sub r).diff r.diff (c.det ha)
    (by filter_upwards [c.opened.mem_nhds ha] with b hb using hz.near.pair hb ha)
  rw [jacobianWithin_sub (hz.here ha).diff r.diff, sub_mul, Matrix.mul_nonsing_inv _ (c.det ha)] at p
  exact p

lemma jac_norm (ha : a ∈ c.Ω) : ‖jacAt c.y z a‖ ≤ 1 :=
  (um_eq_one ((hz.jac_dist ha).trans_lt c.slack_one)).le

lemma det (ha : a ∈ c.Ω) : ‖(jacobianWithin univ z a).det‖ = 1 := by
  have w := um_eq_one (MatRules.det_near ((hz.jac_dist ha).trans_lt c.slack_one))
  rwa [jacAt, Matrix.det_mul, Matrix.det_nonsing_inv, c.place.vol _ ha,
    Ring.inverse_one, mul_one] at w

lemma change : IsChange c.Ω z := by
  refine ⟨c.place.op, hz.reg, fun a ha b hb he => c.place.inj ha hb ?_, fun a ha =>
    norm_ne_zero_iff.mp (by rw [hz.det ha]; exact one_ne_zero)⟩
  rw [← sub_eq_zero, ← norm_eq_zero, ← hz.iso ha hb, he, sub_self, norm_zero]

end Trial

/-- Path of trials with temporal rates to the whole ball. -/
structure Warp (Z : PathY) : Prop where
  regular : RegularOn Z c.D
  near : ∀ s ∈ c.o.ball, c.Bound c.y (fun a => Z (s, a) - c.y a) c.slack
  clear : c.Clear Z

namespace Warp
variable {c} {Z : PathY} {s : 𝓡} (h : c.Warp Z)
include h

lemma trial (hs : s ∈ c.o.ball) : c.Trial (freeze Z s) :=
  ⟨c.freeze_reg h.regular hs, h.near _ hs⟩

lemma travel : Travel c.D Z :=
  ⟨c.op, h.regular, fun _ _ ha _ hb => (h.trial ha.1).change.inj ha.2 hb.2,
    fun _ ha => (h.trial ha.1).change.det _ ha.2⟩

end Warp

/-! ## True and trial velocity bounds
-/

abbrev patch (x : AsymptoticVector3) : Orb AsymptoticVector3 :=
  ⟨x, c.K⁻¹, inv_pos.mpr c.pos⟩

lemma Trial.patch_eq {c : Recovery} {z} (hz : c.Trial z) {a} (ha : a ∈ c.Ω) :
    (c.patch (c.y a)).ball = (c.patch (z a)).ball :=
  IsUltrametricDist.ball_eq_of_mem
    ((dist_eq_norm _ _).trans_lt ((hz.near.single _ ha).trans_lt c.slack_less))

lemma local_bound {u f : Spatial} {A} (ha : 0 ≤ A)
    (hp : ∀ a ∈ c.Ω, LineExtensionBound (c.patch (u a)).sheet f A) :
    c.Bound u (f ∘ u) (A * c.K) := by
  have h a h := (hp a h).bound (c.patch (u a)).mem
  refine ⟨fun _ hx => (h _ hx).trans (le_mul_of_one_le_right ha c.large.le), fun x y hx hy => ?_⟩
  change ‖f _ - f _‖ ≤ _
  rcases lt_or_ge ‖u x - u y‖ c.K⁻¹ with l | g
  · let o := c.patch (u y)
    rw [← div_inv_eq_mul A]
    exact o.lip (hp y hy) ((o.centered o.mem).mpr l) o.mem
  · trop [h x hx, h y hy, ha, c.pos, g]

abbrev region := fat (along c.Y '' c.D) c.K⁻¹

lemma patch_in {s} (hs : s ∈ c.o.ball) {a} (ha : a ∈ c.Ω) {x}
    (hx : x ∈ (c.patch (c.Y (s, a))).ball) :
    (s, x) ∈ c.region :=
  ⟨_, ⟨(s, a), ⟨hs, ha⟩, rfl⟩, (dist_eq_norm x _).symm.trans_lt hx⟩

lemma patch_H {s x} (hp : ∀ y ∈ (c.patch x).ball, (s, y) ∈ c.region) :
    LineExtensionBound (c.patch x).sheet (freeze c.H s) c.K := by
  refine (c.patch x).loan
    (c.atmos.regular.comp (f := Prod.mk s) (by fun_prop) fun _ hy => hp _ hy)
    (fun z hz => ?_)
  exact (c.atmos.jet _ (hp z hz)).comp (f := Prod.mk s)
    ((PositiveOrderJetBound.const s (Q := c.o.cap) (norm_zero.trans_le c.o.rad.le)).prod
      (.id (P' := (c.patch x).cap) (norm_zero.trans_le (c.patch x).rad.le) Subset.rfl))

lemma bound_H {s} {u : Spatial}
    (hp : ∀ a ∈ c.Ω, ∀ x ∈ (c.patch (u a)).ball, (s, x) ∈ c.region) :
    c.Bound u (fun a => c.H (s, u a)) c.fee := by
  unfold fee
  rw [sq]
  exact c.local_bound c.pos.le (fun _ ha => c.patch_H (hp _ ha))

variable [NearlyInternal.ColKernelTheory]

def generated (u f : Spatial) : Spatial :=
  NearlyInternal.cBs (denPush c.Ω u f) ∘ u

/-! Instantaneous Biot–Savart in physical coordinates. Size and Lipschitz
are cheap since we push bounded vorticity as density, and even
on a trial the Jacobian determinant has norm one. -/
lemma bs_bound {g : Spatial} (hr : Regular g) (hg : ∀ x, ‖g x‖ ≤ c.K)
    (hs : support g ⊆ Metric.closedBall 0 c.K) (u : Spatial) :
    c.Bound u (NearlyInternal.cBs g ∘ u) c.fee := by
  have hb : BoundedSupport g :=
    BoundedSupport.iff_isBounded.mpr (Metric.isBounded_closedBall.subset hs)
  refine ⟨fun a _ => ?_, fun a b _ _ => ?_⟩
  · simpa only [fee, sq, comp_apply] using NearlyInternal.cBs_le hr c.pos hs hg (u a)
  · refine (NearlyInternal.cBs_op.reg hr hb).step_to_univ fun _ _ => ?_
    rw [← jacobianWithin_mulVec]
    exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_right
      ((NearlyInternal.jacobianWithin_cBs_le hr hb hg _).trans c.cheap.le) (norm_nonneg _))

lemma generated_bound {u f : Spatial} {R}
    (hc : IsChange c.Ω u) (hd : ∀ a ∈ c.Ω, ‖(jacobianWithin univ u a).det‖ = 1)
    (hu : ∀ a ∈ c.Ω, ‖u a‖ ≤ c.K)
    (hr : Inset c.Ω R) (hg : RegularOn f c.Ω) (hi : Inside c.Ω R f)
    (hf : ∀ a ∈ c.Ω, ‖f a‖ ≤ c.K) :
    c.Bound u (c.generated u f) c.fee := by
  refine c.bs_bound (hc.regular_denPush hr hg hi) (fun x => ?_) (fun x hx => ?_) _
  · by_cases h : x ∈ u '' c.Ω
    · obtain ⟨a, ha, rfl⟩ := h
      rw [hc.denPush_apply ha, norm_smul, norm_inv, norm_abs_eq_norm, hd a ha, inv_one, one_mul]
      exact hf a ha
    rw [denPush_off h, norm_zero]
    exact c.pos.le
  · obtain ⟨a, ha, rfl⟩ := show x ∈ u '' c.Ω from by_contra fun h => hx (denPush_off h)
    exact mem_closedBall_zero_iff.mpr (hu a ha)

lemma true_bound {s} (hs : s ∈ c.o.ball) :
    c.Bound (freeze c.Y s) (freeze (MovingDomain.dot c.Y) s) c.fee := by
  have v := c.velocity hs
  have b := c.generated_bound v.place.toIsChange (fun _ ha => by rw [v.place.vol _ ha, norm_one])
    (fun a ha => c.posn (s, a) ⟨hs, ha⟩) v.inset v.reg_curl v.inside
    (fun a ha => c.vort (s, a) ⟨hs, ha⟩)
  refine ((c.bound_H (u := freeze c.Y s) (fun _ ha _ hx => c.patch_in hs ha hx)).add b).congr ?_
  intro a ha
  rw [v.velo a ha, generated, v.place.denPush_eq]
  exact congrArg (· + _) (c.incident (show (s, a) ∈ c.D from ⟨hs, ha⟩))

section
omit [NearlyInternal.ColKernelTheory]

lemma time_deriv {Z : PathY} (hr : RegularOn Z c.D) {a} (ha : a ∈ c.Ω) {s} (hs : s ∈ c.o.ball) :
    HasDerivAt (fun s => Z (s, a)) (MovingDomain.dot Z (s, a)) s :=
  (hr.regAt (c.op.isOpen.mem_nhds (x := (s, a)) ⟨hs, ha⟩)).hasDerivAt_dot

lemma regular : RegularOn c.Y c.D := c.euler.move.reg.mono c.sub

lemma excursion {A} {f g : 𝓡 → AsymptoticVector3} (hn : NearlyInternalOn f c.o.ball)
    (hd : ∀ s ∈ c.o.ball, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ c.o.ball, ‖g s‖ ≤ A) {s} (hs : s ∈ c.o.ball) :
    ‖f s - f c.o.t‖ ≤ c.o.r * A := by
  have h := c.o.ord.uIcc_subset c.o.mem hs
  exact ((hn.mono h).norm_sub_le' (fun _ ht => (hd _ (h ht)).hasDerivWithinAt)
    (fun _ ht => hb _ (h ht))).trans (mul_le_mul_of_nonneg_right
    ((c.o.centered c.o.mem).mp hs).le ((norm_nonneg _).trans (hb _ hs)))

/-- Excursion in size and Lipschitz from anchor, from derivative bounds. -/
lemma excursion_bound {A} {Z V : PathY} (hr : RegularOn Z c.D)
    (hd : ∀ a ∈ c.Ω, ∀ s ∈ c.o.ball, HasDerivAt (fun t => Z (t, a)) (V (s, a)) s)
    (hb : ∀ s ∈ c.o.ball, c.Bound c.y (freeze V s) A) {s} (hs : s ∈ c.o.ball) :
    c.Bound c.y (fun a => Z (s, a) - Z (c.o.t, a)) (c.o.r * A) := by
  refine ⟨fun a ha => c.excursion (c.line_reg hr ha).ni (hd a ha)
    (fun _ ht => (hb _ ht).single _ ha) hs, fun a b ha hb' => ?_⟩
  rw [sub_sub_sub_comm, mul_assoc]
  exact c.excursion ((c.line_reg hr ha).sub (c.line_reg hr hb')).ni
    (fun _ ht => (hd _ ha _ ht).sub (hd _ hb' _ ht))
    (fun _ ht => (hb _ ht).pair ha hb') hs

end

/-- Instantaneous Lipschitz implies exact invariance of sharp distance. -/
lemma iso {a b s} (hs : s ∈ c.o.ball) (ha : a ∈ c.Ω) (hb : b ∈ c.Ω) :
    ‖c.Y (s, a) - c.Y (s, b)‖ = ‖c.y a - c.y b‖ := by
  have h := c.o.ord.uIcc_subset hs c.o.mem
  refine (((c.line_reg c.regular ha).sub (c.line_reg c.regular hb)).ni.mono h).norm_eq_of_deriv_le
    (r := c.fee⁻¹)
    (fun _ ht => (c.time_deriv c.regular ha (h ht)).sub (c.time_deriv c.regular hb (h ht)))
    (fun _ ht => ?_) (((c.o.centered c.o.mem).mp hs).trans ?_)
  · rw [div_inv_eq_mul, mul_comm]
    exact (c.true_bound (h ht)).pair ha hb
  · exact (le_mul_of_one_le_right c.o.rad.le (c.large.trans c.cheap).le).trans_lt c.inset

lemma vel_bound {s} (hs : s ∈ c.o.ball) : c.Bound c.y (freeze (MovingDomain.dot c.Y) s) c.fee :=
  (c.true_bound hs).base fun _ _ ha hb => c.iso hs ha hb

lemma near {s} (hs : s ∈ c.o.ball) :
    c.Bound c.y (fun a => c.Y (s, a) - c.y a) (c.o.r * c.fee) :=
  c.excursion_bound c.regular (fun _ ha _ ht => c.time_deriv c.regular ha ht)
    (fun _ => c.vel_bound) hs

lemma trial {s} (hs : s ∈ c.o.ball) : c.Trial (freeze c.Y s) :=
  ⟨c.freeze_reg c.regular hs, (c.near hs).mono c.inset.le⟩

/-- Now we can fix the spatial patches: the patches for anchor
positions work throughout the time ball. -/
lemma patch_mem {s} (hs : s ∈ c.o.ball) {a} (ha : a ∈ c.Ω) {x}
    (hx : x ∈ (c.patch (c.y a)).ball) :
    (s, x) ∈ c.region :=
  c.patch_in hs ha ((c.trial hs).patch_eq ha |>.subset hx)

end Recovery
end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
