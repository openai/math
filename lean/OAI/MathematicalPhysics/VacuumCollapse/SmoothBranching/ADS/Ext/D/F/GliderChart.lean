module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderStation

/-!
# Glider slabs and geometry of station charts

* Comparison of steps, also for the ray test regions.
* Jacobians and the background metric relation.
* Translation properties.
* Jacobian determinant, including the orientation at halo core.
* Reference glider covector in the pocket.
* Momentum of the station song and direction comparison.
* Echoes of phase increments, and conclusion of the Geometry package.

Most estimates use the geometry fee (or a modest enlargement comparable
to the aperture fee). Slab comparison and the direction estimate also
involve smaller lengths, down to the Penrose length times the inverse
halo radius.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice XPay ZoomCalc.ZMove

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "ε" => geo k.c.y
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

local notation "fee" => k.c.annFee
local notation "half" => k.c.glowWidth
local notation "r" => k.c.haloRate

include h

lemma ann : ExactPrice fee k.c.b.a := RoadRates.exact_price h.regular.a.pos.ne'

lemma fee_lo : -ε ≤ fee := h.ann.price_iff.mp h.regular.a.val

lemma fee_hi : fee ≤ ε := h.ann.low_iff.mp (low_pos h.regular.a)

lemma fee_bounds : -ε ≤ fee ∧ fee ≤ ε := ⟨h.fee_lo, h.fee_hi⟩

lemma half_scale : ExactPrice half (k.c.b.a * α) := by
  rw [Chance.glowWidth, mul_comm (0.5 : ℝ), add_comm]
  exact h.ann.mul (ExactPrice.mon _)

section
omit h [Request] [Design] [Forecast]
variable {x : K} {w : ℝ}
lemma scale_div_iff (e : ExactPrice w x) (p : ℝ) (y : K) :
    Price p (y / x) ↔ Price (p + w) y := by
  rw [← inv_mul_eq_div, scale_iff e.inv, sub_neg_eq_add]

lemma high_div_iff (e : ExactPrice w x) (p : ℝ) (y : K) :
    High p (y / x) ↔ High (p + w) y := by
  constructor
  · rintro ⟨q, lt, g⟩
    exact ⟨_, add_lt_add_left lt w, (scale_div_iff e q y).mp g⟩
  · rintro ⟨q, lt, g⟩
    refine ⟨q - w, lt_sub_iff_add_lt.mpr lt, (scale_div_iff e _ y).mpr ?_⟩
    rwa [sub_add_cancel]
end

lemma halo_iff (x : K) : k.c.Halo (k.xSlot i) x ↔ Price (-r) (k.across i x) := by
  rw [Kiosk.across, scale_div_iff h.half_scale, Chance.glowWidth,
    ← add_assoc, ← sub_eq_neg_add]
  rfl

lemma step_iff (x y : K) (P) :
    High P (k.across i y - k.across i x) ↔ High (half + P) (y - x) := by
  rw [Kiosk.across, Kiosk.across, ← sub_div, sub_sub_sub_cancel_right,
    high_div_iff h.half_scale, add_comm]

lemma across_near {x : K} (m : Price (-(ω * 0.105)) (k.across i x)) :
    Price (ω * 0.275) x := by
  rw [Kiosk.across, scale_div_iff h.half_scale] at m
  have p : ω * 0.275 ≤ -(ω * 0.105) + half := by xpay budget [h.fee_bounds]
  simpa only [sub_add_cancel] using (m.mono p).add (h.slot i).price

/-! ## Step comparison -/

variable [ArcTheory] [PlaneTheory] {u v X Y : K4} {P H R : ℝ}

lemma ξ_step {s t : K} (g : High R (t - s)) (lo : 2 * γ ≤ R) :
    High R ((k.base i).ξ t - (k.base i).ξ s) := by
  obtain ⟨_, lt, g⟩ := g
  exact ⟨_, lt, h.ξ_lip i g (lo.trans lt.le)⟩

/-- At across-distance costing `-H`, step costs `P` (across)
and `R` (circuit). -/
structure StepRates (k : Kiosk) (P H R : ℝ) : Prop where
  lo : 2 * k.c.dfee ≤ R
  hi : R ≤ k.c.ω * 0.21
  radial : P ≤ k.c.ω * 0.11
  bound : -(k.c.ω * 0.105) ≤ -H
  cross : P ≤ -H + R
  stay : -H ≤ P

lemma step_comparison (e : StepRates k P H R)
    (a : Price (-H) (k.across i (u 2))) (b : Price (-H) (k.across i (v 2))) :
    High (half + P) (v 2 - u 2) ∧ High (R + fee) (v 3 - u 3) ↔
      High P (k.see i v 2 - k.see i u 2) ∧ High R (k.see i v 3 - k.see i u 3) := by
  have au := a.mono e.bound
  have bv := b.mono e.bound
  rw [← h.step_iff i, ← high_div_iff h.ann, sub_div]
  have g := ((h.see_angle i (h.zone_of i bv) bv).sub
    (h.see_angle i (h.zone_of i au) au)).high (e.hi.trans_lt (by xpay budget []))
  rw [sub_sub_sub_comm] at g
  have c : High R (k.see i v 3 - k.see i u 3) ↔ High R (v 3 / k.c.b.a - u 3 / k.c.b.a) := by
    constructor
    · intro m; simpa only [sub_add_cancel] using g.add m
    · intro m; simpa only [sub_sub_cancel] using m.sub g
  rw [c]
  apply and_congr_left
  intro cs
  have d := ((h.see_expansion i bv).sub (h.see_expansion i au)).high
    (e.radial.trans_lt (by xpay budget []))
  have xi := (h.bounds i).ξ_unit (u 3 / k.c.b.a)
  have m : High P ((k.see i v 2 - k.see i u 2) +
      (k.across i (v 2) - k.across i (u 2)) * (k.base i).ξ (u 3 / k.c.b.a)) :=
    (congrArg (High P) (by ring)).mp (d.sub ((b.mul_high (h.ξ_step i cs e.lo)).mono e.cross))
  constructor
  · intro t
    simpa only [add_sub_cancel_right] using m.sub ((t.mul_price xi.price).mono (add_zero _).ge)
  · intro t
    have n := (m.sub t).mul_price xi.inv.price
    rwa [add_zero, add_sub_cancel_left, mul_inv_cancel_right₀ xi.ne] at n

lemma see_step (e : StepRates k P H R) (a : Price (-H) (k.across i (u 2)))
    (x : High (half + P) (v 2 - u 2)) (s : High (R + fee) (v 3 - u 3)) :
    High P (k.see i v 2 - k.see i u 2) ∧ High R (k.see i v 3 - k.see i u 3) := by
  have d := (((h.step_iff i _ _ _).mpr x).price.mono e.stay).add a
  rw [sub_add_cancel] at d
  exact (h.step_comparison i e a d).mp ⟨x, s⟩

lemma read_step (e : StepRates k P H R) (a : Price (-H) (X 2))
    (x : High P (Y 2 - X 2)) (s : High R (Y 3 - X 3)) :
    High (half + P) (k.read i Y 2 - k.read i X 2) ∧
      High (R + fee) (k.read i Y 3 - k.read i X 3) := by
  have d := (x.price.mono e.stay).add a
  rw [sub_add_cancel] at d
  have m := shaft_of (a.mono e.bound)
  have n := shaft_of (d.mono e.bound)
  apply (h.step_comparison i e ((h.read_cost i m _).mpr a) ((h.read_cost i n _).mpr d)).mpr
  rw [h.see_read i m, h.see_read i n]
  exact ⟨x, s⟩

omit h [ArcTheory] [PlaneTheory] in
lemma step_regular : StepRates k r r (2 * r) := by constructor <;> xpay budget []

omit h [ArcTheory] [PlaneTheory] in
lemma step_glow : StepRates k 0 0 (2 * r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [neg_zero]⟩ <;> xpay budget []

/-! ## Ray probe -/

local notation "Test" => J.Ray.Emission.Test

omit h [ArcTheory] [PlaneTheory] in
lemma region {z : Test} (m : z ∈ k.emission.region) :
    Price (-(ω * 0.1001)) (z.1 2) :=
  m.1.mono (by
    change _ ≤ ω * (-0.1 - 0.95 * (1 / 10^7))
    xpay budget [])

omit h [ArcTheory] [PlaneTheory] in
lemma ride_eq : k.ride i = k.c.b.moving (k.locus i) := by
  apply funext; intro z
  apply funext
  apply byFour <;> simp only [ride, Spine.moving, Spine.dirY, Spine.dirU, Spine.drift,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, getFour] <;>
    simp [mul_comm] <;> rfl

lemma window_step {z w : Test} (m : z ∈ k.emission.region) (d : w ∈ k.emission.window z) :
    High (ω * 0.2003) (k.read i w.1 - k.read i z.1) ∧
      High (ω * 0.6001) (k.read i w.1 2 - k.read i z.1 2) := by
  have x0 : High (ω * 0.0001) _ := d.1 0
  have x1 : High (ω * 0.0001) _ := d.1 1
  have x2 : High (ω * 0.1002) _ := d.1 2
  have x3 : High (ω * 0.2004) _ := d.1 3
  have g : Price (ω * 0.2004) (dil α w.1 - dil α z.1) := by
    apply byFour <;> simp only [Pi.sub_apply, dil, dilWeight, getFour, ← mul_sub]
    · exact ((Price.mon _).mul x0.price).mono (by xpay budget [])
    · rw [α_sq]
      exact ((Price.mon _).mul x1.price).mono (by xpay budget [])
    · exact ((Price.mon _).mul x2.price).mono (by xpay budget [])
    · rw [one_mul]; exact x3.price
  have a := region m
  have n : z.1 ∈ k.shaft := shaft_of (a.mono (by xpay budget []))
  refine ⟨((h.outward_reg i).price_diff n g (by xpay budget [])).high
    (by xpay budget []), ?_⟩
  exact (h.read_step i (by constructor <;> xpay budget []) a x2 x3).1.mono
    (by xpay budget [h.fee_bounds])

omit h [ArcTheory] [PlaneTheory] in
lemma observer (f : Gateway) (i : f.Stop) (z : Test) :
    LensTest.observer f i z = f.read i z.1 := by
  rw [Kiosk.read, outward, ride_eq]
  rfl

end Glider.Planted

namespace Glider

/-- Hypotheses at a gateway associated with a folio. -/
structure Lit (f : Gateway) (o : Folio f.toKiosk) : Prop extends Planted f.toKiosk where
  vivid : o.Vivid
  lit : f.g = o.needles

namespace Lit
variable {f : Gateway} {o : Folio f.toKiosk} (h : Lit f o)
open Planted
include h

lemma joined (j) : f.Joined j.1 (o.lab j) ((f.g j).tone, (f.g j).freq) := by
  rw [h.lit]
  exact (h.vivid.linked j).1

lemma charge (j) : f.charge j = (o.lab j).q := by
  rw [Label.q, show (o.lab j).1 = _ from h.joined j]
  rfl

lemma phase (j) (u : K4) (m : Price f.c.dfee (u 2)) :
    (f.g j).phase f.c 0 u = f.song j.1 (o.lab j) u := by
  rw [h.lit]
  exact h.phase_song h.vivid _ _ m

lemma tested [ArcTheory] [PlaneTheory] : LensTest.Tested f := by
  have depth {z} (m : z ∈ f.emission.region) : Price (-(f.c.ω * 0.105)) (z.1 2) :=
    (region m).mono (by xpay f.c.y.pos [])
  refine ⟨fun j => ?_, fun i x m p => ?_, fun i x y m d => ?_⟩
  · have t := h.vivid.trial j
    refine ⟨_, _, t.ground.transverse, t.key, fun x m => ?_⟩
    have n : x.1 ∈ f.shaft := shaft_of (depth m)
    have a := h.across_near j.1 ((h.read_cost j.1 n _).mpr (depth m))
    rw [observer, h.charge, h.phase j _ (a.mono (by xpay f.c.y.pos [])),
      Kiosk.song, h.see_read _ n]
    rfl
  · rw [observer]
    exact h.read_cost _ (shaft_of (depth m)) p
  · rw [observer, observer]
    exact h.window_step i m d

end Lit
end Glider

/-- Pocket temporal factor. -/
def Chance.clockT (c : Chance) : K := c.b.pocketUnit * c.b.red

/-- Pocket axial factor. -/
def Chance.clockZ (c : Chance) : K := c.b.pocketUnit / 3

/-! ## Jacobians -/
local notation "jac" => T.Glide.jac
local notation "pb" => T.Glide.pull

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

section
omit [Request] [Design] [Forecast]
variable {f g : K4 → K4} {x : K4}
open Filter

lemma ext_jac {A B : KMat 4 4} (e : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have t := e (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at t
  exact congrFun t i

lemma jac_congr (e : f =ᶠ[nhdsZ x] g) : jac f x = jac g x := by
  ext i j
  exact difZ_congr (e.mono (fun _ h => congrFun h i)) _

variable [ArcTheory]

lemma expand {f : K4 → K} (hf : HolAt f x) (v : K4) :
    difZ f x v = (fun j => difZ f x (Pi.single j 1)) ⬝ᵥ v := by
  have t : ∑ j, v j • (Pi.single j 1 : K4) = v := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← t]
  rw [hf.difZ_dir_sum, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf.difZ_dir_smul, smul_eq_mul, mul_comm]

lemma jac_vec (hf : HolAt f x) (v : K4) : jac f x *ᵥ v = difZ f x v := by
  ext i
  rw [← hf.difZ_apply, expand (hf.apply i)]
  rfl

lemma jac_comp (hg : HolAt g (f x)) (hf : HolAt f x) :
    jac (g ∘ f) x = jac g (f x) * jac f x := by
  apply ext_jac
  intro v
  rw [← Matrix.mulVec_mulVec, jac_vec hf, jac_vec hg]
  exact (jac_vec (hg.comp hf) v).trans (hg.difZ_comp hf v)

lemma pull_comp (hg : HolAt g (f x)) (hf : HolAt f x) (m : K4 → KMat 4 4) :
    pb (pb m g) f x = pb m (g ∘ f) x := by
  unfold T.Glide.pull
  rw [jac_comp hg hf, Matrix.transpose_mul]
  simp only [mul_assoc, Function.comp_apply]

lemma left_jac (hg : HolAt g (f x)) (hf : HolAt f x)
    (e : ∀ᶠ y in nhdsZ x, g (f y) = y) :
    jac g (f x) * jac f x = 1 := by
  rw [← jac_comp hg hf, jac_congr (f := g ∘ f) (g := fun y => y) e]
  apply ext_jac
  intro v
  rw [jac_vec HolAt.id, difZ_id, Matrix.one_mulVec]

lemma column_step (hf : HolAt f x) {v w : K4}
    (g : ∀ s : K, f (x + s • v) = f x + s • w) : jac f x *ᵥ v = w := by
  let t := fun (s : K) => x + s • v
  have p : t 0 = x := by simp [t]
  have a : HolAt f (t 0) := p.symm ▸ hf
  have b := HolAt.id (x := (0 : K))
  have c := a.difZ_comp ((HolAt.const _).add (b.smul (HolAt.const v))) 1
  rw [funext g] at c
  simp only [t, (HolAt.const _).difZ_add (b.smul (HolAt.const _)), b.difZ_smul (HolAt.const _),
    difZ_const, difZ_id, smul_zero, zero_add, add_zero, one_smul, zero_smul] at c
  exact (jac_vec hf v).trans c.symm

omit [ArcTheory] in
lemma dil_at (d : K) (u : K4) : HolAt (dil d) u :=
  ⟨0, (hol_dil d).mono (Set.subset_univ _)⟩

lemma dil_jac (d : K) (u : K4) : jac (dil d) u = Matrix.diagonal (dilWeight d) := by
  apply ext_jac
  intro v
  apply column_step (dil_at d u)
  intro s
  ext i
  simp only [dil, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
  ring

omit [ArcTheory] in
lemma lift_jac [TransferTheory] [FilterTheory] {A B : Type} [Reps A B]
    {f : A → K4 → K4} {U} {p} (g : LiftsOn (Function.uncurry f) (Set.univ ×ˢ U))
    (d : ∀ x ∈ U, disc p x ⊆ U) (m : ∀ a x, x ∈ U → Hol (f a) (disc p x)) :
    LiftsOn (fun z : A × K4 => jac (f z.1) z.2) (Set.univ ×ˢ U) := by
  apply LiftsOn.matrix
  intro i j
  exact LiftsOn.difZ_family
    ((g.apply i).comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ e => ⟨trivial, d _ e.1.2 e.2⟩))
    (fun _ e => (m _ _ e.2).apply i) LiftsOn.id.snd (LiftsOn.const (Pi.single j 1))

end

open Filter

variable [ArcTheory] {u v X : K4}

include h

lemma see_at (m : u ∈ k.zone) : HolAt (k.see i) u := ⟨_, h.hol_see i m⟩

lemma inward_jac (m : u ∈ k.zone) :
    jac (k.outward i) (k.inward i u) * jac (k.inward i) u = 1 :=
  left_jac ((h.outward_reg i).atZ (h.inward_mem i m)) ((h.inward_reg i).atZ m)
    (mem_of_superset (disc_mem_nhdsZ _) (fun _ d => h.out_in i (h.disc_zone m d)))

lemma see_left (m : u ∈ k.zone) :
    jac (k.read i) (k.see i u) * jac (k.see i) u = 1 :=
  left_jac ((h.read_reg i).atZ (h.see_mem i m)) (h.see_at i m)
    (mem_of_superset (disc_mem_nhdsZ _) (fun _ d => h.read_see i (h.disc_zone m d)))

lemma see_jac (m : u ∈ k.zone) :
    jac (k.see i) u = Matrix.diagonal (dilWeight α⁻¹) * jac (k.inward i) u := by
  rw [← dil_jac _ (k.inward i u)]
  exact jac_comp (dil_at _ _) ((h.inward_reg i).atZ m)

lemma pocket_at (u) : HolAt k.c.b.pocket u :=
  (h.pocket_reg Set.univ).atZ trivial

lemma pocket_jac (u) : jac k.c.b.pocket u = Matrix.diagonal
    ![k.c.clockT, k.c.clockZ, k.c.b.a⁻¹, k.c.b.a⁻¹] := by
  apply ext_jac
  intro v
  apply column_step (h.pocket_at _)
  intro s
  apply funext
  apply byFour <;> simp only [Ann.pocket, Ann.atDepth, Matrix.mulVec_diagonal,
    Chance.clockT, Chance.clockZ, getFour, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

lemma pocket_det (u) : (jac k.c.b.pocket u).det ≠ 0 := by
  have t := left_jac ((h.unpocket_reg Set.univ).atZ trivial) (h.pocket_at u)
    (Eventually.of_forall h.rg.unpocket_pocket)
  have d := congrArg Matrix.det t
  rw [Matrix.det_mul, Matrix.det_one] at d
  exact right_ne_zero_of_mul_eq_one d

omit [ArcTheory] in
lemma zone_near (m : u ∈ k.zone) : k.c.b.Near (k.c.b.pocket u 2) := by
  have n := h.regular.quiet_small
  change |k.c.b.pdag + u 2 / k.c.b.a - k.c.b.p₀| < _
  rw [add_sub_right_comm]
  exact (abs_add_le ..).trans_lt
    ((add_lt_add_of_le_of_lt h.regular.pdag (tiny m h.regular.quiet)).trans
      (by linarith only [n, h.regular.quiet.pos]))

omit [ArcTheory] in
lemma zone_band (m : u ∈ k.zone) : k.c.b.pocket u ∈ k.c.b.band :=
  h.rg.near_wide (h.zone_near m)

lemma tangent_vec (m : u ∈ k.zone) :
    jac k.c.b.pocket u *ᵥ k.c.tangent u = k.c.b.vel (k.c.b.pocket u) := by
  rw [h.pocket_jac]
  apply funext
  apply byFour <;> simp only [Matrix.mulVec_diagonal, getFour, Chance.clockT, Chance.clockZ,
    Chance.tangent, h.rg.vel_p (h.zone_band m), h.rg.vel_s (h.zone_band m)]
  · field_simp [h.red.ne_zero, h.unit.pos.ne']
  · field_simp [h.unit.pos.ne']
  · exact mul_zero _
  · exact inv_mul_cancel₀ h.ann.ne_zero

omit [ArcTheory] in
lemma move_eq : k.c.b.moveChart (k.locus i) = k.c.b.pocket ∘ k.outward i := by
  funext v
  rw [Function.comp_apply, outward, h.rg.pocket_unpocket, ride_eq]
  rfl

omit [ArcTheory] in
lemma move_in (m : u ∈ k.zone) :
    k.c.b.moveChart (k.locus i) (k.inward i u) = k.c.b.pocket u := by
  rw [h.move_eq, Function.comp_apply, h.out_in i m]

lemma move_at (m : v ∈ k.tube) : HolAt (k.c.b.moveChart (k.locus i)) v := by
  rw [h.move_eq]
  exact (h.pocket_at _).comp ((h.outward_reg i).atZ m)

lemma move_chain (m : u ∈ k.zone) :
    jac (k.c.b.moveChart (k.locus i)) (k.inward i u) * jac (k.inward i) u =
      jac k.c.b.pocket u := by
  rw [← jac_comp (h.move_at i (h.inward_mem i m)) ((h.inward_reg i).atZ m)]
  exact jac_congr (mem_of_superset (disc_mem_nhdsZ _) (fun _ d => h.move_in i (h.disc_zone m d)))

lemma speed_vec (m : u ∈ k.zone) :
    jac (k.inward i) u *ᵥ k.c.tangent u = k.c.b.vMoving (k.locus i) (k.inward i u) := by
  have d := h.pocket_det u
  rw [← h.move_chain i m, Matrix.det_mul] at d
  rw [Spine.vMoving, h.move_in i m, ← h.tangent_vec m, ← h.move_chain i m,
    Matrix.mulVec_mulVec, ← mul_assoc,
    Matrix.nonsing_inv_mul _ (left_ne_zero_of_mul d).isUnit, one_mul]

lemma move_metric (m : v ∈ k.tube) :
    k.c.b.gMoving (k.locus i) v = pb k.c.b.g (k.c.b.moveChart (k.locus i)) v := by
  unfold Spine.gMoving Spine.gGauss Spine.moveChart
  rw [← ride_eq]
  exact pull_comp ((h.gauss_reg i).atZ m) ((h.ride_reg i _).atZ m) _

lemma metric (m : u ∈ k.zone) :
    k.c.b.gPocket u = k.c.b.a ^ 2 • pb (k.c.b.gMoving (k.locus i)) (k.inward i) u := by
  rw [Ann.gPocket]
  unfold T.Glide.pull
  rw [h.move_metric i (h.inward_mem i m), ← h.move_chain i m, T.Glide.pull, h.move_in i m]
  simp only [Matrix.transpose_mul, mul_assoc]

lemma apex_eq (m : u ∈ k.zone) :
    k.c.apex u = (jac (k.inward i) u)ᵀ *ᵥ k.c.b.gMoving (k.locus i) (k.inward i u)
      *ᵥ k.c.b.vMoving (k.locus i) (k.inward i u) := by
  rw [Chance.apex, h.metric i m, Matrix.smul_mulVec,
    inv_smul_smul₀ (pow_ne_zero _ h.ann.ne_zero), ← h.speed_vec i m,
    T.Glide.pull, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
section
variable [TransferTheory] [FilterTheory]

lemma lift_inward_jac :
    LiftsOn (fun z : k.Stop × K4 => jac (k.inward z.1) z.2) (Set.univ ×ˢ k.zone) :=
  lift_jac h.lift_inward (fun _ m =>
    (disc_anti (by xpay budget [])).trans (h.disc_zone m))
    (fun i => (h.inward_reg i).hol)

lemma lift_see_jac :
    LiftsOn (fun z : k.Stop × K4 => jac (k.see z.1) z.2) (Set.univ ×ˢ k.zone) :=
  lift_jac h.lift_see (fun _ m =>
    (disc_anti (by xpay budget [])).trans (h.disc_zone m)) (fun i _ => h.hol_see i)

lemma lift_read_jac :
    LiftsOn (fun z : k.Stop × K4 => jac (k.read z.1) z.2) (Set.univ ×ˢ k.shaft) :=
  lift_jac h.lift_read (fun _ m =>
    (disc_anti (by xpay budget [])).trans (disc_shaft m)) (fun i => (h.read_reg i).hol)
end

end Glider.Planted

/-! ## Station translations -/

namespace Glider

/-- Equivalent Penrose points for stationary envelopes. -/
def Orbit (x y : K4) : Prop := y 2 = x 2 ∧ Turn (y 3 - x 3)

/-- Equivalent pocket points. -/
def Same (k : Kiosk) (x y : K4) : Prop := y 2 = x 2 ∧ k.c.DeckY (y 3 - x 3)

end Glider

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

variable {x y u v X Y : K4}

lemma same_mem (e : Same k u v) (m : u ∈ k.zone) : v ∈ k.zone := by
  show Price _ (v 2 / _)
  rw [e.1]
  exact m

omit [Request] [Design] [Forecast] in
lemma turn_zero : Turn 0 := by rw [Turn, zero_div]; exact .zero

lemma orbit_mem (e : Orbit X Y) (m : X ∈ k.shaft) : Y ∈ k.shaft := by
  show Price _ (α * Y 2)
  rw [e.1]
  exact m

lemma pocket_shift (u d : K4) (m : d 2 = 0) :
    k.c.b.pocket (u + d) = k.c.b.pocket u +
      ![k.c.clockT * d 0, k.c.clockZ * d 1, 0, d 3 / k.c.b.a] := by
  apply funext
  apply byFour <;> simp only [Ann.pocket, Pi.add_apply, Chance.clockT, Chance.clockZ, getFour,
    m, add_zero] <;> ring

include h

lemma deckY (d : K) : k.c.DeckY d ↔ Turn (d / k.c.b.a) := by
  constructor
  · rintro ⟨t, g, rfl⟩
    rwa [mul_div_cancel_left₀ _ h.ann.ne_zero]
  · exact fun e => ⟨_, e, (mul_div_cancel₀ _ h.ann.ne_zero).symm⟩

lemma gauss_shift (m : x ∈ k.tube) (t z : K) {r} (e : Turn r) :
    k.c.b.gauss (k.locus i) (x + ![t,z,0,r]) = k.c.b.gauss (k.locus i) x + ![t,z,0,r] := by
  have d : Deck ![0,0,0,r] := ⟨rfl, turn_zero, rfl, e⟩
  have g (x : K4) : x + ![t,z,0,r] = T.Glide.slide t z (x + ![0,0,0,r]) := by
    apply funext; apply byFour <;> simp only [T.Glide.slide, getFour, Pi.add_apply, add_zero]
  have n : (x + ![0,0,0,r]) ∈ k.tube := by
    show Price _ (x 2 + 0)
    rw [add_zero]; exact m
  rw [g, h.rg.gauss_slide (h.tube_gdom i n), h.rg.gauss_deck (h.tube_gdom i m) d, ← g]

lemma gauss_orbit (m : x ∈ k.tube) (e : Orbit x y) :
    Orbit (k.c.b.gauss (k.locus i) x) (k.c.b.gauss (k.locus i) y) := by
  have eq : y = x + ![y 0 - x 0,y 1 - x 1,0,y 3 - x 3] := by
    apply funext; apply byFour <;> simp only [Pi.add_apply, getFour, add_sub_cancel, e.1, add_zero]
  rw [eq, h.gauss_shift i m _ _ e.2]
  exact ⟨add_zero _, by simpa only [Pi.add_apply, getFour, add_sub_cancel_left] using e.2⟩

lemma read_same (m : X ∈ k.shaft) (e : Orbit X Y) : Same k (k.read i X) (k.read i Y) := by
  have g : Orbit (k.ride i (dil α X)) (k.ride i (dil α Y)) :=
    ⟨congrArg (α * ·) e.1, by rw [ride_dil3, ride_dil3]; exact e.2⟩
  have t := h.gauss_orbit i (x := k.ride i (dil α X)) m g
  refine ⟨congrArg k.c.b.x t.1, ⟨_, t.2, ?_⟩⟩
  simp only [Kiosk.read, outward, Ann.unpocket, getFour]
  ring
lemma inward_shift (m : u ∈ k.zone) (d : K4) (b : d 2 = 0) (e : Turn (d 3 / k.c.b.a)) :
    k.inward i (u + d) = k.inward i u +
      k.unride i ![k.c.clockT * d 0, k.c.clockZ * d 1, 0, d 3 / k.c.b.a] := by
  have n : k.normal i u ∈ k.tube := h.inward_mem i m
  have z : k.normal i (u + d) = k.normal i u +
      ![k.c.clockT * d 0, k.c.clockZ * d 1, 0, d 3 / k.c.b.a] := by
    apply h.normal_unique
    · show Price _ (k.normal i u 2 + 0)
      rw [add_zero]; exact n
    rw [h.gauss_shift i n _ _ e, normal, h.rg.gauss_ungauss (h.zone_udom i m), pocket_shift u d b]
  rw [inward, inward, z]
  apply funext
  apply byFour <;> simp only [unride, Pi.add_apply, getFour] <;> ring

lemma see_translate (m : u ∈ k.zone) (e : Same k u v) :
    k.see i v 2 = k.see i u 2 ∧ k.see i v 3 = k.see i u 3 + (v 3 - u 3) / k.c.b.a := by
  have z := h.inward_shift i m (v - u) (sub_eq_zero.mpr e.1) ((h.deckY _).mp e.2)
  rw [add_sub_cancel] at z
  simp only [see, z, dil, Pi.add_apply, unride, getFour, add_zero, dilWeight, one_mul, Pi.sub_apply,
    and_self]

lemma see_orbit (m : u ∈ k.zone) (e : Same k u v) : Orbit (k.see i u) (k.see i v) :=
  let t := h.see_translate i m e
  ⟨t.1, by rw [t.2, add_sub_cancel_left]; exact (h.deckY _).mp e.2⟩

variable [ArcTheory]
open Filter

omit h [Request] [Design] [Forecast] in
lemma jac_translation {f : K4 → K4} {d c} (hi : HolAt f u) (hj : HolAt f (u + d))
    (e : ∀ᶠ y in nhdsZ u, f (y + d) = f y + c) : jac f (u + d) = jac f u := by
  apply ext_jac; intro v
  have z := difZ_congr e v
  have a : HolAt (fun y => y) u := HolAt.id
  rw [hj.difZ_comp (f := fun y => y + d) (a.add (.const _)), a.difZ_add (.const _),
    hi.difZ_add (.const _), difZ_id, difZ_const, difZ_const, add_zero, add_zero] at z
  rw [jac_vec hi, jac_vec hj, z]

lemma inward_same (m : u ∈ k.zone) (e : Same k u v) :
    jac (k.inward i) v = jac (k.inward i) u := by
  rw [show v = u + (v - u) from (add_sub_cancel ..).symm]
  have n := same_mem e m
  refine jac_translation ((h.inward_reg i).atZ m) (by
    rw [add_sub_cancel]; exact (h.inward_reg i).atZ n)
    (mem_of_superset (disc_mem_nhdsZ _) (fun _ d =>
      h.inward_shift i (h.disc_zone m d) (v-u) (sub_eq_zero.mpr e.1) ((h.deckY _).mp e.2)))

lemma see_same (m : u ∈ k.zone) (e : Same k u v) :
    jac (k.see i) v = jac (k.see i) u := by
  rw [h.see_jac i m, h.see_jac i (same_mem e m), h.inward_same i m e]

lemma read_jac_inv (m : X ∈ k.shaft) :
    jac (k.read i) X = (jac (k.see i) (k.read i X))⁻¹ := by
  have t := Matrix.inv_eq_left_inv (h.see_left i (h.read_mem i m))
  rwa [h.see_read i m, eq_comm] at t

lemma read_orbit (m : X ∈ k.shaft) (e : Orbit X Y) :
    jac (k.read i) Y = jac (k.read i) X := by
  rw [h.read_jac_inv i m, h.read_jac_inv i (orbit_mem e m),
    h.see_same i (h.read_mem i m) (h.read_same i m e)]

lemma inward_col (m : u ∈ k.zone) (d : K4) (b : d 2 = 0) (e : d 3 = 0) :
    jac (k.inward i) u *ᵥ d = k.unride i ![k.c.clockT * d 0, k.c.clockZ * d 1, 0, 0] := by
  apply column_step ((h.inward_reg i).atZ m)
  intro s
  have g : (s • d) 3 / k.c.b.a = 0 := by simp [e]
  rw [h.inward_shift i m _ (by simp [b]) (by rw [g]; exact turn_zero), g]
  congr 1
  apply funext
  apply byFour <;> simp only [unride, Pi.smul_apply, getFour, smul_eq_mul] <;> ring

lemma inward_axis (m : u ∈ k.zone) (j) :
    jac (k.inward i) u j 1 = (Pi.single 1 (k.c.clockZ / (k.slope i).cu) : K4) j := by
  have g := h.inward_col i m (Pi.single 1 1) (by simp) (by simp)
  rw [Matrix.mulVec_single_one] at g
  show (jac (k.inward i) u).col 1 j = _
  rw [g]
  revert j
  apply byFour <;> simp [unride, getFour]

end Glider.Planted

namespace Kiosk
variable (k : Kiosk) (i : k.Stop)

/-- Factors in the toric Jacobian to Penrose coordinates. -/
def headT : K := k.c.penScale⁻¹ * (k.c.clockT / (k.slope i).ct)
def headZ : K := k.c.penScale⁻¹ ^ 2 * (k.c.clockZ / (k.slope i).cu)

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

variable [ArcTheory] {u : K4}

/-- Determinant of the lower right two-by-two. -/
def foot (J : KMat 4 4) := J 2 2 * J 3 3 - J 2 3 * J 3 2

omit [Request] [Design] [Forecast] [ArcTheory] in
lemma det_block (J : KMat 4 4) (a : J 0 1 = 0) (b : J 2 1 = 0) (c : J 3 1 = 0)
    (d : J 2 0 = 0) (e : J 3 0 = 0) : J.det = J 0 0 * J 1 1 * foot J := by
  rw [Matrix.det_succ_column J 1, Fin.sum_univ_four, a, b, c]
  simp only [mul_zero, zero_mul, add_zero, zero_add, Matrix.det_fin_three,
    Matrix.submatrix_apply, foot, show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl, d, e]
  norm_num
  ring

include h

lemma see_axis (m : u ∈ k.zone) :
    (jac (k.see i) u).col 1 = Pi.single 1 (k.headZ i) := by
  funext j
  show jac (k.see i) u j 1 = _
  rw [h.see_jac i m, Matrix.diagonal_mul, h.inward_axis i m, Pi.single_apply, Pi.single_apply]
  split
  · subst j; rfl
  · exact mul_zero _

lemma see_det (m : u ∈ k.zone) :
    (jac (k.see i) u).det = k.headT i * k.headZ i * foot (jac (k.see i) u) := by
  have z (j) : jac (k.see i) u j 1 = _ := congrFun (h.see_axis i m) j
  have g := h.inward_col i m (Pi.single 0 1) (by simp) (by simp)
  rw [Matrix.mulVec_single_one] at g
  simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    mul_zero] at g
  have t (j) : jac (k.inward i) u j 0 = _ := congrFun g j
  rw [det_block _ (z 0) (z 2) (z 3), z 1, Pi.single_eq_same]
  · congr 2
    rw [h.see_jac i m, Matrix.diagonal_mul, t]
    simp [headT, unride, dilWeight, getFour]
  · rw [h.see_jac i m, Matrix.diagonal_mul, t]
    exact mul_zero _
  · rw [h.see_jac i m, Matrix.diagonal_mul, t]
    exact mul_zero _

/-! ### Orientation at core depths

We can also obtain the sign we need by finite differences, using
the depth comparison already established.
-/

local notation "fee" => k.c.annFee
local notation "a" => k.c.b.a
local notation "good" => ω * 0.05

omit [ArcTheory] in
lemma inward_radial (m : Price 0 (k.across i (u 2))) :
    Price (ω * 0.5) (k.inward i u 2) := by
  have n := h.zone_of i (m.mono (by xpay budget []))
  have z : Price 0 (α⁻¹ * k.inward i u 2) := (h.see_cost i n _).mpr m
  rwa [scale_iff (ExactPrice.mon _).inv, sub_neg_eq_add, zero_add] at z

omit [ArcTheory] in
lemma inward_angular (m : Price 0 (k.across i (u 2))) :
    Price (ω * 0.5) (u 3 / a - k.inward i u 3) := by
  have n := h.zone_of i (m.mono (by xpay budget []))
  have z := h.see_angle i n m
  rw [see_3, add_zero] at z
  exact z

lemma sample (m : Price 0 (k.across i (u 2))) (p q : Fin 4)
    {x : K} (cost : Price (ω * 0.4) x) :
    Price (ω * 0.75) (k.inward i (u + Pi.single q (x * a)) p - k.inward i u p -
      x * (a * jac (k.inward i) u p q)) := by
  have n := h.zone_of i (m.mono (by xpay budget []))
  have j := (h.inward_reg i).apply p
  have t := shift_taylor j n (w := u + Pi.single q (x * a))
    (show _ < ω * 0.4 + fee by xpay budget [h.fee_bounds])
  have lin : difZ (fun y => k.inward i y p) u (Pi.single q (x * a)) =
      x * (a * jac (k.inward i) u p q) := by
    rw [show (Pi.single q (x * a) : K4) = (x * a) • Pi.single q 1 by
      ext l; simp [Pi.single_apply], (j.atZ n).difZ_dir_smul, ← mul_assoc]
    rfl
  rw [add_sub_cancel_left, lin] at t
  exact (t (price_single (cost.mul h.ann.price) q)).mono (by xpay budget [h.fee_bounds])

lemma angular_column (m : Price 0 (k.across i (u 2))) :
    Price good (a * jac (k.inward i) u 2 3) ∧ Price good (a * jac (k.inward i) u 3 3 - 1) := by
  let x := mon (ω * 0.4)
  have ex : ExactPrice (ω * 0.4) x := .mon _
  let v := u + Pi.single 3 (x * a)
  have mv : Price 0 (k.across i (v 2)) := by simpa [v] using m
  have ev : v 3 / a = u 3 / a + x := by
    rw [show v 3 = u 3 + x * a by simp [v], add_div, mul_div_cancel_right₀ _ h.ann.ne_zero]
  have t (p) := (h.sample i m p 3 ex.price).mono (show ω * 0.5 ≤ _ by xpay budget [])
  constructor
  · have s := ((h.inward_radial i mv).sub (h.inward_radial i m)).sub (t 2)
    rw [sub_sub_cancel, scale_iff ex] at s
    exact s.mono (by xpay budget [])
  · have s : Price (ω * 0.5) (x * (a * jac (k.inward i) u 3 3 - 1)) := by
      have r := ((h.inward_angular i m).sub (h.inward_angular i mv)).sub (t 3)
      rw [ev] at r
      exact (congrArg (Price _) (by dsimp only [v]; ring)).mp r
    rw [scale_iff ex] at s
    exact s.mono (by xpay budget [])

variable [PlaneTheory]

lemma depth_column (m : Price 0 (k.across i (u 2))) :
    Price good (a * jac (k.inward i) u 2 2 + (k.base i).ξ (u 3 / a)) := by
  let v := u + Pi.single 2 (α * a)
  have ev : k.across i (v 2) = k.across i (u 2) + 1 := by
    rw [Kiosk.across, Kiosk.across, show v 2 = u 2 + a * α by simp [v, mul_comm],
      add_sub_right_comm, add_div, div_self h.half_scale.ne_zero]
  have mv : Price 0 (k.across i (v 2)) := ev.symm ▸ m.add .one
  have ex : ExactPrice (ω * 0.5) α := .mon _
  have t := ex.inv.price.mul (h.sample i m 2 2 (ex.price.mono (by xpay budget [])))
  rw [mul_sub, inv_mul_cancel_left₀ ex.ne_zero, mul_sub] at t
  change Price _ (k.see i v 2 - k.see i u 2 - _) at t
  have z := (h.see_expansion i (mv.mono (by xpay budget []))).sub
    (h.see_expansion i (m.mono (by xpay budget [])))
  rw [ev, show v 3 = u 3 by simp [v]] at z
  exact (congrArg (Price good) (by ring)).mp
    ((z.mono (by xpay budget [])).sub (t.mono (by xpay budget [])))

lemma orientation (m : Price 0 (k.across i (u 2))) :
    foot (jac (k.see i) u) < 0 := by
  have n := h.zone_of i (m.mono (by xpay budget []))
  have p := (h.inward_reg i).price_jac n
  obtain ⟨s, t⟩ := h.angular_column i m
  have d := h.depth_column i m
  have e : High 0 (a ^ 2 * foot (jac (k.inward i) u) + (k.base i).ξ (u 3 / a)) :=
    (congrArg (High 0) (by unfold foot; ring)).mp
      (((d.high (by xpay budget [])).add
        ((t.mul (h.ann.price.mul (p 2 2))).high (by xpay budget [h.fee_bounds]))).sub
        ((s.mul (h.ann.price.mul (p 3 2))).high (by xpay budget [h.fee_bounds])))
  have xi := (h.bounds i).ξ_unit (u 3 / a)
  obtain ⟨_, sh, ne⟩ := xi
  have z := (abs_lt.mp ((e.abs_lt (sh.exactPrice ne).low).trans_eq
    (abs_of_pos ((h.base_valid i).ξ_pos _)))).2
  have neg := neg_of_mul_neg_right ((add_lt_iff_neg_right _).mp z) (sq_nonneg a)
  rw [h.see_jac i n, show foot _ = α⁻¹ * foot (jac (k.inward i) u) by
    simp only [foot, Matrix.diagonal_mul, dilWeight, getFour]; ring]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (mon_pos _)) neg

end Glider.Planted

/-! ## Actual glider covector -/

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

variable {u : K4}

include h

section
omit h [Request] [Design] [Forecast]
variable {r s : ℝ} {x y : K}

lemma pos_mul (a : Pos r x) (b : Pos s y) : Pos (r+s) (x*y) := by
  rw [show r+s = -(-r + -s) by ring]
  exact ⟨mul_pos a.pos b.pos, by rw [neg_neg]; exact a.val.mul b.val,
    by rw [neg_neg, mul_inv]; exact a.inv.mul b.inv⟩

lemma pos_inv (a : Pos r x) : Pos r x⁻¹ :=
  ⟨inv_pos.mpr a.pos, a.inv, by rw [inv_inv]; exact a.val⟩

lemma pos_div (a : Pos r x) (b : Pos s y) : Pos (r+s) (x/y) :=
  (div_eq_mul_inv x y).symm ▸ pos_mul a (pos_inv b)

lemma pos_unit (a : ExactPrice 0 x) (b : 0 < x) : Pos 0 x :=
  ⟨b, by rw [neg_zero]; exact a.price, a.inv.price⟩

lemma three : Pos 0 (3 : K) :=
  pos_unit (by dprice []) (by norm_num)
end

lemma red_pos : Pos 0 k.c.b.red :=
  pos_unit h.red h.regular.red_pos

lemma clockT : Pos γ k.c.clockT :=
  (pos_mul h.unit h.red_pos).mono (add_zero _).le

lemma clockZ : Pos γ k.c.clockZ :=
  (pos_div h.unit three).mono (add_zero _).le

lemma tangent_pos (m : u ∈ k.zone) : Pos (2 * γ) (k.c.tangent u 0) :=
  (pos_div (pos_div (h.rg.vel_t (h.zone_band m)) h.red_pos) h.unit).mono (by xpay budget [])

lemma tangent_price (m : u ∈ k.zone) : Price (-(2 * γ)) (k.c.tangent u) := by
  apply byFour
  · exact (h.tangent_pos m).val
  · exact (pos_div (pos_mul (h.rg.vel_z (h.zone_band m)) three) h.unit).val.mono
      (by xpay budget [])
  · exact .zero
  · exact h.rg.a.val.mono (by xpay budget [])

lemma ann_sq : Pos (2 * γ) (k.c.b.a ^ 2) := by
  rw [sq, two_mul]
  exact pos_mul h.rg.a h.rg.a

lemma apex_price (m : u ∈ k.zone) : Price (-(5 * γ)) (k.c.apex u) :=
  (h.ann_sq.inv.smul ((h.rg.pocket_reg.price (show u ∈ k.c.b.pocketBand from h.zone_band m)).mulVec
    (h.tangent_price m))).mono (by xpay budget [])

lemma pocket_close (m : u ∈ k.zone) : Geo.Meridian.Close (k.c.b.gPocket u) := by
  have n : u ∈ k.c.b.pocketBand := h.zone_band m
  refine ⟨h.rg.pocket_symm n, fun i j => ?_⟩
  rw [show Geo.Meridian.mink = keta 4 by
    ext i j; revert i j
    apply byFour <;> apply byFour <;> simp [Geo.Meridian.mink, keta]]
  exact (h.rg.close n i j).trans (by norm_num)
variable [ArcTheory]

lemma apex_eval (m : u ∈ k.zone) (v : K4) :
    k.c.apex u ⬝ᵥ v = T.Glide.pair (k.c.b.g (k.c.b.pocket u))
      (k.c.b.vel (k.c.b.pocket u)) (jac k.c.b.pocket u *ᵥ v) := by
  have s : (k.c.b.gPocket u)ᵀ = _ := (h.pocket_close m).symm
  rw [Chance.apex, smul_dotProduct, ← s, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Ann.gPocket, Matrix.smul_mulVec, dotProduct_smul, inv_smul_smul₀ (pow_ne_zero _ h.ann.ne_zero),
    T.Glide.pull, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h.tangent_vec m]
  rfl

lemma apex_zero (m : u ∈ k.zone) : k.c.apex u ⬝ᵥ k.c.tangent u = 0 := by
  rw [h.apex_eval m, h.tangent_vec m]
  exact h.rg.null (h.zone_band m)

lemma apex_axis (m : u ∈ k.zone) : Low (2 * γ) (k.c.apex u 1) := by
  have w := h.zone_band m
  let x := k.c.b.cu (k.c.b.pocket u 2) / k.c.clockZ
  have t : Price (-(2 * γ)) x := by
    have d := h.fly.flights (h.zone_near m)
    exact (d.cu_price.div (low_pos h.clockZ)).mono (by xpay budget [])
  have p : k.c.apex u 1 * x = 1 := by
    rw [← dotProduct_single, h.apex_eval m, h.pocket_jac, Matrix.diagonal_mulVec_single]
    simp only [getFour, x, mul_div_cancel₀ _ h.clockZ.pos.ne']
    convert (h.rg.momenta w).2 using 2
    apply funext; apply byFour <;> simp [Spine.dirU]
  rw [eq_inv_of_mul_eq_one_left p]
  simpa only [neg_neg] using t.inv (right_ne_zero_of_mul_eq_one p)

section
omit h [Request] [Design] [Forecast] [ArcTheory]
open Geo.Meridian

lemma null_compare {v : K4} (hv : v ⬝ᵥ (nullGram *ᵥ v) = 0) :
    |v 2 * v 2| ≤ |2 * v 0 * v 1| := by
  rw [abs_of_nonneg (mul_self_nonneg _)]
  simp [nullGram, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at hv
  apply le_trans _ (le_abs_self (2 * v 0 * v 1))
  linarith only [hv, sq_nonneg (v 3)]

lemma axial_low {g : Geo.Mat K} {s} (f : IsFrame g s)
    {v : K4} {p} (a : Low p (v 1)) : Low p ((v ᵥ* Geo.frame g s) 2) := by
  let y := Geo.frame g s 1 2
  have b : |y - 1| ≤ 0.01 := f.bound 1 2
  have z : Low 0 y := by
    have z : Low 0 ((1 : K) / 2) := by dprice []
    refine z.of_abs_le ?_
    rw [abs_of_pos (by norm_num)]
    linarith only [(abs_le.mp b).1, le_abs_self y]
  have ye : y = (Geo.root (g 1 1))⁻¹ := by
    change ((Geo.frame g s).col 2) 1 = _
    rw [Geo.frame_axial]; simp
  change Low p (v ⬝ᵥ (Geo.frame g s).col 2)
  rw [Geo.frame_axial, ← ye, dotProduct_smul, dotProduct_single, mul_one]
  exact (zero_add p) ▸ z.mul a

lemma meridian_low {g : Geo.Mat K} {s} (f : IsFrame g s)
    {v : K4} {p q} (a : Low p (v 1)) (b : Price (-q) v) (n : v ⬝ᵥ (g⁻¹ *ᵥ v) = 0) :
    Low (p + p + q) (v ⬝ᵥ Geo.forward g s 0) := by
  rw [f.g_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec] at n
  have t := axial_low f a
  have w := (t.mul t).of_abs_le (null_compare n)
  intro high
  have j : Price 0 (2 : K) := by dprice []
  change High (p+p+q) ((v ᵥ* Geo.frame g s) 0) at high
  have r : Price (0 + -q) (v ᵥ* Geo.frame g s) := by
    rw [← Matrix.mulVec_transpose]
    exact Price.mulVec (fun i l => f.price l i) b
  exact w (((j.mul_high high).mul_price (r 1)).mono (by linarith only))

end
lemma apex [Geo.MeridianTheory] (near : Price (0.01 * ω) (u 2)) : Apex k.c u := by
  have m := h.near_zone near
  have f := Geo.MeridianTheory.isFrame (h.pocket_close m)
  have z : (k.c.b.gPocket u)⁻¹ *ᵥ k.c.apex u = (k.c.b.a^2)⁻¹ • k.c.tangent u := by
    rw [Chance.apex, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (f false).g_det.isUnit, Matrix.one_mulVec]
  have n : k.c.apex u ⬝ᵥ ((k.c.b.gPocket u)⁻¹ *ᵥ k.c.apex u) = 0 := by
    rw [z, dotProduct_smul, h.apex_zero m, smul_zero]
  have p := h.apex_price m
  have a := h.apex_axis m
  refine ⟨n, p.mono (by xpay budget []), a.mono (by xpay budget []), ?_,
    fun s => (meridian_low (f s) a p n).mono (by xpay budget [])⟩
  rw [z]
  exact (pos_mul (pos_inv h.ann_sq) (h.tangent_pos m)).mono (by xpay budget [])

end Glider.Planted

/-! ## Momentum of the station song -/

namespace Kiosk
variable (k : Kiosk)

/-- Scaled phase gradient in moving coordinates. -/
def vocals (l : J.Label) : K4 :=
  ![k.c.penScale * l.b, l.q, 0, k.c.penScale ^ 2 * l.ell]

/-- Clipped version of the song gradient. -/
def sound (i : k.Stop) (l : J.Label) (z : K × K) : K4 :=
  (mon k.c.ω)⁻¹ • ((jac (k.inward i) (k.apron z))ᵀ *ᵥ k.vocals l)

end Kiosk

namespace Glider.Planted
open scoped ZoomCalc.ZMove.Side

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

variable [ArcTheory] {u : K4}
include h

lemma sound_scaled (m : Price (0.01 * ω) (u 2)) (l) :
    mon ω • k.sound i l (tailXY u) = (jac (k.inward i) u)ᵀ *ᵥ k.vocals l := by
  have e : Same k u (k.apron (tailXY u)) :=
    ⟨clip_eq (m.mono (by xpay budget [])), ⟨0, turn_zero, (sub_self _).trans (mul_zero _).symm⟩⟩
  rw [sound, smul_inv_smul₀ (mon_pos _).ne', h.inward_same i (h.near_zone m) e]

lemma song_at (m : u ∈ k.zone) (l) : HolAt (k.song i l) u := by
  unfold song toneOf
  have z := h.see_at i m
  exact (((HolAt.const _).mul (z.apply _)).add ((HolAt.const _).mul (z.apply _))).add
    ((HolAt.const _).mul (z.apply _))

lemma dif_song (m : Price (0.01 * ω) (u 2)) (l) (v) :
    difZ (k.song i l) u v = k.sound i l (tailXY u) ⬝ᵥ v := by
  let L : K4 →ₗ[K] K := {
    toFun := fun w => k.vocals l ⬝ᵥ w
    map_add' := dotProduct_add _
    map_smul' := fun x w => dotProduct_smul x _ w }
  have f : (fun y => mon ω • k.song i l y) = fun y => L (k.inward i y) := by
    funext y
    rw [smul_eq_mul, song_scaled]
    show _ = k.vocals l ⬝ᵥ _
    rw [dotProduct, Fin.sum_univ_four]
    simp only [vocals, getFour, zero_mul, add_zero]
  have t := h.near_zone m
  have b := (h.inward_reg i).atZ t
  apply smul_right_injective _ (mon_pos ω).ne'
  beta_reduce
  rw [← (h.song_at i t l).difZ_const_smul, f, b.difZ_linear, ← jac_vec b,
    ← smul_dotProduct, h.sound_scaled i m, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  rfl

lemma sound_deck (l) {d} (g : k.c.DeckY d) (x y) :
    k.sound i l (x,y+d) = k.sound i l (x,y) := by
  have e : Same k (k.apron (x,y)) (k.apron (x,y+d)) :=
    ⟨rfl, by change k.c.DeckY (y+d-y); rwa [add_sub_cancel_left]⟩
  exact congrArg (fun J : KMat 4 4 => (mon ω)⁻¹ • (Jᵀ *ᵥ k.vocals l))
    (h.inward_same i (h.apron_mem _) e)

omit [ArcTheory] h in
lemma sound_arc {l : K → Label} (g : Arc l) (z) : Arc fun t => k.sound i (l t) z := by
  unfold sound Matrix.mulVec dotProduct vocals Label.b Label.q Label.ell
  zmove
  exact fun _ _ _ => g

lemma lift_sound [TransferTheory] [FilterTheory] :
    Lifts (fun z : k.Stop × Label × K × K => k.sound z.1 z.2.1 z.2.2) := by
  unfold sound vocals Label.b Label.q Label.ell
  zmove [lift_apron (k:=k), h.lift_inward_jac]
  · zside
  · exact fun _ _ _ _ => ⟨trivial, h.apron_mem _⟩

variable {l : Label} (w : Trial k i l)
local notation "pitch" => ω * 0.5

include w

omit h [ArcTheory] in
lemma vocals_cost : Price 0 (k.vocals l) := by
  apply byFour
  · exact ((Price.mon _).mul w.ground.transverse).mono (by xpay budget [])
  · exact w.ground.charge.price
  · exact .zero
  · show Price 0 (α ^ 2 * l.ell)
    rw [α_sq]; exact ((Price.mon _).mul w.key).mono (by xpay budget [])

lemma sound_reg [TransferTheory] [FilterTheory] :
    Rate k.c.gleamFee {z | Price γ z.1} (fun z => mon ω • k.sound i l z) := by
  simp only [sound, smul_inv_smul₀ (mon_pos _).ne']
  exact ((((h.inward_reg i).jac h.wide_zone).transpose.comp_shift
    h.apron_reg (fun _ _ => h.apron_mem _) (by xpay budget []) (by xpay budget [])).mulVec
    (Rate.const (w := 0) (by rw [neg_zero]; exact vocals_cost i w))
    (by xpay budget []) le_rfl).mono (by xpay budget [])

local notation "r" => k.c.haloRate

omit w [ArcTheory] in
lemma halo_near (m : k.c.Halo (k.xSlot i) (u 2)) : Price (0.01 * ω) (u 2) :=
  (h.across_near i (((h.halo_iff i _).mp m).mono (by xpay budget []))).mono (by xpay budget [])

omit w [ArcTheory] in
lemma halo_depth (m : k.c.Halo (k.xSlot i) (u 2)) :
    Price (pitch - r) (k.inward i u 2) := by
  have g := (h.see_cost i (h.near_zone (h.halo_near i m)) _).mpr ((h.halo_iff i _).mp m)
  change Price _ (α⁻¹ * _) at g
  rw [scale_iff (ExactPrice.mon _).inv] at g
  exact g.mono (by xpay budget [])

omit w [ArcTheory] in
lemma velocity_reg : Rate γ k.tube (k.c.b.vMoving (k.locus i)) :=
  h.fly.velocity.slice _ (fun _ => h.tube_gdom i)

omit w [ArcTheory] in
lemma metric_reg : Rate γ k.tube (k.c.b.gMoving (k.locus i)) :=
  h.fly.metric.slice _ (fun _ => h.tube_gdom i)

omit w [ArcTheory] h in
lemma axis_mem (z : u 2 = 0) : u ∈ k.tube := by
  show Price _ (u 2); rw [z]; exact .zero

omit w [ArcTheory] in
lemma axis_eval (z : u 2 = 0) :
    k.c.b.gMoving (k.locus i) u *ᵥ k.c.b.vMoving (k.locus i) u = Pi.single 1 1 := by
  have b := h.fly.axis (h.near i) z
  rw [(h.fly.along (h.quiet i) z).vel, Matrix.mulVec_single_one]
  apply funext
  apply byFour
  · exact b.ys
  · exact b.us
  · exact congrFun (h.fly.row (h.tube_gdom i (axis_mem z))) 3
  · exact b.ss

omit w in
lemma axis_price (d : Price (pitch - r) (u 2)) :
    Price (pitch - r - 4 * γ)
      ((k.c.b.gMoving (k.locus i) u *ᵥ k.c.b.vMoving (k.locus i) u) - Pi.single 1 1) := by
  let v := u - Pi.single 2 (u 2)
  have z : v 2 = 0 := by simp [v]
  have m : v ∈ k.tube := axis_mem z
  have s : Price (pitch - r) (u - v) := by
    simpa only [v, sub_sub_cancel] using price_single d 2
  have t := (h.metric_reg i).mulVec (h.velocity_reg i) h.rg.width h.rg.width
  rw [← h.axis_eval i z]
  exact (t.price_diff m s (by xpay budget [])).mono (by xpay budget [])

lemma direction (m : k.c.Halo (k.xSlot i) (u 2)) :
    Price ((0.4 - 0.511 * RoadRates.κ) * ω)
      (mon ω • k.sound i l (tailXY u) - l.q • k.c.apex u) := by
  have n := h.halo_near i m
  have b := h.near_zone n
  have a : Price pitch (k.vocals l - l.q • (Pi.single 1 1 : K4)) := by
    apply byFour <;> simp [vocals, getFour]
    · exact ((Price.mon _).mul w.ground.transverse).mono (by xpay budget [])
    · rw [α_sq]; exact ((Price.mon _).mul w.key).mono (by xpay budget [])
  have j := (h.inward_reg i).price_jac b
  have jt : Price _ (jac (k.inward i) u)ᵀ := fun x y => j y x
  have d := w.ground.charge.price.smul (h.axis_price i (h.halo_depth i m))
  change Price _ (l.q • _) at d
  have e := jt.mulVec ((a.mono (by xpay budget [])).sub d)
  rw [smul_sub, sub_sub_sub_cancel_right] at e
  rw [h.sound_scaled i n, h.apex_eq i b, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  exact e.mono (by xpay budget [])

end Glider.Planted
end

/-!
## Echoes of glider phases

Comparison of phase increments over an echo segment. The derivative
of the phase along nearby gliders involves velocity terms that can be
large in the halo; to compare them we use the *precise* leading
velocity jet. Also gathers the geometry guarantees of a folio.

-/

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J

namespace Glider
omit [Request] [Design] [Forecast]

/-- Values at price p, even better agreement. -/
structure Coupled (r p : ℝ) (x y : K) : Prop where
  left : Price p x
  right : Price p y
  step : High (p + r) (y - x)

namespace Coupled
variable {r p q : ℝ} {x y u v : K}

lemma refl (h : Price p x) : Coupled r p x x :=
  ⟨h, h, by rw [sub_self]; exact .zero⟩

lemma mono (h : Coupled r p x y) (m : q ≤ p) : Coupled r q x y :=
  ⟨h.left.mono m, h.right.mono m, h.step.mono (by gcongr)⟩

lemma add (h : Coupled r p x y) (g : Coupled r p u v) : Coupled r p (x+u) (y+v) :=
  ⟨h.left.add g.left, h.right.add g.right, by
    rw [add_sub_add_comm]
    exact h.step.add g.step⟩

lemma neg (h : Coupled r p x y) : Coupled r p (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [← neg_sub']; exact h.step.neg⟩

lemma sub (h : Coupled r p x y) (g : Coupled r p u v) : Coupled r p (x-u) (y-v) :=
  by simpa only [sub_eq_add_neg] using h.add g.neg

lemma mul (h : Coupled r p x y) (g : Coupled r q u v) :
    Coupled r (p+q) (x*u) (y*v) :=
  ⟨h.left.mul g.left, h.right.mul g.right, by
    rw [show y*v - x*u = y*(v-u) + (y-x)*u by ring]
    exact ((h.right.mul_high g.step).mono (by linarith only)).add
      ((h.step.mul_price g.left).mono (by linarith only))⟩

lemma times (h : Coupled r 0 x y) (g : Coupled r q u v) : Coupled r q (x*u) (y*v) :=
  (h.mul g).mono (zero_add _).ge

lemma inv (h : Coupled r 0 x y) (a : Plane.Appreciable x) (b : Plane.Appreciable y) :
    Coupled r 0 x⁻¹ y⁻¹ :=
  ⟨a.inv.price, b.inv.price, by
    rw [show y⁻¹ - x⁻¹ = -(y-x)*x⁻¹*y⁻¹ by field_simp [a.ne, b.ne]; ring]
    exact ((h.step.neg.mul_price a.inv.price).mul_price b.inv.price).mono (by simp)⟩

end Coupled
end Glider

namespace Kiosk
variable (k : Kiosk) (i : k.Stop)

/-- First depth derivative of the moving velocity in Y. -/
def leadY (s : K) := difZ (k.base i).W s 1 / (k.base i).ξ s

/-- Half second depth derivative of that in U. -/
def leadU (s : K) :=
  let p := k.base i
  (2 : K)⁻¹ * (-(difZ (fun t => difZ p.ξ t 1 * p.ξ t + p.W t) s 1) / p.ξ s ^ 2)

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

variable [ArcTheory]
local notation "r" => k.c.haloRate
local notation "pitch" => ω * 0.5
local notation "step" => Coupled (2*r)

section
omit [Request] [Design] [Forecast]
variable {w R : ℝ} {f : K → K}

lemma couple (g : ∀ s, Hol f (disc w s)) (p : ∀ s, Price 0 (f s))
    (d : ∀ s, Price 0 (difZ f s 1)) (lt : w ≤ R) (m : 2*w ≤ R) {x y}
    (e : High R (y-x)) : Coupled R 0 (f x) (f y) := by
  refine ⟨p _, p _, ?_⟩
  obtain ⟨_, eq, b⟩ := e
  have z := (g x).price_sub_difZ_disc (fun _ _ => p _) (b.high (lt.trans_lt eq)) b
  have a : HolAt f x := ⟨_, g x⟩
  rw [a.difZ_eq_smul, smul_eq_mul] at z
  have t := (z.high (show 0+R < _ by linarith only [eq, m])).add
    ((b.mul (d x)).high (by linarith only [eq]))
  rwa [sub_add_cancel] at t
end

lemma couple_reg {f : K → K} (g : Plane.Reg f γ) (b : Plane.LimitedSix f)
    {x y} (e : High (2*r) (y-x)) : step 0 (f x) (f y) :=
  couple g.hol (fun s => (b.value s).price) (fun s => (b.dif s).price)
    (by xpay budget []) (by xpay budget []) e

lemma couple_dif {f : K → K} (g : Plane.Reg f γ) (b : Plane.LimitedSix f)
    {x y} (e : High (2*r) (y-x)) : step 0 (difZ f x 1) (difZ f y 1) := by
  refine couple (fun s => (g.hol s).hol_difZ_const (.disc ..) _) (fun s => (b.dif s).price)
    (fun s => ?_) (by xpay budget []) (by xpay budget []) e
  have d := (b.iter 2 (by decide) s).price
  simpa only [iterZ_succ, iterZ_zero] using d

include h

section
variable [PlaneTheory]

lemma couple_leads {x y} (e : High (2*r) (y-x)) :
    step 0 (k.leadY i x) (k.leadY i y) ∧ step 0 (k.leadU i x) (k.leadU i y) := by
  have v := h.base_valid i
  have c := v.calculus
  have b := h.bounds i
  have f := couple_reg c.f b.f e
  have k2 := couple_reg c.k b.k e
  have ξ := couple_reg v.ξ_reg b.ξ e
  have ξ' := couple_dif v.ξ_reg b.ξ e
  have ξ'' := f.sub (k2.times ξ)
  rw [← eq_sub_iff_add_eq.mpr (v.center x), ← eq_sub_iff_add_eq.mpr (v.center y)] at ξ''
  have A := (couple_reg v.A_reg b.A e).inv (b.A_unit _) (b.A_unit _)
  have xi := ξ.inv (b.ξ_unit _) (b.ξ_unit _)
  have w : step 0 (difZ (k.base i).W x 1) (difZ (k.base i).W y 1) := by
    simp only [c.W_dif, one_div, mul_inv, sq]
    exact (A.times A).sub (f.times ξ)
  constructor
  · simpa only [leadY, div_eq_mul_inv] using w.times xi
  · have H := v.ξ_reg.holAt
    have W (s) : HolAt (k.base i).W s := ⟨_, c.W_uniform.hol s⟩
    simp only [leadU, div_eq_mul_inv, mul_inv, sq,
      (((H _).holAt_difZ_const _).mul (H _)).difZ_add (W _),
      ((H _).holAt_difZ_const _).difZ_mul (H _)]
    exact (Coupled.refl (by dprice [])).times
      (((((ξ''.times ξ).add (ξ'.times ξ')).add w).neg).times (xi.times xi))

end

/-! ## Taylor expansion of field velocity, in moving units -/

open Filter

omit h [Request] [Design] [Forecast] in
lemma second_vec {f : K4 → K} {x} (g : HolAt f x) (c : K) (v : K4) :
    difZ (fun y => difZ f y (c • v)) x (c • v) =
      c*c * difZ (fun y => difZ f y v) x v := by
  have e : (fun y => difZ f y (c • v)) =ᶠ[nhdsZ x] (fun y => c • difZ f y v) := by
    obtain ⟨_, t⟩ := g
    exact mem_of_superset (disc_mem_nhdsZ _) (fun _ m =>
      (show HolAt f _ from ⟨_, t.center m⟩).difZ_dir_smul c v)
  rw [difZ_congr e, (g.holAt_difZ_const v).difZ_const_smul,
    (g.holAt_difZ_const v).difZ_dir_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

local notation "V" => k.c.b.vMoving (k.locus i)

lemma speed_expansion {u : K4} (m : Price (pitch - r) (u 2)) :
    Price (ω * 0.77) (V u 0 - k.leadY i (u 3) * u 2) ∧
    Price (ω * 1.15) (V u 1 - k.leadU i (u 3) * u 2 * u 2) ∧
    Price (ω * 0.35) (V u 3 - 1) := by
  let v := u - Pi.single 2 (u 2)
  have z : v 2 = 0 := by simp [v]
  have n : v ∈ k.tube := axis_mem z
  have p : Price (pitch-r) (u - v) := by simpa only [v, sub_sub_cancel] using price_single m 2
  have d : u ∈ disc γ v := p.high (by xpay budget [])
  have e : u - v = u 2 • Pi.single 2 1 := by
    simp only [v, sub_sub_cancel]
    ext j
    simp [Pi.single_apply]
  have g := h.fly.along (h.quiet i) z
  have r0 := h.velocity_reg i
  refine ⟨?_, ?_, ?_⟩
  · have a := r0.apply 0
    have t := (a.hol _ n).price_sub_difZ_disc (a.val _ n) d p
    have b : difZ (fun y => V y 0) v (Pi.single 2 1) = k.leadY i (v 3) := g.dn_y
    rw [e, (a.atZ n).difZ_dir_smul, b, smul_eq_mul, show v 3 = u 3 by simp [v],
      g.vel, show (Pi.single 3 1 : K4) 0 = 0 from rfl, sub_zero, mul_comm (u 2)] at t
    exact t.mono (by xpay budget [])
  · have a := r0.apply 1
    have t := (a.hol _ n).price_sub_difZ2_disc (a.val _ n) d p
    have b : (2 : K)⁻¹ * difZ (fun y => difZ (fun z => V z 1) y (Pi.single 2 1)) v
        (Pi.single 2 1) = k.leadU i (v 3) :=
      congrArg ((2 : K)⁻¹ * ·) g.d2_u
    rw [e, second_vec (a.atZ n), (a.atZ n).difZ_dir_smul, g.dn_u, smul_zero,
      g.vel, show (Pi.single 3 1 : K4) 1 = 0 from rfl, sub_zero, sub_zero,
      smul_eq_mul, mul_comm (u 2 * u 2), ← mul_assoc, b, show v 3 = u 3 by simp [v],
      ← mul_assoc] at t
    exact t.mono (by xpay budget [])
  · have t := (r0.apply 3).price_diff n p (by xpay budget [])
    rw [g.vel] at t
    exact t.mono (by xpay budget [])

omit h [Request] [Design] [Forecast] [ArcTheory] in
lemma couple_replace {R p q : ℝ} {x y u v : K}
    (n : 0 ≤ R) (m : Coupled R p x y) (a : Price q (u-x)) (b : Price q (v-y)) (lt : p + R < q) :
    Coupled R p u v := by
  have e : Coupled R p (u-x) (v-y) :=
    ⟨a.mono (by linarith only [n,lt]), b.mono (by linarith only [n,lt]), (b.sub a).high lt⟩
  simpa only [sub_add_cancel] using e.add m
variable {l : Label}
section
variable [PlaneTheory]

lemma couple_speed (w : Trial k i l) {x y : K4}
    (a : step (pitch-r) (x 2) (y 2)) (b : High (2*r) (y 3 - x 3)) :
    step (ω - 2*r) (k.vocals l ⬝ᵥ V x) (k.vocals l ⬝ᵥ V y) := by
  obtain ⟨lx0, lx1, lx3⟩ := h.speed_expansion i a.left
  obtain ⟨ly0, ly1, ly3⟩ := h.speed_expansion i a.right
  obtain ⟨t, u⟩ := h.couple_leads i b
  have n : 0 ≤ 2*r := by xpay budget []
  have h0 := couple_replace n (t.times a) lx0 ly0 (by xpay budget [])
  have h1 := couple_replace n ((u.times a).mul a) lx1 ly1 (by xpay budget [])
  have h3 := couple_replace n (Coupled.refl (Price.one)) lx3 ly3 (by xpay budget [])
  simp only [dotProduct, Fin.sum_univ_four, vocals, getFour, α_sq, zero_mul, add_zero]
  refine ((Coupled.mono ((Coupled.refl ((Price.mon _).mul w.ground.transverse)).mul h0)
    (by xpay budget [])).add
    (((Coupled.refl w.ground.charge.price).times h1).mono (by xpay budget []))).add
    (((Coupled.refl ((Price.mon _).mul w.key)).mul h3).mono (by xpay budget []))

omit [PlaneTheory] in
lemma speed_value {x : K4} (m : k.c.Halo (k.xSlot i) (x 2)) (l) :
    mon ω * (k.sound i l (tailXY x) ⬝ᵥ k.c.tangent x) =
      k.vocals l ⬝ᵥ V (k.inward i x) := by
  have n := h.halo_near i m
  rw [← smul_eq_mul, ← smul_dotProduct, h.sound_scaled i n,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, h.speed_vec i (h.near_zone n)]

lemma tangent_est (w : Trial k i l) {x : K4} (m : k.c.Halo (k.xSlot i) (x 2)) :
    Price ((0.8 - 1.022 * RoadRates.κ) * ω)
      (mon ω * (k.sound i l (tailXY x) ⬝ᵥ k.c.tangent x)) := by
  rw [h.speed_value i m]
  exact (h.couple_speed i w (Coupled.refl (h.halo_depth i m))
    (by rw [sub_self]; exact .zero)).left.mono (by xpay budget [])

omit [PlaneTheory] [ArcTheory] in
lemma halo_step {x y} (m : k.c.Halo (k.xSlot i) x) (a : High k.c.hiWidth (y - x)) :
    k.c.Halo (k.xSlot i) y := by
  have e : k.c.haloWidth ≤ k.c.hiWidth := by xpay budget [h.fee_bounds]
  have z := (a.price.mono e).add m
  rw [sub_add_sub_cancel] at z
  exact z

lemma echo_speed (w : Trial k i l) {x y : K4} (m : k.c.Halo (k.xSlot i) (x 2))
    (a : High k.c.hiWidth (y 2 - x 2)) (b : High k.c.yCore (y 3 - x 3)) :
    High 0 (k.sound i l (tailXY y) ⬝ᵥ k.c.tangent y -
      k.sound i l (tailXY x) ⬝ᵥ k.c.tangent x) := by
  have n := h.halo_step i m a
  obtain ⟨d, s⟩ := h.see_step i step_regular ((h.halo_iff i _).mp m) a b
  simp only [see, dil, dilWeight, getFour, one_mul] at d s
  rw [← mul_sub, inv_mul_eq_div, high_div_iff (ExactPrice.mon _)] at d
  have p := (h.couple_speed i w
    ⟨h.halo_depth i m, h.halo_depth i n, d.mono (by xpay budget [])⟩ s).step
  rw [← h.speed_value i m, ← h.speed_value i n, ← mul_sub] at p
  have z := (ExactPrice.mon ω).inv.price.mul_high p
  rw [inv_mul_cancel_left₀ (mon_pos _).ne'] at z
  exact z.mono (by xpay budget [])

end

end Glider.Planted

/-! ## Along a glider -/

namespace Kiosk

def courseNormal (k : Kiosk) (u : K4) (t : K) :=
  let q := k.c.b.pocket u
  k.c.b.ungauss (q 2) q + t • k.c.b.drift (q 2)

def course (k : Kiosk) (u : K4) (t : K) :=
  k.c.b.unpocket (k.c.b.gauss (k.c.b.pocket u 2) (k.courseNormal u t))

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

variable {u v : K4}
local notation "pt" => k.c.b.pocket
include h

lemma course_udom (m : u ∈ k.zone) : (pt u 2, pt u) ∈ k.c.b.udom :=
  ⟨h.zone_near m, by rw [sub_self, abs_zero]; exact h.rg.near.pos⟩

lemma course_axis (m : u ∈ k.zone) (t) : k.courseNormal u t 2 = 0 := by
  have z := h.rg.ungauss_n (h.course_udom m)
  simp only [courseNormal, Spine.drift, Pi.add_apply, Pi.smul_apply, getFour, smul_zero, add_zero]
  simpa using z

lemma course_dom (m : u ∈ k.zone) (t) : (pt u 2, k.courseNormal u t) ∈ k.c.b.gdom :=
  ⟨h.zone_near m, by simp only [h.course_axis m, abs_zero]; exact h.rg.near.pos⟩

lemma course_zero (m : u ∈ k.zone) : k.course u 0 = u := by
  rw [course, courseNormal, zero_smul, add_zero, h.rg.gauss_ungauss (h.course_udom m),
    h.rg.unpocket_pocket]

lemma course_depth (m : u ∈ k.zone) (t) : k.course u t 2 = u 2 := by
  have z := h.rg.gauss_n (h.course_dom m t)
  simp [h.course_axis m, sub_eq_zero] at z
  show k.c.b.x _ = _
  rw [z]
  exact congrFun (h.rg.unpocket_pocket u) 2

lemma course_angle (m : u ∈ k.zone) (t) : k.course u t 3 = u 3 + t * k.c.b.a := by
  have z (s) : k.course u s 3 = (k.c.b.ungauss (pt u 2) (pt u) 3 + s) * k.c.b.a := by
    have d := h.rg.gauss_s (h.course_dom m s)
    simp [h.course_axis m, sub_eq_zero] at d
    show _ * k.c.b.a = _
    rw [d]
    simp only [courseNormal, Spine.drift, Pi.add_apply, Pi.smul_apply, getFour, smul_eq_mul,
      mul_one]
  have d := z 0
  rw [h.course_zero m, add_zero] at d
  rw [z, add_mul, d]

lemma course_mem (m : u ∈ k.zone) (t) : k.course u t ∈ k.zone := by
  show Price _ (k.course u t 2 / _)
  rw [h.course_depth m]
  exact m

omit h in
lemma lift_normal_course (u : K4) : Lifts (k.courseNormal u) := by
  unfold courseNormal
  zmove

variable [ArcTheory]

lemma lift_course (m : u ∈ k.zone) : Lifts (k.course u) :=
  (h.rg.gauss_reg.lifts.comp ((LiftsOn.const _).pair (lift_normal_course _))
      (fun _ _ => h.course_dom m _)).post (h.unpocket_reg _).lifts

lemma course_dif (m : u ∈ k.zone) (t) :
    HolAt (k.course u) t ∧ difZ (k.course u) t 1 = k.c.tangent (k.course u t) := by
  have a : HolAt (fun x => x) t := .id
  have b : HolAt (k.courseNormal u) t :=
    (HolAt.const _).add (a.smul (.const _))
  have c : HolAt (k.c.b.gauss (pt u 2)) (k.courseNormal u t) :=
    (h.rg.gauss_reg.atZ (h.course_dom m t)).comp ((HolAt.const _).pair .id)
  have d : HolAt (k.course u) t :=
    ((h.unpocket_reg Set.univ).atZ trivial).comp (c.comp b)
  refine ⟨d, ?_⟩
  have e : (fun x => pt (k.course u x)) = (fun x => k.c.b.gauss (pt u 2) (k.courseNormal u x)) :=
    funext fun _ => h.rg.pocket_unpocket _
  have db : difZ (k.courseNormal u) t 1 = k.c.b.drift (pt u 2) := by
    rw [show k.courseNormal u = _ from funext fun _ => (courseNormal.eq_def ..),
      (HolAt.const _).difZ_add (a.smul (.const _)), a.difZ_smul (.const _),
      difZ_const, difZ_const, smul_zero, zero_add, difZ_id, one_smul, add_zero]
  have z := (h.pocket_at _).difZ_comp d 1
  rw [e, c.difZ_comp b, db, ← jac_vec c,
    h.rg.drift_tangent (h.course_dom m t) (h.course_axis m t),
    ← congrFun e t, ← h.tangent_vec (h.course_mem m _),
    ← jac_vec (h.pocket_at _)] at z
  have e' := congrArg ((T.Glide.jac pt (k.course u t))⁻¹ *ᵥ ·) z.symm
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (h.pocket_det _).isUnit,
    Matrix.one_mulVec] using e'

lemma along_song (m : k.c.Halo (k.xSlot i) (u 2)) (l) :
    Lifts (fun x => k.song i l (k.course u x)) ∧
      ∀ x, HasDifZ (fun t => k.song i l (k.course u t)) x 1
        (k.sound i l (tailXY (k.course u x)) ⬝ᵥ k.c.tangent (k.course u x)) := by
  have n := h.halo_near i m
  have z := h.near_zone n
  have t := h.lift_song.comp ((LiftsOn.const i).pair ((LiftsOn.const l).pair (h.lift_course z)))
    (fun _ _ => ⟨trivial, trivial, h.course_mem z _⟩)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨a, b⟩ := h.course_dif z x
  have d := h.song_at i (h.course_mem z x) l
  rw [← b, ← h.dif_song i (by rw [h.course_depth z]; exact n), ← d.difZ_comp a]
  exact (d.comp a).hasDifZ _

omit [ArcTheory] in
lemma course_step {d} (g : k.c.stepAlong u d v) :
    Price 0 (d / k.c.b.a) ∧ v = k.course u (d / k.c.b.a) := by
  constructor
  · refine (show Price 0 (20 : K) by dprice []).of_abs_le ?_
    rw [abs_div, abs_of_pos h.rg.a.pos, abs_of_pos (by norm_num : (0 : K) < 20)]
    exact (div_le_iff₀ h.rg.a.pos).mpr g.1
  · exact (h.rg.unpocket_pocket v).symm.trans (congrArg k.c.b.unpocket g.2)

omit [ArcTheory] in
lemma halo_course (m : k.c.Halo (k.xSlot i) (u 2)) (t) :
    k.c.Halo (k.xSlot i) (k.course u t 2) := by
  rwa [h.course_depth (h.near_zone (h.halo_near i m))]

variable [IntegrationTheory]

omit h [ArcTheory] [Request] [Design] [Forecast] in
lemma high_of_dif {f g : K → K} (lf : Lifts f) (d : ∀ x, HasDifZ f x 1 (g x))
    (a : ∀ x, High 0 (g x)) {x y} (m : Price 0 (y-x)) : High 0 (f y - f x) := by
  wlog lt : x < y generalizing x y
  · rcases (le_of_not_gt lt).eq_or_lt with r | r
    · rw [r, sub_self]; exact .zero
    simpa only [neg_sub] using (this (show Price 0 (x-y) by simpa using m.neg) r).neg
  obtain ⟨z, _, e⟩ := mean_valueZ lt (lf.mono (Set.subset_univ _)) (fun t _ => d t)
  rw [e]
  simpa using (a z).mul_price m

lemma echo_song [PlaneTheory] {l} (w : Trial k i l) (m : k.c.Halo (k.xSlot i) (u 2))
    (a : High k.c.hiWidth (v 2 - u 2)) (b : High k.c.yCore (v 3 - u 3)) {t} (p : Price 0 t) :
    High 0 ((k.song i l (k.course v t) - k.song i l v) -
      (k.song i l (k.course u t) - k.song i l u)) := by
  have n := h.halo_step i m a
  have z := h.near_zone (h.halo_near i m)
  have y := h.near_zone (h.halo_near i n)
  obtain ⟨lu, du⟩ := h.along_song i m l
  obtain ⟨lv, dv⟩ := h.along_song i n l
  have g (x) := h.echo_speed i w (y := k.course v x) (h.halo_course i m x)
    (by rwa [h.course_depth y, h.course_depth z])
    (by rwa [h.course_angle y, h.course_angle z, add_sub_add_right_eq_sub])
  have e := high_of_dif (lv.sub lu) (fun x => (dv x).sub (du x)) g
    (show Price 0 (t - 0) by rwa [sub_zero])
  rwa [h.course_zero z, h.course_zero y, sub_sub_sub_comm] at e

end Glider.Planted

/-! ## Geometry at a lit gateway -/

namespace Glider.Lit
variable {f : Gateway} {o : Folio f.toKiosk} (h : Lit f o)
open Planted
include h

local notation "ω" => f.c.ω
local notation "budget" => f.c.y.pos
local notation "γ" => f.c.dfee

lemma dot_charge (w : Word f.Glider) : (w.dot o.lab).q = w.dot f.charge := by
  rw [funext h.charge]
  exact w.map_dot ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst (K × K) K)) o.lab

lemma clear {i w} (a : LocalWord f.toKiosk i w) (b : w.len ≤ f.c.m.v 242.1) (n : w ≠ 0) :
    Bright (w.dot f.charge) ∧
      ExactPrice 0 ((w.dot fun j => (f.g j).freq) / (f.c.G * f.c.mz)) := by
  have t := (h.vivid.words a b n).bright
  rw [h.dot_charge] at t
  refine ⟨t, ?_⟩
  have eq : f.c.penScale ^ 2 * (f.slope i).cu * (w.dot fun j => (f.g j).freq) =
      w.dot f.charge := by
    refine (w.map_dot (.mulLeft (f.c.penScale ^ 2 * (f.slope i).cu))
      (fun j => (f.g j).freq)).trans (w.dot_congr ?_)
    intro j jmem
    rw [← a j (Finsupp.mem_support_iff.mp jmem)]
    rfl
  have u : Plane.Appreciable (f.c.penScale ^ 2 * (f.slope i).cu * (f.c.G * f.c.mz)) :=
    bright_app.mp (h.bright i)
  have z := (bright_app.mp t).mul u.inv
  rw [← eq, ← div_eq_mul_inv, mul_div_mul_left _ _ (left_ne_zero_of_mul u.ne)] at z
  exact z.exactPrice

lemma song_eq (j) (u : K4) (m : Price (0.01 * ω) (u 2)) :
    (f.g j).phase f.c 0 u = f.song j.1 (o.lab j) u :=
  h.phase _ _ (m.mono (by xpay budget []))

variable [ArcTheory]
open Filter

lemma momentum (j) (u : K4) (m : Price (0.01 * ω) (u 2)) :
    (f.g j).momentum f.c u = f.sound j.1 (o.lab j) (tailXY u) := by
  have e : (f.g j).phase f.c 0 =ᶠ[nhdsZ u] f.song j.1 (o.lab j) := by
    refine mem_of_superset (disc_mem_nhdsZ (0.01 * ω)) (fun v d => h.song_eq _ _ ?_)
    simpa only [Pi.sub_apply, sub_add_cancel] using ((mem_disc.mp d).price 2).add m
  funext p
  rw [Chirp.momentum, difZ_congr e, h.dif_song _ m, dotProduct_single, mul_one]

variable [PlaneTheory]

lemma focus {j u} (m : f.c.Halo (f.xSlot j.1) (u 2)) : Focus f j u := by
  have w := h.vivid.trial j
  constructor
  · rw [h.momentum _ _ (h.halo_near _ m), h.charge]
    exact h.direction _ w m
  · rw [h.momentum _ _ (h.halo_near _ m)]
    exact h.tangent_est _ w m

lemma geometry [Geo.MeridianTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] : Geometry f := by
  refine
    { apex := h.apex
      focus := h.focus
      momentum := ?_
      positive j := by rw [h.charge]; exact (h.vivid.trial j).positive
      charges := ?_
      clear := h.clear
      echo := ?_ }
  · intro u m j
    rw [h.momentum _ _ m]
    have z : Price γ (tailXY u).1 := m.mono (by xpay budget [])
    exact (h.sound_reg _ (h.vivid.trial j)).price (x := tailXY u) z
  · rw [funext h.charge]
    exact h.vivid.lab.fst.snd
  · intro u v u' v' d j m a b x y
    obtain ⟨p, rfl⟩ := h.course_step x
    obtain ⟨_, rfl⟩ := h.course_step y
    have n := h.halo_step _ m a
    dsimp only
    rw [h.song_eq _ _ (h.halo_near _ (h.halo_course _ n _)),
      h.song_eq _ _ (h.halo_near _ n), h.song_eq _ _ (h.halo_near _ (h.halo_course _ m _)),
      h.song_eq _ _ (h.halo_near _ m)]
    exact h.echo_song _ (h.vivid.trial j) m a b p

end Glider.Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
