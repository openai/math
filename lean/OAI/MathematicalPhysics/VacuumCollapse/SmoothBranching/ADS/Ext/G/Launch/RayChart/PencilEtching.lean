module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart.PencilQuiver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilAperture
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Screen metric and the aperture of the pencil

Reflecting proof (ADS ggeo, gend). Completing the pencil
specifications through individual pulses:

* We estimate the normalized angular metric along a leg, including
  its Euler derivative. For the compact contribution to the derivative,
  rather than losing a width we use AF control of the pilot one-jet.
* We provide the pulse part of `Wire` and `Aperture`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen Screen.Pulse
open scoped Matrix FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Common hypotheses for this part of the pencil construction.

set_option linter.unusedSectionVars false
variable [DressBasic] [spoken : Spoke] [GlyphTheory] [Channel.Theory]
  [ArcTheory] [KmanTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [AxK.Theory]
include spoken

open AxK

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Priced also through one Euler derivative (in angle x). -/
def Rate (p : ℝ) (x : K) (f : K → A) : Prop :=
  Price p (f x) ∧ ∃ v, HasDifZ f x (K.sin x) v ∧ Price p v

namespace Rate

variable {p q : ℝ} {x : K} {f g : K → A}

lemma mono (hf : Rate p x f) (h : q ≤ p) : Rate q x f :=
  let ⟨a, _, d, k⟩ := hf; ⟨a.mono h, _, d, k.mono h⟩

lemma cheap (hf : Rate 4000 x f) : Rate 0 x f := hf.mono (by norm_num)

lemma congr (hf : Rate p x f) (e : Filter.EventuallyEq (nhdsZ x) f g) : Rate p x g :=
  let ⟨a, _, d, k⟩ := hf
  let eq : f x = g x := show x ∈ {y | f y = g y} from mem_of_mem_nhdsZ e
  ⟨eq ▸ a, _, d.congr e, k⟩

lemma const {a : A} (ha : Price p a) : Rate p x (fun _ => a) :=
  ⟨ha, _, .const _, .zero⟩

lemma add (hf : Rate p x f) (hg : Rate p x g) : Rate p x (fun y => f y + g y) :=
  let ⟨a, _, d, h⟩ := hf; let ⟨b, _, e, k⟩ := hg
  ⟨a.add b, _, d.add e, h.add k⟩

lemma neg (hf : Rate p x f) : Rate p x (fun y => -f y) :=
  let ⟨a, _, d, h⟩ := hf; ⟨a.neg, _, d.neg, h.neg⟩

lemma sub (hf : Rate p x f) (hg : Rate p x g) : Rate p x (fun y => f y - g y) :=
  let ⟨a, _, d, h⟩ := hf; let ⟨b, _, e, k⟩ := hg
  ⟨a.sub b, _, d.sub e, h.sub k⟩

lemma mul {f g : K → K} (hf : Rate p x f) (hg : Rate q x g) :
    Rate (p+q) x (fun y => f y * g y) :=
  let ⟨a, _, d, h⟩ := hf; let ⟨b, _, e, k⟩ := hg
  ⟨a.mul b, _, d.mul e, (h.mul b).add (a.mul k)⟩

lemma inv {f : K → K} (hf : Rate p x f) (e : ExactPrice p (f x)) :
    Rate (-p) x (fun y => (f y)⁻¹) :=
  let ⟨_, _, d, k⟩ := hf
  ⟨by zprice [e], _, d.inv e.ne_zero, by zprice [k, e]⟩

variable {m n : ℕ}

lemma dot {f g : K → KV n} (hf : Rate p x f) (hg : Rate q x g) :
    Rate (p+q) x (fun y => f y ⬝ᵥ g y) :=
  let ⟨a, _, d, h⟩ := hf; let ⟨b, _, e, k⟩ := hg
  ⟨by zprice [a, b], _, dot_has d e, by zprice [h, b, a, k]⟩

lemma mulVec {f : K → KMat m n} {g : K → KV n} (hf : Rate p x f) (hg : Rate q x g) :
    Rate (p+q) x (fun y => f y *ᵥ g y) :=
  let ⟨a, u, d, h⟩ := hf; let ⟨b, v, e, k⟩ := hg
  ⟨a.mulVec b, u *ᵥ g x + f x *ᵥ v, d.bilinear e (Matrix.mulVecBilin K K),
    (h.mulVec b).add (a.mulVec k)⟩

lemma event {f : K → K} {g : K → KV n} (hf : Rate p x f) (hg : Rate p x g) :
    Rate p x (fun y => ktx (f y) (g y)) :=
  let ⟨a, _, d, h⟩ := hf; let ⟨b, _, e, k⟩ := hg
  ⟨a.ktx b, _, ktx_has d e, h.ktx k⟩

lemma space {f : K → KV (n+1)} (hf : Rate p x f) : Rate p x (fun y => ksp (f y)) :=
  let ⟨a, v, d, h⟩ := hf
  let L : KV (n+1) →ₗ[K] KV n := LinearMap.pi fun i => LinearMap.proj i.succ
  ⟨a.ksp, ksp v, d.linear L, h.ksp⟩

lemma smul {f : K → K} (hf : Rate p x f) (hg : Rate q x g) :
    Rate (p+q) x (fun y => f y • g y) :=
  let ⟨a, _, d, h⟩ := hf; let ⟨b, _, e, k⟩ := hg
  ⟨a.smul b, _, d.smul e, (h.smul b).add (a.smul k)⟩

lemma by_ball (hx : x ∈ path) (hf : Hol f (relBall (s 405) x))
    (hp : ∀ y ∈ relBall (s 405) x, Price (s 430) (f y)) :
    Rate 4000 x f := by
  obtain ⟨a, e⟩ := exists_exact (clean hx).pos.ne'
  rw [relBall_eq_kBall _ e, kBall_eq_disc] at hf hp
  have k : HolAt f x := ⟨_, hf⟩
  have v : Price a x.sin := by zprice [e, sector_val_sin (clean hx).sector]
  exact ⟨(hp _ mem_disc_self).mono (by price []), _, k.hasDifZ _,
    (hf.price_difZ_disc hp mem_disc_self v).mono (by price [])⟩

lemma factor (hx : x ∈ path) : Rate 0 x stereo :=
  ⟨(clean hx).stereo_exact.price, _, (HasDifZ.const _).add (hasDifZ_cos _ _),
    by zprice [sector_val_sin (clean hx).sector, (clean hx).price]⟩

lemma factor_inv (hx : x ∈ path) : Rate 0 x (fun y => (stereo y)⁻¹) :=
  ((factor hx).inv (clean hx).stereo_exact).mono (by norm_num)

lemma costly (hx : x ∈ path) : Rate 0 x cost := by
  refine ⟨(clean hx).cost_price, _, (HasDifZ.const _).div (hasDifZ_sin _ _) (sin_ne hx), ?_⟩
  have c : Price 0 x.cos := by
    have h : Price 0 (1+x.cos) := (clean hx).stereo_exact.price
    zprice [h]
  have h : Price 0 (massUnit / x.sin) := (clean hx).cost_price
  zprice [c, h, sin_ne hx]

lemma lapse (hx : x ∈ path) : Rate 0 x black :=
  ((const .one).sub (((costly hx).mul (factor hx)).mono (by norm_num))).congr
    ((path_mem_nhds hx).mono fun _ hy => by simp only [Set.mem_ofPred_eq, ← (clean hy).one_sub_black, sub_sub_cancel])

lemma body_radius (hx : x ∈ path) (hp : Price p (bodyR x)) : Rate p x bodyR := by
  refine ⟨hp, bodyR x, ?_, hp⟩
  have d := rt_dif hx 1
  rw [one_mul, mul_one] at d
  have h := (((rt_at hx).hasDifZ x.sin).const_smul (2 / massUnit))
  have e y : (2 / massUnit) • rt y = bodyR y := by
    rw [smul_eq_mul, rt, bodyR]; ring
  simp only [d, e] at h
  exact h

end Rate
end

variable {σ : Bool}

lemma fitted : Fitted Beacon.pilot Lens.tri :=
  ⟨Spoke.worthy.toShape, Spoke.close, Spoke.tri⟩

lemma body_strand : Strand σ (fun _ _ _ x _ => bodyR x) :=
  Strand.rho_val.div_const massUnit

lemma lapse_strand : Strand σ (fun _ _ _ x _ => black x) :=
  ((Strand.const 1).sub (cost_strand.mul Strand.factor)).congr
    (fun _ _ _ _ _ _ hx _ => by rw [← (clean hx).one_sub_black, sub_sub_cancel])

lemma dir_strand (σ) : Strand σ (fun z q θ x n => ((atlas σ).dir z q θ x n).val) :=
  (fit σ).sight_strand

lemma shield_strand (σ) :
    Strand σ (fun z q θ x n => shield x ((atlas σ).dir z q θ x n).val) := by
  have a := (lapse_strand (σ := σ)).neg
  have b := Strand.factor (σ := σ) |>.pow 2
  have c := b.mul black_inv_strand
  have d := (Strand.const 0).event (dir_strand σ)
  unfold shield tripod
  refine Strand.add (Strand.mat (fun i j => ?_)) ((c.sub b).smul (Strand.mat fun i j =>
    (d.apply i).mul (d.apply j)))
  simp only [Matrix.diagonal_apply]
  split
  · exact (a.event (Strand.pi fun _ => b)).apply i
  · exact Strand.const _

lemma sky_strand (σ) :
    Strand σ (fun z q θ x n =>
      stone z θ ((atlas σ).jump false z q θ x n) - shield x ((atlas σ).dir z q θ x n).val) :=
  ((atlas_ok σ).pull false
    (show Strand σ (packed σ true stone) from stamp σ)).sub (shield_strand σ)

lemma dust_strand (σ) :
    Strand σ (fun z q θ x n =>
      (bow σ z q θ x).cov (orbit σ z q θ x n) - blank (way σ) x ((atlas σ).dir z q θ x n).val) :=
  (fit σ).cov_strand.sub
    ((Strand.const dt).sub ((Strand.const _).smul (Strand.factor.smul
      ((Strand.const _).event (dir_strand σ)))))

lemma core_strand (σ) :
    Strand σ (fun z q θ x n => core Lens.tri x ((atlas σ).dir z q θ x n).val) :=
  (Strand.const _).event (body_strand.smul (mulVec_strand (Strand.const _) (dir_strand σ)))

namespace Shot

variable (S : Shot σ)

/-! ## Along the ray

`shift` lets us vary the evaluation point radially along the ray.
We split `metric` into Schwarzschild comparison and error `sky`;
for the latter we can get an Euler derivative estimate by comparing
with the pilot contribution `fleck`. The evaluation point `seat`
in the pilot uses the *actual* coordinate of the ray, not a radial
ray; thus the estimate on the metric comparison transfers with no
loss due to the displacement itself. -/

def metric := stone S.z S.θ S.event
def sky := S.metric - shield S.x S.dir.val
def seat := core Lens.tri S.x S.dir.val
def fleck := blockChip Beacon.pilot Lens.tri S.seat

lemma seat_rad : srad S.seat = bodyR S.x :=
  core_rad (clean S.hx) fitted.frame S.dir.prop

lemma seat_price {a} (h : Price a (bodyR S.x)) : Price a S.seat := by
  exact Price.zero.ktx (by zprice [h, sphere_price S.dir, fitted.frame.trans.price])

lemma seat_three : 3 ≤ srad S.seat :=
  S.seat_rad ▸ (lane_three w₀ S.hx).le

lemma fleck_cost {a} (h : ExactPrice (-a) (bodyR S.x)) :
    Cost (-a) (s 260 + a) (blockChip Beacon.pilot Lens.tri) S.seat :=
  fitted.block_cost (by rwa [S.seat_rad]) S.seat_three

lemma area : ∃ a ≥ (0 : ℝ), ExactPrice (-a) (bodyR S.x) := by
  obtain ⟨a, h⟩ := exists_exact (clean S.hx).body_pos.ne'
  exact ⟨-a, by zprice [h, (clean S.hx).body_low], by rwa [neg_neg]⟩

lemma sky_fleck_price : Price (s 430) (S.sky - S.fleck) := by
  obtain ⟨_, h⟩ := armed S.vol (.top _)
  let t := (face σ)⌜S.toPage⌝ S.x S.dir + pitch * (jog (atlas σ).d)⌜S.toPage⌝ S.x S.n
  rcases far_or_near cap S.hx with hf|hn
  · obtain ⟨a, _, ha⟩ := S.area
    exact (h.far_shield_pair S.θ t S.dir hf).diff.sub ((S.fleck_cost ha).value.mono
      (by zprice [ha, far_body h.tier hf]))
  · rw [sky, sub_sub]
    exact (h.near_chip S.θ t S.dir hn).mono (by price [])

open Classical in
def shift (y : K) : Shot σ where
  toPage := S.toPage
  n := S.n
  x := if y ∈ path then y else S.x
  hx := by split <;> first | assumption | exact S.hx

lemma shift_x {y} (hy : y ∈ path) : (S.shift y).x = y := ite_eq_left hy

lemma shift_self : S.shift S.x = S := by simp [shift, S.hx]

lemma stay : relBall (s 402) S.x ⊆ path :=
  ((orbit_strand σ).vista S.vol).stay _ S.hx

lemma wide {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : Sheet A} (hf : Strand σ f) :
    Hol (fun y => f⌜S.toPage⌝ (S.shift y).x S.n) (relBall (s 402) S.x) :=
  ((hf.vista S.vol).radial _ S.price _ _ S.hx S.n).congr
    fun _ hy => by rw [S.shift_x (S.stay hy)]

lemma seat_hol : Hol (fun y => (S.shift y).seat) (relBall (s 402) S.x) :=
  S.wide (core_strand σ)

lemma seat_stay {a} (ha : ExactPrice (-a) (bodyR S.x)) :
    Set.MapsTo (fun y => (S.shift y).seat) (relBall (s 405) S.x) (disc (w-a) S.seat) := by
  have h y (hy : y ∈ relBall (s 402) S.x) : Price (-a) (S.shift y).seat := by
    apply (S.shift y).seat_price
    rw [S.shift_x (S.stay hy)]
    zprice [ha, mem_relBall.mp ((bodyR_rel (clean S.hx).sector (clean (S.stay hy)).sector).mpr hy)]
  obtain ⟨b, hb⟩ := exists_exact (clean S.hx).pos.ne'
  have k := S.seat_hol
  intro y hy
  have hy' := relBall_anti (show (s 402 : ℝ) ≤ s 405 by price []) hy
  rw [relBall_eq_kBall _ hb, kBall_eq_disc] at k h hy hy'
  have d := k.price_sub_disc h hy' mem_disc_self (mem_disc.mp hy).price
  rw [shift_self] at d
  exact d.high (by price [w₁])

lemma fleck_hol : Hol (fun y => (S.shift y).fleck) (relBall (s 405) S.x) :=
  let ⟨_, _, ha⟩ := S.area
  (fitted.block_hol (by rwa [S.seat_rad]) S.seat_three).comp
    (S.seat_hol.mono (relBall_anti (by price []))) (S.seat_stay ha)

lemma shift_eq : Filter.EventuallyEq (nhdsZ S.x) id (fun y => (S.shift y).x) :=
  (path_mem_nhds S.hx).mono (fun _ hy => (S.shift_x hy).symm)

lemma dir_rate : Rate 0 S.x (fun y => (S.shift y).dir.val) := by
  refine ⟨sphere_price _, _, ((runs σ S.toPage S.n).has S.hx).fst.congr ?_, ?_⟩
  · filter_upwards [path_mem_nhds S.hx] with y hy
    rw [dir_val, state, S.shift_x hy]; rfl
  · exact ((fit σ).field_pays S.toPage _ S.hx S.n).1

lemma rate_x {p} {f : K → K} (h : Rate p S.x f) :
    Rate p S.x (fun y => f (S.shift y).x) :=
  h.congr (S.shift_eq.fun_comp f)

lemma seat_rate {a} (h : Price a (bodyR S.x)) :
    Rate a S.x (fun y => (S.shift y).seat) :=
  (Rate.const .zero).event (((S.rate_x (Rate.body_radius S.hx h)).smul
    ((Rate.const fitted.frame.trans.price).mulVec S.dir_rate)).mono (by price []))

lemma fleck_rate : Rate 4000 S.x (fun y => (S.shift y).fleck) := by
  obtain ⟨a, ha, e⟩ := S.area
  obtain ⟨_, _, d, h⟩ := S.seat_rate e.price
  have k := S.fleck_cost e
  rw [← shift_self S] at k
  exact Rate.mono ⟨k.value, _, d.comp k.reg, k.first h⟩ (by price [ha])

lemma sky_rate : Rate 4000 S.x (fun y => (S.shift y).sky) := by
  have h : Hol (fun y => (S.shift y).sky) (relBall (s 402) S.x) := S.wide (sky_strand σ)
  simpa only [sub_add_cancel] using (Rate.by_ball S.hx
    ((h.mono (relBall_anti (by price []))).sub S.fleck_hol)
    (fun _ _ => sky_fleck_price _)).add S.fleck_rate

lemma dust_rate : Rate 4000 S.x (fun y => (S.shift y).dust) := by
  have h : Hol (fun y => (S.shift y).dust) (relBall (s 402) S.x) := S.wide (dust_strand σ)
  exact Rate.by_ball S.hx (h.mono (relBall_anti (by price []))) (fun _ _ =>
    (dust_price _).mono (by price []))

lemma jacobi_rate {v} (hv : Price 0 v) :
    Rate 4000 S.x (fun y => ((S.shift y).jacobi v).1 - tangent S.n.val v) ∧
    Rate 4000 S.x (fun y => ((S.shift y).jacobi v).2.2) := by
  have k : HasDifZ (fun y => (S.shift y).jacobi v) S.x S.x.sin _ :=
    (jac_euler σ S.toPage S.hx S.n v).congr (S.shift_eq.fun_comp
      (fun y => (jac σ v)⌜S.toPage⌝ y S.n))
  have d := jac_rate σ S.toPage S.hx S.n hv
  exact ⟨⟨((S.shift _).jacobi_pair hv).diff, _, k.fst.sub (.const _), d.1.sub Price.zero⟩,
    ⟨jacobi_value _ hv, _, k.snd.snd, d.2.2⟩⟩

lemma jacobi_cheap {v} (hv : Price 0 v) : Rate 0 S.x (fun y => ((S.shift y).jacobi v).1) := by
  simpa only [sub_add_cancel] using
    (S.jacobi_rate hv).1.cheap.add (Rate.const (S.tangent_price hv))

lemma time_rate {v} (hv : Price 0 v) : Rate 4000 S.x (fun y => (S.shift y).aimVec v 0) := by
  simp only [aim_time]
  exact ((((S.rate_x (Rate.factor S.hx)).mul (S.rate_x (Rate.costly S.hx))).mul
    (S.jacobi_rate hv).2).mono (by norm_num)).sub
      ((S.dust_rate.space.dot (S.jacobi_cheap hv)).mono (by norm_num))

lemma aim_rate {v} (hv : Price 0 v) : Rate 0 S.x (fun y => (S.shift y).aimVec v) :=
  ((S.time_rate hv).cheap.event (S.jacobi_cheap hv)).congr
    (Filter.Eventually.of_forall fun y => by beta_reduce; rw [← (S.shift y).aim_space, ktx_ksp])

def gram (v w) :=
  let t := (stereo S.x)⁻¹
  (t • S.aimVec v) ⬝ᵥ (S.metric *ᵥ (t • S.aimVec w))

/-- Correction to the normalized angular metric due to deviation
from model spacetime metric and time tilt of the Jacobi fields. -/
def gramError (v w) :=
  (stereo S.x)⁻¹ * (stereo S.x)⁻¹ * (
    S.aimVec v ⬝ᵥ (S.sky *ᵥ S.aimVec w) +
    S.aimVec v 0 * (-black S.x * S.aimVec w 0))

lemma gram_eq (v w) :
    S.gram v w = S.gramError v w + (S.jacobi v).1 ⬝ᵥ (S.jacobi w).1 := by
  have e : S.aimVec v ⬝ᵥ (shield S.x S.dir.val *ᵥ S.aimVec w) =
      S.aimVec v 0 * (-black S.x * S.aimVec w 0) +
      stereo S.x ^ 2 * ((S.jacobi v).1 ⬝ᵥ (S.jacobi w).1) := by
    conv_lhs => rw [← ktx_ksp (S.aimVec v), ← ktx_ksp (S.aimVec w)]
    rw [shield, tripod_ktx, S.aim_space, S.aim_space, S.aim_orth, mul_zero, zero_smul, add_zero,
      ktx_dotProduct, dotProduct_smul, smul_eq_mul]
  dsimp only [gram, gramError, sky]
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    Matrix.sub_mulVec, dotProduct_sub, e]
  field_simp [(clean S.hx).stereo_exact.ne_zero]
  ring

lemma gramError_rate {v w} (hv : Price 0 v) (hw : Price 0 w) :
    Rate 4000 S.x (fun y => (S.shift y).gramError v w) := by
  have a := S.rate_x (Rate.factor_inv S.hx)
  exact ((a.mul a).mul
    (((S.aim_rate hv).dot (S.sky_rate.mulVec (S.aim_rate hw))).add
      (((S.time_rate hv).mul ((S.rate_x (Rate.lapse S.hx)).neg.mul
        (S.time_rate hw))).mono (by norm_num)))).mono (by norm_num)

lemma gram_rate {v w} (hv : Price 0 v) (hw : Price 0 w) :
    Rate 4000 S.x (fun y => (S.shift y).gram v w - tangent S.n.val v ⬝ᵥ tangent S.n.val w) :=
  (((S.gramError_rate hv hw).add
    (((S.jacobi_rate hv).1.dot (S.jacobi_cheap hw)).mono (by norm_num))).add
    (((Rate.const (S.tangent_price hv)).dot (S.jacobi_rate hw).1).mono (by norm_num))).congr
      (Filter.Eventually.of_forall fun y => by
        beta_reduce; rw [sub_dotProduct, dotProduct_sub, gram_eq]; abel)

end Shot

/-! ## Aperture -/

lemma shot_label {z : Dial} {θ : Phase} {a} (hz : Vol z) (ha : (θ, a) ∈ rect σ false z) :
    ∃ S : Shot σ, z = S.z ∧ θ = S.θ ∧ a = S.label :=
  ⟨⟨⟨_, _, θ, hz, ha.2⟩, _, rayUnit a, ha.1⟩, rfl, rfl, (pack_off σ false z θ a).symm⟩

lemma shot_event {z : Dial} {θ : Phase} {a} (hz : Vol z) (ha : (θ, a) ∈ rect σ true z) :
    ∃ S : Shot σ, z = S.z ∧ θ = S.θ ∧ a = S.event := by
  obtain ⟨S, rfl, rfl, e⟩ := shot_label hz ((atlas_ok σ).maps hz ha)
  refine ⟨S, rfl, rfl, ?_⟩
  rw [← S.forward_eq, ← e]
  exact ((atlas_ok σ).inverse hz ha).symm

lemma leg_sign (σ) : KSph.sign σ = (way σ).val := by cases σ <;> rfl

lemma black_rt (x) : 1 - massUnit / rt x = black x := by
  rw [black, rt, bodyR, inv_div, div_div_eq_mul_div]
  ring

lemma Shot.approx (S : Shot σ) :
    Passage.approx σ S.event = blade (way σ) S.x S.dir.val := by
  have e : srad S.event = rt S.x := srad_pack _ _ _ _ _ _ _ S.hx
  rw [Passage.approx, S.event_dr, S.event_factor, e, leg_sign, ← massUnit, black_rt,
    blade, stick, smul_smul, div_eq_mul_inv, mul_right_comm]

lemma Shot.tang (S : Shot σ) (v) : Wire.tang S.label v = tangent S.n.val v := by
  rw [Wire.tang, Shot.label, sdir_pack _ _ _ _ _ _ _ S.hx, tangent]

abbrev wound (pen : Pencil K) : Wire where
  pen := pen
  change σ := (atlas σ).change

variable (pen : Pencil K)

lemma screen_strand (σ v) :
    letI := wound pen; Strung σ false (Wire.screen σ v) := by
  let := wound pen
  have c : Strung σ false (Wire.change σ false) := (atlas_ok σ).change_strung false
  have f : Strand σ (packed σ false (Wire.change σ false)) := c
  refine (Strand.factor_inv.smul (Strand.radius_inv.smul
    (f.spin (Strand.const v)))).congr fun z hz q hq θ x hx n => ?_
  change (stereo x)⁻¹ • ((rt x)⁻¹ • _) = Wire.screen σ v z θ (pack σ false z q θ x n)
  rw [Wire.screen, Wire.tang, factor_pack _ _ _ _ _ _ _ hx, sdir_pack _ _ _ _ _ _ _ hx,
    ← angle_response c hz hq θ hx n v, angVec_label,
    (pack_at c hz hq θ hx n).difZ_dir_smul, inv_smul_smul₀ (rt_pos hx).ne', tangent]

lemma gram_strand (σ v w) :
    letI := wound pen; Strung σ false (Wire.gram σ v w) := by
  let := wound pen
  have s (d) : Strand σ (packed σ false (Wire.screen σ d)) := screen_strand pen σ d
  have g : Strand σ (packed σ false (fun z θ a => stone z θ (Wire.change σ false z θ a))) :=
    (atlas_ok σ).pull_cell false (stamp σ)
  exact (s v).dot (mulVec_strand g (s w))

lemma Shot.screen_eq (S : Shot σ) (v) :
    letI := wound pen; Wire.screen σ v S.z S.θ S.label = (stereo S.x)⁻¹ • S.aimVec v := by
  let := wound pen
  rw [Wire.screen, S.tang, label, factor_pack _ _ _ _ _ _ _ S.hx]; rfl

lemma Shot.wire_gram (S : Shot σ) (v w) :
    letI := wound pen; Wire.gram σ v w S.z S.θ S.label = S.gram v w := by
  let := wound pen
  have e : Wire.change σ false S.z S.θ S.label = S.event := S.forward_eq
  rw [Wire.gram, e, S.screen_eq pen, S.screen_eq pen]
  rfl

lemma Shot.label_euler (S : Shot σ) :
    HasDifZ (fun y => (S.shift y).label) S.x S.x.sin (srad S.label • dr S.label) := by
  have d := rt_dif S.hx 1
  rw [one_mul, mul_one] at d
  have h := ktx_has (.const S.q) (((rt_at S.hx).hasDifZ S.x.sin).smul (.const S.n.val))
  rw [d, smul_zero, add_zero] at h
  rw [S.label_dr, label, srad_pack _ _ _ _ _ _ _ S.hx, ← ktx_smul, mul_zero]
  exact h.congr (S.shift_eq.fun_comp (fun y => ktx S.q (rt y • S.n.val)))

lemma Shot.gram_euler (S : Shot σ) {v w} (hv : Price 0 v) (hw : Price 0 w) :
    letI := wound pen
    Price 4000 (difZ (Wire.gram σ v w S.z S.θ) S.label (srad S.label • dr S.label)) := by
  let := wound pen
  obtain ⟨_, r, d, h⟩ := S.gram_rate hv hw
  have g := S.label_euler.comp (g := Wire.gram σ v w S.z S.θ)
    (by rw [S.shift_self]; exact field_at (gram_strand pen σ v w) S.vol S.label_mem)
  rw [S.shift_self] at g
  have e := (g.sub (.const _)).uniq (d.congr (Filter.Eventually.of_forall fun y =>
    congrArg (· - _) ((S.shift y).wire_gram pen v w).symm))
  rw [sub_zero] at e
  exact e.symm ▸ h

theorem aperture (σ) :
    letI := wound pen; ∀ z θ, Vol z → Aperture σ z θ := by
  let := wound pen
  intro z θ hz
  exact {
    maps h := (atlas_ok σ).maps hz h
    rad h := (atlas σ).radius h
    inverse h := (atlas_ok σ).inverse hz h
    wall space q n h := (atlas_ok σ).wall_map space ⟨_, _, θ, hz, h⟩ n
    offset h := (atlas_ok σ).offset hz h
    null h := by
      obtain ⟨S, rfl, rfl, rfl⟩ := shot_event hz h
      have e : Wire.change σ true S.z S.θ S.event = S.label := S.back_eq
      rw [e]
      exact S.radial_back
    gradient h := by
      obtain ⟨S, rfl, rfl, rfl⟩ := shot_event hz h
      rw [S.approx]; exact S.gradient_pair.diff.mono (by norm_num)
    speed h := by
      obtain ⟨S, rfl, rfl, rfl⟩ := shot_event hz h
      rw [leg_sign, S.event_factor, ← sub_neg_eq_add, ← neg_div]
      exact S.speed_pair.diff.mono (by norm_num)
    gram h hv hw := by
      obtain ⟨S, rfl, rfl, rfl⟩ := shot_label hz h
      rw [S.tang, S.tang, S.wire_gram pen]
      have g := (S.gram_rate hv hw).1
      simp only [S.shift_self] at g
      exact g.mono (by norm_num)
    gram_euler h hv hw := by
      obtain ⟨S, rfl, rfl, rfl⟩ := shot_label hz h
      exact (S.gram_euler pen hv hw).mono (by norm_num)
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart
