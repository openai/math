module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Carrier momentum

Price control of the E cone on a gateway. Also some geometry estimates
from chance validity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide J RoadRates
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Frame estimates -/

namespace Radar
open Geo Geo.Meridian Matrix

omit [Request] [Design] [Forecast]

variable {g : KMat 4 4}

theorem gram_price : Price 0 (nullGram : KMat 4 4) := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | exact Price.zero | exact Price.one | exact Price.one.neg

theorem inverse_price {s} (h : IsFrame g s) : Price 0 g⁻¹ := by
  rw [h.g_inv]
  have pt : Price 0 (frame g s)ᵀ := fun i j => h.price j i
  simpa only [zero_add] using (h.price.matMul gram_price).matMul pt

theorem inverse_radial {s} (h : IsFrame g s) : Low 0 (g⁻¹ 2 2) := by
  let f := frame g s
  have he (v : Fin 4 → K) : f 2 ⬝ᵥ v = f 2 3 * v 3 := by
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ (3 : Fin 4)) ?_
    intro i _ hi
    rw [show f 2 i = 0 from h.tangent i hi, zero_mul]
  have hv : g⁻¹ 2 2 = f 2 3 * f 2 3 := by
    rw [h.g_inv, mul_assoc]
    change f 2 ⬝ᵥ (fun i => ((nullGram : KMat 4 4) * fᵀ) i 2) = _
    rw [he]
    have h3 : ((nullGram : KMat 4 4) * fᵀ) 3 2 = f 2 3 := by
      change nullGram 3 ⬝ᵥ f 2 = _
      rw [dotProduct_comm, he, show nullGram 3 3 = (1 : K) from rfl, mul_one]
    rw [h3]
  have f3 : 1/2 ≤ f 2 3 := by
    have b : -(0.01 : K) ≤ f 2 3 - 1 := (abs_le.mp (h.bound 2 3)).1
    linarith only [b]
  have l : Low 0 (f 2 3) := by
    refine Low.of_abs_le (a := 1/2) (by zprice []) ?_
    rw [abs_of_pos (by norm_num : 0 < (1/2 : K))]
    exact f3.trans (le_abs_self _)
  rw [hv]
  simpa only [zero_add] using l.mul l

private theorem dot_pick {v w : KV 4} {p : ℝ}
    (h : Price p (v ⬝ᵥ w)) {i} (l : Low 0 (w i))
    (rest : ∀ j, j ≠ i → Price p (v j * w j)) : Price p (v i) := by
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have t := h.sub (Price.sum (s := Finset.univ.erase i) (fun j hj =>
    rest j (Finset.ne_of_mem_erase hj)))
  rw [add_sub_cancel_right] at t
  simpa only [sub_zero, mul_div_cancel_right₀ _ l.ne_zero] using t.div l

omit [Zoom] in
private theorem bootstrap_pos {α : Type} [Prices α] [AddCommGroup α]
    [PriceGroup α] [PriceFinite α] {x : α} {p : ℝ} (hp : 0 < p)
    (step : ∀ q : ℝ, q ≤ 0 → Price q x → Price (p + q) x) :
    Price p x := by
  suffices Price 0 x by simpa using step 0 le_rfl this
  by_cases h : x = 0
  · rw [h]; exact .zero
  obtain ⟨q, hq⟩ := exists_exact h
  rcases le_or_gt 0 q with h | h
  · exact hq.price.mono h
  exact (not_le_of_gt (lt_add_of_pos_left q hp)
    ((step q h.le hq.price).le hq.low)).elim

/-- Two covectors with almost matching readings on the time/axis translations,
almost matching quadratic norms, and approximately tangent to a depth level.
The meridian speed test excludes opposite sheets. -/
theorem catch_up {A : KMat 4 4} {x y u v : KV 4} {p : ℝ} (hp : 0 < p)
    (a : A.IsSymm) (e : A *ᵥ x = u) (f : A *ᵥ y = v)
    (hA : Price 0 A) (radial : Low 0 (A 2 2))
    (hv : Price 0 v)
    (speed : Low 0 ((u + v) 3))
    (time : Price p ((x - y) 0))
    (pitch : Price p ((x - y) 1))
    (ut : Price p (u 2)) (vt : Price p (v 2))
    (defect : Price p (x ⬝ᵥ u - y ⬝ᵥ v)) :
    Price p (x - y) := by
  apply bootstrap_pos hp
  intro q hq hd
  have pq : p + q ≤ p := add_le_of_nonpos_right hq
  have hsub : A *ᵥ (x - y) = u - v := by rw [mulVec_sub, e, f]
  have mix : x ⬝ᵥ v = y ⬝ᵥ u := by
    rw [← f, dotProduct_mulVec, ← mulVec_transpose, a.eq, e, dotProduct_comm]
  have key : Price (p + q) ((x - y) ⬝ᵥ (u + v)) := by
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, mix, add_comm (y ⬝ᵥ u) (y ⬝ᵥ v),
      add_sub_add_right_eq_sub]
    exact defect.mono pq
  have hs : Price q (u + v) := by
    have h := hA.mulVec hd
    rw [zero_add, hsub] at h
    simpa only [sub_add_cancel] using (h.add (hv.mono hq)).add (hv.mono hq)
  have h3 : Price (p + q) ((x - y) 3) := by
    refine dot_pick key speed ?_
    intro j h
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
    · exact time.mul (hs 0)
    · exact pitch.mul (hs 1)
    · rw [add_comm p]
      exact (hd 2).mul (ut.add vt)
  have lateral (i) (h : i ≠ 2) : Price (p + q) ((x - y) i) := by
    rcases show i = 0 ∨ i = 1 ∨ i = 3 by omega with rfl | rfl | rfl
    · exact time.mono pq
    · exact pitch.mono pq
    · exact h3
  intro i
  rcases eq_or_ne i 2 with rfl | h
  · refine dot_pick ?_ radial (fun i h => ?_)
    · rw [dotProduct_comm]
      change Price _ ((A *ᵥ _) 2)
      rw [hsub]
      exact (ut.sub vt).mono pq
    · simpa only [add_zero] using (lateral i h).mul (hA 2 i)
  · exact lateral i h

theorem forward_price {s} (h : IsFrame g s) : Price 0 (forward g s 0) :=
  fun i => h.price i 0

theorem metric_price (h : Close g) : Price 0 g := by
  have hm : Price 0 (mink : KMat 4 4) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first | exact Price.zero | exact Price.one | exact Price.one.neg
  intro i j
  have p : Price 0 (g i j - mink i j) :=
    (Price.one.of_abs_le ((h.bound i j).trans (by norm_num)))
  simpa only [sub_add_cancel] using p.add (hm i j)

theorem heading_price (h : Close g) {s} (fr : IsFrame g s) :
    Price 0 (heading g s 0) := by
  have hm := ((metric_price h).mulVec (forward_price fr)).neg
  rw [zero_add] at hm
  exact hm

variable [MeridianTheory]

theorem locks (h : Close g) {x v : KV 4} (e : g⁻¹ *ᵥ x = v)
    {p : ℝ} (hp : 0 < p) (speed : v 3 < -0.9)
    (time : x 0 = 1) (pitch : Price p (x 1))
    (radial : Price p (v 2)) (d : Price p (x ⬝ᵥ v)) :
    Price p (x - heading g false 0) ∧ Price 0 x ∧ Price 0 v := by
  have fr := MeridianTheory.isFrame h false
  have dir := MeridianTheory.isDirection h false (q := 0) (by norm_num)
  have hi := inverse_price fr
  have key : Price p (x - heading g false 0) := by
    refine catch_up hp (IsSymm.inv h.symm) e dir.dual hi (inverse_radial fr)
      (forward_price fr).neg ?_ ?_ ?_ radial ?_ ?_
    · apply Low.of_abs_le ExactPrice.one.low
      rw [abs_one, Pi.add_apply, Pi.neg_apply]
      have hb : -(0.01 : K) ≤ forward g false 0 3 - 1 :=
        (abs_le.mp (dir.forward_bound 3)).1
      refine le_trans ?_ (neg_le_abs _)
      linarith only [hb, speed]
    · rw [Pi.sub_apply, time, dir.leading, sub_self]
      exact .zero
    · rwa [Pi.sub_apply, dir.axial, zero_mul, sub_zero]
    · rw [Pi.neg_apply, dir.tangent, neg_zero]
      exact .zero
    · rwa [dotProduct_neg, dir.null, neg_zero, sub_zero]
  have hx := (key.mono hp.le).add (heading_price h fr)
  rw [sub_add_cancel] at hx
  exact ⟨key, hx, by simpa only [e, zero_add] using hi.mulVec hx⟩

end Radar

/-! ## Chirp calculus -/

namespace Chirp

variable {p : Chirp} {c : Chance} {u : KV 4} {r : ℝ}

def axial (p : Chirp) (c : Chance) : K := p.freq * c.b.pocketUnit / 3

theorem phase_eq (p : Chirp) (c : Chance) (a : KV 3) :
    p.phase c a = fun u => p.tempo c * u 0 + p.axial c * u 1 + p.space (u 2, u 3) +
      (p.tone * a 0 + p.freq * a 1) := by
  funext u
  change p.tone * (u 0 * c.b.pocketUnit * c.b.red + _) +
    p.freq * (u 1 * c.b.pocketUnit / 3 + _) + _ = _
  unfold tempo axial
  ring

theorem phase_hol {S : Set (KV 4)} {U : Set (K × K)} (h : Hol p.space U)
    (maps : Set.MapsTo (fun v => (v 2, v 3)) S U)
    (c : Chance) (a : KV 3) : Hol (p.phase c a) S := by
  rw [phase_eq]
  have hi (i : Fin 4) : Hol (fun v => v i) S := Hol.id.apply i
  refine .add (.add (.add (.mul (.const _) (hi 0)) (.mul (.const _) (hi 1))) ?_) (.const _)
  exact h.comp ((hi 2).pair (hi 3)) maps

theorem phase_disc (h : Hol p.space (disc r (u 2, u 3))) (c : Chance) (a : KV 3) :
    Hol (p.phase c a) (disc r u) := by
  refine phase_hol h (fun v hv => ?_) _ _
  have h' := mem_disc.mp hv
  exact high_prod_iff.mpr ⟨h'.apply 2, h'.apply 3⟩

theorem phase_at (h : HolAt p.space (u 2, u 3)) (c : Chance) (a : KV 3) :
    HolAt (p.phase c a) u :=
  let ⟨r, hr⟩ := h
  ⟨r, phase_disc hr c a⟩

variable [ArcTheory]

theorem momentum_hol {S : Set (KV 4)} (h : Hol (p.phase c 0) S) (wide : WideZ S) :
    Hol (p.momentum c) S :=
  hol_pi_iff.mpr fun _ => h.hol_difZ_const wide _

theorem momentum_disc (h : Hol p.space (disc r (u 2, u 3))) (c : Chance) :
    Hol (p.momentum c) (disc r u) :=
  momentum_hol (phase_disc h _ _) (.disc ..)

theorem difZ_phase (h : HolAt p.space (u 2, u 3)) (c : Chance) (a : KV 3) (v : KV 4) :
    difZ (p.phase c a) u v = p.tempo c * v 0 + p.axial c * v 1 +
      difZ p.space (u 2, u 3) (v 2, v 3) := by
  rw [phase_eq, ← add_zero (_ + difZ _ _ _)]
  apply HasDifZ.difZ
  have hi (i) : HasDifZ (fun w => w i) u v (v i) := HasDifZ.id.apply _
  exact ((((hi 0).const_smul _).add ((hi 1).const_smul _)).add
    (((hi 2).pair (hi 3)).comp h)).add (.const _)

theorem momentum_time (h : HolAt p.space (u 2, u 3)) (c : Chance) :
    p.momentum c u 0 = p.tempo c := by
  rw [momentum, difZ_phase h]
  change _ * 1 + _ * 0 + difZ _ _ 0 = _
  rw [mul_one, mul_zero, difZ_dir_zero, add_zero, add_zero]

theorem momentum_axial (h : HolAt p.space (u 2, u 3)) (c : Chance) :
    p.momentum c u 1 = p.axial c := by
  rw [momentum, difZ_phase h]
  change _ * 0 + _ * 1 + difZ _ _ 0 = _
  rw [mul_one, mul_zero, difZ_dir_zero, add_zero, zero_add]

theorem momentum_dot (h : HolAt p.space (u 2, u 3)) (c : Chance) (v : KV 4) (a : KV 3) :
    p.momentum c u ⬝ᵥ v = difZ (p.phase c a) u v := by
  have hat := phase_at h c 0
  rw [difZ_phase h, ← difZ_phase h c 0, dotProduct_comm]
  conv_rhs => arg 3; rw [← Finset.univ_sum_single v]
  rw [hat.difZ_dir_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (v i) : KV 4) = v i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e, hat.difZ_dir_smul]
  rfl

theorem momentum_space (h : HolAt p.space (u 2, u 3)) (c : Chance) (v : K × K) :
    p.momentum c u 2 * v.1 + p.momentum c u 3 * v.2 =
      difZ p.space (u 2, u 3) v := by
  have h' := momentum_dot h c ![0, 0, v.1, v.2] 0
  rw [dotProduct, Fin.sum_univ_four, difZ_phase h] at h'
  simpa using h'

theorem space_price {b y : ℝ} (h : HolAt p.space (u 2, u 3))
    (m : Price b (p.momentum c u)) {v} (hv : Price y v) :
    Price (b + y) (difZ p.space (u 2, u 3) v) := by
  rw [← momentum_space h c]
  exact ((m 2).mul hv.1).add ((m 3).mul hv.2)

end Chirp

namespace Front

variable {f : Front} {c : Chance} {u : KV 4}

theorem cone_def (f : Front) (c : Chance) :
    f.cone c = fun w => (f.tempo c)⁻¹ • f.chirp.momentum c w := by
  funext _ _
  rw [cone, div_eq_inv_mul]
  rfl

theorem tempo_ne (h : f.Sound c) : f.tempo c ≠ 0 := by
  intro he
  refine h.pitch.low.ne_zero ?_
  rw [pitch, he, div_zero]

theorem tempo_cone (h : f.Sound c) (u : KV 4) :
    f.tempo c • f.cone c u = f.chirp.momentum c u := by
  rw [cone_def, smul_inv_smul₀ (tempo_ne h)]

theorem Sound.space_at (h : f.Sound c) {z} (hz : f.Footprint c z) :
    HolAt f.chirp.space z :=
  ⟨_, h.space_hol hz⟩

variable [ArcTheory]

theorem Sound.cone_disc (h : f.Sound c) (hu : f.Footprint c (u 2, u 3)) :
    Hol (f.cone c) (disc c.flagFee u) := by
  rw [cone_def]
  exact Hol.smul (.const _) (f.chirp.momentum_disc (h.space_hol hu) c)

theorem Sound.cone_time (h : f.Sound c) (hu : f.Footprint c (u 2, u 3)) :
    f.cone c u 0 = 1 := by
  change f.chirp.momentum c u 0 / _ = _
  rw [Chirp.momentum_time (h.space_at hu)]
  exact div_self (tempo_ne h)

theorem Sound.cone_pitch (h : f.Sound c) (hu : f.Footprint c (u 2, u 3)) :
    f.cone c u 1 = f.pitch c := by
  change f.chirp.momentum c u 1 / _ = _
  rw [Chirp.momentum_axial (h.space_at hu)]
  rfl

theorem Sound.radar [Geo.MeridianTheory] (h : f.Sound c)
    (hu : f.Footprint c (u 2, u 3))
    (hg : Geo.Meridian.Close (c.b.gPocket u))
    (db : 0 < c.db)
    (t : Low (-0.001 * c.ω - 0.4 * c.db) (f.tempo c)) :
    Price (0.4 * c.db) (f.cone c u - Geo.heading (c.b.gPocket u) false 0) ∧
      Price 0 (f.cone c u) ∧ Price 0 (f.vector c u) := by
  have r := h.ray hu
  refine Radar.locks hg rfl (by positivity) r.direction (h.cone_time hu) ?_ ?_ ?_
  · rw [h.cone_pitch hu]
    exact h.pitch.price
  · exact r.transverse.price.mono (by linarith only [db])
  · have d := r.defect.div t
    rw [mul_div_cancel_left₀ _ (tempo_ne h), sub_sub_cancel] at d
    exact d

end Front

/-! ## Era scale estimates -/

namespace Chance.Valid
variable {c : Chance} (h : c.Valid)
include h

omit [Request] [Design] [Forecast] h in
theorem low_pos {w : ℝ} {x : K} (u : Pos w x) : Low w x := by
  simpa only [neg_neg, inv_inv] using u.inv.inv (inv_ne_zero u.pos.ne')

theorem annFee_exact : ExactPrice c.annFee c.b.a :=
  exact_price h.regular.a.pos.ne'

theorem annFee_lo : -geo c.y ≤ c.annFee :=
  h.regular.a.val.le h.annFee_exact.low

theorem annFee_hi : c.annFee ≤ geo c.y :=
  h.annFee_exact.price.le (low_pos h.regular.a)

theorem room : c.Room :=
  ⟨le_trans (by eprice [c.y.pos]) h.annFee_lo,
    h.annFee_hi.trans (by eprice [c.y.pos])⟩

theorem red_exact : ExactPrice 0 c.b.red := by
  rw [h.regular.red]; zprice []

theorem unit_price : Price (-(2 * geo c.y)) c.b.pocketUnit :=
  (h.regular.len.val.div (low_pos h.regular.a)).mono (by linarith only)

theorem unit_low : Low (2 * geo c.y) c.b.pocketUnit :=
  ((low_pos h.regular.len).div h.regular.a.val h.regular.a.pos.ne').mono (by linarith only)

theorem quiet : c.b.Quiet c.b.pdag :=
  h.regular.pdag.trans_lt (by linarith only [h.regular.quiet.pos])

theorem ell_range : 1 / 2 < c.b.ℓ c.b.pdag ∧ c.b.ℓ c.b.pdag < 2 :=
  h.regular.ℓ_pos (h.regular.near_wide (h.regular.quiet_near h.quiet))

theorem ell_pos : 0 < c.b.ℓ c.b.pdag :=
  lt_trans (by norm_num) h.ell_range.1

theorem ell_exact : ExactPrice 0 (c.b.ℓ c.b.pdag) := by
  constructor
  · refine Price.of_abs_le (a := c.b.ℓ c.b.pdag) (b := 2) (by zprice []) ?_
    rw [abs_of_pos h.ell_pos, abs_of_pos (by norm_num : (0 : K) < 2)]
    exact h.ell_range.2.le
  · refine Low.of_abs_le (a := 1/2) (by zprice []) ?_
    rw [abs_of_pos h.ell_pos, abs_of_pos (by norm_num : (0 : K) < 1/2)]
    exact h.ell_range.1.le

theorem cu_pos : 0 < c.b.cu c.b.pdag :=
  div_pos h.regular.vz.pos h.ell_pos

theorem cu_price : Price (-geo c.y) (c.b.cu c.b.pdag) :=
  (h.regular.vz.val.div h.ell_exact.low).mono (by rw [sub_zero])

theorem cu_low : Low (geo c.y) (c.b.cu c.b.pdag) :=
  ((low_pos h.regular.vz).div h.ell_exact.price h.ell_pos.ne').mono (by rw [sub_zero])

theorem mz_low : Low 0 c.mz := by
  refine ExactPrice.one.low.of_abs_le ?_
  rw [abs_of_pos h.mz_pos, abs_one]
  simpa only [zero_add] using IntK.add_one_le .zero h.mz_int h.mz_pos

theorem scale_pos : 0 < c.G * c.mz * c.b.cu c.b.pdag := (mon_pos _).trans_le h.G_lo

theorem scale_exact : ExactPrice (-c.ω) (c.G * c.mz * c.b.cu c.b.pdag) := by
  constructor
  · refine Price.of_abs_le (b := 2 * mon (-c.ω)) (by zprice []) ?_
    rw [abs_of_pos h.scale_pos]
    exact h.G_hi.trans (le_abs_self _)
  · refine Low.of_abs_le (a := mon (-c.ω)) (by zprice []) ?_
    rw [abs_of_pos (mon_pos _)]
    exact h.G_lo.trans (le_abs_self _)

theorem G_pos : 0 < c.G :=
  pos_of_mul_pos_left (pos_of_mul_pos_left h.scale_pos h.cu_pos.le) h.mz_pos.le

theorem ref_price : Price (-c.ω - geo c.y) (c.G * c.mz) := by
  simpa only [mul_div_cancel_right₀ _ h.cu_pos.ne'] using h.scale_exact.price.div h.cu_low

theorem ref_low : Low (-c.ω + geo c.y) (c.G * c.mz) := by
  simpa only [mul_div_cancel_right₀ _ h.cu_pos.ne', sub_neg_eq_add] using
    h.scale_exact.low.div h.cu_price h.cu_pos.ne'

theorem G_price : Price (-c.ω - 2 * geo c.y) c.G := by
  have a := h.ref_price.div h.mz_low
  rw [mul_div_cancel_right₀ _ h.mz_pos.ne'] at a
  exact a.mono (by eprice [c.y.pos])

theorem G_low : Low (-c.ω + 2 * geo c.y) c.G := by
  have a := h.ref_low.div h.mz_price h.mz_pos.ne'
  rw [mul_div_cancel_right₀ _ h.mz_pos.ne'] at a
  exact a.mono (by linarith only)

theorem quiet_depth {x} (a : High (2 * geo c.y) x) : c.b.Quiet (c.b.atDepth x) := by
  have cost := a.div (low_pos h.regular.a)
  have hx : |x / c.b.a| < c.b.quiet / 2 := by
    conv_rhs => rw [← abs_of_pos (half_pos h.regular.quiet.pos)]
    exact cost.abs_lt (by zprice [low_pos h.regular.quiet])
  rw [Spine.Quiet, Ann.atDepth, add_sub_right_comm]
  refine lt_of_le_of_lt (abs_add_le ..) ?_
  linarith only [hx, h.regular.pdag, h.regular.quiet.pos]

theorem band_depth {u : KV 4} (a : High (2 * geo c.y) (u 2)) :
    u ∈ c.b.pocketBand :=
  h.regular.near_wide (h.regular.quiet_near (h.quiet_depth a))

theorem flag_pocket {u : KV 4} (a : Price c.flagFee (u 2)) : u ∈ c.b.pocketBand :=
  h.band_depth (a.high (by eprice [c.y.pos]))

theorem close_band {u} (m : u ∈ c.b.pocketBand) :
    Geo.Meridian.Close (c.b.gPocket u) := by
  refine ⟨h.regular.pocket_symm m, fun i j => ?_⟩
  rw [show Geo.Meridian.mink = keta 4 by
    ext i j; fin_cases i <;> fin_cases j <;> rfl]
  exact (h.regular.close m i j).trans (by norm_num)

theorem flag_close {u : KV 4} (a : Price c.flagFee (u 2)) :
    Geo.Meridian.Close (c.b.gPocket u) :=
  h.close_band (h.flag_pocket a)

end Chance.Valid

/-! ## The charge unit -/

namespace Circuit.Near
omit [Request] [Design] [Forecast]
variable {α : Type} {q : α → K} {G : K}

theorem pos (h : Circuit.Near q G) (g : 0 < G) (i : α) : 0 < q i := by
  obtain ⟨M, hm, hr⟩ := h
  have m : 0 < K.real M := by simpa using K.real_strictMono hm
  exact pos_of_mul_pos_right (g.trans_le (hr i).1) m.le

theorem exact (h : Circuit.Near q G) (g : 0 < G) (i : α) : ExactPrice 0 (q i / G) := by
  have u := h.pos g i
  obtain ⟨M, hm, hr⟩ := h
  have m : 0 < K.real M := by simpa using K.real_strictMono hm
  have e := ExactPrice.real hm.ne'
  constructor
  · refine e.price.of_abs_le ?_
    rw [abs_of_pos (div_pos u g), abs_of_pos m]
    exact (div_le_iff₀ g).mpr (hr i).2
  · refine Low.of_abs_le (a := (K.real M)⁻¹) (by zprice [e]) ?_
    rw [abs_of_pos (div_pos u g), abs_of_pos (inv_pos.mpr m)]
    exact (inv_le_comm₀ m (div_pos u g)).mpr (by
      rw [inv_div]
      exact (div_le_iff₀ u).mpr (hr i).1)

end Circuit.Near

namespace Kiosk.Good
variable {k : Kiosk} {H} (h : k.Good H) (v : k.c.Valid)
include h v

theorem qty_pos (i) : 0 < k.circuit.qty i := h.ok.near.pos v.G_pos i

theorem qty_ratio (i) : ExactPrice 0 (k.circuit.qty i / k.c.G) :=
  h.ok.near.exact v.G_pos i

theorem qty_price (i) : Price (-k.c.ω - 2 * geo k.c.y) (k.circuit.qty i) := by
  simpa only [zero_add, div_mul_cancel₀ _ v.G_pos.ne'] using
    (h.qty_ratio v i).price.mul v.G_price

theorem qty_low (i) : Low (-k.c.ω + 2 * geo k.c.y) (k.circuit.qty i) := by
  simpa only [zero_add, div_mul_cancel₀ _ v.G_pos.ne'] using
    (h.qty_ratio v i).low.mul v.G_low

end Kiosk.Good

/-! ## Carrier bounds -/

namespace Front

structure Sized (f : Front) (c : Chance) : Prop where
  ratio : ExactPrice 0 (f.freq / c.mz / c.G)
  freq_price : Price (-c.ω - geo c.y) f.freq
  freq_low : Low (-c.ω + geo c.y) f.freq
  tone_price : Price (-c.ω - 0.4 * c.db - geo c.y) f.tone
  tone_low : Low (-c.ω - 0.4 * c.db + geo c.y) f.tone
  tempo_price : Price (-c.ω - 0.4 * c.db - 3 * geo c.y) (f.tempo c)
  tempo_low : Low (-c.ω - 0.4 * c.db + 3 * geo c.y) (f.tempo c)
  heading {u : KV 4} : f.Footprint c (u 2, u 3) →
    Price (0.4 * c.db) (f.cone c u - Geo.heading (c.b.gPocket u) false 0)
  cone {u : KV 4} : f.Footprint c (u 2, u 3) → Price 0 (f.cone c u)
  vector {u : KV 4} : f.Footprint c (u 2, u 3) → Price 0 (f.vector c u)
  hess {u : KV 4} : f.Footprint c (u 2, u 3) →
    ∀ {e}, Price 0 e → Price (-c.flagFee) (difZ (f.cone c) u e)
  space {z} : f.Footprint c z →
    ∀ {e}, Price 0 e → Price (-2 * c.ω) (difZ f.space z e)

variable {f : Front} {c : Chance}

theorem tone_of_pitch (h : f.Sound c) (v : c.Valid) :
    f.tone = f.freq / (f.pitch c * (3 * c.b.red)) := by
  rw [eq_div_iff (mul_ne_zero h.pitch.low.ne_zero
    (mul_ne_zero (by norm_num) v.regular.red_pos.ne'))]
  rw [pitch, tempo]
  field_simp [v.regular.red_pos.ne', v.regular.pocketUnit_pos.ne', h.tone_pos.ne']

theorem Sound.sized [ArcTheory] [Geo.MeridianTheory] (h : f.Sound c) (v : c.Valid)
    (r : ExactPrice 0 (f.freq / c.mz / c.G)) : f.Sized c := by
  have r' := r
  rw [← div_mul_eq_div_div, mul_comm c.mz] at r'
  have ne := mul_ne_zero v.G_pos.ne' v.mz_pos.ne'
  have fp := r'.price.mul v.ref_price
  have fl := r'.low.mul v.ref_low
  rw [zero_add, div_mul_cancel₀ _ ne] at fp fl
  have p : ExactPrice (0.4 * c.db) (f.pitch c * (3 * c.b.red)) := by
    zprice [h.pitch, v.red_exact]
  have tp : Price (-c.ω - 0.4 * c.db - geo c.y) f.tone := by
    rw [tone_of_pitch h v]
    zprice [fp, p]
  have tl : Low (-c.ω - 0.4 * c.db + geo c.y) f.tone := by
    rw [tone_of_pitch h v]
    zprice [fl, p]
  have ep : Price (-c.ω - 0.4 * c.db - 3 * geo c.y) (f.tempo c) := by
    rw [tempo]; zprice [tp, v.unit_price, v.red_exact]
  have el : Low (-c.ω - 0.4 * c.db + 3 * geo c.y) (f.tempo c) := by
    rw [tempo]; zprice [tl, v.unit_low, v.red_exact]
  have lock {u : KV 4} (hu : f.Footprint c (u 2, u 3)) :=
    h.radar hu (v.flag_close hu.1) (by eprice [c.y.pos]) (el.mono (by eprice [c.y.pos]))
  refine ⟨r, fp, fl, tp, tl, ep, el, fun hu => (lock hu).1, fun hu => (lock hu).2.1,
    fun hu => (lock hu).2.2, ?_, ?_⟩
  · intro u hu e he
    have hp (x) (hx : x ∈ disc c.flagFee u) : Price 0 (f.cone c x) := by
      have a := (mem_disc.mp hx).price
      exact (lock (hu.move ((a 2).pair (a 3)))).2.1
    simpa using (h.cone_disc hu).price_difZ_disc hp (mem_disc_self ..) he
  · intro z hz e he
    let u : KV 4 := ![0, 0, z.1, z.2]
    have m : Price (-2 * c.ω) (f.chirp.momentum c u) := by
      rw [← tempo_cone h]
      have t₁ : c.db ≤ c.ω := by eprice [c.y.pos]
      have t₂ : 10 * geo c.y ≤ c.ω := by eprice [c.y.pos]
      exact (ep.smul (lock (u := u) hz).2.1).mono (by
        linarith only [t₁, t₂, v.regular.width])
    have t := Chirp.space_price (u := u) (h.space_at hz) m he
    rw [add_zero] at t
    exact t

end Front

theorem Choir.External.sized [ArcTheory] [Geo.MeridianTheory] {c : Chance} {s : Choir}
    (h : s.External c) (v : c.Valid) (i : s.Voice) : (s.front i).Sized c := by
  refine (h.valid i).sized v ?_
  obtain ⟨a, b⟩ := h.comparable i
  constructor
  · refine Price.of_abs_le (b := 10) (by zprice []) ?_
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) a)]
    exact b.trans (le_abs_self _)
  · refine Low.of_abs_le (a := 1/10) (by zprice []) ?_
    rw [abs_of_pos (by norm_num : 0 < (1 : K) / 10)]
    exact a.trans (le_abs_self _)

namespace Gateway.Won
variable {f : Gateway} (h : f.Won)
include h

theorem carrier_source (i : f.Carrier) :
    ∃ s : f.Stop, (f.front i).freq = f.c.mz * f.circuit.qty (s, 1) := by
  rcases i with i | ⟨i, b⟩
  · exact ⟨_, h.pins.freq (.inl i)⟩
  · exact ⟨_, h.pins.freq (.inr ((i, b), .wire))⟩

theorem sized [ArcTheory] [Geo.MeridianTheory] (v : f.c.Valid) (i : f.Carrier) :
    (f.front i).Sized f.c := by
  have s : (f.front i).Sound f.c := h.orchestra.valid i
  refine s.sized v ?_
  obtain ⟨t, ht⟩ := h.carrier_source i
  rw [ht, mul_div_cancel_left₀ _ v.mz_pos.ne']
  exact h.good.qty_ratio v _

end Gateway.Won

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
