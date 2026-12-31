module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceScript
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-! # The rhythm test -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Law
open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-!
## Derivative-to-distance tests on angles

Straight chords through the southern cap project back to that
cap, with length remaining comparable since the cap is comfortably
smaller than a hemisphere. For global estimates use short chords.
-/

namespace Chords
variable {f : V 3 → V 3} {b M : ℝ}
  (hf : ∀ r : ℝ, 0 < r → ∀ z, f (r • z) = f z)

include hf

lemma slope {z : V 3} (hr : 1/2 ≤ rad z)
    (hd : DifferentiableAt ℝ f (dir z)) (hm : ‖fderiv ℝ f (dir z)‖ ≤ M) :
    DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ 2 * M := by
  let r := (rad z)⁻¹
  let S := r • ContinuousLinearMap.id ℝ (V 3)
  have hp : 0 < rad z := (by norm_num : (0:ℝ) < 1/2).trans_le hr
  have he : f ∘ S = f := funext (hf r (inv_pos.mpr hp))
  have hs : ‖S‖ ≤ 2 := by
    dsimp only [S,r]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ContinuousLinearMap.norm_id, mul_one]
    rw [← one_div, div_le_iff₀ hp]
    linear_combination 2*hr
  change DifferentiableAt ℝ f (S z) at hd
  have h := hd.hasFDerivAt.comp z S.hasFDerivAt
  rw [he] at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, mul_comm 2]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul hm hs (norm_nonneg _)
    ((norm_nonneg _).trans hm))

variable (hd : ∀ z, rad z = 1 → DifferentiableAt ℝ f z)
include hd

lemma sphere (hm : ∀ z, rad z = 1 → ‖fderiv ℝ f z‖ ≤ M)
    (hM : 4 ≤ M) (hr : ∀ z, rad z = 1 → rad (f z) = 1)
    {x y} (hx : rad x = 1) (hy : rad y = 1) :
    dist (f x) (f y) ≤ 2 * M * dist x y := by
  rcases le_total (1/4 : ℝ) (dist x y) with h | h
  · calc
      _ ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
      _ ≤ 1+1 := add_le_add ((norm_le_rad _).trans_eq (hr _ hx)) ((norm_le_rad _).trans_eq (hr _ hy))
      _ = 2*4*(1/4) := by norm_num
      _ ≤ _ := by gcongr
  have localBound (z) (hz : z ∈ Metric.closedBall y (1/4)) :
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ 2 * M := by
    have h1 := (rad_sub_rad_le y z).trans (rad_le (y-z))
    rw [hy, ← dist_eq_norm, dist_comm] at h1
    have h2 := h1.trans (mul_le_mul (show √(3:ℕ) ≤ 2 by rw [Real.sqrt_le_iff]; norm_num)
      (Metric.mem_closedBall.mp hz) dist_nonneg (by norm_num))
    have he : 1/2 ≤ rad z := by linear_combination h2
    have hx := rad_dir (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) he))
    exact slope hf he (hd _ hx) (hm _ hx)
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (localBound z hz).1) (fun z hz => (localBound z hz).2)
    (Metric.mem_closedBall_self (by norm_num)) (Metric.mem_closedBall.mpr h)

lemma south (hb : b ≤ -1/2) (hm : ∀ z, rad z = 1 → z 2 ≤ b → ‖fderiv ℝ f z‖ ≤ M)
    {x y} (hx : rad x = 1) (hy : rad y = 1) (hx' : x 2 ≤ b) (hy' : y 2 ≤ b) :
    dist (f x) (f y) ≤ 2 * M * dist x y := by
  let S := {z : V 3 | rad z ≤ 1 ∧ z 2 ≤ b}
  have convex : Convex ℝ S := by
    intro x hx y hy r s hr hs he
    have h {x y c} (hx : x ≤ c) (hy : y ≤ c) : r*x+s*y ≤ c := by
      calc
        _ ≤ r*c+s*c := by gcongr
        _ = c := by rw [← add_mul, he, one_mul]
    refine ⟨(rad_add_le ..).trans ?_, h hx.2 hy.2⟩
    rw [rad_smul, rad_smul, abs_of_nonneg hr, abs_of_nonneg hs]
    exact h hx.1 hy.1
  have localBound (z) (hz : z ∈ S) :
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ 2 * M := by
    have hk : -z 2 ≤ rad z :=
      ((neg_le_abs _).trans (norm_le_pi_norm z 2)).trans (norm_le_rad z)
    have he : 1/2 ≤ rad z := by linear_combination hk + hz.2 + hb
    have hp : 0 < rad z := lt_of_lt_of_le (by norm_num) he
    have hu := rad_dir (rad_pos_iff.mp hp)
    refine slope hf he (hd _ hu) (hm _ hu ((inv_mul_le_iff₀ hp).mpr (hz.2.trans ?_)))
    simpa only [one_mul] using
      mul_le_mul_of_nonpos_right hz.1 (hb.trans (by norm_num))
  rw [dist_eq_norm, dist_eq_norm]
  exact convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (localBound z hz).1) (fun z hz => (localBound z hz).2)
    ⟨hy.le, hy'⟩ ⟨hx.le, hx'⟩

omit hf hd

-- Transport a chord estimate, at small additive cost in slope.

lemma stable {ι : Type} {l : Filter ι} {g : ι → V 3 → V 3}
    (h : TendsCOn 1 l g f {x | rad x = 1}) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ x y, rad x = 1 → rad y = 1 →
      dist (g i x) (g i y) ≤ dist (f x) (f y) + ε * dist x y := by
  filter_upwards [h.eventually_lipschitzOnWith_sub (isCompact_rad_eq _) le_rfl
    (ε := ⟨ε,he.le⟩) he] with i hi x y hx hy
  have e := hi.dist_le_mul x hx y hy
  have b := dist_add_add_le (f x) (g i x - f x) (f y) (g i y - f y)
  rw [add_sub_cancel, add_sub_cancel] at b
  exact b.trans (add_le_add_right e _)

end Chords

/-!
## Calibration beat in ticker variables

The height rate in the ticker agrees with log radial gain for
sheet propagation.
-/

namespace Tempo.Meter

open SmoothBranching.Geometry Core Core.Listen

variable {m : Motif} {a : Ticker} {H : Sheet}
  (h : Meter m a H)

include h

lemma hit (j : ℕ) : Hit m.target m.tune.β m.A m.d m.b a.g H
    (start m.dt j) (start m.dt (j+1)) := by
  simpa [start, Motif.A] using h.listen.hit j

variable [SpeedAPI] [Sheet.BridgeAPI] (hr : a.Regular)
include hr

lemma step (t u : ℝ) (x : V 3) : a.go t u x = H.step a.g t x u := by
  rw [h.front.step_flow, Ticker.go]
  refine hr.good.flow_congr h.front.field ?_ trivial trivial (rad_angle _)
  intro s _ x hx
  rw [Ticker.field, h.sheet, Sheet.B, HJ.Ambient.B_eq hx]

lemma fee (t u : ℝ) (x : V 3) : a.fee t u x = cost a.g H t u x := by
  simp only [Ticker.fee, Ticker.rate, h.step hr, h.sheet]
  rw [cost, ← h.front.rate, mul_div_cancel_right₀ _ (h.front.facing_ne _ _), Real.log_exp]
  rfl

lemma turn (t u : ℝ) : polarTurn m.tune.β m.d a t u = Listen.turn m.tune.β m.d a.g H t u := by
  simp only [polarTurn, h.step hr, h.fee hr]
  rfl

end Tempo.Meter

/-! ## The beat conditions pass to windows -/

open Core SmoothBranching.Geometry

namespace Tempo

variable {m : Motif} {a : Ticker} {H : Sheet}
  {ι : Type} {l : Filter ι} {f : ι → Ticker}

lemma compact {p : ι → V 3 → Prop} {S : Set (V 3)} (hc : IsCompact S)
    (hp : ∀ x ∈ S, ∀ᶠ q in l ×ˢ 𝓝 x, p q.1 q.2) :
    ∀ᶠ i in l, ∀ x ∈ S, p i x := by
  have he : ∀ᶠ q in l ×ˢ 𝓝ˢ S, p q.1 q.2 := hc.mem_prod_nhdsSet_of_forall hp
  exact he.curry.mono fun i h _ hx => h.self_of_nhdsSet _ hx

lemma homogeneous (t u : ℝ) (r : ℝ) (hr : 0 < r) (x : V 3) :
    a.go t u (r • x) = a.go t u x := by rw [Ticker.go, angle_smul hr]; rfl

variable [SpeedAPI] (hf : a.RegularLimit l f)
include hf

lemma both (t u : ℝ) {x} (hx : rad x = 1) :
    TendsCAt 1 l (fun i y => (f i).ticket (t,u,y)) (fun y => a.ticket (t,u,y)) x :=
  ((tendsCAt_const (tendsto_const_nhds (x := t))).prodMk
    ((tendsCAt_const (tendsto_const_nhds (x := u))).prodMk tendsCAt_id)).andThen
      ((hf.ticket t u (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))).of_le (by decide))

lemma moves (t u : ℝ) :
    TendsCOn 1 l (fun i => (f i).go t u) (a.go t u) {x | rad x = 1} :=
  fun _ hx => (both hf t u hx).fst

lemma differentiable (t u : ℝ) (x) (hx : rad x = 1) :
    DifferentiableAt ℝ (a.go t u) x :=
  (moves hf t u x hx).contDiffAt.differentiableAt (by decide)

variable [Sheet.BridgeAPI] (h : Meter m a H) {t u : ℝ}
    (he : Hit m.target m.tune.β m.A m.d m.b a.g H t u)
include h he

lemma repels :
    ∀ᶠ i in l, ∀ x y, rad x = 1 → rad y = 1 → x 2 ≤ m.b → y 2 ≤ m.b →
      dist ((f i).go u t x) ((f i).go u t y) ≤ dist x y / 2 := by
  have hb (z) (hz : rad z = 1) (hs : z 2 ≤ m.b) : ‖fderiv ℝ (a.go u t) z‖ ≤ 1/100 := by
    rw [funext (h.step hf.toRegular u t)]
    exact (he.repels _ hz hs).le
  filter_upwards [Chords.stable (moves hf u t) (by norm_num : (0:ℝ)<48/100)]
    with i hi x y hx hy hx' hy'
  refine (hi x y hx hy).trans ?_
  have hh := Chords.south (homogeneous u t) (differentiable hf u t)
    h.listen.south.2.le hb hx hy hx' hy'
  linear_combination hh

lemma prices :
    ∀ᶠ i in l, ∀ x, rad x = 1 → (f i).fee t u x ∈ Icc (0.9 * m.A) (1.1 * m.A) ∧
      ∀ y, rad y = 1 → dist ((f i).go t u x) ((f i).go t u y) ≤
        Real.exp ((f i).fee t u x / 10) * dist x y := by
  obtain ⟨hL,hp⟩ := he.price
  have hl : ∀ᶠ i in l, ∀ x, rad x = 1 → (f i).fee t u x ∈ Icc (0.9 * m.A) (1.1 * m.A) := by
    refine compact (isCompact_rad_eq _) (fun x hx => ?_)
    have ht : a.fee t u x ∈ Ioo (0.9 * m.A) (1.1 * m.A) := by
      rw [h.fee hf.toRegular]
      exact (hp x hx).1
    exact (both hf t u hx).snd.tendsto.eventually (Icc_mem_nhds ht.1 ht.2)
  have h4 : 4 ≤ Real.exp (m.A/1000) := by
    have := Real.add_one_le_exp (m.A/1000)
    linarith only [this,hL]
  have hb (z) (hz : rad z = 1) : ‖fderiv ℝ (a.go t u) z‖ ≤ Real.exp (m.A/1000) := by
    rw [funext (h.step hf.toRegular t u)]
    exact (hp z hz).2.le
  have hr (z) (_hz : rad z = 1) : rad (a.go t u z) = 1 := by
    rw [h.step hf.toRegular, H.rad_step]
  filter_upwards [hl, Chords.stable (moves hf t u) (Real.exp_pos (m.A/1000))]
    with i hl hi x hx
  refine ⟨hl x hx, fun y hy => ?_⟩
  have hh := Chords.sphere (homogeneous t u) (differentiable hf t u) hb h4 hr hx hy
  refine (hi x y hx hy).trans ((add_le_add_left hh _).trans ?_)
  rw [← add_mul, ← add_one_mul]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  calc
    _ ≤ Real.exp (m.A/1000)*Real.exp (m.A/1000) :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) h4) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hL, (hl x hx).1]

lemma accent {δ : ι → ℝ} (hd : Tendsto δ l (𝓝 0)) :
    ∀ᶠ i in l, Accent m (δ i) (f i) t u := by
  have hc : IsCompact ({x : V 3 | rad x = 1} ∩ {x | m.b ≤ x 2}) :=
    (isCompact_rad_eq _).inter_right (isClosed_le continuous_const (continuous_apply _))
  have hr : ∀ᶠ i in l, ∀ x ∈ ({x : V 3 | rad x = 1} ∩ {x | m.b ≤ x 2}),
      min (x 2) (high m.d) + δ i ≤ (f i).go t u x 2 := by
    refine compact hc (fun x hx => ?_)
    have hs : min (x 2) (high m.d) + 0 < a.go t u x 2 := by
      rw [add_zero, h.step hf.toRegular]
      exact he.rises x hx.1 hx.2
    have hx' := tendsto_pi_nhds.mp (show Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) from tendsto_snd) 2
    exact (((hx'.min (tendsto_const_nhds (x := high m.d))).add (hd.comp tendsto_fst)).eventually_lt
      (tendsto_pi_nhds.mp (moves hf t u x hx.1).tendsto _) hs).mono (fun _ => le_of_lt)
  obtain ⟨ε,he',r,hn⟩ := he.disk
  rw [← h.turn hf.toRegular] at hn
  have hp : 0 < (m.target.tol/2 - ε)/2 := half_pos (sub_pos.mpr he')
  filter_upwards [hr, prices hf h he, repels hf h he, Polar.near h.listen.small m.tune.β hf t u hp,
    hd.eventually (ge_mem_nhds hp)] with i hr hp hs ha hd
  exact {
    disk := ⟨r, Compare.weaken (Compare.triangle ha hn) (by linear_combination hd)⟩
    rises := fun hx hb => hr _ ⟨hx,hb⟩
    repels := hs _ _
    fee := fun hx => (hp _ hx).1
    lip := fun hx hy => (hp _ hx).2 _ hy }

omit he

lemma keep (k : ℕ) {δ : ι → ℝ} (hd : Tendsto δ l (𝓝 0)) :
    ∀ᶠ i in l, InTime m k (δ i) (f i) :=
  (eventually_all_finite (finite_Iio k)).mpr fun j _ => accent hf h (h.hit j) hd

lemma stable (k : ℕ) : ∃ δ > 0, ∀ᶠ i in l, InTime m k δ (f i) := by
  have hg : a.RegularLimit (𝓝 (0:ℝ) ×ˢ l) (f ∘ Prod.snd) := {
    toRegular := hf.toRegular
    metric p := (hf.metric p).reindex tendsto_snd
    radius q hq := (hf.radius q hq).reindex tendsto_snd }
  have he := (keep hg h k tendsto_fst).curry
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

end Tempo

/-! ## Reading in rhythm -/

lemma Accent.window {a f : Ticker} {w t u} {m δ}
    (h : Accent m δ f t u) (hw : a.Window w f) :
    Accent m δ a (w+t) (w+u) where
  disk := by rw [← hw.polar]; exact h.disk
  rises hx hb := by rw [← hw.go]; exact h.rises hx hb
  repels hx hy hx' hy' := by rw [← hw.go, ← hw.go]; exact h.repels hx hy hx' hy'
  fee hx := by rw [← hw.fee]; exact h.fee hx
  lip hx hy := by rw [← hw.go, ← hw.go, ← hw.fee]; exact h.lip hx hy

namespace Tempo

public theorem makeAPI [SpeedAPI] [Sheet.BridgeAPI] : API where
  stable k h := fun hf => Tempo.stable hf h k
  accent {m a k} hk {P} hp {δ} hw i := by
    obtain ⟨j, l, hl, rfl⟩ : ∃ j l, l < k ∧ i = k*j+l :=
      ⟨i/k,i%k, Nat.mod_lt _ hk, (Nat.div_add_mod i k).symm⟩
    have eb t : start m.dt (k*j+t) = start P j + start m.dt t := by
      rw [hp]; unfold start; push_cast; ring
    obtain ⟨f,w,h⟩ := hw j
    rw [eb, Nat.add_assoc, eb]
    exact (h l hl).window w

end Tempo

end Law
end

public section
namespace Assembly.Core

attribute [scoped instance] BlackHoleFormation.Law.Tempo.makeAPI

end Assembly.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
