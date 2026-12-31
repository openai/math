module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerGalleryContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerGalleryKitProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer.Retrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook

/-!
# Building a room after training

Geometry of a junction station; see ADS `jbelt`.

The room uses the final glider chart, by transitioning to it after following
the training rig. This fixes the exact choice of chart for both descriptions
(gliders on one hand, rectangle and deck action on the other). To compare
tangents it will suffice that the transition is very close to the identity
and both charts are individually regular. In particular this step works
without setting up a global active-to-quiet chart diffeomorphism.

In the second half we also sew a quiet vacuum metric through the chamber.
This proves the assertions of `GalleryTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped DPrice XPay

section
namespace Gallery.Seed

open ZoomCalc T.Glide Room.Gallery Trainer
open Anchor (Rack ceiling)
open scoped Matrix

local notation "Jac" => T.Glide.jac

variable [Zoom] [Request] [Design] [Forecast]
variable {b : Rack} {m : Mask} {a : Ann K} {G : Rest} {w : ℝ}
variable (h : Seed b m a G w)
local notation "s" => b.stage
local notation "pJ" => b.spot.pJ
local notation "V" => ceiling b.p
local notation "r" => room b m a
local notation "M" => b.spine.moveChart pJ

variable {q y z : K4}

theorem frame (y : K4) : (s).frame.move (dil (s).α⁻¹ y) = b.moving y := by
  rw [Rack.moving, Spine.moving_eq]
  generalize hy : dil (s).α⁻¹ y = u
  have e : y = dil (s).α u := by rw [← hy, dil_out]
  rw [e]
  have e₀ : (s).frame.t u = (s).frame.ct * ((s).α * u 0) + (s).frame.τ * u 3 := by
    change (s).α * _ * _ + _ = _
    ring
  have e₁ : (s).frame.z u = (s).frame.cz * ((s).α * u 0) +
      (s).frame.cu * ((s).α ^ 2 * u 1) + (s).frame.dz * u 3 := by
    change (s).α * _ * _ + (s).α ^ 2 * _ * _ + _ = _
    ring
  rw [Frame.move, e₀, e₁, show dil _ u 3 = u 3 from one_mul _]
  rfl

theorem ceiling_shirt : V ≤ (s).shirt := by xpay (s).weight_pos []

theorem shirt_cost : (s).shirt < (s).fy (s).cost := by xpay (s).weight_pos []

theorem Y_sub : (s).Y ⊆ sleeve V := sleeve_sub ceiling_shirt

theorem Q_sub : Spine.strip pJ (s).shirt ⊆ b.strip V := fun _ hq => High.mono hq ceiling_shirt

theorem near (hq : q ∈ Spine.strip pJ (s).shirt) : High (Anchor.outWidth b.p / 10) (q 2 - pJ) :=
  (show High (s).shirt (q 2 - pJ) from hq).mono (by xpay (s).weight_pos [])

omit [Request] [Design] [Forecast] in
theorem bridge_rate [ArcTheory] {c d : Spine K} {p : K} {t v}
    (g : c.Bridge d p t w v) :
    ShiftRate (w+w) (Spine.strip p t) (c.transfer d) := by
  have hw := g.source.regular.width
  have hid : ShiftRate w (Spine.strip p t) (fun q => q) := .id hw
  exact g.target.regular.unchart_reg.comp
    (((hid.apply 1).pair (hid.apply 3)).pair
      (g.source.regular.chart_reg.restrict g.source.band))
    (fun _ => g.branch) hw

/-! ## Coordinate changes on the sleeves -/

section Charts

include h

theorem ε_ceiling : b.ε ≤ V := h.rack.width.trans (by xpay b.p.weight_pos [])
theorem ε_seam : b.ε ≤ (s).seam := h.ε_ceiling.trans (by xpay (s).weight_pos [])
theorem ε_shirt : b.ε ≤ (s).shirt := h.ε_ceiling.trans ceiling_shirt

theorem wide : b.spine.Glideway pJ (s).shirt :=
  h.rack.glideway.mono h.ε_shirt

theorem way : b.spine.Glideway pJ (s).seam :=
  h.rack.glideway.mono h.ε_seam

theorem bridge :
    b.spine.Bridge a.toSpine pJ (s).shirt (s).seam ((s).fy (s).cost) :=
  { source := ⟨h.way.regular, seam_shirt s, (h.rack.collar h.ε_shirt).pitch⟩
    target := collar_from_depth h.regular h.x_lo h.x_hi
    bound := by xpay (s).weight_pos []
    close := fun _ hq => (h.chart.chart _ (near hq)).sub_symm }

theorem X_zone : (r).X s ⊆ b.Z V :=
  fun _ hx => High.mono (h.bridge.symm.cinch_sub hx) ceiling_shirt

theorem forward_close (hy : y ∈ sleeve V) :
    High (s).shirt (b.forward m y - M y) :=
  (h.roads.forward_close _ hy).high shirt_cost

theorem forward (hy : y ∈ (s).Y) : b.forward m y ∈ (r).Q s :=
  Spine.disc_strip (h.wide.into hy) (h.forward_close (Y_sub hy))

theorem forward_only (hy : y ∈ sleeve V) (hq : b.forward m y ∈ (r).Q s) :
    y ∈ (s).Y := by
  have hm : M y ∈ Spine.strip pJ (s).shirt := disc_Q hq (h.forward_close hy).sub_symm
  rw [← (h.rack.glideway.mono h.ε_ceiling).back_into hy]
  exact h.wide.back hm

theorem backward (hq : q ∈ (r).Q s) : b.backward m q ∈ (s).Y := by
  apply h.forward_only (h.roads.backward_into (Q_sub hq))
  rwa [h.roads.forward_backward (Q_sub hq)]

theorem deploy_maps (hy : y ∈ (s).Y) : (r).deploy y ∈ (r).Q s :=
  h.bridge.mem (h.forward hy)

theorem fold_maps (hq : q ∈ (r).Q s) : (r).fold q ∈ (s).Y :=
  h.backward (h.bridge.symm.mem hq)

theorem deploy_fold (hq : q ∈ (r).Q s) : (r).deploy ((r).fold q) = q := by
  change b.spine.transfer _ (b.forward _ (b.backward _ _)) = _
  rw [h.roads.forward_backward (Q_sub <| h.bridge.symm.mem hq), h.bridge.symm.inverse hq]

theorem fold_deploy (hy : y ∈ (s).Y) : (r).fold ((r).deploy y) = y := by
  change b.backward _ (a.transfer _ (b.spine.transfer _ _)) = _
  rw [h.bridge.inverse (h.forward hy), h.roads.backward_forward (Y_sub hy)]

theorem deploy_shift {v : K4} (hy : y ∈ (s).Y) (h₂ : v 2 = 0) (h₃ : Turn (v 3)) :
    (r).deploy (y + v) = (r).deploy y + (s).frame.move (dil (s).α⁻¹ v) := by
  rw [frame]
  change b.spine.transfer _ (b.forward _ _) = _
  have e : b.forward m (y + v) = b.forward m y + b.moving v := by
    obtain ⟨_, _, _, hi, rfl⟩ := as_shift4 h₂ h₃
    exact h.roads.forward_shift _ (Y_sub hy) _ _ _ hi
  rw [e]
  apply h.bridge.shift (h.forward hy)
  · rwa [Rack.moving, Spine.moving_two]
  · rwa [Rack.moving, Spine.moving_three]

theorem deploy_rev (hy : y ∈ (s).Y) : (r).deploy (rev y) = rev ((r).deploy y) := by
  change b.spine.transfer _ (b.forward _ _) = _
  rw [h.roads.forward_rev _ (Y_sub hy)]
  exact h.bridge.flip_comm (h.forward hy)

theorem via : Set.EqOn (r).φ (b.via m) (s).Y :=
  fun _ hy => h.bridge.chart (h.forward hy)

theorem via_jac : Set.EqOn (Jac (r).φ) (Jac (b.via m)) (s).Y :=
  fun _ hy => jac_congr ((sleeve_eventually hy).mono (fun _ hz => h.via hz))

theorem deploy_rate [ArcTheory] : ShiftRate ((s).shirt / 100) (s).Y (r).deploy :=
  ((bridge_rate h.bridge).comp (h.roads.forward_rate.restrict Y_sub) (fun _ => h.forward)
    (add_nonneg (seam_pos s).le (seam_pos s).le)).mono (by xpay (s).weight_pos [])

theorem fold_rate [ArcTheory] : ShiftRate (s).shirt ((r).Q s) (r).fold :=
  (h.roads.backward_rate.comp (bridge_rate h.bridge.symm)
    (fun _ hq => Q_sub (h.bridge.symm.mem hq)) (by xpay (s).weight_pos [])).mono
    (by xpay (s).weight_pos [])

theorem wellCut [ArcTheory] : (r).WellCut s G where
  valid := h.rack.stage
  regular := h.regular
  len := h.way.regular.len
  x_lo := h.x_lo
  x_hi := h.x_hi
  deploy_maps := h.deploy_maps
  fold_maps := h.fold_maps
  deploy_fold := h.deploy_fold
  fold_deploy := h.fold_deploy
  deploy_shift := h.deploy_shift
  deploy_rev := h.deploy_rev
  deploy_rate := h.deploy_rate.mono (by xpay (s).weight_pos [])
  fold_rate := h.fold_rate
  metric hy := by
    rw [T.Glide.pull, h.via_jac hy, h.via hy]
    exact h.cold hy
  selector := by
    obtain ⟨f, hf⟩ := h.roads.reader
    refine ⟨f, fun _ hx X hX => ?_⟩
    obtain ⟨y, hy, rfl, hX'⟩ := hf _ (h.X_zone hx) X hX
    have hc : High (s).shirt (b.spine.pitch (b.spine.chart _) - pJ) :=
      h.bridge.symm.cinch_sub hx
    rw [h.way.regular.pitch_chart (h.roads.strip_sub (h.roads.forward_into hy))] at hc
    exact ⟨_, h.forward_only hy hc, h.via (h.forward_only hy hc), hX'⟩

theorem deploy_close (hy : y ∈ (s).Y) :
    Price ((s).fy (0.99 * (s).cost)) ((r).deploy y - M y) :=
  ((h.bridge.diff (h.forward hy)).mono (by xpay (s).weight_pos [])).sub_trans
    ((h.roads.forward_close _ (Y_sub hy)).mono (by xpay (s).weight_pos []))

theorem cart (hq : q ∈ (r).Q s) :
    Price ((s).fy (0.9 * (s).cost)) (a.gCart (a.chart q) - b.spine.gCart (a.chart q)) :=
  (h.close _ (h.X_zone (h.bridge.target.chart_mem hq))).mono (by xpay (s).weight_pos [])

variable [ArcTheory]

theorem cart' (hq : q ∈ (r).Q s) :
    Price ((s).fy (0.9 * (s).cost)) (a.gCart (a.chart q) - b.spine.gCart (b.spine.chart q)) :=
  (h.cart hq).sub_trans
    ((h.way.regular.cart_reg.price_diff (h.bridge.source.tube (h.bridge.source.chart_mem hq))
      (h.bridge.symm.close _ hq) (by xpay (s).weight_pos [])).mono (by xpay (s).weight_pos []))

omit h [Request] [Design] [Forecast] [ArcTheory] in
theorem basis (j : Fin 4) : Price 0 (Pi.single j 1 : K4) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

omit h [Request] [Design] [Forecast] in
theorem jac_sub_price {t} {f g : K4 → K4}
    (hf : Hol f (disc w y)) (hg : Hol g (disc w y))
    (hp : ∀ x ∈ disc w y, Price t (f x - g x)) :
    Price (t - w) (Jac f y - Jac g y) := by
  intro i j
  have := ((hf.apply i).sub (hg.apply i)).price_difZ_disc
    (fun x hx => (hp x hx).apply i) mem_disc_self (basis j)
  rwa [add_zero, ((hf.apply i).at_disc mem_disc_self).difZ_sub
    ((hg.apply i).at_disc mem_disc_self)] at this

theorem pull_close (hq : q ∈ (r).Q s) : Price ((s).fy (0.75 * (s).cost))
    (T.Glide.pull a.gCart a.chart q - T.Glide.pull b.spine.gCart b.spine.chart q) := by
  let lhs := h.bridge.target
  let rhs := h.bridge.source
  have jd := jac_sub_price
    ((lhs.regular.chart_reg.mono lhs.width).hol _ (lhs.band hq))
    ((rhs.regular.chart_reg.mono rhs.width).hol _ (rhs.band hq))
    (fun x hx => h.bridge.symm.close x (disc_Q hq hx))
  have jt : Price ((s).fy (s).cost - (s).shirt) ((Jac a.chart q)ᵀ - (Jac b.spine.chart q)ᵀ) :=
    fun i j => jd j i
  unfold T.Glide.pull
  have product_diff (x y z u v t : KMat 4 4) :
      x * y * z - u * v * t = (x-u)*y*z + u*(y-v)*z + u*v*(z-t) := by
    rw [sub_mul, sub_mul, mul_sub, sub_mul, mul_sub]
    abel
  rw [product_diff]
  have lj := lhs.regular.chart_reg.price_jac (lhs.band hq)
  have rt : Price (-(s).seam) (Jac b.spine.chart q)ᵀ :=
    fun i j => (rhs.regular.chart_reg.price_jac (rhs.band hq)) j i
  have lc := lhs.regular.cart_reg.price (lhs.tube (lhs.chart_mem hq))
  have rc := rhs.regular.cart_reg.price (rhs.tube (rhs.chart_mem hq))
  apply Price.add
  · exact .add (((jt.matMul lc).matMul lj).mono (by xpay (s).weight_pos []))
      (((rt.matMul (h.cart' hq)).matMul lj).mono (by xpay (s).weight_pos []))
  · exact ((rt.matMul rc).matMul jd).mono (by xpay (s).weight_pos [])

theorem hatched : (r).Hatched s b.spine where
  deploy hy := (h.deploy_close hy).mono (by xpay (s).weight_pos [])
  pull := h.pull_close
  cart := h.cart
  cart' := h.cart'
  chart hq := h.bridge.symm.close _ hq

end Charts

/-! ## Placement in pitch

We compare first derivatives of deployment with the moving chart. The
normal slot is particularly simple *on* the station, giving us both
a calibrated displacement and strict monotonicity.
-/

section Taylor

omit [Request] [Design] [Forecast]

def foot (y : K4) := Function.update y 2 0

theorem foot_two : foot y 2 = 0 := Function.update_self ..
theorem foot_three : foot y 3 = y 3 := Function.update_of_ne (by decide) ..

theorem sub_foot : y - foot y = y 2 • Pi.single 2 1 := by
  ext i
  by_cases hi : i = 2
  · subst i; simp [foot]
  · simp [foot, hi]

theorem price_foot (hy : Price w (y 2)) : Price w (y - foot y) := by
  rw [sub_foot]
  simpa only [add_zero] using hy.smul (basis 2)

theorem disc_foot (hy : High w (y 2)) : y ∈ disc w (foot y) :=
  let ⟨_, h₁, h₂⟩ := hy
  (price_foot h₂).high h₁

theorem shift_taylor [ArcTheory] {f : K4 → K4} {U} {t} {d : K}
    (hf : ShiftRate w U f) (hy : y ∈ U)
    (he : z-y = d • Pi.single 2 1) (hd : High w d) (hp : Price t d) :
    Price (2*(t-w)) (f z 2 - f y 2 - d * Jac f y 2 2) := by
  have hz : z ∈ disc w y := by
    change High w (z-y)
    rw [he]
    simpa only [add_zero] using hd.smul_price (basis 2)
  have hp' : Price t (z-y) := by
    rw [he]
    simpa only [add_zero] using hp.smul (basis 2)
  have hf' := (hf.apply 2).hol y hy
  have := (hf'.sub (.const (f y 2))).price_sub_difZ_disc
    (fun _ hq => ((hf.apply 2).diff y hy _ hq).price) hz hp'
  have ha := hf'.at_disc mem_disc_self
  rwa [zero_add, sub_self, sub_zero, ha.difZ_sub (.const _), difZ_const, sub_zero,
    he, ha.difZ_dir_smul] at this

end Taylor

theorem foot_Y : foot y ∈ (s).Y := by
  change High _ (foot y 2)
  rw [foot_two]
  exact .zero

include h

theorem moving_gdom (hy : y ∈ (s).Y) : (pJ, b.spine.moving pJ y) ∈ b.spine.gdom :=
  h.wide.in_gdom (Spine.Glideway.moving_mem hy)

theorem moving_n (hy : y ∈ (s).Y) : |M y 2 - (pJ - y 2)| ≤ |y 2| / 10 := by
  have := h.way.regular.gauss_n (h.moving_gdom hy)
  rwa [Spine.moving_two] at this

theorem moving_axis (hy : y 2 = 0) : M y 2 = pJ := by
  have hy' : High (s).shirt (y 2) := hy.symm ▸ High.zero
  simpa [hy, sub_eq_zero] using h.moving_n hy'

theorem moving_row (hy : y 2 = 0) :
    Jac M y 2 = Pi.single 2 (-((s).ξ (y 3))⁻¹) := by
  have hy' : High (s).shirt (y 2) := hy.symm ▸ High.zero
  ext i
  rw [Pi.single_apply]
  split
  next h₂ =>
    subst i
    have hξ := h.way.regular.gauss_ξ (h.moving_gdom hy') (by rwa [Spine.moving_two])
    rw [Spine.moving_three] at hξ
    refine Eq.trans ?_ hξ
    unfold T.Glide.jac
    apply difZ_congr_line
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Spine.moveChart, Spine.moving_add,
      show b.spine.moving pJ (t • Pi.single 2 1) = t • Pi.single 2 1 by
        rw [Spine.moving_eq]
        ext j
        fin_cases j <;> simp]
  next h₂ =>
    refine Eq.trans ?_ (difZ_const pJ y (Pi.single i 1))
    apply difZ_congr_line
    refine Filter.Eventually.of_forall fun t => h.moving_axis ?_
    simp [hy, Ne.symm h₂]

theorem deploy_error (hy : y ∈ (s).Y) :
    High ((s).fy ((s).cost / 2)) ((r).deploy y - M y) :=
  (h.deploy_close hy).high (by xpay (s).weight_pos [])

theorem deploy_diff (hy : y ∈ (s).Y) :
    Price (-(s).fee) ((r).deploy y - (s).frame.move (dil (s).α⁻¹ y)) := by
  rw [frame]
  exact ((h.deploy_close hy).mono (by xpay (s).weight_pos [])).sub_trans
    ((h.way.regular.gauss_shift (h.moving_gdom hy)).mono (by xpay (s).weight_pos []))

theorem deploy_n (hy : y ∈ (s).Y) :
    |(r).deploy y 2 - (pJ - y 2)| ≤ |y 2| / 10 + mon ((s).fy ((s).cost / 2)) := by
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((h.deploy_error hy).apply 2).abs_lt_mon.le (h.moving_n hy))

theorem deploy_s (hy : y ∈ (s).Y) :
    |(r).deploy y 3 - y 3| ≤ |y 2| + mon ((s).fy ((s).cost / 2)) := by
  have := h.way.regular.gauss_s (h.moving_gdom hy)
  rw [Spine.moving_two, Spine.moving_three] at this
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((h.deploy_error hy).apply 3).abs_lt_mon.le this)

variable [ArcTheory]

theorem moving_rate : ShiftRate ((s).shirt / 100) (s).Y M :=
  (h.way.rate.restrict (sleeve_sub (seam_shirt s))).mono (by xpay (s).weight_pos [])

theorem deploy_ξ {t} (hy : y ∈ (s).Y) (hp : Price t (y 2)) :
    Price (min ((s).fy ((s).cost / 2)) (2*t - (s).fee))
      (pJ - (r).deploy y 2 - y 2 / (s).ξ (y 3)) := by
  have hm := shift_taylor h.moving_rate foot_Y sub_foot
    (High.mono hy (by xpay (s).weight_pos [])) hp
  rw [h.moving_axis foot_two, h.moving_row foot_two, Pi.single_eq_same, foot_three,
    mul_neg, ← div_eq_mul_inv, sub_neg_eq_add] at hm
  have hd : Price ((s).fy ((s).cost / 2)) ((r).deploy y 2 - M y 2) :=
    ((h.deploy_error hy).apply 2).price
  rw [show pJ - _ - _ = -(((r).deploy y 2 - M y 2) + (M y 2 - pJ + y 2 / (s).ξ (y 3))) by abel]
  apply Price.neg
  exact (hd.mono (min_le_left ..)).add (hm.mono ((min_le_right ..).trans (by
    linarith only [shirt_fee s, shirt_pos s])))

theorem deploy_jac_close (hy : y ∈ (s).Y) :
    Price ((s).fy (0.98 * (s).cost)) (Jac (r).deploy y - Jac M y) := by
  have c : (s).shirt / 100 ≤ (s).shirt := by xpay (s).weight_pos []
  exact (jac_sub_price ((h.deploy_rate.mono c).hol _ hy) ((h.moving_rate.mono c).hol _ hy)
    (fun _ hz => h.deploy_close (disc_Y hy hz))).mono (by xpay (s).weight_pos [])

omit [ArcTheory] in
theorem quiet : b.spine.Quiet pJ :=
  h.bridge.source.quiet (by rw [sub_self]; exact .zero)

omit [ArcTheory] in
theorem plane : (s).toPlane.Valid (s).seam :=
  h.way.flown.planes h.quiet

omit [ArcTheory] in
theorem ξ_exact [PlaneTheory] (σ) : ExactPrice 0 ((s).ξ σ) :=
  let ⟨_, e, n⟩ := (PlaneTheory.bounds h.plane).ξ_unit σ
  e.exactPrice n

variable [TransferTheory] [FilterTheory]

theorem deploy_row {t} (hy : y ∈ (s).Y) (hp : Price t (y 2))
    (ht : (s).shirt ≤ t) (hu : t ≤ (s).fy (0.98 * (s).cost)) :
    Price (t - 2 * ((s).shirt / 100))
      (Jac (r).deploy y 2 - Pi.single 2 (-((s).ξ (y 3))⁻¹)) := by
  rw [← foot_three (y := y), ← h.moving_row foot_two]
  have eq := (h.moving_rate.jac wide_Y).price_diff foot_Y (price_foot hp)
    (by linarith only [ht, shirt_pos s])
  exact (((h.deploy_jac_close hy).mono (by linarith only [hu, shirt_pos s])).sub_trans eq) 2

variable [PlaneTheory]

theorem deploy_anti (hy : y ∈ (s).Y) (hz : z ∈ (s).Y)
    (off : ∀ i, i ≠ 2 → y i = z i) (le : y 2 ≤ z 2) :
    (r).deploy z 2 ≤ (r).deploy y 2 := by
  rcases le.eq_or_lt with eq|lt
  · have : y = z := by
      ext i
      by_cases hi : i = 2
      · subst i; exact eq
      · exact off i hi
    rw [this]
  let d := z 2 - y 2
  have hd : 0 < d := sub_pos.mpr lt
  obtain ⟨t, ht⟩ := exists_exact hd.ne'
  have he : z - y = d • Pi.single 2 1 := by
    ext i
    by_cases hi : i = 2
    · subst i; simp [d]
    · simp [hi, off i hi]
  have hi : High (s).shirt d := High.sub hz hy
  have lin := shift_taylor h.deploy_rate hy he
    (hi.mono (by xpay (s).weight_pos [])) ht.price
  have slope := h.deploy_row hy (High.price hy) le_rfl (by xpay (s).weight_pos [])
  let c := -((s).ξ (y 3))⁻¹
  have slope' : High 0 (Jac (r).deploy y 2 2 - c) := by
    have := (slope.high (show 0 < _ by xpay (s).weight_pos [])).apply 2
    rwa [Pi.sub_apply, Pi.single_eq_same] at this
  have near : High t ((r).deploy z 2 - (r).deploy y 2 - d*c) := by
    apply High.sub_trans (lin.high (by linarith only [shirt_pos s, ht.high_iff.mp hi]))
    rw [← mul_sub]
    simpa only [add_zero] using ht.price.mul_high slope'
  have cost : Low t (d*c) := by
    simpa only [neg_zero, add_zero] using (ht.mul (h.ξ_exact (y 3)).inv.neg).low
  have sign : d*c < 0 := mul_neg_of_pos_of_neg hd
    (neg_neg_of_pos (inv_pos.mpr (h.plane.ξ_pos _)))
  have lt' := (le_abs_self _).trans_lt (near.abs_lt cost)
  rw [abs_of_neg sign] at lt'
  linarith only [lt']

theorem placement : (r).Placement s where
  deploy_diff := h.deploy_diff
  deploy_n := h.deploy_n
  deploy_anti := h.deploy_anti
  deploy_s := h.deploy_s
  deploy_ξ := h.deploy_ξ

/-! ## Glider velocity

The two low-order coefficients needed after dilation require Taylor at
the actual station (moving chart); all changes of chart back to the moving
chart are much cheaper than these coefficients. We first price the
coefficient functions, including dependence on circuit parameter.
-/

local notation "R" => Set.univ
local notation "Q" => fun σ => difZ b.stage.ξ σ 1 * b.stage.ξ σ + b.stage.W σ

omit [TransferTheory] [FilterTheory] in
theorem W_shift : ShiftRate (s).shirt R (s).W := by
  let bounds := PlaneTheory.bounds h.plane
  let c := 2 * (s).c
  have pc : Price (-(s).seam) c := by
    obtain ⟨_, e, n⟩ := bounds.c
    unfold c
    dprice (s).weight_pos [e.exactPrice n]
  let f := (c * ·)
  have hf : ShiftRate (s).seam R f := by
    simpa only [zero_add, smul_eq_mul, f] using
      (ShiftRate.id (U := (R : Set K)) le_rfl).const_smul pc (seam_pos s).le
  have hw : Adapted (s).seam R (s).W :=
    let hw := (PlaneTheory.calculus h.plane).W_uniform
    ⟨hw.lifts, fun x _ => hw.hol x⟩
  have hd : Rate (s).seam R (fun σ => (s).W σ - f σ) :=
    ⟨hw.sub hf.toAdapted, fun _ _ σ _ =>
      (bounds.W σ).price.mono (neg_nonpos.mpr (seam_pos s).le)⟩
  rw [show (s).W = (fun σ => ((s).W σ - f σ) + f σ) by ext; simp]
  exact ((hd.shift (seam_pos s).le).mono (by xpay (s).weight_pos [])).add
    (hf.mono (seam_shirt s))

theorem W_rate : Rate (s).shirt R (fun σ => difZ (s).W σ 1) :=
  h.W_shift.difZ_const .one .univ

theorem Q_rate : Rate (s).shirt R (fun σ => difZ Q σ 1) := by
  have hs := (seam_pos s).le
  have hx : Rate (s).seam R (s).ξ :=
    let hx := h.plane.ξ_reg.uniform
    ⟨⟨hx.lifts, fun x _ => hx.hol x⟩, fun _ _ σ _ =>
      (h.ξ_exact σ).price.mono (neg_nonpos.mpr hs)⟩
  have hx' := hx.difZ_const .one .univ hs
  have hp := (hx'.mul hx (by positivity) hs).shift (by positivity)
  have hq : ShiftRate (s).shirt R Q :=
    (hp.mono (by xpay (s).weight_pos [])).add h.W_shift
  exact hq.difZ_const .one .univ

local notation "FY" => b.stage.fy

section

omit [TransferTheory] [FilterTheory] [PlaneTheory]

local notation "v₀" => b.spine.vMoving pJ

omit [ArcTheory] in
theorem v_rate : Rate (s).shirt (s).Y v₀ :=
  h.wide.flown.velocity.slice _ fun _ hy => h.wide.in_gdom hy

theorem expansion (hy : y ∈ (s).Y) (hp : Price (FY 0.48) (y 2)) :
    let n := y 2 / (s).ξ (y 3)
    Price (FY 0.95) (v₀ y 0 - n * difZ (s).W (y 3) 1) ∧
    Price (FY 1.43) (v₀ y 1 + n ^ 2 / 2 * difZ Q (y 3) 1) := by
  dsimp only
  let jet := h.wide.flown.along h.quiet (foot_two (y := y))
  constructor
  · have hf := h.v_rate.apply 0
    have hf' := hf.hol _ (foot_Y (y := y))
    have ha := hf'.at_disc mem_disc_self
    have e := hf'.price_sub_difZ_disc (hf.val _ foot_Y) (disc_foot hy) (price_foot hp)
    rw [sub_foot, ha.difZ_dir_smul, jet.dn_y, foot_three, jet.vel, Pi.single_eq_of_ne
      (by decide), sub_zero, smul_eq_mul, ← mul_div_assoc, mul_div_right_comm] at e
    exact e.mono (by xpay (s).weight_pos [])
  · have hf := h.v_rate.apply 1
    have hf' := hf.hol _ (foot_Y (y := y))
    have ha := hf'.at_disc mem_disc_self
    have e := hf'.price_sub_difZ2_disc (hf.val _ foot_Y) (disc_foot hy) (price_foot hp)
    have sq := ha.iterZ_dir_const_smul (y 2) (fun _ : Fin 2 => Pi.single 2 1)
    rw [iterZ_succ, iterZ_succ 1] at sq
    simp only [iterZ_one] at sq
    rw [sub_foot, sq, ha.difZ_dir_smul, jet.dn_u, jet.d2_u, foot_three, jet.vel,
      Pi.single_eq_of_ne (by decide), sub_zero, smul_zero, sub_zero, smul_eq_mul,
      smul_eq_mul, neg_div, mul_neg, mul_neg, sub_neg_eq_add] at e
    rw [div_pow, show _ / _ / (2:K) * _ = (2:K)⁻¹ * ((y 2)^2 * (difZ Q (y 3) 1 /
      ((s).ξ (y 3))^2)) by ring]
    exact e.mono (by xpay (s).weight_pos [])

theorem velocity_close (hy : y ∈ (s).Y) :
    Price (FY 2) (Jac (r).fold ((r).deploy y) *ᵥ a.vel ((r).deploy y) - v₀ y) := by
  let q := (r).deploy y
  have hq := h.deploy_maps hy
  have traveled : Jac M y *ᵥ v₀ y = b.spine.vel (M y) := by
    rw [Spine.vMoving, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (h.wide.jac_info hy).1.isUnit, Matrix.one_mulVec]
  have here : Price (FY (s).cost) (a.vel q - b.spine.vel q) :=
    h.chart.k _ _ (near hq)
  have there : Price (FY (0.99*(s).cost) - 2*(s).shirt) (b.spine.vel q - b.spine.vel (M y)) :=
    h.wide.regular.k_reg.price_diff
      (x := (M y 2, M y 3)) (y := (q 2, q 3)) (h.wide.band (h.wide.into hy))
      (((h.deploy_close hy).apply 2).pair ((h.deploy_close hy).apply 3))
      (by xpay (s).weight_pos [])
  have error : Price (FY 3) (b.spine.vel (M y) - Jac (r).deploy y *ᵥ v₀ y) := by
    rw [← traveled, ← Matrix.sub_mulVec]
    exact ((h.deploy_jac_close hy).sub_symm.mulVec (h.v_rate.price hy)).mono
      (by xpay (s).weight_pos [])
  have e := (here.mono (by xpay (s).weight_pos [])).sub_trans
    ((there.mono (by xpay (s).weight_pos [])).sub_trans error)
  have pe := (h.fold_rate.price_jac hq).mulVec e
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, jac_fold_deploy h.wellCut hy,
    Matrix.one_mulVec] at pe
  exact pe.mono (by xpay (s).weight_pos [])

end

local notation "α" => b.stage.α

theorem location (hd : Price (FY (-0.01)) ((pJ - q 2)/α)) :
    ∃ y ∈ (s).Y, (r).deploy y = q ∧ Price (FY 0.48) (y 2) := by
  have hp : Price (FY 0.48) (pJ - q 2) := by
    rw [← div_mul_cancel₀ (pJ - q 2) (αne s)]
    dprice (s).weight_pos [hd, αexact s]
  have hq : q ∈ (r).Q s := hp.sub_symm.high (by xpay (s).weight_pos [])
  refine ⟨_, h.fold_maps hq, h.deploy_fold hq,
    (n_price_iff h.placement (h.fold_maps hq) (by xpay (s).weight_pos [])).mp ?_⟩
  rw [h.deploy_fold hq]
  exact hp.sub_symm

theorem glider (hd : Price (FY (-0.01)) ((pJ - q 2)/α)) :
    let d := (pJ - q 2)/α
    let v := Jac (r).fold q *ᵥ a.vel q
    Price (FY 0.25) (v 0 / α - d * difZ (s).W (q 3) 1) ∧
    Price (FY 0.25) (v 1 / α ^ 2 + d ^ 2 / 2 * difZ Q (q 3) 1) := by
  obtain ⟨y, hy, e, hp⟩ := h.location hd
  intro d v
  let n := y 2 / (s).ξ (y 3)
  let X := pJ - q 2
  let v₁ := b.spine.vMoving pJ y
  have hv : Price (FY 2) (v - v₁) := by
    unfold v
    rw [← e]
    exact h.velocity_close hy
  have hX : Price (FY 0.95) (X - n) := by
    unfold X
    rw [← e]
    exact (h.deploy_ξ hy hp).mono (by xpay (s).weight_pos [])
  have hn : Price (FY 0.48) n := by
    unfold n; dprice (s).weight_pos [hp, h.ξ_exact (y 3)]
  have hs : Price (FY 0.48) (q 3 - y 3) := by
    rw [← e]
    exact (hp.abs.add ((Price.mon (FY ((s).cost/2))).mono
      (by xpay (s).weight_pos []))).of_abs_le ((h.deploy_s hy).trans (le_abs_self _))
  have hm : (s).shirt < FY 0.48 := by xpay (s).weight_pos []
  have mem := Set.mem_univ (y 3)
  constructor
  · have approx : Price (FY 0.95) (v 0 - n * difZ (s).W (y 3) 1) :=
      ((hv.apply 0).mono (by xpay (s).weight_pos [])).sub_trans (h.expansion hy hp).1
    have diff : Price (FY 0.94)
        (n * difZ (s).W (y 3) 1 - X * difZ (s).W (q 3) 1) := by
      dprice (s).weight_pos [hX, hn, h.W_rate.price mem, h.W_rate.price_diff mem hs hm]
    have total := (approx.mono (by xpay (s).weight_pos [])).sub_trans diff
    rw [show d = X/α from rfl, mul_comm (_/α), ← mul_div_assoc,
      mul_comm _ X, ← sub_div]
    dprice (s).weight_pos [total, αexact s]
  · have approx : Price (FY 1.43) (v 1 + n ^ 2 / 2 * difZ Q (y 3) 1) := by
      rw [← sub_add_cancel (v 1) (v₁ 1), add_assoc]
      exact ((hv.apply 1).mono (by xpay (s).weight_pos [])).add (h.expansion hy hp).2
    have diff : Price (FY 1.42)
        (X ^ 2 / 2 * difZ Q (q 3) 1 - n ^ 2 / 2 * difZ Q (y 3) 1) := by
      dprice (s).weight_pos [hX, hn, h.Q_rate.price mem, h.Q_rate.price_diff mem hs hm]
    have total := (approx.mono (by xpay (s).weight_pos [])).add diff
    rw [add_assoc, add_sub_cancel] at total
    rw [show d = X/α from rfl, div_pow, div_right_comm, div_mul_eq_mul_div, ← add_div]
    dprice (s).weight_pos [total, αexact s]

/-! ## A null tangent from pocket coordinates

A vector crossing the slab cannot be null while nearly having no U slot.
We can do the test in the pilot, since between rooms and the pocket chart
there is exact agreement of metric cones.
-/

section Null

omit [TransferTheory] [FilterTheory] [PlaneTheory]

def transverse (c : K) : KMat 4 4 :=
  Matrix.diagonal ![c^2, 0, 1, 0]

omit h [Request] [Design] [Forecast] [ArcTheory] in
theorem transverse_pair (c : K) (v : K4) :
    pair (transverse c) v v = (c * v 0)^2 + (v 2)^2 := by
  simp [pair, Matrix.mulVec_diagonal, transverse, dotProduct, Fin.sum_univ_succ]
  ring

theorem pilot_diff (hp : Price (FY 0.48) (y 2)) :
    Price (FY 0.46) (G.g y - G.g (section4 0 (y 3))) := by
  have ratio : w ≤ (s).shirt := h.width.trans ceiling_shirt
  have rate : Rate (s).shirt R G.g :=
    ⟨Adapted.mono ⟨h.trains.uniform.lifts, fun x _ => h.trains.uniform.hol x⟩ ratio,
      fun _ _ z _ => (h.trains.timber.g_price.apply z).mono (neg_nonpos.mpr (shirt_pos s).le)⟩
  have eq : section4 0 (y 3) + shift4 (y 0) (y 1) 0 = foot y := by
    ext i
    fin_cases i <;> simp [section4, shift4, foot]
  rw [← h.trains.timber.valid.still (section4 0 (y 3)) (y 0) (y 1) 0 (by simp), eq]
  exact (rate.price_diff trivial (price_foot hp) (by xpay (s).weight_pos [])).mono
    (by xpay (s).weight_pos [])

omit [ArcTheory] in
theorem transverse_contact (σ) {i j : Fin 4} (hi : i ≠ 1) (hj : j ≠ 1) :
    Price (4 * FY ((1 - (s).β) / 2))
      (G.g (section4 0 σ) i j - transverse ((s).A σ) i j) := by
  let pilot := h.trains.timber
  by_cases ei : i = 2
  · subst i; rw [pilot.gaussian]
    by_cases ej : j = 2
    · subst j; simp [transverse]
    · simp [ej, Ne.symm ej, transverse]
  by_cases ej : j = 2
  · subst j; rw [(pilot.valid.sym _).apply, pilot.gaussian]
    simp [ei, transverse]
  have or' : ∀ k : Fin 4, k ≠ 1 → k ≠ 2 → k = 0 ∨ k = 3 := by decide
  rcases or' i hi ei with rfl|rfl <;> rcases or' j hj ej with rfl|rfl
  · exact pilot.contact.yy σ
  · simpa [transverse] using pilot.contact.ys σ
  · rw [(pilot.valid.sym _).apply]
    simpa [transverse] using pilot.contact.ys σ
  · simpa [transverse] using pilot.contact.ss σ

theorem transverse_diff (hp : Price (FY 0.48) (y 2))
    {i j : Fin 4} (hi : i ≠ 1) (hj : j ≠ 1) :
    Price (FY 0.46) (G.g y i j - transverse ((s).A (y 3)) i j) :=
  (show Price (FY 0.46) (G.g y i j - _) from h.pilot_diff hp i j).sub_trans
    ((h.transverse_contact _ hi hj).mono (by xpay (s).weight_pos []))

variable {v : K4}
local notation "lowU" => b.stage.fy (b.stage.b'/100)
local notation "test" => b.stage.fy (b.stage.b'/110)
local notation "half" => b.stage.fy (b.stage.b'/230)

theorem pilot_positive (hp : Price (FY 0.48) (y 2)) (hv : Price (-(s).fee) v)
    (hu : Price lowU (v 1)) (null : pair (G.g y) v v = 0) :
    Price half (v 2) := by
  let c := (s).A (y 3)
  let D := G.g y - transverse c
  have hg := h.trains.timber.g_price.apply y
  have p : Price test (pair D v v) := by
    unfold pair Matrix.mulVec dotProduct
    apply Price.sum; intro i _
    rw [Finset.mul_sum]
    apply Price.sum; intro j _
    change Price test (v i * (D i j * v j))
    by_cases hi : i = 1
    · subst i
      have e : D 1 j = G.g y 1 j := by
        by_cases hj : j = 1
        · subst j; simp [D, transverse]
        · simp [D, transverse, Ne.symm hj]
      rw [e]
      exact (hu.mul ((hg 1 j).mul (hv j))).mono (by xpay (s).weight_pos [])
    by_cases hj : j = 1
    · subst j
      rw [show D i 1 = G.g y i 1 by simp [D, transverse, hi]]
      exact ((hv i).mul ((hg i 1).mul hu)).mono (by xpay (s).weight_pos [])
    exact ((hv i).mul ((h.transverse_diff hp hi hj).mul (hv j))).mono (by xpay (s).weight_pos [])
  have add : pair D v v + pair (transverse c) v v = 0 := by
    rw [← Jacobian.pair_add, sub_add_cancel]
    exact null
  have pt : Price test (pair (transverse c) v v) := by
    rw [← neg_eq_of_add_eq_zero_right add]
    exact p.neg
  rw [transverse_pair] at pt
  have sq : Price test ((v 2)^2) := by
    apply pt.of_abs_le
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_abs_self _)
  by_contra he
  have hl := Low.of_not he
  rw [pow_two] at sq
  exact hl.mul hl (sq.high (by xpay (s).weight_pos []))

open T.Glide.Jacobian

theorem pilot_null {v : K4} (hq : a.pocket z ∈ (r).Q s)
    (null : pair (a.gPocket z) v v = 0) :
    let l := Jac (r).fold (a.pocket z) *ᵥ (Jac a.pocket z *ᵥ v)
    pair (G.g ((r).fold (a.pocket z))) l l = 0 := by
  rw [Ann.gPocket, pair_scale, T.Glide.pull, pair_conj, Spine.g, pair_scale, T.Glide.pull,
    pair_conj] at null
  have ne := pow_ne_zero 2 h.regular.a.pos.ne'
  have ne' := inv_ne_zero (pow_ne_zero 2 h.regular.len.pos.ne')
  have cart := (mul_eq_zero.mp ((mul_eq_zero.mp null).resolve_left ne)).resolve_left ne'
  have hy := h.fold_maps hq
  intro l
  have eq : Jac (r).deploy ((r).fold (a.pocket z)) *ᵥ l = Jac a.pocket z *ᵥ v := by
    unfold l
    rw [Matrix.mulVec_mulVec, jac_deploy_fold h.wellCut hq, Matrix.one_mulVec]
  have band := h.bridge.target.band (h.deploy_maps hy)
  have je : Jac (r).φ ((r).fold (a.pocket z)) = _ :=
    jac_comp ((h.regular.chart_reg.hol _ band).at_disc mem_disc_self)
      ((h.deploy_rate.hol _ hy).at_disc mem_disc_self)
  rw [← h.wellCut.metric hy, pair_scale, T.Glide.pull, pair_conj, je,
    ← Matrix.mulVec_mulVec, eq, Room.φ, h.deploy_fold hq]
  exact mul_eq_zero_of_right _ cart

end Null

variable [PocketTheory]

omit [TransferTheory] [FilterTheory] [PlaneTheory] [ArcTheory] in
theorem pocket_price (z) : Price (-(s).shirt) (Jac a.pocket z) := by
  rw [Ann.jac_pocket]
  apply diagonal_price
  have red : Price 0 a.red := by
    rw [h.regular.red]
    simpa only [zero_div] using (Price.ofNat 3).sqrt
  have unit : Price (-(s).shirt) a.pocketUnit :=
    (h.regular.len.val.div h.regular.a.priceLow).mono (by xpay (s).weight_pos [])
  have inv := h.regular.a.inv.mono (neg_le_neg (seam_shirt s))
  intro i
  fin_cases i
  · exact (unit.mul red).mono (by simp)
  · change Price _ (a.pocketUnit / 3)
    dprice (s).weight_pos [unit]
  · exact inv
  · exact inv

theorem pocket {v : K4} (hd : Price (FY (-0.01)) ((pJ - a.pocket z 2)/α))
    (hv : Price 0 v) (null : pair (a.gPocket z) v v = 0)
    (low : Low (FY ((s).b'/1000)) (v 2)) :
    Low (FY ((s).b'/100))
      ((Jac (r).fold (a.pocket z) *ᵥ (Jac a.pocket z *ᵥ v)) 1) := by
  obtain ⟨y, hy, e, hp⟩ := h.location hd
  have hq : a.pocket z ∈ (r).Q s := e ▸ h.deploy_maps hy
  have ey : (r).fold (a.pocket z) = y := by rw [← e, h.fold_deploy hy]
  let k := Jac a.pocket z *ᵥ v
  let l := Jac (r).fold (a.pocket z) *ᵥ k
  have hl : Price (-(s).fee) l :=
    ((h.fold_rate.price_jac hq).mulVec ((h.pocket_price z).mulVec hv)).mono
      (by xpay (s).weight_pos [])
  have hl₀ : pair (G.g y) l l = 0 := by
    rw [← ey]
    exact h.pilot_null hq null
  intro hu
  have hl₂ := h.pilot_positive hp hl hu.price hl₀
  have eq : k = Jac (r).deploy y *ᵥ l := by
    rw [← ey]
    unfold l
    rw [Matrix.mulVec_mulVec, jac_deploy_fold h.wellCut hq, Matrix.one_mulVec]
  have row := h.deploy_row hy hp (by xpay (s).weight_pos []) (by xpay (s).weight_pos [])
  have hk : Price (FY ((s).b'/300)) (k 2) := by
    rw [eq]
    unfold Matrix.mulVec dotProduct
    apply Price.sum
    intro i _
    by_cases hi : i = 2
    · subst i
      exact ((h.deploy_rate.price_jac hy 2 2).mul hl₂).mono (by xpay (s).weight_pos [])
    have p := row.apply i
    rw [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero] at p
    exact (p.mul (hl i)).mono (by xpay (s).weight_pos [])
  have e₂ : v 2 = a.a * k 2 := by
    unfold k
    rw [Ann.jac_pocket, Matrix.mulVec_diagonal]
    exact (mul_inv_cancel_left₀ h.regular.a.pos.ne' _).symm
  apply low
  rw [e₂]
  exact (h.regular.a.val.mul hk).high (by xpay (s).weight_pos [])

theorem built : Built b m a G where
  proper := {
    toWellCut := h.wellCut
    toPlacement := h.placement
    glider := fun _ => h.glider
    pocket := fun _ _ => h.pocket }
  hatched := h.hatched
  via := h.via
  jac := h.via_jac

end Gallery.Seed
end

/-!
# Sewing quiet overlap at the glider station

See ADS `jbelt`, `janchor`. Here the sewing uses a gauge transition (distinct
from the later transition of active and quiet fields). The beacon goes in
in Gaussian gauge. Leave it as-is at the quiet edge. Taper the gauge change,
not the field: thus beyond the transition we have only the tiny beacon
discrepancy with the quiet continuation; and exact vacuum throughout.

* Bring the stationary continuation into the room; apply retraining.
* Install the beacon.
* Taper. Differentiating the taper is expensive (the edge width), but
  the gauge change has a much higher price than this.
* Return with the quiet through estimate in Penrose units.
-/

section

open ZoomCalc T.Glide Trainer Room.Gallery
open Anchor (reach outWidth)
open scoped Matrix

namespace Gallery.Quilt

local notation "Jac" => T.Glide.jac

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {z : Params} {G : Rest}

abbrev hem (s : Stage) := s.fy (0.01 * s.b')
abbrev lane (s : Stage) := s.fy (0.31 * s.w)
abbrev δ (s : Stage) := s.fy (s.v 240)
abbrev δ' (s : Stage) := s.fy (s.v 239.9)
abbrev η (z : Params) := z.fy (z.v 234)

variable {r : Room} {Λ : K} {ga : Metric}

structure Next (s : Stage) (z : Params) : Prop where
  step : s.m.Next z.m
  weight : z.weight = s.fy (z.v 240)

/-! ## Bring in the next stationary patch -/

section Patch

theorem sub : sleeve s.fee ⊆ s.Y := sleeve_sub (shirt_fee s)

theorem equiv (h : r.WellCut s G) : Equivariant s.fee r.φ where
  shift a b i hi := by
    let v := dil s.α⁻¹ (shift4 a b i)
    refine ⟨s.frame.t v, s.frame.z v, fun y hy => ?_⟩
    have h₃ : Turn (shift4 a b i 3) := turn_shift4 a b hi
    rw [Room.φ, h.deploy_shift (sub hy) (show shift4 a b i 2 = 0 from rfl) h₃]
    apply h.regular.chart_shift_turn ((collar h).band (h.deploy_maps (sub hy)))
    · exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ rfl)
    · change Turn (1 * _)
      rwa [one_mul]
  rev y hy := by
    rw [Room.φ, h.deploy_rev (sub hy)]
    exact h.regular.chart_flip ((collar h).band (h.deploy_maps (sub hy)))

variable (n : Next s z)
include n

theorem reach_sub (h : r.WellCut s G) : r.X s ⊆ reach r.ann (outWidth z) := by
  intro x hx
  have j : Price (s.fy s.w) r.xJ := by
    apply Price.of_abs_le (b := 2 * mon (s.fy s.w)) (by dprice s.weight_pos [])
    rw [abs_of_pos ((half_pos <| mon_pos _).trans_le h.x_lo)]
    exact h.x_hi.trans (le_abs_self _)
  have e : r.ann.level x = r.ann.a * (r.ann.pitch x - r.pJ) + r.xJ := by
    rw [Ann.level, Room.xJ, Ann.x, Ann.x]; ring
  change High s.shirt _ at hx
  have p : Price (s.shirt / 2) (r.ann.level x) := by
    rw [e]; dprice s.weight_pos [j, hx, h.regular.a.val]
  exact p.high (by xpay s.weight_pos [n.step,n.weight])

variable (h : r.WellCut s G) (g : Anchor.Charged z r.ann Λ ga)
include h g

theorem patch : Anchor.Patch s.fee (r.X s) Λ ga :=
  let u := reach_sub n h
  { rate := (g.rate.restrict u).mono (by xpay s.weight_pos [n.step,n.weight])
    symm := fun _ hx => g.symm _ (u hx)
    toric := fun _ hx => g.toric _ (u hx)
    rev := fun _ hx => g.rev _ (u hx)
    vac := fun _ hx => g.vac _ (u hx) }

variable [ArcTheory]

theorem close : Anchor.Close (sleeve s.fee) (δ s) (cargo r.len ga r.φ) G.g := by
  intro y hy
  have hy := sub hy
  rw [← show cargo r.len r.ann.gCart r.φ y = _ from h.metric hy,
    cargo_apply, cargo_apply, ← smul_sub, ← twist_sub, twist, ← inv_pow]
  have d := (g.close _ (reach_sub n h (φ_maps h hy))).mono
    (show 2 * δ s ≤ _ from by xpay s.weight_pos [n.step,n.weight])
  have j := (φ_rate h).price_jac hy
  have jt : Price _ (Jac r.φ y)ᵀ := fun a b => j b a
  exact ((h.len.inv.pow 2).smul ((jt.mul d).mul j)).mono (by norm_num; xpay s.weight_pos [])

theorem change_gauge [RG.Theory] [ElemTheory] [Cal.ZoomTheory] [TransferTheory]
    [FilterTheory] [EE.Theory] [AxK.Theory] (t : s.Trains G s.fee)
    (l : r.len ^ 2 * Λ = G.lam) :
    ∃ m H, Shifted s G G.lam (cargo r.len ga r.φ) (hem s) (δ s) m H := by
  rw [← l]
  refine retrain t le_rfl (fee_pos s)
    (by xpay s.weight_pos []) (by xpay s.weight_pos [])
    (patch n h g) (fun _ hx => Filter.mem_of_superset (disc_mem_nhdsZ _) (disc_X h hx))
    h.len.pos.ne' (((φ_rate h).restrict sub).mono (two_shirt_fee s))
    (equiv h) (fun _ hy => φ_maps h (sub hy)) (by xpay s.weight_pos []) (close n h g) ?_
  rw [l, sub_self]; exact Price.zero

end Patch

/-! ## Beacon -/

abbrev narrow (s : Stage) := s.fy (1.1 * s.w)
abbrev broad (s : Stage) := s.fy (0.5 * s.b')
abbrev patchBox (s : Stage) (y : K4) := box (Room.hushWidth s) y

theorem widths (s : Stage) : broad s ≤ narrow s := by xpay s.weight_pos []
theorem bounds (s : Stage) (i) : broad s ≤ Room.hushWidth s i ∧ Room.hushWidth s i ≤ narrow s := by
  unfold Room.hushWidth
  split
  · exact ⟨widths s,le_rfl⟩
  · exact ⟨le_rfl,widths s⟩

theorem narrow_sub {y} : disc (narrow s) y ⊆ patchBox s y :=
  fun _ hx i => (High.apply hx i).mono (bounds s i).2

theorem broad_sub {y} : patchBox s y ⊆ disc (broad s) y := by
  intro x hx
  apply high_pi_iff.mpr; intro i
  exact High.mono (hx i) (bounds s i).1

variable {b : Metric} {m : Mask} {H : Rest}
variable (t : s.Trains G s.fee)

theorem δ_pos (s : Stage) : 0 < δ' s := by xpay s.weight_pos []

section
include t

theorem robust [ArcTheory] (e : Price (δ' s) (b - G.g)) (y) : Robust (b y) :=
  (trains_robust t y).stable ((e y).high (δ_pos s))

theorem metric [ArcTheory] [Cal.ZoomTheory] (e : Price (δ' s) (b - G.g))
    (a : ∀ y, HolAt b y) (sy : SymF b) (y) : EE.Spot.IsMetricAt b y :=
  ⟨Cal.niceM_zoom.mpr (a y), Filter.Eventually.of_forall sy,
    (robust t e y).det.ne_zero⟩

theorem install [Soft.Beacon] (n : Next s z) {g : Metric}
    (j : Shifted s G G.lam g (hem s) (δ s) m H) :
    ∃ b, Soft.Flame s G (η z) (s.edge / s.α) H.g b := by
  have calm : Soft.Calm s G :=
    ⟨t.timber, t.reversible, t.transverse,
      fun _ hy => t.vacuum _ (hy.mono (by xpay s.weight_pos []))⟩
  refine Soft.Beacon.install t.valid calm
    (trains_mono t (by xpay s.weight_pos [])).uniform
    j.trains.timber.valid.still ?_ (j.close.g.sub_symm.mono (by xpay s.weight_pos [])) ?_
    (by xpay s.weight_pos [n.step,n.weight])
  · refine ⟨(trains_mono j.trains (by xpay s.weight_pos [])).uniform,
      j.trains.timber.valid.sym, j.trains.reversible, j.trains.timber.gaussian, ?_⟩
    rw [show Soft.replace G H.g = H from by change Rest.mk G.lam _ = _; rw [← j.lam]]
    exact fun _ hy => j.trains.vacuum _ (hy.mono (by xpay s.weight_pos []))
  · rw [mul_div_cancel₀ _ (αne s)]
    exact (Price.mon _).mono (by xpay s.weight_pos [])

theorem beacon [ArcTheory] [Cal.ZoomTheory] (n : Next s z) {g : Metric}
    (j : Shifted s G G.lam g (hem s) (δ s) m H)
    (f : Soft.Flame s G (η z) (s.edge / s.α) H.g b) : Room.Hushed s G b := by
  have e : Price (δ' s) (b - G.g) :=
    (f.price.mono (by xpay s.weight_pos [n.step,n.weight])).sub_trans
      (j.close.g.sub_symm.mono (by xpay s.weight_pos []))
  have k := f.through
  have l := metric t e k.uniform.holAt k.sym
  exact
    { lifts := k.uniform.lifts
      hol := fun y => (k.uniform.hol y).mono broad_sub
      sym := k.sym
      rev := k.reversible
      lattice := f.lattice
      metric := l
      vacuum := fun hy => k.vacuum _ hy
      ricci := fun hy => sub_eq_zero.mp ((vacuum_iff (G := Soft.replace G b)
        (k.sym _) (l _).det_ne).mp (k.vacuum _ hy))
      close := e }

end

/-! ## Gauge adjustments -/

structure Adjustment (s : Stage) (θ : K4 → K4) : Prop where
  lifts : Lifts θ
  hol (y) : Hol θ (patchBox s y)
  shift (y a b k) : IntK k → θ (y + shift4 a b k) = θ y + shift4 a b k
  reversal (y) : θ (rev y) = rev (θ y)
  height (y) : Price (δ s) (θ y - y)

local notation "Pull" => T.Glide.pull

namespace Adjustment

variable {θ : K4 → K4} (a : Adjustment s θ)
include a

theorem adapted : Adapted (narrow s) Set.univ θ :=
  ⟨a.lifts, fun _ _ => (a.hol _).mono narrow_sub⟩

theorem atZ (y) : HolAt θ y := a.adapted.atZ trivial

theorem tiny (y) : High (narrow s) (θ y - y) :=
  (a.height y).high (by xpay s.weight_pos [])

theorem into {y} : Set.MapsTo θ (patchBox s y) (patchBox s y) :=
  fun _ hx i => High.sub_trans (narrow_sub (a.tiny _) i) (hx i)

theorem lane_into : Set.MapsTo θ (sleeve (lane s)) (sleeve (lane s)) :=
  fun _ hx => sleeve_disc hx ((a.tiny _).mono (by xpay s.weight_pos []))

variable [ArcTheory]

theorem jac_height (y) : Price (δ' s) (Jac θ y - 1) := by
  rw [← jac_id y]
  exact (Seed.jac_sub_price (a.adapted.hol y trivial) .id (fun _ _ => a.height _)).mono
    (by xpay s.weight_pos [])

theorem jac_price (y) : Price 0 (Jac θ y) := by
  rw [← sub_add_cancel (Jac _ _) 1]
  apply ((a.jac_height y).mono (δ_pos s).le).add
  intro i j; rw [Matrix.one_apply]; split
  · exact .one
  · exact .zero

theorem jac_hol (y) : Hol (Jac θ) (patchBox s y) := by
  change Hol (fun x i j => Jac θ x i j) _
  exact hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun _ =>
    ((a.hol y).apply i).hol_difZ_const (WideZ.box ..) _

theorem hol_pull (k : Room.Hushed s G b) (y) : Hol (Pull b θ) (patchBox s y) :=
  let l := a.jac_hol y
  (((l.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap).mul
    ((k.hol y).comp (a.hol y) a.into)).mul l)

theorem lifts_pull [TransferTheory] [FilterTheory] (k : Room.Hushed s G b) :
    Lifts (Pull b θ) := by
  have j := a.adapted.jac .univ
  have w : LiftsOn b Set.univ := k.lifts
  exact (j.transpose.lifts.mul (w.comp a.adapted.lifts (fun _ _ => trivial))).mul j.lifts

include t

theorem price (k : Room.Hushed s G b) (y) : Price (δ' s) (Pull b θ y - b y) := by
  have val (x) := (robust t k.close x).price
  have arg := ArcTheory.price_sub_disc ((k.hol y).mono narrow_sub) (fun _ _ => val _)
    (a.tiny y) mem_disc_self (a.height y)
  apply Price.sub_trans _ (arg.mono (by xpay s.weight_pos []))
  let d := Jac θ y
  rw [show Pull b θ y - b (θ y) =
    (d-1)ᵀ * b (θ y) * d + b (θ y) * (d-1) by
      rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, one_mul,
        sub_mul, mul_sub, mul_one, sub_add_sub_cancel]; rfl]
  have jt : Price (δ' s) (d - 1)ᵀ := fun i j => a.jac_height y j i
  exact (((jt.mul (val _)).mul (a.jac_price _)).mono (by simp)).add
    (((val _).mul (a.jac_height y)).mono (by simp))

theorem pull_hushed [TransferTheory] [FilterTheory] [Cal.ZoomTheory] [EE.Theory]
    (k : Room.Hushed s G b) : Room.Hushed s G (Pull b θ) := by
  have e : Price (δ' s) (Pull b θ - G.g) := fun y => (price t a k y).sub_trans (k.close y)
  have hb (y) : HolAt b y := ⟨_, (k.hol y).mono narrow_sub⟩
  have sy : SymF (Pull b θ) := fun _ => twist_symm (k.sym _)
  have lm := metric t e (fun _ => pull_holAt (hb _) (a.atZ _)) sy
  have vac : ∀ y ∈ sleeve (lane s), residual G.lam (Pull b θ) y = 0 := by
    intro y hy
    have d := (lm y).det_ne
    rw [← cargo_one] at d ⊢
    simpa only [one_pow, one_mul] using
      (cargo_vac one_ne_zero (hb _) (Filter.Eventually.of_forall k.sym)
        (a.atZ _) d).mpr (sub_eq_zero.mpr (k.ricci (a.lane_into hy)))
  refine ⟨a.lifts_pull k, a.hol_pull k, sy, ?_, ?_, lm, ?_,
    fun hy => sub_eq_zero.mp (vac _ hy), e⟩
  · rw [← cargo_one]
    funext y
    rw [revF_eq_twist, cargo_equiv (a.atZ _) (a.atZ _) Affine.reversal Affine.reversal
      (Filter.Eventually.of_forall a.reversal), ← revF_eq_twist, k.rev, cargo_apply]
  · intro y u v i hi h
    rw [← cargo_one]
    refine (twist_one _).symm.trans ?_
    have sh := Affine.shift (shift4 u v i)
    rw [cargo_equiv (a.atZ _) (a.atZ _) sh sh
      (Filter.Eventually.of_forall fun _ => a.shift _ _ _ _ hi),
      twist_one, k.lattice _ _ _ _ hi h, cargo_apply]
  · exact fun hy => (vacuum_iff (G := Soft.replace G (Pull b θ))
      (sy _) (lm _).det_ne).mpr (vac _ hy)

end Adjustment

/-! ## Two hem cutoffs -/

section Cut
open scoped KArith
omit [Request] [Design] [Forecast]

def cap (w : ℝ) (x : K) :=
  (1 - mon (-w) * x).smoothTransition * (1 + mon (-w) * x).smoothTransition

variable {x : K} {w : ℝ}

theorem cap_price : Price 0 (cap w x) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by simp)

theorem cap_one (h : High w x) : cap w x = 1 := by
  have e : High 0 (mon (-w) * x) :=
    ((Price.mon _).mul_high h).mono (by simp)
  rw [cap, K.smoothTransition.one_of_small, K.smoothTransition.one_of_small, mul_one]
  · simpa using e.neg
  · simpa using e

theorem cap_zero (h : ¬ Price w x) : cap w x = 0 := by
  rw [cap]
  rcases le_or_gt (1 - mon (-w) * x) 0 with a|a
  · rw [K.smoothTransition.zero_of_nonpos a, zero_mul]
  rcases le_or_gt (1 + mon (-w) * x) 0 with b|b
  · rw [K.smoothTransition.zero_of_nonpos b, mul_zero]
  exfalso
  have p : Price 0 (mon (-w) * x) :=
    Price.one.of_abs_le (by rw [abs_one, abs_le]; constructor <;> karith [a,b])
  have c := (ExactPrice.mon (-w)).inv.price.mul p
  rw [inv_mul_cancel_left₀ (mon_pos _).ne'] at c
  exact h (c.mono (by simp))

theorem cap_uniform [ElemTheory] (w : ℝ) : UniformZ w (cap w) where
  lifts :=
    let i := (LiftsOn.const (mon (-w))).mul (.id (A := K) (U := Set.univ))
    ((LiftsOn.const 1).sub i).smoothTransition.mul
      ((LiftsOn.const 1).add i).smoothTransition
  hol x := by
    have r : Hol (fun y => mon (-w) * y) (disc w x) := (Hol.const _).mul .id
    have h y (hy : y ∈ disc w x) : High 0 (mon (-w) * y - mon (-w) * x) := by
      rw [← mul_sub]
      exact ((Price.mon _).mul_high hy).mono (by simp)
    refine ((hol_smoothTransition (1 - mon (-w) * x)).comp ((Hol.const 1).sub r) ?_).mul
      ((hol_smoothTransition (1 + mon (-w) * x)).comp ((Hol.const 1).add r) ?_)
    · intro y hy
      change High 0 (_ - _)
      rw [sub_sub_sub_cancel_left]
      exact (h y hy).sub_symm
    · intro y hy
      change High 0 (_ - _)
      rw [add_sub_add_left_eq_sub]
      exact h y hy

end Cut

abbrev lip (s : Stage) := s.fy (1.06 * s.w)

/-- 0 both near the edge and outside the lane collar. -/
def sash (s : Stage) (x : K) := cap (lane s) x - cap (lip s) x

theorem lane_lip (s : Stage) : lane s ≤ lip s := by xpay s.weight_pos []

variable {y : K4} {x : K}

theorem sash_zero (h : High (lip s) x) : sash s x = 0 := by
  rw [sash, cap_one (h.mono (lane_lip s)), cap_one h, sub_self]

theorem sash_support (h : sash s x ≠ 0) : Price (lane s) x := by
  by_contra a
  exact h (by rw [sash, cap_zero a, cap_zero (fun p => a (p.mono (lane_lip s))), sub_self])

theorem sash_uniform [ElemTheory] (s : Stage) : UniformZ (lip s) (sash s) :=
  let f := cap_uniform (lane s)
  let g := cap_uniform (lip s)
  ⟨LiftsOn.sub f.lifts g.lifts,
    fun x => ((f.hol x).mono (disc_anti (lane_lip s))).sub (g.hol x)⟩

/-! ## Tapering -/

def taper (s : Stage) (f : K4 → K4) (y : K4) :=
  y + sash s (y 2) • (f y - y)

section Taper

variable {f : K4 → K4}

theorem taper_zero (hy : sash s (y 2) = 0) : taper s f y = y := by
  rw [taper, hy, zero_smul, add_zero]

theorem hem_lt (s : Stage) : hem s < lane s := by xpay s.weight_pos []

theorem at_hem (hy : sash s (y 2) ≠ 0) : y ∈ sleeve (hem s) :=
  (sash_support hy).high (hem_lt s)

theorem adjustment [ElemTheory] (k : Feather s.toParams (hem s) (δ s) f) :
    Adjustment s (taper s f) where
  lifts := by
    refine LiftsOn.id.add ?_
    apply extend (p := hem s) (c := fun y => y 2) (V := sleeve (hem s))
      (LiftsOn.id.apply _) (fun _ _ h => h) _ (hem_lt s)
    · intro y _ h
      exact sash_support (fun a => h (by rw [a, zero_smul]))
    · exact (LiftsOn.comp (sash_uniform s).lifts (LiftsOn.id.apply _) (fun _ _ => trivial)).smul
        (k.adapted.lifts.sub .id)
  hol y := by
    have sub : patchBox s y ⊆ disc (hem s) y := broad_sub.trans (disc_anti (by xpay s.weight_pos []))
    by_cases h : y ∈ sleeve (hem s)
    · refine Hol.id.add (Hol.smul ?_ (((k.adapted.hol y h).mono sub).sub .id))
      apply ((sash_uniform s).hol (y 2)).comp (Hol.id.apply 2)
      exact fun _ hz => (show High (narrow s) _ from hz 2).mono (by xpay s.weight_pos [])
    · apply Hol.id.congr
      intro z hz
      refine (taper_zero ?_).symm
      by_contra a
      exact h (sleeve_disc (at_hem a) (High.sub_symm (sub hz)))
  shift y u v i hi := by
    have two : (y + shift4 u v i) 2 = y 2 := add_zero _
    rw [taper, taper, two]
    by_cases h : sash s (y 2) = 0
    · rw [h, zero_smul, zero_smul, add_zero, add_zero]
    · rw [k.shift _ (at_hem h) u v i hi, add_sub_add_right_eq_sub, add_right_comm]
  reversal y := by
    rw [taper, taper, show rev y 2 = y 2 from rfl]
    by_cases h : sash s (y 2) = 0
    · rw [h, zero_smul, zero_smul, add_zero, add_zero]
    rw [k.rev y (at_hem h)]
    change _ = revLin _
    rw [map_add, map_smul, map_sub]; rfl
  height y := by
    by_cases h : sash s (y 2) = 0
    · rw [taper_zero h, sub_self]
      exact Price.zero
    rw [taper, add_sub_cancel_left]
    exact ((cap_price.sub cap_price).smul (k.value _ le_rfl y (at_hem h))).mono
      (by xpay s.weight_pos [])

theorem taper_near (h : Price (s.fy (1.09 * s.w)) (y 2)) :
    Pull b (taper s f) y = b y := by
  have hy := h.high (show lip s < _ from by xpay s.weight_pos [])
  have j : Jac (taper s f) y = Jac (fun z => z) y :=
    jac_congr ((sleeve_eventually hy).mono (fun _ hz => taper_zero (sash_zero hz)))
  rw [T.Glide.pull, j, taper_zero (sash_zero hy), jac_id, Matrix.transpose_one, one_mul, mul_one]

theorem taper_far (hy : y ∈ sleeve (lane s)) (h : Low (s.fy (1.04 * s.w)) (y 2)) :
    Pull b (taper s f) y = Pull b f y := by
  have eq z' (hz : z' ∈ disc (lip s) y) : taper s f z' = f z' := by
    have a := sleeve_disc hy (disc_anti (lane_lip s) hz)
    have c : ¬ Price (lip s) (z' 2) := by
      intro p
      have d : Price (lip s) (y 2) := by
        simpa using p.sub (High.apply hz 2).price
      have e := d.high (show s.fy (1.04*s.w) < lip s from by xpay s.weight_pos [])
      exact lt_irrefl _ (e.abs_lt h)
    rw [taper, sash, cap_one a, cap_zero c, sub_zero, one_smul, add_sub_cancel]
  have j : Jac (taper s f) y = Jac f y :=
    jac_congr ⟨lip s, fun _ hz => eq _ hz⟩
  rw [T.Glide.pull, j, eq y mem_disc_self]; rfl

end Taper

/-! ## Welding -/

omit [Request] [Design] [Forecast] in
theorem twist_price {p : ℝ} {D X : KMat 4 4} (d : Price 0 D) (h : Price p X) :
    Price p (twist D X) :=
  let d' : Price 0 Dᵀ := fun i j => d j i
  ((d'.mul h).mul d).mono (by simp)

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory] [EE.Theory]

include t

theorem weld (n : Next s z) (h : r.WellCut s G)
    (j : Shifted s G G.lam (cargo r.len ga r.φ) (hem s) (δ s) m H)
    (f : Soft.Flame s G (η z) (s.edge / s.α) H.g b) :
    Weld r s G z ga b (Pull b (taper s m.leave)) := by
  let θ := taper s m.leave
  have a : Adjustment s θ := adjustment j.wings.leave
  have k := beacon t n j f
  refine ⟨⟨k, Adjustment.pull_hushed t a k, f.through.gaussian,
    f.through.uniform, taper_near⟩, f.lamp, ?_⟩
  intro u hu lo
  let y := dil s.α u
  have hy : y ∈ sleeve (lane s) := hu
  have e : Pull H.g θ y = cargo r.len ga r.φ y :=
    (taper_far hy lo).trans (j.leave (sleeve_sub (hem_lt s).le hy))
  rw [pullG_dilate h (hu.mono (by xpay s.weight_pos [])) e.symm]
  have d : Price (η z - Soft.toll s) (Pull b θ y - Pull H.g θ y) := by
    rw [T.Glide.pull, T.Glide.pull, ← sub_mul, ← mul_sub]
    exact twist_price (a.jac_price y) (f.price _)
  rw [dilate_eq, dilate_eq, ← smul_sub, ← sub_mul, ← mul_sub, ← inv_pow]
  have pay := twist_price (diagonal_price (weight_price s)) d
  exact (((αexact s).inv.price.pow 2).smul pay).mono
    (by norm_num; xpay s.weight_pos [n.step,n.weight])

end Gallery.Quilt

open Gallery.Quilt

theorem galleryTheory [Request] [Design] [Forecast] [ArcTheory] [TransferTheory] [FilterTheory]
    [PlaneTheory] [PocketTheory] [RG.Theory] [ElemTheory] [Cal.ZoomTheory]
    [EE.Theory] [AxK.Theory] [Soft.Beacon] : GalleryTheory where
  build h := h.built
  quiet {_ r s G w z Λ ga} h t c i u g l := by
    have n : Next s z := ⟨i,u⟩
    have tc := trains_mono t (c.trans (show _ ≤ s.fee from by xpay s.weight_pos []))
    obtain ⟨m,H,j⟩ := change_gauge n h.toWellCut g tc l
    obtain ⟨b,f⟩ := install tc n j
    exact ⟨_,_,weld tc n h.toWellCut j f⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.galleryTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
