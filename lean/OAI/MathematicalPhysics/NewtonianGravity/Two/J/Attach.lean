module

public import OAI.MathematicalPhysics.NewtonianGravity.Junctions
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Arm.RegularSpec
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Euler Filter Real
open scoped Topology ContDiff FastNormed FastBox

variable {E : PFrame} {t : ℝ} {S : Station}

/-- An outer arm germ at fixed R. The unstable prescription u yields an exact
binding parameter for a zero-spin string along the arm. Its value at 0 is suitable
for aiming when irrationality holds. -/
structure Focus (S : Station) (d : EDwell E t) (R : ℝ) (u : ℝ → Pair)
    (δ : Pair) (K : ℝ × W → W) : Prop where
  outer : Outer S E R (d.unstable (u 0)) δ K
  real : E.IsReal
  aligned : (d.unstable (u 0)).1 = 0
  yaw : δ.2 = 0
  smooth : CAt ∞ u 0
  small : ‖u 0‖ < d.r
  energy (c) : (u c).1 = S.h * R ^ 2
  pin : ∀ᶠ c in 𝓝 0,
    (K (0, d.unstable (u c))).1 = 0 ∧ (K (0, d.unstable (u c))).2.1 = c
  aimed : ∀ᶠ s in 𝓝 0, Aimed d ((0, s), u 0)

/-! ## Outer arm germ -/

namespace Germ

-- A contracting backwards string characterizes the right-hand limit.
lemma string (d : EDwell E t) (x : Pair → Seed ES ℝ) (g : Pair → Pair)
    (hg : ∀ p, ‖g p‖ ≤ ‖p‖)
    (hx : ∀ᶠ p in 𝓝 0, ‖x p‖ < d.r)
    (hs : ∀ᶠ p in 𝓝 0, advance E .future t (echart E .future) (x (g p)) = x p) :
    ∀ᶠ p in 𝓝 0, d.unstable (x p).2 = shape (echart E .future) (x p) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (hx.and hs)
  simp only [dist_zero_right] at h
  filter_upwards [near_lt (E := Pair) (r := ε) (by rwa [norm_zero])] with p hp
  have hb (n : ℕ) : ‖g^[n] p‖ < ε := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact lt_of_le_of_lt (hg _) ih
  have hc := (h hp).1
  rw [d.unstable_sol hc]
  refine congrArg _ (d.right_unique hc (fun n => x (g^[n] p))
    (fun n => (h (hb n)).1) ?_ rfl)
  intro n
  rw [Function.iterate_succ_apply']
  exact (h (hb n)).2

variable {m : Wedge}

def arm (m : Wedge) (p : Pair) := armCuts.arm .future m p.1 p.2

lemma arm_limit (ec : ArmCutSpec) (hm : m.Pos) :
    Tendsto (arm m) (𝓝 0) (𝓝 0) := by
  rw [show (0 : W) = arm m 0 from (ec.arm_zero _ (ec.zero hm)).symm]
  exact (ec.analytic _ (ec.zero hm)).continuousAt.tendsto

def mode (m : Wedge) (p : Pair) : Pair := (p.1, grow m.frame (arm m p))

lemma mode_limit (ec : ArmCutSpec) (hm : m.Pos) :
    Tendsto (mode m) (𝓝 0) (𝓝 0) :=
  (continuous_fst.tendsto _).prodMk_nhds <|
    (grow m.frame).map_zero ▸
      ((grow m.frame).continuous.tendsto _).comp (arm_limit ec hm)

lemma on_graph (r : RadialSpec) (ec : ArmCutSpec)
    (d : EDwell m.frame t) (hm : m.Pos) (hp : 0 < m.p - 1) :
    ∀ᶠ p in 𝓝 0, d.unstable (mode m p) = arm m p := by
  let x (p : Pair) := seed (echart m.frame .future) p.1 0 (arm m p)
  have hx : Tendsto x (𝓝 0) (𝓝 0) := by
    have h := ((decay m.frame).continuous.tendsto _).comp (arm_limit ec hm)
    rw [map_zero] at h
    exact (tendsto_const_nhds.prodMk_nhds h).prodMk_nhds (mode_limit ec hm)
  let g (p : Pair) := (p.1 / exp (2 * t), p.2 / exp ((m.p - 1) * t))
  suffices hh : ∀ᶠ p in 𝓝 0, d.unstable (x p).2 = shape (echart m.frame .future) (x p) from
    hh.mono fun p h => h.trans (shape_seed ..)
  apply string d x g
  · have ha (y a : ℝ) (ha : 0 < a) : ‖y / exp (a * t)‖ ≤ ‖y‖ := by
      rw [norm_div, Real.norm_of_nonneg (exp_pos _).le]
      exact div_le_self (norm_nonneg _) (one_le_exp_iff.mpr (mul_pos ha d.t_pos).le)
    exact fun p => max_le_max (ha _ _ zero_lt_two) (ha _ _ hp)
  · exact hx.eventually (near_lt d.zero_lt)
  · have hg : Tendsto g (𝓝 0) (𝓝 0) := by
      have h : Continuous g := (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
      simpa only [show g 0 = 0 from Prod.ext (zero_div _) (zero_div _)] using h.tendsto 0
    have h := (tendsto_const_nhds.prodMk_nhds hg).eventually (r.step_arm hm .future t)
    filter_upwards [h] with p hp
    have h₁ : (g p).1 * exp (2 * t) = p.1 := div_mul_cancel₀ _ (exp_ne_zero _)
    have h₂ : (g p).2 * exp ((m.p - 1) * t) = p.2 := div_mul_cancel₀ _ (exp_ne_zero _)
    dsimp only at hp
    rw [h₁, h₂] at hp
    rw [advance, show x (g p) = seed _ _ _ _ from rfl, shape_seed]
    change seed _ (exp t ^ 2 * (g p).1) (down t * 0)
      (m.frame.step _ _ (g p).1 0 (armCuts.arm _ _ _ _)) = _
    rw [mul_comm (_ ^ _), ← exp_nat_mul, Nat.cast_ofNat, h₁, mul_zero, hp]
    rfl

lemma aim {d : EDwell E t} (hf : Flex d) :
    ∀ᶠ u in 𝓝 0, ∀ᶠ s in 𝓝 0, Aimed d ((0, s), u) :=
  (((tendsto_const_nhds.prodMk_nhds tendsto_snd).prodMk_nhds tendsto_fst).eventually hf).curry

def params (S : Station) (p : ℝ → ℝ) (R c : ℝ) : Pair :=
  (S.h * R ^ 2, p c * R ^ (Wedge.p S.m - 1))

lemma params_limit {p : ℝ → ℝ} (hc : ContinuousAt p 0) (hp : 0 < Wedge.p S.m - 1) :
    Tendsto (fun z => params S p z.1 z.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 0) := by
  let L := (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (0 : ℝ))
  have hr : Tendsto Prod.fst L (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have h := ((hr.pow 2).const_mul S.h).prodMk_nhds
    ((hc.tendsto.comp tendsto_snd).mul ((continuousAt_rpow_const _ _ (.inr hp.le)).tendsto.comp hr))
  rw [zero_rpow hp.ne', mul_zero, zero_pow (by decide), mul_zero] at h
  exact h

lemma focus (r : RadialSpec) (ec : ArmCutSpec) (ej : EjectionSpec) (a : Arm.Regular S)
    {d : EDwell (Wedge.frame S.m) t} (hf : Flex d) :
    ∃ R u δ K, Focus S d R u δ K := by
  obtain ⟨p, z, h, hz⟩ := a .future
  have hm : Wedge.Pos S.m := d.good.central.pos
  have hp : 0 < Wedge.p S.m - 1 := ej.growth_pos .near hm
  have he := (on_graph r ec d hm hp).and
    ((mode_limit ec hm).eventually ((near_lt d.zero_lt).and (aim hf)))
  obtain ⟨R, ⟨T, hT⟩, hR⟩ :=
    (h.passage.and ((params_limit h.amp.continuousAt hp).eventually he).curry).exists
  let u (c : ℝ) := mode S.m (params S p R c)
  let x (c : ℝ) := arm S.m (params S p R c)
  have hull : ∀ᶠ c in 𝓝 0, d.unstable (u c) = x c :=
    hR.mono fun _ hc => hc.1
  obtain ⟨hc, ht, hs, hb⟩ := hT.self_of_nhds
  have hx : CAt ∞ x 0 := h.amp.jThen (AnalyticAt.cAt (ec.analyticAt .future hs))
  obtain ⟨K, k, hk⟩ := Outer.make (S := S) (w := x 0) d.good rfl
    (ec.on_cut .future hs) h.safe.self_of_nhds (hop_zero_iff.mpr hb) ht
  have kv : ∀ᶠ c in 𝓝 0, K (0, x c) = (0, z c) :=
    k.agree (tendsto_const_nhds.prodMk_nhds hx.continuousAt)
      (hk.symm ▸ tendsto_const_nhds.prodMk_nhds h.smooth.continuousAt)
      (hc.tendsto.prodMk_nhds tendsto_const_nhds)
      (hT.mono fun _ h => hop_zero_iff.mpr h.2.2.2)
  refine ⟨R, u, _, K, hull.self_of_nhds.symm ▸ k, Wedge.frame_real _, ?_, rfl, ?_,
    hR.self_of_nhds.2.1, fun _ => rfl, ?_, hR.self_of_nhds.2.2⟩
  · rw [hull.self_of_nhds]
    exact ec.center_zero .future hs.2
  · exact CAt.const.prodMk (hx.jThen (ContDiff.cAt (grow (Wedge.frame S.m)).contDiff))
  · filter_upwards [hull, kv, hz] with c hx hk hz
    rw [hx, hk]
    exact ⟨rfl, hz⟩

end Germ

/-! ## Long finite dwell and implicit pinning -/

namespace Focus
section
variable (d : EDwell E t) (R : ℝ) (u : ℝ → Pair) (K : ℝ × W → W)

/-- Prescribe the unstable boundary by the arm. -/
def data (p : Pin) : Seed ES ℝ := (p.1, u p.2)

/-- Arrival spin and shape before traversing the outer leg. -/
def land (n : ℕ) (p : Pin) :=
  (p.1.1 * geo t R n, d.right n (data u p))

def limit (p : Pin) : ℝ × W :=
  (0, d.unstable (u p.2))

def out (n : ℕ) (p : Pin) :=
  K (land d R u n p)

end

variable {d : EDwell E t} {R : ℝ} {u : ℝ → Pair} {δ : Pair} {K : ℝ × W → W}
  (h : Focus S d R u δ K)
include h

lemma pos : 0 < R := h.outer.on_cut.pos
lemma smooth_data : CAt ∞ (data u) 0 := cAt_fst.prodMk (cAt_snd.jThen h.smooth)
lemma small_data : ‖data u 0‖ < d.r := pair_lt d.zero_lt h.small

lemma land_conv : CConv ∞ atTop 0 (land d R u) (limit d u) := by
  have hj : CConv ∞ atTop (0 : Pin)
      (fun n p => p.1.1 * geo t R n) (fun _ => 0) :=
    (cConv_id.fst.fst.mul (cConv_const (geo_tendsto d.t_pos R))).congr
      (.of_forall fun _ => rfl) (.of_forall fun p => (mul_zero p.1.1).symm)
  exact hj.prodMk ((cConv_fixed h.smooth_data.ev).post (d.conv_right h.small_data))

lemma out_conv : CConv ∞ atTop 0 (out d R u K) (K ∘ limit d u) :=
  h.land_conv.comp_left h.outer.smooth.ev

/-- Solve for the limiting binding parameter so that the actual binding
is prescribed. -/
lemma solve :
    ∃ c : ℕ → Pin → ℝ, CConv ∞ atTop 0 c Prod.snd ∧
      ∀ᶠ b in patch 0, (out d R u K b.1 (b.2.1, c b.1 b.2)).2.1 = b.2.2 := by
  have hb : CConv ∞ atTop 0 (fun n p => (out d R u K n p).2.1) Prod.snd := by
    refine h.out_conv.snd.fst.congr (.of_forall fun _ => rfl) ?_
    exact ((continuous_snd.tendsto (0 : Pin)).eventually h.pin).mono fun _ h => h.2.symm
  have hg := ((cConv_id (x := (0 : Pin × ℝ))).fst.fst.prodMk cConv_id.snd).post hb
  have hv : CConv ∞ atTop ((0 : Pin), (0 : Pin).2)
      (fun n b => (out d R u K n (b.1.1, b.2)).2.1 - b.1.2)
      (fun b => b.2 - b.1.2) := hg.sub cConv_id.fst.snd
  have hd : (fderiv ℝ (fun b : ℝ => b - 0) 0).IsInvertible := by
    simp only [sub_zero, fderiv_fun_id]
    exact ⟨.refl .., rfl⟩
  have hi := hv.implicit_graph (q := Prod.snd) (by simp)
    continuous_snd.continuousAt (.of_forall fun _ => sub_self _) hd
  exact ⟨_, hi.conv, hi.solves.mono fun _ h => sub_eq_zero.mp h⟩

lemma trip :
    Trip S E (patch 0)
      (fun b => geo t R b.1) (fun b => b.2.1.1 * geo t R b.1)
      (fun b => d.left b.1 (data u b.2)) (fun b => out d R u K b.1 b.2) := by
  refine d.launch h.outer CTend.num ?_ h.land_conv.ctJ
  have hz : CTend (fun b => data u b.2) (patch 0) (𝓝 (data u 0)) :=
    (cConv_fixed h.smooth_data.ev).ctJ
  filter_upwards [hz.cont, hz.tends.eventually (near_lt h.small_data)] with b hb hs
  exact ⟨hb, hs, h.energy _, rfl⟩

lemma land_rate :
    ∃ q ∈ Set.Ioo 0 1, ∃ C, ∀ᶠ b in patch (0 : Pin),
      dist (land d R u b.1 b.2) (limit d u b.2) ≤ C * q ^ b.1 := by
  let q := max (down t) d.q
  have hq : q ∈ Set.Ioo 0 1 := ⟨lt_max_of_lt_left (down_pos _), max_lt (down_lt d.t_pos) d.q_lt⟩
  let C := ‖shape (echart E .future)‖ * (2 * d.r)
  have hc : 0 ≤ C := mul_nonneg (norm_nonneg _) (mul_nonneg zero_le_two d.r_pos.le)
  refine ⟨q, hq, max (d.r * R) C, ?_⟩
  have hz := (cConv_fixed (l := (atTop : Filter ℕ)) h.smooth_data.ev).tendsto
  filter_upwards [hz.eventually (near_lt h.small_data)] with b hb
  refine max_le ?_ ?_
  · change dist (b.2.1.1 * geo t R b.1) 0 ≤ _
    rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (geo_pos t h.pos _).le,
      geo, ← mul_assoc]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (down_pos _).le (le_max_left ..) _)
      (pow_nonneg (down_pos _).le _) (le_max_of_le_right hc)
    exact le_max_of_le_left (mul_le_mul_of_nonneg_right (left_lt (left_lt hb)).le h.pos.le)
  · apply (d.unstable_rate hb _).trans
    rw [mul_comm (_ ^ _), ← mul_assoc]
    exact mul_le_mul (le_max_right ..) (pow_le_pow_left₀ d.q_pos.le (le_max_right ..) _)
      (pow_nonneg d.q_pos.le _) (le_max_of_le_right hc)

lemma rate :
    ∃ q ∈ Set.Ioo 0 1, ∃ C, ∀ᶠ b in patch 0, ‖(out d R u K b.1 b.2).1‖ ≤ C * q ^ b.1 := by
  obtain ⟨q, hq, C, hc⟩ := h.land_rate
  obtain ⟨L, V, hV, hL⟩ :=
    (h.outer.smooth.fst.contDiffAt.of_le (by simp)).exists_lipschitzOnWith
  refine ⟨q, hq, L * C, ?_⟩
  have hv : ∀ᶠ p in 𝓝 0, limit d u p ∈ V ∧ (K (limit d u p)).1 = 0 :=
    (h.land_conv.contDiffAt.continuousAt.eventually hV).and
      (((continuous_snd.tendsto _).eventually h.pin).mono fun _ h => h.1)
  filter_upwards [hc, tendsto_snd.eventually hv, h.land_conv.tendsto.eventually hV]
    with b hb hlim hv
  rw [← dist_zero_right, ← hlim.2, mul_assoc]
  exact (hL.dist_le_mul _ hv _ hlim.1).trans (mul_le_mul_of_nonneg_left hb L.coe_nonneg)

lemma aim (hi : Irr E t)
    {s : ES} (hs : ‖s‖ < d.r) (ha : Aimed d ((0, s), u 0)) (hv : (d.stable (0, s)).1 ≠ 0)
    {f : ℕ → ES} (hf : Tendsto f atTop (𝓝 s)) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Spreads (fun n => (out d R u K n ((0, f n), c n)).1) := by
  let z (n : ℕ) := data u ((0, f n), c n)
  have hz : Tendsto z atTop (𝓝 ((0, s), u 0)) :=
    (tendsto_const_nhds.prodMk_nhds hf).prodMk_nhds (h.smooth.continuousAt.tendsto.comp hc)
  have ht := (d.conv_right (pair_lt (pair_lt d.zero_lt hs) h.small)).tendsto_apply hz
  have hw := ha hi hv hz (.of_forall fun _ => rfl)
  obtain ⟨A, hA, hB, hk⟩ := h.outer.factor h.real h.aligned h.pin.self_of_nhds.1 h.yaw
  refine hw.transfer ?_ (hA.tendsto.comp ht) hB
  filter_upwards [ht.eventually hk] with n hn
  change (K (0 * geo t R n, _)).1 = _
  rw [zero_mul]
  exact hn

lemma attach : Attachment S d := by
  obtain ⟨c, hc, hb⟩ := h.solve
  let g (n : ℕ) (p : Pin) := (p.1, c n p)
  have hg : CConv ∞ atTop 0 g id := cConv_id.fst.prodMk hc
  have hz := hg.comp_left h.smooth_data.ev
  refine ⟨R, h.pos,
    fun n p => d.left n (data u (g n p)), fun n p => out d R u K n (g n p),
    ⟨hz.post (d.conv_left h.small_data), h.trip.comp (CTend.num.pair hg.ctJ), ?_, ?_⟩, ?_⟩
  · filter_upwards [hz.tendsto.eventually (near_lt h.small_data),
      hb, (hg.post h.out_conv).eventually_contDiffAt] with b hs hb hc
    exact ⟨d.code_left hs _, hb, hc⟩
  · obtain ⟨q, hq, C, hC⟩ := h.rate
    exact ⟨q, hq, C, hg.tendsto_nhds.eventually hC⟩
  · intro hi
    have hp : Tendsto (fun s => ((0, s), 0)) (𝓝 0) (𝓝 (0 : Pin)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
    filter_upwards [near_lt d.zero_lt, h.aimed, hp.eventually hc.eventually] with s hs ha hc hv f hf
    exact h.aim hi hs ha hv hf
      (hc.tendsto_apply ((tendsto_const_nhds.prodMk_nhds hf).prodMk_nhds tendsto_const_nhds))

end Focus

/-- Euler dwell with arm continuation. -/
public theorem attach (r : RadialSpec) (ec : ArmCutSpec) (ej : EjectionSpec)
    (a : Arm.Regular S) {d : EDwell (Wedge.frame S.m) t} (hf : Flex d) :
    Attachment S d := by
  obtain ⟨_, _, _, _, h⟩ := Germ.focus r ec ej a hf
  exact h.attach

/-! ## Late-cut matching -/

namespace LateCut

variable {s : Side} {ρ ε : ℝ}

lemma orient_on {h j : ℝ} {w} (hw : E.On ρ h (s.time j) w) :
    E.On ρ h j (orient s w) := by
  cases s
  · exact hw
  · exact neg_neg j ▸ hw.rev

/-- The smallness test persists through any outward step. -/
lemma extend {ρ' : ℝ} {x y : W} {δ}
    (hs : Stays E s ε ρ x) (hm : E.m.Pos) (hr : ρ < ρ') (hy : E.On ρ' 0 1 y)
    (hp : Hop E.m 0 (E.slice s ρ 0 (1, x)) (E.slice s ρ' 0 (1, y)) δ)
    (hd : 0 < s.time δ.1) :
    ‖y‖ < ε ∧ Stays E s ε ρ' y := by
  refine ⟨hs hr hy hp hd, ?_⟩
  intro r hr' z hz a h ha
  apply hs (hr.trans hr') hz (hp.trans h hm (.inl rfl))
  cases s
  · exact add_pos hd ha
  · change 0 < -(δ.1 + a.1)
    rw [neg_add]
    exact add_pos hd ha

lemma extend_oriented {ρ' : ℝ} {x y : W} {δ}
    (hs : Stays E s ε ρ (orient s x)) (he : E.Good) (hr : ρ < ρ')
    (hx : E.On ρ 0 (s.time 1) x) (hy : E.On ρ' 0 (s.time 1) y)
    (hp : Hop E.m 0 (E.slice .future ρ 0 (s.time 1, x)) (E.slice .future ρ' 0 (s.time 1, y)) δ)
    (hd : 0 < δ.1) :
    ‖y‖ < ε ∧ Stays E s ε ρ' (orient s y) := by
  rw [← orient_norm s y]
  have hm := he.central.pos
  cases s
  · exact extend hs hm hr (orient_on hy) hp hd
  · have h := (hp.rev hm (.inl rfl)).symm hm (.inl rfl)
    rw [← he.slice_rev _ hx, ← he.slice_rev _ hy, Side.time_past, neg_neg] at h
    refine extend hs hm hr (orient_on hy) h ?_
    exact neg_pos.mpr (neg_neg_of_pos hd)

lemma spin_step (s : Side) (ρ t : ℝ) :
    down t * innerSpin s ρ = innerSpin s (ρ * exp t) := by
  rw [down, mul_comm, innerSpin, innerSpin, ← div_eq_mul_inv, div_mul_eq_div_div]

/-- A small inner-cut seed meeting the test. -/
def Valid (E : PFrame) (s : Side) (ε : ℝ) (z : Seed ES ℝ) : Prop :=
  ∃ ρ > 0, ‖innerSpin s ρ‖ < ε ∧ ∃ w : W, ‖w‖ < ε ∧
    Stays E s ε ρ (orient s w) ∧ seed (echart E .future) 0 (innerSpin s ρ) w = z

def FitsBall (d : EDwell E t) (ε : ℝ) : Prop :=
  ∀ ⦃a w⦄, ‖a‖ < ε → ‖w‖ < ε → ‖seed (echart E .future) 0 a w‖ < d.r

variable {d : EDwell E t}

lemma persists (hb : FitsBall d ε) {z} (h : Valid E s ε z) :
    ‖z‖ < d.r ∧ Valid E s ε (advance E .future t (echart E .future) z) := by
  obtain ⟨r, hr, ha, w, hw, hs, rfl⟩ := h
  have hz := hb ha hw
  have hk := d.reg hz
  rw [shape_seed] at hk
  change E.StepAt .future t 0 (innerSpin s r) w at hk
  have hc : 0 = (0 : ℝ) * r ^ 2 := (zero_mul _).symm
  have hh := extend_oriented hs d.good
    ((lt_mul_iff_one_lt_right hr).mpr (one_lt_exp_iff.mpr d.t_pos))
    (hk.source hr hc rfl) (hk.target hr hc rfl) (hk.hop hr hc rfl)
    (mul_pos (pow_pos hr _) (hk.elapsed_pos d.t_pos))
  refine ⟨hz, _, mul_pos hr (exp_pos t), ?_, _, hh.1, hh.2, ?_⟩
  · rw [← spin_step, norm_mul, Real.norm_of_nonneg (down_pos _).le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (down_lt d.t_pos).le) ha
  · rw [advance, shape_seed, ← spin_step]
    exact congrArg (fun b => seed _ b _ _) (mul_zero _).symm

/-- The stable retraction used at late cuts. -/
def retract (d : EDwell E t) (s : Side) (ρ : ℝ) (x : W) :=
  orient s (d.stable (innerSpin s ρ, decay E (orient s x)))

lemma fixes (hb : FitsBall d ε) (hr : 0 < ρ) (ha : ‖innerSpin s ρ‖ < ε)
    ⦃x : W⦄ (hx : ‖x‖ < ε) (hs : Stays E s ε ρ x) :
    retract d s ρ x = x := by
  let z := seed (echart E .future) 0 (innerSpin s ρ) (orient s x)
  let f := advance E .future t (echart E .future)
  have h : Valid E s ε z :=
    ⟨ρ, hr, ha, orient s x, by rwa [orient_norm], by rwa [orient_twice], rfl⟩
  have hall (n : ℕ) : Valid E s ε (f^[n] z) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact (persists hb ih).2
  have hz := (persists hb h).1
  have hv : d.sol (0, ⊤) z = z :=
    d.left_unique hz (fun n => f^[n] z) (fun n => (persists hb (hall n)).1)
      (fun n => (Function.iterate_succ_apply' ..).symm) rfl
  change orient s (d.stable z.1) = x
  rw [d.stable_sol hz, hv, shape_seed, orient_twice]

def prescribe (E : PFrame) (s : Side) (ρ : ℝ) (v : W × ℝ) : Pin :=
  ((innerSpin s ρ, decay E (orient s v.1)), v.2)

variable {R j : ℝ} {A P : ℕ → Pin → W}

lemma tail (hb : FitsBall d ε) (hm : E.m = S.m) (hj : 0 < j) (k : ℕ)
    (he : ρ = R / geo t j k)
    (hr : 0 < ρ) (ha : ‖innerSpin s ρ‖ < ε)
    {z : W} (h : Fits S d R A P (prescribe E s ρ (z, 0))) :
    ∃ G B Q, Tail S E (geo t j) s ε ρ z G B Q := by
  let p := prescribe E s ρ
  have hp : ContDiff ℝ ∞ p :=
    (contDiff_const.prodMk ((decay E).contDiff.comp
      ((orient s).contDiff.comp contDiff_fst))).prodMk contDiff_snd
  have hc : CConv ∞ (atTop : Filter ℕ) (z, 0) (fun _ => p) p :=
    cConv_fixed (.of_forall fun _ => hp.contDiffAt)
  have hn := tendsto_sub_atTop_nat k
  have hg := (CTend.index hn).pair hc.ctJ
  have ht : Trip S E (patch (z, 0))
      (fun b => geo t j b.1 * ρ) (fun b => s.time (geo t j b.1))
      (fun b => A (b.1 - k) (p b.2)) (fun b => P (b.1 - k) (p b.2)) := by
    apply (h.trip.comp hg).congr
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop k)] with b hk
    rw [geo_shift hj R hk, ← he]
    exact ⟨rfl, innerSpin_mul s hr _, rfl, rfl⟩
  refine ⟨retract d s ρ, fun n v => orient s (A (n - k) (p v)),
      fun n v => orient s (P (n - k) (p v)), fixes hb hr ha,
      (hc.post (h.conv.reindex hn)).clm (orient s), ?_,
      ht.orient_flows s d.good (hm ▸ d.good.central.pos)⟩
  obtain ⟨q, hq, C, hC⟩ := h.rate
  obtain ⟨N, hN, hwin⟩ := decay_wins d.t_pos hq hj C k
  refine ⟨N, hN, ?_⟩
  filter_upwards [ht.on_cut, ht.safe, hg.tends.eventually h.pins, hg.tends.eventually hC,
    tendsto_fst.eventually hwin] with b hx hy hpins hb hw
  rw [orient_binding, orient_fst, orientPair_norm]
  exact ⟨(orient s).contDiff.contDiffAt.comp _ (hpins.2.2.comp _ hp.contDiffAt),
    orient_on hx, orient_safe s hy, hpins.2.1, (pow_le_pow_left₀ (norm_nonneg _) hb _).trans hw⟩

lemma small (h : Fits S d R A P 0) :
    ∃ ε > 0, FitsBall d ε ∧ ∀ ⦃s ρ z⦄, ‖innerSpin s ρ‖ < ε → ‖z‖ < ε →
      Fits S d R A P (prescribe E s ρ (z, 0)) := by
  have hw : Tendsto (@Prod.snd ℝ W) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have hd := ((decay E).continuous.tendsto _).comp hw
  have hg := ((grow E).continuous.tendsto _).comp hw
  rw [map_zero] at hd hg
  have ha := (continuous_fst.tendsto _).prodMk_nhds hd
  have hb : Tendsto (fun p : ℝ × W => seed (echart E .future) 0 p.1 p.2) (𝓝 0) (𝓝 0) :=
    ha.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hg)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
    ((hb.eventually (near_lt d.zero_lt)).and
      ((ha.prodMk_nhds tendsto_const_nhds).eventually h.eventually))
  simp only [dist_zero_right] at he
  refine ⟨ε, hε, fun _ _ hx hy => (he (pair_lt hx hy)).1, ?_⟩
  intro s ρ z hr hz
  exact (he (pair_lt hr ((orient_norm s z).trans_lt hz))).2

lemma spin_small (hε : 0 < ε) : ∀ᶠ r in atTop, ∀ s, ‖innerSpin s r‖ < ε := by
  refine eventually_all.mpr fun s => ?_
  exact (innerSpin_tendsto s).eventually (near_lt (by rwa [norm_zero]))

end LateCut

/-- Matching at cofinally late cuts, for geometric spins. -/
public theorem late {j : ℝ} {d : EDwell E t} (ha : Attachment S d) (hm : E.m = S.m)
    (hj : 0 < j) : Late S E (geo t j) := by
  obtain ⟨R, hR, _, _, h, -⟩ := ha
  obtain ⟨ε, hε, hb, hf⟩ := LateCut.small h
  have hg := geo_large d.t_pos hj hR
  refine ⟨ε, hε, hg.frequently (Eventually.frequently ?_)⟩
  filter_upwards [hg.eventually (LateCut.spin_small hε)] with k hk s z hz
  exact LateCut.tail hb hm hj k rfl (div_pos hR (geo_pos _ hj _)) (hk s) (hf (hk s) hz)

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
