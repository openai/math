module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Cross.Interfaces
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Finale

/-!
# Crossing proof

Vacuum path for the corollary on independence. Connecting two statistical
waves at neighboring frequencies, as part of connecting the actual vacuum
solutions. This uses the proof technology
of V.D4–7 but with *two* engines. The result is `Cross.API` (`Cross.provider` below).

* Routing metric slots at neighboring frequencies (`shift`)
* Deterministic estimates for mixing two waves (`bend`, `Fund.mix`)
* Moving Wick tensor prices, padding for different noise spaces (`PadCode`)
* Obtaining the key correction in the mixture: a mixed return wave
  (`Duo`, `Register.correction`)
* Reading, building the two segments (`viable`)

Two-frequency convention: with `{g f : Freq}`, the default is `f`. Use
`atFreq[g]` to switch the implicit argument, e.g. in a packet estimate
about an object which needn't itself mention a frequency. Pretty printing
can hide the difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Cross

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stat Stat.D Render Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Routing slots at neighboring frequencies

The treatment of a dyadic component as “low” (for the gas variation),
or its contribution to the background change driving the leading wave,
can jump as the frequency moves. In connecting two neighboring waves we
make linear changes to the slots of the second. This lets us arrange
agreement not only about the gas and total low input for computing the
residual, but also (at one end of a deformation) about the controls
of the leading wave.
-/

section Slots

def cut (q : ℝ) : ℕ := ⌊Real.logb 2 q⌋₊

variable {p q n m : ℝ}

theorem le_cut {i : ℕ} (h : 1 ≤ p) : i ≤ cut p ↔ dyFreq i ≤ p := by
  rw [cut, Nat.le_floor_iff (Real.logb_nonneg one_lt_two h),
      Real.le_logb_iff_rpow_le one_lt_two (one_pos.trans_le h),
      Real.rpow_natCast, dyFreq]

theorem cut_mono (hp : 1 ≤ p) (h : p ≤ q) : cut p ≤ cut q :=
  (le_cut (hp.trans h)).mpr (((le_cut hp).mp le_rfl).trans h)

theorem cut_double (hp : 1 ≤ p) : cut (2 * p) = cut p + 1 := by
  have pp : 0 < p := one_pos.trans_le hp
  rw [cut, cut, Real.logb_mul (by norm_num) pp.ne', Real.logb_self_eq_one one_lt_two,
      add_comm, Nat.floor_add_one (Real.logb_nonneg one_lt_two hp)]

theorem cut_lt_of_double (hp : 1 ≤ p) (h : 2 * p ≤ q) : cut p < cut q := by
  rw [← Nat.add_one_le_iff, ← cut_double hp]
  exact cut_mono (by linarith only [hp]) h

theorem cut_le_last (hp : 1 ≤ p) (h : p ≤ n ^ 3) : cut p ≤ lastBlock n :=
  (cut_mono hp h).trans (Nat.floor_le_ceil _)

/-- Through slot `i` inclusive. -/
def upto (i : ℕ) (u : Parts) := ∑ j ∈ Finset.range (i + 1), u.1 j

theorem through_eq (hp : 1 ≤ p) (h : cut p ≤ lastBlock n) (u : Parts) :
    Parts.through n p u = upto (cut p) u := by
  rw [Parts.through_apply, upto]
  congr 1
  ext i
  simp only [Finset.mem_filter, blocks, Finset.mem_range, Nat.lt_add_one_iff, ← le_cut hp]
  exact and_iff_right_of_imp fun hi => hi.trans h

def Stop (p : ℝ) (u : Parts) := ∀ i, p < dyFreq i → u.1 i = 0

theorem v_eq (hp : 1 ≤ p) (h : cut p ≤ lastBlock n) {u : Parts} (hu : Stop p u) :
    Parts.v n u = upto (cut p) u := by
  rw [Parts.v_apply, upto]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_).symm
  intro i _ hi
  exact hu i (lt_of_not_ge fun h => hi <|
    Finset.mem_range.mpr (Nat.lt_add_one_iff.mpr ((le_cut hp).mpr h)))

/-! ### Slot routing -/

/-- Feed slot i+1 a multiple of slot i, removing the contribution from
slot i. -/
def route (r : ℕ → ℝ) : Parts →ₗ[ℝ] Parts :=
  (LinearMap.pi (fun i =>
    Parts.slot i - r i • Parts.slot i +
    (if i = 0 then 0 else r (i - 1)) • Parts.slot (i - 1))).prod (LinearMap.snd ..)

section
variable (r : ℕ → ℝ)

theorem route_apply (u : Parts) :
    route r u =
    (fun i => u.1 i - r i • u.1 i +
      (if i = 0 then 0 else r (i - 1)) • u.1 (i - 1), u.2) := rfl

theorem route_scroll (j : ℤ) (u : Parts) :
    route r (scroll j u) = scroll j (route r u) := by
  apply Prod.ext _ rfl
  funext i
  change _ = scroll j (u.1 i - r i • u.1 i +
    (if i = 0 then 0 else r (i - 1)) • u.1 (i - 1))
  rw [map_add, map_sub, map_smul, map_smul]
  rfl

theorem upto_route (i : ℕ) (u : Parts) :
    upto i (route r u) = upto i u - r i • u.1 i := by
  induction i with
  | zero => simp [upto, route_apply]
  | succ i ih =>
    have hu (w : Parts) : upto (i + 1) w = upto i w + w.1 (i + 1) := Finset.sum_range_succ ..
    rw [hu, hu, ih, route_apply]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    abel

end

theorem route_curve (r : ℝ → ℕ → ℝ) (hr : ∀ i, Curve 1 (fun s => r s i)) (u : Parts) :
    Curve 1 (fun s => route (r s) u) := by
  simp only [route_apply]
  refine .prodMk (.pi fun i => ?_) (.const _)
  refine Curve.add ?_ ?_
  · simp only [sub_eq_add_neg, ← smul_neg]
    exact Curve.add (.const _) ((hr i).smul (n := 0) (.const _))
  by_cases h : i = 0
  · simp only [ite_eq_left h]
    exact .const _
  simp only [ite_eq_right h]
  exact (hr (i - 1)).smul (n := 0) (.const _)

/-- If a cut advanced by a single dyadic step, recover the old sum
by routing on the new last slot. -/
theorem upto_match {r : ℕ → ℝ} {i j : ℕ} (hi : i ≤ j) (hj : j ≤ i + 1)
    (hr : r j = if i < j then 1 else 0) (u : Parts) :
    upto j (route r u) = upto i u := by
  rw [upto_route, hr]
  rcases hi.eq_or_lt with rfl|h
  · simp
  obtain rfl : j = i + 1 := by omega
  rw [ite_eq_left h, one_smul, upto, Finset.sum_range_succ, add_sub_cancel_right]
  rfl

/-! ### The deformation -/

def jump (t : Tune) (n m s : ℝ) (i : ℕ) :=
  if i = cut (m ^ t.ag) then
    if cut (n ^ t.ag) < i then (1 : ℝ) else 0
  else if i = cut (knee m) ∧ cut (knee n) < i then 1 - s else 0

/-- Move slot past the new very-low cut if that cut advanced; likewise
move fraction 1-s of the slot at the new knee if that advanced. -/
def shift (t : Tune) (n m s : ℝ) := route (jump t n m s)

theorem shift_curve (t : Tune) (n m : ℝ) (u : Parts) :
    Curve 1 (fun s => shift t n m s u) := by
  refine route_curve _ (fun i => ?_) _
  unfold jump
  split_ifs <;> try exact Curve.const _
  simpa only [smul_eq_mul, mul_neg_one, sub_eq_add_neg] using Curve.line (1 : ℝ) (-1)

theorem shift_scroll (t : Tune) (n m s : ℝ) (j : ℤ) (u : Parts) :
    shift t n m s (scroll j u) = scroll j (shift t n m s u) :=
  route_scroll _ _ _

structure Step (p q : ℝ) : Prop where
  lower : 1 ≤ p
  upper : 1 ≤ q
  mono : cut p ≤ cut q
  step : cut q ≤ cut p + 1

theorem step_power {a : ℝ} (hn : 1 ≤ n) (hl : n ≤ m) (hu : m ≤ 2 * n)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : Step (n ^ a) (m ^ a) := by
  have nn : 0 ≤ n := zero_le_one.trans hn
  have hp := Real.one_le_rpow hn ha
  have h := Real.rpow_le_rpow nn hl ha
  refine ⟨hp, hp.trans h, cut_mono hp h, ?_⟩
  rw [← cut_double hp]
  apply cut_mono (hp.trans h)
  refine (Real.rpow_le_rpow (nn.trans hl) hu ha).trans ?_
  rw [Real.mul_rpow (by norm_num) nn]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hp)
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two ha').trans (Real.rpow_one _).le

/-- Ordering and separation of the cuts we need at two frequencies n ≤ m.
`warm` names the cut at exponent .39 (used by `Err.cool`). -/
structure Geometry (t : Tune) (n m : ℝ) : Prop where
  lowStep : Step (n ^ t.ag) (m ^ t.ag)
  kneeStep : Step (knee n) (knee m)
  warm : 1 ≤ m ^ (0.39 : ℝ)
  low_warm : cut (m ^ t.ag) < cut (m ^ (0.39 : ℝ))
  warm_knee : cut (m ^ (0.39 : ℝ)) < cut (knee m)
  knee_crop : cut (knee m) < cut (cropFreq n t.beta)
  crop_one : 1 ≤ cropFreq n t.beta
  crop_le : cropFreq n t.beta ≤ cropFreq m t.beta
  crop_last : cut (cropFreq n t.beta) ≤ lastBlock n
  crop_last' : cut (cropFreq n t.beta) ≤ lastBlock m

namespace Geometry
variable {t : Tune} (h : Geometry t n m)
include h

theorem low_knee : cut (m ^ t.ag) < cut (knee m) := h.low_warm.trans h.warm_knee

theorem no_jump (s : ℝ) {i : ℕ} (hi : cut (cropFreq n t.beta) ≤ i) : jump t n m s i = 0 := by
  have hk := h.knee_crop.trans_le hi
  rw [jump, ite_eq_right (h.low_knee.trans hk).ne', ite_eq_right (fun hi => hk.ne' hi.1)]

theorem stop (s : ℝ) {u : Parts} (hu : Stop (cropFreq n t.beta) u) :
    Stop (cropFreq n t.beta) (shift t n m s u) := by
  intro i hi
  have hi' : cut (cropFreq n t.beta) < i :=
    lt_of_not_ge (mt (le_cut h.crop_one).mp hi.not_ge)
  simp [shift, route_apply, hu i hi, h.no_jump s (show cut _ ≤ i - 1 by omega)]

theorem v (s : ℝ) {u : Parts} (hu : Stop (cropFreq n t.beta) u) :
    Parts.v m (shift t n m s u) = Parts.v n u := by
  rw [v_eq h.crop_one h.crop_last' (h.stop s hu), v_eq h.crop_one h.crop_last hu,
    shift, upto_route, h.no_jump s le_rfl, zero_smul, sub_zero]

theorem lo (s : ℝ) (u : Parts) : Parts.lo m t.ag (shift t n m s u) = Parts.lo n t.ag u := by
  have hlow := (h.low_knee.trans h.knee_crop).le
  rw [Parts.lo, Parts.lo, through_eq h.lowStep.upper (hlow.trans h.crop_last'),
    through_eq h.lowStep.lower (h.lowStep.mono.trans (hlow.trans h.crop_last))]
  exact upto_match h.lowStep.mono h.lowStep.step (by rw [jump, ite_eq_left rfl]) u

theorem fog_eq (s : ℝ) (d : Core) (u : Parts) :
    fog m t.ag d (shift t n m s u) = fog n t.ag d u := by rw [fog, fog, h.lo]; rfl

theorem w (u : Parts) : Parts.w m (shift t n m 0 u) = Parts.w n u := by
  rw [Parts.w, Parts.w, through_eq h.kneeStep.upper (h.knee_crop.le.trans h.crop_last'),
    through_eq h.kneeStep.lower (h.kneeStep.mono.trans (h.knee_crop.le.trans h.crop_last))]
  exact upto_match h.kneeStep.mono h.kneeStep.step (by simp [jump, h.low_knee.ne']) u

theorem controls (u : Parts) : Err.controls m (shift t n m 0 u) = Err.controls n u := by
  rw [Err.controls_apply, Err.controls_apply, h.w]
  rfl

theorem end_through (y : Y) (hp : 1 ≤ p) (hl : cut (m ^ t.ag) < cut p)
    (hu : cut p ≤ cut (cropFreq n t.beta)) :
    Parts.through m p (shift t n m 1 (crop (cropFreq n t.beta) y)) =
    Parts.through m p (crop (cropFreq m t.beta) y) := by
  have hj : jump t n m 1 (cut p) = 0 := by simp [jump, hl.ne']
  simp only [through_eq hp (hu.trans h.crop_last'), shift, upto_route, hj, zero_smul, sub_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (le_cut h.crop_one).mp ((Nat.lt_add_one_iff.mp (Finset.mem_range.mp hi)).trans hu)
  simp only [crop_apply, clip, ite_eq_left hi', ite_eq_left (hi'.trans h.crop_le)]

end Geometry

open Stat.D.Err Stat.D.Err.Engine in
/-- Only a few controls matter to the exact recipe. -/
theorem master_eq {K : Type} [Fintype K] (e : Engine K) (d : Core) {u u' : Parts}
    (hw : Parts.w n u = Parts.w n u') (hlaunch : u.2 = u'.2) (hcool : cool n u = cool n u') :
    e.master n d u = e.master n d u' := by
  have hcontrols : controls n u = controls n u' := by
    rw [controls_apply, controls_apply, hw, hlaunch]
  unfold master W1 W3 W5 wLoad1 wLoad3 wLoad5 return1 return3
    V1 V3 p1 p3 kick triple H1 H3 Err.Engine.insert r Z zHigh zLong zLoad pairLoad zShort A μ
  rw [hcontrols, hw, hcool]

/-- At the end of the deformation (`shift` at 1), we can identify the
second wave exactly. The low routing remains in place even here, but
doesn't change either the knee sum or the sum at the .39 cut. -/
theorem Geometry.end_master {t : Tune} (h : Geometry t n m)
    {K : Type} [Fintype K] (e : Err.Engine K) (d : Core) (y : Y) :
    e.master m d (shift t n m 1 (crop (cropFreq n t.beta) y)) =
    e.master m d (crop (cropFreq m t.beta) y) :=
  master_eq e d (h.end_through y h.kneeStep.upper h.low_knee h.knee_crop.le) rfl
    (h.end_through y h.warm h.low_warm (h.warm_knee.trans h.knee_crop).le)

/-! ### Neighboring frequencies -/

def Next (f g : Freq) : Prop := Ev (f.N ≤ g.N ∧ g.N ≤ 2 * f.N)

namespace Next

open Stat.Peers
variable {g f : Freq} {t : Tune} (h : Next f g)
include h

theorem peers : Peers f g := by
  apply Peers.of_two
  filter_upwards [h, g.huge.pos] with _ h hp
  exact ⟨h.1.trans (le_mul_of_one_le_left hp.le one_le_two), h.2⟩

omit h in
theorem ahead (f : Freq) {a b : ℝ} (hab : a < b) : Ev (2 * f.N ^ a ≤ f.N ^ b) := by
  filter_upwards [(@freq_lt f _ _ hab).strict.lt_mul (C := 1 / 2) (by norm_num),
    f.huge.pos] with _ h hp
  rw [abs_of_pos (Real.rpow_pos_of_pos hp a), abs_of_pos (Real.rpow_pos_of_pos hp b)] at h
  linarith only [h]

/-- The smaller input cutoff is valid at both frequencies. -/
theorem crop_cut (ht : t.Good) : atFreq[g] SlotCut t.δ (cropFreq f.N t.beta) := by
  have ha : (1 : ℝ) < 1 + 10 * t.beta := by linarith only [ht.beta_pos]
  filter_upwards [h, ahead f ha, atFreq[f] ht.crop_cut, f.huge.pos] with _ h hl hu hp
  rw [Real.rpow_one] at hl
  exact ⟨h.2.trans hl, hu.2.trans (Real.rpow_le_rpow hp.le h.1 (by linarith only [ht.δ_pos]))⟩

theorem geometry (ht : t.Good) : Ev (Geometry t f.N g.N) := by
  have h₁ : t.ag < 0.39 := ht.ag.2.trans (by norm_num [gap])
  have h₂ : 0.39 < 1 - gap := by norm_num [gap]
  have h₃ : 1 - gap < 1 := by norm_num [gap]
  have hb : 0 ≤ 1 + 10 * t.beta := by linarith only [ht.beta_pos]
  have hb' : 1 + 10 * t.beta ≤ 3 := by linarith only [ht.beta_le, ht.delta.2, h₁]
  filter_upwards [h, f.huge.one_lt, ahead g h₁, ahead g h₂, ahead g h₃,
    h.crop_cut ht] with _ h hn low warm high crop
  have hp := zero_le_one.trans hn.le
  have hm := hn.le.trans h.1
  have hs := step_power hn.le h.1 h.2 ht.ag.1.le ((h₁.trans h₂).trans h₃).le
  have hs' := step_power hn.le h.1 h.2 (ht.ag.1.trans (h₁.trans h₂)).le h₃.le
  have hw := Real.one_le_rpow hm (ht.ag.1.trans h₁).le
  have hc := hm.trans crop.1
  have hc' : cropFreq f.N t.beta ≤ f.N ^ 3 := by
    simpa only [cropFreq, Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hn.le hb'
  rw [Real.rpow_one] at high
  exact ⟨hs, hs', hw, cut_lt_of_double hs.upper low, cut_lt_of_double hw warm,
    cut_lt_of_double hs'.upper (high.trans crop.1), hc, Real.rpow_le_rpow hp h.1 hb,
    cut_le_last hc hc', cut_le_last hc (hc'.trans (pow_le_pow_left₀ hp h.1 3))⟩

end Next

/-! ### Slot costs -/

open Stat.Peers

section
variable [Freq]

theorem slot_stable (d : Hy Core) (δ : ℝ) (p : Hy ℝ) :
    Stable subpow (Slot d δ p) where
  zero := ⟨.zero, .zero, by simp only [lhs_zero]; exact .zero⟩
  congr hx e :=
    ⟨hx.bundle.congr e, hx.slice.congr e, hx.eqn.congr (e.mono (congrArg _))⟩
  add hx hy :=
    ⟨hx.bundle.add hy.bundle, hx.slice.add hy.slice,
      by simpa only [lhs_add] using hx.eqn.add hy.eqn⟩
  smul ha hx :=
    ⟨hx.bundle.const_smul (ha.mono subpow_le_poly),
      by simpa only [one_mul] using hx.slice.rsmul ha,
      by simpa only [one_mul, lhs_smul] using hx.eqn.rsmul ha⟩

variable {d : Hy Core} {δ : ℝ}

theorem slot_move {p q : Hy ℝ} (hp : Ev (0 < p)) (hq : Ev (0 < q)) (e : p ≐ₛ q)
    {v : Hy Tensor} (hv : Slot d δ p v) : Slot d δ q v := by
  have powers : subpow.StdPowers 0 := Budget.subpow_powers _ _
  exact ⟨⟨hv.bundle.low.mono e.1, fun ht h => (hv.bundle.packet ht (h.of_same e.symm hp)).mono e⟩,
    hv.slice.trans (.mul (.refl _) (e.rpow powers (.const _) hp hq).1),
    hv.eqn.trans (.mul (.refl _) (e.rpow powers (.const _) hp hq).1)⟩

theorem slot_prev (i : Hy ℕ) {v : Hy Tensor} (hv : Slot d δ (dyFreq (i - 1)) v) :
    Slot d δ (dyFreq i) v := by
  have h : Ev (|dyFreq (i - 1)| ≤ 1 * |dyFreq i| ∧ |dyFreq i| ≤ 2 * |dyFreq (i - 1)|) := by
    filter_upwards with _
    rw [abs_of_pos (dyFreq_pos _), abs_of_pos (dyFreq_pos _), dyFreq, dyFreq, one_mul, ← pow_succ']
    exact ⟨pow_le_pow_right₀ one_le_two (Nat.sub_le ..),
      pow_le_pow_right₀ one_le_two (by omega)⟩
  exact slot_move (p := dyFreq (i - 1)) (q := dyFreq i)
    (.of_forall (dyFreq_pos _)) (.of_forall (dyFreq_pos _))
    ⟨subpow.of_bound (.of_at _ (h.mono And.left)), subpow.of_bound (.of_at _ (h.mono And.right))⟩ hv

omit [Freq] in
theorem jump_le (t : Tune) (n m s : ℝ) (i : ℕ) :
    |jump t n m s i| ≤ 1 + |s| := by
  have h := abs_sub (1 : ℝ) s
  rw [abs_one] at h
  unfold jump
  split_ifs <;> simp [h, add_nonneg, abs_nonneg]

theorem slot_shift (t : Tune) (n m : Hy ℝ) {u : Hy Parts}
    (hu : ∀ i : Hy ℕ, Slot d δ (dyFreq i) (u.1 i)) {s : Hy ℝ} (hs : s ≲ₛ 1) (i : Hy ℕ) :
    Slot d δ (dyFreq i) ((shift t n m s u).1 i) := by
  have cheap {a : Hy ℝ} (ha : Ev (|a| ≤ 1 + |s|)) : a ≲ₛ 1 :=
    Budget.Bound.trans (subpow.of_bound (.of_at 1 <|
      ha.mono fun h => by rw [one_mul]; exact h.trans (le_abs_self _))) (.add (.refl _) hs.abs)
  have hj : jump t n m s i ≲ₛ 1 := cheap (.of_forall (jump_le ..))
  have hj' : (if i = 0 then 0 else jump t n m s (i - 1)) ≲ₛ 1 := by
    apply cheap
    filter_upwards with _
    split
    · rw [abs_zero]; positivity
    · exact jump_le ..
  have h := slot_stable d δ (dyFreq i)
  exact h.add (h.sub (hu i) (h.smul hj (hu i))) (h.smul hj' (slot_prev i (hu (i - 1))))

end

/-- Shift respects the metric input prices. Even a slot that moves has
the right frequency (adjacent dyads are comparable). -/
theorem Next.shift_allowed {g f : Freq} (h : Next f g) {t : Tune} (ht : t.Good)
    {d : Hy Core} {u : Hy Parts} (hu : Allowed d t.δ (cropFreq f.N t.beta) u)
    {s : Hy ℝ} (hs : s ≲ₛ 1) :
    atFreq[g] Allowed d t.δ (cropFreq f.N t.beta) (shift t f.N g.N s u) := by
  have hslt (i : Hy ℕ) : Slot d t.δ (dyFreq i) (u.1 i) := by
    by_cases hi : Ev (i ∈ blocks f.N)
    · exact hu.slot hi
    have st := slot_stable d t.δ (dyFreq i)
    refine st.congr st.zero ?_
    filter_upwards [hu.stop, ev_not.mpr hi, h.geometry ht] with _ hu hi h
    refine (hu i (lt_of_not_ge fun h' => hi ?_)).symm
    exact Finset.mem_range.mpr <| Nat.lt_add_one_iff.mpr <|
      ((le_cut h.crop_one).mpr h').trans h.crop_last
  have hr : radius f.N t.δ ≲ₛ radius g.N t.δ := subpow.of_bound (h.peers.rpow _).1
  refine @Allowed.mk g _ _ _ _ ?_ ?_ ?_
  · rw [← h.peers.subpow_eq]
    exact hu.launch.trans hr
  · intro i _
    have hi := slot_shift t f.N g.N hslt hs i
    refine @Slot.mk g _ _ _ _ (h.peers.cbundle hi.bundle) ?_ ?_
    · rw [← h.peers.subpow_eq]; exact hi.slice.trans (hr.mul (.refl _))
    · rw [← h.peers.subpow_eq]; exact hi.eqn.trans (hr.mul (.refl _))
  · filter_upwards [hu.stop, h.geometry ht] with _ hu h using h.stop s hu

/-! ### The batches used with the probabilistic estimates -/

/-- Parts batch with common crop bound, closed under period shifts. -/
structure Roster [Freq] {I : Hy Type} (t : Tune) (d : Hy Core) (P : Hy ℕ) (B : Hy ℝ)
    (U : Family (I → Parts)) : Prop where
  cut : SlotCut t.δ B
  allowed (i : Family I) : Allowed d t.δ B (U i)
  loops : BatchLoops P U

section
variable {g f : Freq} {t : Tune} {d : Hy Core} {P : Hy ℕ}
  {I : Hy Type} {U : Family (I → Parts)}

theorem Roster.batch {B : Hy ℝ} (h : Roster t d P B U) : Batch d t.δ U :=
  fun i => (h.allowed i).top h.cut

theorem Roster.moved (h : Roster t d P (cropFreq f.N t.beta) U)
    (hn : Next f g) (ht : t.Good) :
    atFreq[g] Roster t d P (cropFreq f.N t.beta) (fun i => shift t f.N g.N 0 (U i)) := by
  refine @Roster.mk g _ _ _ _ _ _ (hn.crop_cut ht)
    (fun i => hn.shift_allowed ht (h.allowed i) (.zero)) ?_
  filter_upwards [h.loops] with _ h j hj i
  obtain ⟨i', hi⟩ := h j hj i
  exact ⟨i', by rw [hi, shift_scroll]⟩

/-- For an internal batch covering all limited deformation parameters,
while only incurring subpower losses. -/
def leash (n s : ℝ) := if |s| ≤ Real.log n then s else 0

theorem leash_cost (s : Hy ℝ) : leash f.N s ≲ₛ 1 := by
  refine Budget.Bound.trans (subpow.of_bound (.of_at 1 ?_)) f.huge.log_subpow
  filter_upwards with _
  rw [one_mul, leash]
  split
  · exact le_trans ‹_› (le_abs_self _)
  · simp

theorem leash_eq {s : Hy ℝ} (hs : s ≲ 1) : Ev (leash f.N s = s) := by
  obtain ⟨C, _, h⟩ := hs
  filter_upwards [h, f.huge.log.const_lt C] with _ h hl
  rw [abs_one, mul_one] at h
  exact ite_eq_left (h.trans hl.le)

theorem Roster.relax (h : Roster t d P (cropFreq f.N t.beta) U)
    (hn : Next f g) (ht : t.Good) :
    atFreq[g] Roster t d P (cropFreq f.N t.beta)
      (fun i : I × ℝ => shift t f.N g.N (leash f.N i.2) (U i.1)) := by
  refine @Roster.mk g _ _ _ _ _ _ (hn.crop_cut ht)
    (fun i => hn.shift_allowed ht (h.allowed i.1) (leash_cost i.2)) ?_
  filter_upwards [h.loops] with _ h j hj
  rintro ⟨i, s⟩
  obtain ⟨i', hi⟩ := h j hj i
  refine ⟨(i', s), ?_⟩
  dsimp only
  rw [hi, shift_scroll]

end

local notation "N" => Freq.N

/-- One batch can service all the inputs to the vacuum iteration. -/
theorem obtain_roster [Freq] [Later] [YSpaceAPI] {C : Hy Calendar} {d : Hy Core}
    {P : Hy ℕ} {t : Tune} (hc : Calendar.Good C) (ht : t.Good) (hd : Ev (d ∈ C.K))
    (hp : Ev (C.p ∣ P)) :
    let B : Hy ℝ := cropFreq N t.beta
    ∃ U : Hy (Parts → Parts), Roster t d P B U ∧ (∀ [UIdx], U 0 = 0) ∧
      ∀ y : Hy Y, BudgetY C t d bottomLevel y → Ev (U (crop B y) = crop B y) := by
  classical
  intro B
  let In : Hy (Parts → Prop) := fun u => u ∈ batch N C.l t.δ d ∧ Stop B u
  let U : Hy (Parts → Parts) := fun u => if In u then u else 0
  have mem : Ev (∀ u, In (U u)) := by
    filter_upwards [Freq.huge.one_lt] with _ hn u
    unfold U
    split
    · assumption
    · exact ⟨zero_in_batch hn.le, fun _ _ => rfl⟩
  refine ⟨U, ⟨ht.crop_cut, fun u => ?_, ?_⟩, by simp [U], fun y hy => ?_⟩
  · exact { YSpaceAPI.batch_allowed hc ht.ag ht.delta hd (mem.mono fun h => (h u).1) with
      stop := mem.mono fun h => (h u).2 }
  · filter_upwards [mem, hc.loops hd, hp] with _ hm hd hp j hj u
    have hl : scroll j d = d := by
      obtain ⟨k, rfl⟩ := hj
      rw [mul_comm]
      exact (hd.of_dvd hp).scroll_mul k
    refine ⟨scroll j (U u), ite_eq_left (show In (scroll j (U u)) from ⟨?_, ?_⟩)⟩
    · simpa only [hl] using batch_scroll (hm u).1 j
    · intro i hi
      change scroll j ((U u).1 i) = 0
      rw [(hm u).2 i hi, map_zero]
  · exact (ht.in_batch hy).mono fun h => ite_eq_left (show In _ from ⟨h, crop_stop B y⟩)

end Slots

/-!
## Connecting two pre-solutions: deterministic estimates

We have two realized waves x, y with the same parts input v (total).
For linear interpolation the most difficult part of the equation error
is the quadratic discrepancy between interpolating and then evaluating
the quadratic, and vice versa. This is a multiple of Q on the diagonal
of the difference. When the leading waves match well, just one interaction
needs a new corrector: Q on the jump in the lower Z waves on one side and
the jump in H on the other. This is the same type of interaction as for
each wave alone (where W dealt with it).

Here we set up sufficient conditions for both inputs and the corrector
and give the payment. We also include the transfers needed for pulling
these conditions back from the second frequency.
-/

open Stat.D.Err
local notation "N" => Freq.N

section Payment

/-! ### Algebra -/

/-- Linear path plus quadratic correction. -/
def bend (s : ℝ) (x y C : Tensor) : Tensor :=
  (1 - s) • x + s • y + (s * (1 - s)) • C

local notation "twice " x:max => (2 : ℝ) • x

theorem bent_residual (d : Core) (F v w x y C : Tensor) (s : ℝ) :
    let z := bend s x y C
    let t := s * (1 - s)
    let c X := cube d (v + X)
    let r X := F + L d X + Q d (v + X) (v + X) + c X
    r z =
      ((1 - s) • (r x + (c z - c x)) + s • (r y + (c z - c y))) +
      t • ((move d w C - Q d (y - x) (y - x)) +
        twice (Q d (v - w) C + Q d z C) - t • Q d C C) := by
  simp only [bend, move_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  rw [Q_comm d C v, Q_comm d C x, Q_comm d C y]
  module

theorem quadratic (d : Core) (x r H : Tensor) :
    Q d x x - twice (Q d r H) =
      (Q d r r + Q d H H) + Q d (x - (r + H)) (x + (r + H)) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [Q_comm d x r, Q_comm d x H, Q_comm d H r, two_smul ℝ]
  abel

/-! ### Certificates -/

section
variable [Freq]

/-- Package closely paralleling `Yield`, expressed using orders. -/
structure Stamped (d : Hy Core) (ag δ t : ℝ) (u : Hy Parts) (x A A₀ : Hy Tensor) : Prop where
  hard : HardWave d A 0
  jump : Crest True 1 (A - A₀) (-1 - δ)
  rest : Crest False 1 (x - A) (-1.73)
  paid : CLow N (fog N ag d u) → Paid d t (residue N ag d u x) (target δ)

/-- A sum with the estimates on lower Z. -/
def Pack (r : Hy Tensor) : Prop :=
  ∃ (S : Hy (Finset ℕ)) (z : Hy (ℕ → Tensor)),
    Few S ∧ Ev (∑ i ∈ S, z i = r) ∧
      ∀ i : Hy ℕ, Ev (i ∈ S) → ∃ α, Zone α ∧ Crest True α (z i) (-1.5 - 0.5 * α)

/-- More detail about the shape of x-A. -/
structure Pattern (d : Hy Core) (x A r H : Hy Tensor) : Prop where
  lows : Pack r
  insert : HardWave d H (-0.73)
  tail : Crest False 1 (x - A - (r + H)) (-1.80)

/-- C handles the remaining critical quadratic error 2Q(r,H) (r,H here
are the *differences*). -/
structure Correction (d : Hy Core) (δ : ℝ) (w r H C : Hy Tensor) : Prop where
  hard : HardWave d C (-1.19)
  pay : Paid d 1 (move d w C - twice (Q d r H)) (target δ)

variable {d : Hy Core} {t ag δ : ℝ} {u : Hy Parts} {x A A₀ : Hy Tensor}

/-- Change of baseline, needed for the second half of the path. -/
theorem Stamped.adjust (h : Stamped d ag δ t u x A A₀) (hδ : Delta δ) {A₁ : Hy Tensor}
    (e : Crest True 1 (A₀ - A₁) (-1.80)) : Stamped d ag δ t u x A A₁ :=
  { h with jump :=
      (h.jump.add (e.mono (by fees [hδ]))).congr (.of_forall (sub_add_sub_cancel ..)) }

theorem Stamped.congr (h : Stamped d ag δ t u x A A₀) {u' : Hy Parts} {x' : Hy Tensor}
    (eu : Ev (u = u')) (ex : Ev (x = x')) : Stamped d ag δ t u' x' A A₀ where
  hard := h.hard
  jump := h.jump
  rest := h.rest.congr (ex.mono fun e => by rw [e])
  paid hm := (h.paid (hm.congr (eu.mono fun e => by rw [e]))).congr
    ((eu.and ex).mono fun e => by rw [e.1, e.2])

variable [Later] [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI]

-- As in Safe.yield.

theorem Stamped.yield (h : Stamped d ag δ t u x A A₀) (hδ : Delta δ)
    {B : Hy ℝ} (ht : HasOrder B t) : Yield d ag δ B u x A A₀ where
  packet := (h.hard.wave.out Freq.order).bundle.packet trivial Division.Strong.N.high
  amplitude := h.hard.wave.nice Freq.order Freq.order.inv (by fees)
  eqn := h.hard.eqn.nice Freq.order HasOrder.one le_rfl
  rest := h.rest.nice Freq.order (Npow.order _) (by fees)
  jump := h.jump.nice Freq.order (Npow.order _) (by fees [hδ])
  pass hm π := (h.paid hm).finish π ht

variable {e : Hy Scene}

theorem stamped_play {op : Hy Divider} {B : Hy ℝ} (h : Play op d ag δ u e B t)
    (hj : Crest True 1 (e.A - A₀) (-1 - δ)) :
    Stamped d ag δ t u (e.X N) e.A A₀ :=
  ⟨h.safe.A, hj, h.safe.rest, h.total⟩

theorem pattern_safe (h : Safe d ag δ u e) : Pattern d (e.X N) e.A (e.r N) e.H where
  lows := ⟨lower N, e.z, Few.lower, .of_forall rfl, fun i hi =>
    ⟨level i, (Lower.active hi).zone, h.z (Lower.active hi)⟩⟩
  insert := h.H
  tail := by
    refine ((h.far.mono (by fees : (-1.99 : ℝ) ≤ -1.80)).add
      ((h.W.wave.wide .one le_rfl).mono (by fees))).congr (.of_forall ?_)
    intro
    rw [Scene.X, Scene.B]
    abel

end

/-! ### Transport across comparable frequencies -/

open Stat.Peers

section
variable {g f : Freq} (h : Peers f g)
include h

theorem rate_cmp (a : ℝ) : @Npow f a ≐ₛ @Npow g a :=
  ⟨subpow.of_bound (h.rpow a).1, subpow.of_bound (h.rpow a).2⟩

variable {a t ag δ : ℝ} {d : Hy Core} {x : Hy Tensor}

theorem order_move {p : Hy ℝ} (hp : HasOrder p a) : atFreq[g] HasOrder p a :=
  @HasOrder.mk g _ _ hp.pos (h.subpow_eq ▸
    ⟨hp.mag.1.trans (rate_cmp h a).1, (rate_cmp h a).2.trans hp.mag.2⟩)

theorem crest_move {r : Prop} (hx : Crest r t x a) : atFreq[g] Crest r t x a := by
  have sx := hx.stamp
  exact atFreq[g] Crest.of_stamp
    ⟨h.scale (atFreq[f] sx.scale), h.tame (atFreq[f] sx.tame),
      h.cbundle (atFreq[f] sx.bundle), fun z => h.subpow_eq ▸ (atFreq[f] sx.sup z)⟩
    (order_move h (atFreq[f] Npow.order t)) (order_move h (atFreq[f] Npow.order a))

theorem hard_move (hx : HardWave d x a) : atFreq[g] HardWave d x a :=
  @HardWave.mk g _ _ _ (crest_move h hx.wave) (crest_move h hx.eqn)

theorem low_move (hx : CLow N x) : atFreq[g] CLow N x :=
  h.clow (hx.mono (subpow.of_bound h.1))

/-- Pull back a penalty. -/
def penalty_move {B : Hy ℝ} (π : atFreq[g] Penalty d B) : Penalty d B where
  Cost := atFreq[g] π.Cost
  zero := atFreq[g] π.zero
  congr := atFreq[g] π.congr
  add := atFreq[g] π.add
  trans hx b := atFreq[g] π.trans hx (h.subpow_eq ▸ b)
  smul b := atFreq[g] π.smul (h.subpow_eq ▸ b)
  sum b := atFreq[g] π.sum (h.subpow_eq ▸ b)
  direct s b t l c :=
    atFreq[g] π.direct (h.scale s) (h.subpow_eq ▸ b) (h.tame t) (h.clow l) (h.subpow_eq ▸ c)
  gradient t l c dc :=
    atFreq[g] π.gradient (h.tame t) (low_move h l) (h.subpow_eq ▸ c) (h.subpow_eq ▸ dc)
  packet s b t p c l c' l' c'' :=
    atFreq[g] π.packet (h.high s) (h.subpow_eq ▸ b) (h.tame t) (h.cpacket p)
      (h.subpow_eq ▸ c) (h.clow l) (h.subpow_eq ▸ c') (h.clow l') (h.subpow_eq ▸ c'')

theorem paid_move (hx : Paid d t x a) : atFreq[g] Paid d t x a := by
  intro π
  exact atFreq[g] π.trans (atFreq[f] hx.apply (penalty_move h π) (rate_cmp h t).1)
    (rate_cmp h.symm a).2

variable {A A₀ r H C : Hy Tensor}

theorem Pattern.move (hx : Pattern d x A r H) : atFreq[g] Pattern d x A r H := by
  refine @Pattern.mk g _ _ _ _ _ ?_ (hard_move h hx.insert) (crest_move h hx.tail)
  obtain ⟨S, z, hS, he, hz⟩ := hx.lows
  refine ⟨S, z, ?_, he, fun i hi => ?_⟩
  · unfold Few
    rw [← h.subpow_eq]
    exact hS
  obtain ⟨α, ha, hi⟩ := hz i hi
  exact ⟨α, ha, crest_move h hi⟩

theorem Stamped.move {u u' : Hy Parts} (hx : Stamped d ag δ t u x A A₀)
    (v : Ev (Parts.v N u = Parts.v g.N u')) (F : Ev (fog N ag d u = fog g.N ag d u')) :
    atFreq[g] Stamped d ag δ t u' x A A₀ := by
  refine @Stamped.mk g _ _ _ _ _ _ _ _ (hard_move h hx.hard)
    (crest_move h hx.jump) (crest_move h hx.rest) (fun hm => paid_move h ?_)
  refine (hx.paid ((low_move h.symm hm).congr (F.mono Eq.symm))).congr ?_
  filter_upwards [v, F] with _ v F
  rw [residue, residue, v, F]

theorem Correction.moved {w w' : Hy Tensor} (hc : Correction d δ w r H C)
    (e : Ev (w = w')) : atFreq[g] Correction d δ w' r H C :=
  @Correction.mk g _ _ _ _ _ _ (hard_move h hc.hard)
    (paid_move h (hc.pay.congr (e.mono fun e => by rw [e])))

end

/-! ### Payment -/

variable [Freq] {d : Hy Core} {δ t : ℝ}
  {x y A A' r r' H H' C : Hy Tensor}

theorem scale_paid (hx : Paid d t x (target δ)) {s : Hy ℝ} (hs : s ≲ₛ 1) :
    Paid d t (s • x) (target δ) :=
  fun π => (π.stable _).smul hs (hx π)

theorem hard_sub {a : ℝ} (hx : HardWave d x a) (hy : HardWave d y a) :
    HardWave d (x - y) a :=
  ⟨hx.wave.sub hy.wave, by simp only [map_sub]; exact hx.eqn.sub hy.eqn⟩

theorem close_crest (hx : HardWave d x 0) (hy : HardWave d y 0)
    (h : ∀ z : Hy (V 4), dist (x z) (y z) ≲ₛ N ^ (-1.80 : ℝ)) :
    Crest True 1 (y - x) (-1.80) :=
  ⟨Span.one.scale, Npow.tame _, (hard_sub hy hx).wave.stamp.bundle, fun z => by
    simpa only [dist_eq_norm, norm_sub_rev, Npow, Pi.sub_apply] using h z⟩

-- Common payment hypotheses.

structure Fund (d : Hy Core) (δ t : ℝ) : Prop where
  bg : Background d
  divider : ∃ op : Hy Divider, Divider.Good op
  delta : Delta δ
  cap : Cap δ t

namespace Fund
variable (h : Fund d δ t)
include h

theorem span : Span t := (h.cap.loud h.delta).span

variable [Later] [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI]

/-- Pairs of lower waves pay by direct estimation dyad-by-dyad.
The two dyadic arrays need not be indexed alike. -/
theorem lows (hr : Pack r) (hr' : Pack r') : Paid d t (Q d r r') (target δ) := by
  obtain ⟨_, _, hs, e, hz⟩ := hr
  obtain ⟨_, _, hs', e', hz'⟩ := hr'
  refine .mixed hs e (fun i hi => .quadSum hs' e' fun j hj => ?_)
  obtain ⟨_, ha, u⟩ := hz i hi
  obtain ⟨_, hb, v⟩ := hz' j hj
  exact u.strip.damped v h.bg h.delta h.cap (by fees [ha, h.cap]) (by fees [hb, h.cap])

theorem low_diff (hr : Pack r) (hr' : Pack r') :
    Paid d t (Q d (r' - r) (r' - r)) (target δ) := by
  simp only [map_sub, LinearMap.sub_apply]
  exact .sub (.sub (h.lows hr' hr') (h.lows hr hr')) (.sub (h.lows hr' hr) (h.lows hr hr))

/-- The noncritical part of the quadratic discrepancy pays. -/
theorem routine
    (px : Pattern d x A r H) (py : Pattern d y A' r' H')
    (ea : Crest True 1 (A' - A) (-1.80)) (ex : Crest False 1 (y - x) (-1.73)) :
    Paid d t (Q d (y - x) (y - x) - twice (Q d (r' - r) (H' - H))) (target δ) := by
  have minus : Crest False 1 ((y - x) - ((r' - r) + (H' - H))) (-1.80) :=
    ((py.tail.sub px.tail).add (ea.wide .one le_rfl)).congr (.of_forall (by intro; abel))
  have plus : Crest False 1 ((y - x) + ((r' - r) + (H' - H))) (-1.73) :=
    ((ex.add ex).sub (minus.mono (by fees))).congr (.of_forall (by intro; abel))
  have eh := hard_sub py.insert px.insert
  obtain ⟨_, ho⟩ := h.divider
  simp only [quadratic]
  exact ((h.low_diff px.lows py.lows).add
    (eh.angular eh h.bg ho h.delta h.cap (by fees))).add
    ((minus.strip.quad plus h.bg).pay (by fees [h.cap]) (by fees [h.delta]))

/-- C interaction with the wave. -/
theorem wave (hc : HardWave d C (-1.19)) (ha : HardWave d A 0)
    (hx : Crest False 1 (x - A) (-1.73)) : Paid d t (Q d x C) (target δ) := by
  obtain ⟨_, ho⟩ := h.divider
  refine ((ha.angular hc h.bg ho h.delta h.cap (by fees)).add
    ((hx.strip.quad hc.wave h.bg).pay (by fees [h.cap]) (by fees [h.delta]))).congr
    (.of_forall ?_)
  intro
  rw [map_sub, LinearMap.sub_apply, add_sub_cancel]

variable {B : Hy ℝ} {u : Hy Parts}
local notation "v" => Parts.v N u
local notation "w" => Parts.w N u

/-- Interaction with remaining slots in v-w is easier, by slice bound. -/
theorem slots (hB : HasOrder B t) (hu : Allowed d δ B u)
    (hc : HardWave d C (-1.19)) : Paid d t (Q d (v - w) C) (target δ) :=
  let hv := (strip_between hu knee_order hB h.span).congr
    (v_sub_sum hu (ord_le knee_order hB (by fees [h.cap])))
  (hv.quad hc.wave h.bg).pay (by fees [h.cap]) (by fees [h.cap, h.delta])

/-- Cubic evaluated on the total field, differences with a common leading wave. -/
theorem cubes (hB : HasOrder B t) (hu : Allowed d δ B u)
    (ha : HardWave d A 0) (hx : Crest False 1 (x - A) (-1.73))
    (hy : Crest False 1 (y - A) (-1.73)) :
    Paid d t (cube d (v + y) - cube d (v + x)) (target δ) := by
  have amp {z : Hy Tensor} (hz : Crest False 1 (z - A) (-1.73)) : Crest False t (v + z) (-1) := by
    refine ((crest_v hu hB h.span).mono (by fees [h.delta])).add
      (Crest.wide (r := False) ?_ h.span h.cap.1)
    exact (((ha.wave.wide .one le_rfl).mono (by fees : 0 - 1 ≤ (-1 : ℝ))).add
      (hz.mono (by fees))).congr (.of_forall (add_sub_cancel ..))
  refine cube_step (amp hy) (amp hx) ?_ h.bg h.delta h.cap
  exact (((hy.sub hx).wide h.span h.cap.1).strip.mono (by fees : (-1.73 : ℝ) ≤ -1.58)).congr
    (.of_forall (by intro; abel))

/-- Paying for the bend. See `bent_residual` for the splitting. -/
theorem mix {ag : ℝ} {A₀ A₁ : Hy Tensor} (hB : HasOrder B t) (hu : Allowed d δ B u)
    (hx : Stamped d ag δ t u x A A₀) (hy : Stamped d ag δ t u y A' A₁)
    (px : Pattern d x A r H) (py : Pattern d y A' r' H')
    (ea : Crest True 1 (A' - A) (-1.80))
    (hc : Correction d δ w (r' - r) (H' - H) C)
    {s : Hy ℝ} (hs : s ≲ₛ 1) :
    Stamped d ag δ t u (bend s x y C) A A₀ := by
  have hs' : 1 - s ≲ₛ 1 := .sub (.refl _) hs
  have ht : s * (1 - s) ≲ₛ 1 := by simpa only [one_mul] using hs.mul hs'
  -- Common leading wave, differences with price -1.73.
  have yr : Crest False 1 (y - A) (-1.73) :=
    (hy.rest.add ((ea.wide .one le_rfl).mono (by fees))).congr
      (.of_forall (sub_add_sub_cancel ..))
  have ex : Crest False 1 (y - x) (-1.73) :=
    (yr.sub hx.rest).congr (.of_forall (by intro; abel))
  have zr : Crest False 1 (bend s x y C - A) (-1.73) :=
    ((hx.rest.add (ex.stamp.rsmul₁ hs)).add
      (((hc.hard.wave.wide .one le_rfl).mono (by fees)).stamp.rsmul₁ ht)).congr
        (.of_forall (by intro; unfold bend; module))
  refine ⟨hx.hard, hx.jump, zr, fun hm => ?_⟩
  -- Blended residuals, with cubics adjusted.
  have left := (scale_paid ((hx.paid hm).add (h.cubes hB hu hx.hard hx.rest zr)) hs').add
    (scale_paid ((hy.paid hm).add (h.cubes hB hu hx.hard yr zr)) hs)
  -- Quadratic discrepancy: return payment and routine payments.
  have main : Paid d t (move d w C - Q d (y - x) (y - x)) (target δ) :=
    ((hc.pay.up h.cap.1).sub (h.routine px py ea ex)).congr (.of_forall (by intro; abel))
  -- Include the remaining Q interactions with C.
  have cross := ((h.slots hB hu hc.hard).add (h.wave hc.hard hx.hard zr)).smul 2
  have sq : Paid d t (Q d C C) (target δ) :=
    (hc.hard.wave.strip.quad hc.hard.wave h.bg).pay (by fees [h.cap]) (by fees [h.delta])
  exact (left.add (scale_paid ((main.add cross).sub (scale_paid sq ht)) ht)).congr
    (.of_forall (bent_residual d (fog N ag d u) v w x y C s).symm)

end Fund
end Payment

/-!
## Padding

In the bend between nearby frequencies, we pay for the defect by solving
on a certain mixed Wick source. This uses prices on tensors with labeled
noise slots at *either* station. We first show how to get all these bills
on the same noise space and frequency by padding.
-/

open scoped Stat.Peers

section
open Micro

section
variable {g f : Freq} (h : Peers f g) [MaskTheory] {P I : Hy Type} [Testable (P × I)]
variable {m : Family (Mask I)} {x : Bool}
include h

theorem accept_move {X : Hy Type} {a : Family (P × I → Arr X)}
    (ha : (masked subpow m x).Accept a) :
    atFreq[g] (masked subpow m x).Accept a := by
  have h' := (masked.accept_iff le_rfl).mp ha
  unfold ApproxOpen Tame at h'
  rw [h.subpow_eq, h.poly_eq] at h'
  exact atFreq[g] ApproxOpen.accept h'

/-- Moving a mask cost to a comparable nominal frequency. -/
theorem mc_move {r : Prop} {α b : ℝ} {u : Family (P → I → Tensor)}
    (hu : MC m x r α u b) : atFreq[g] MC m x r α u b := by
  refine atFreq[g] MC.of_bill ?_ (order_move h (atFreq[f] Npow.order α))
    (order_move h (atFreq[f] Npow.order b))
  exact atFreq[g] ⟨h.scale (atFreq[f] hu.bill.scale), h.tame (atFreq[f] hu.bill.tame),
    fun i => h.cbundle (atFreq[f] hu.bundle i.1 i.2),
    fun j t => let cost := atFreq[f] hu.bill.cost j t; ⟨cost.1, accept_move h cost.2⟩⟩

end

/-- How to pad a tensor: read an entry when a marker is in its home state,
and otherwise return zero. For estimates, the encoding (read and marker)
will be an injection preserving the specified masks; this lets us tensor
with a delta, then apply the existing pullback rule. -/
structure PadCode (I J : Type) where
  read : J → I
  mark : J → J
  home : J
  sep ⦃a b : J⦄ : read a = read b → mark a = mark b → a = b

namespace PadCode

section
variable {I J K L : Type}

open Classical in
def pad {E : Type} [Zero E] (c : PadCode I J) (x : I → E) (j : J) : E :=
  if c.mark j = c.home then x (c.read j) else 0

structure Respects (c : PadCode I J) (m : Mask I) (n : Mask J) : Prop where
  read (j k : J) : c.read (n.mix j k) = m.mix (c.read j) (c.read k)
  mark (j k : J) : c.mark (n.mix j k) = n.mix (c.mark j) (c.mark k)

/-- Each index has a designated copy at the home marker (necessarily
unique by separation). -/
def Copies (c : PadCode I J) (ρ : I → J) : Prop :=
  ∀ i, c.read (ρ i) = i ∧ c.mark (ρ i) = c.home

def prod (c : PadCode I J) (d : PadCode K L) : PadCode (I × K) (J × L) where
  read := Prod.map c.read d.read
  mark := Prod.map c.mark d.mark
  home := (c.home, d.home)
  sep _ _ r m := Prod.ext (c.sep (congrArg Prod.fst r) (congrArg Prod.fst m))
    (d.sep (congrArg Prod.snd r) (congrArg Prod.snd m))

theorem one (c : PadCode I J) (x : Bool) : c.Respects (mask x) (mask x) := by
  cases x <;> exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {c : PadCode I J} {d : PadCode K L}

theorem Respects.prod {m : Mask I} {n : Mask J} {o : Mask K} {p : Mask L}
    (h : c.Respects m n) (h' : d.Respects o p) :
    (c.prod d).Respects (m.prod o) (n.prod p) where
  read _ _ := Prod.ext (h.read ..) (h'.read ..)
  mark _ _ := Prod.ext (h.mark ..) (h'.mark ..)

theorem Copies.prod {ρ : I → J} {σ : K → L} (h : c.Copies ρ) (h' : d.Copies σ) :
    (c.prod d).Copies (Prod.map ρ σ) :=
  fun _ => ⟨Prod.ext (h _).1 (h' _).1, Prod.ext (h _).2 (h' _).2⟩

variable [Nonempty I]

open Classical in
/-- On one port. If ρ is injective, this pads along ρ by zero. -/
def atomic (ρ : I → J) : PadCode I J where
  read := Function.invFun ρ
  mark j := if j ∈ Set.range ρ then ρ ofNonempty else j
  home := ρ ofNonempty
  sep _ _ r m := by
    split at m <;> split at m
    · next ha hb =>
      exact (Function.invFun_eq ha).symm.trans ((congrArg ρ r).trans (Function.invFun_eq hb))
    · next hb => exact (hb ⟨_, m⟩).elim
    · next ha _ => exact (ha ⟨_, m.symm⟩).elim
    · exact m

theorem atomic_copies {ρ : I → J} (h : Function.Injective ρ) : (atomic ρ).Copies ρ :=
  fun i => ⟨Function.leftInverse_invFun h i, ite_eq_left (Set.mem_range_self _)⟩

end

/-! ### Exact compatibility with injection of noise -/

section
variable {I J K L E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable {ρ : K → L} {n : ℕ}

theorem weight (h : Function.Injective ρ) (ω : L → ℝ) (i : Fin n → K) :
    wickWeight (fun k => ω (ρ k)) i = wickWeight ω (fun a => ρ (i a)) := by
  classical
  unfold wickWeight
  refine Fintype.prod_of_injective ρ h _ _ ?_ ?_
  · intro j hj
    have hold (a) : ρ (i a) ≠ j := fun e => hj ⟨_, e⟩
    simp [hold]
  · intro k
    simp only [h.eq_iff]

variable [AddCommMonoid E] [Module ℝ E]

theorem wick {c : PadCode I J} {e : I ≃ (Fin n → K)} {e' : J ≃ (Fin n → L)}
    {u : I → J} (hc : c.Copies u) (h : Function.Injective ρ)
    (he : ∀ i a, e' (u i) a = ρ (e i a)) (ω : L → ℝ) (x : I → E) :
    wickEval e' ω (c.pad x) = wickEval e (fun k => ω (ρ k)) x := by
  have left : Function.LeftInverse c.read u := fun i => (hc i).1
  rw [wickEval_apply, wickEval_apply]
  refine (Fintype.sum_of_injective u left.injective _ _ ?_ ?_).symm
  · intro j hj
    have hm : c.mark j ≠ c.home :=
      fun h => hj ⟨_, c.sep (hc _).1 ((hc _).2.trans h.symm)⟩
    rw [pad, ite_eq_right hm, smul_zero]
  · intro i
    rw [pad, ite_eq_left (hc i).2, (hc i).1, funext (he i), ← weight h]

abbrev pair (c : PadCode K L) := c.prod c
abbrev triple (c : PadCode K L) := c.prod c.pair

theorem wick_one {c : PadCode K L} (hc : c.Copies ρ) (h : Function.Injective ρ)
    (ω : L → ℝ) (x : K → E) :
    wick1 ω (c.pad x) = wick1 (fun k => ω (ρ k)) x :=
  wick hc h (by intros; rfl) ω x

theorem wick_pair {c : PadCode K L} (hc : c.Copies ρ) (h : Function.Injective ρ)
    (ω : L → ℝ) (x : K × K → E) :
    wick2 ω (c.pair.pad x) = wick2 (fun k => ω (ρ k)) x :=
  wick (hc.prod hc) h (by intro _ a; fin_cases a <;> rfl) ω x

theorem wick_triple {c : PadCode K L} (hc : c.Copies ρ) (h : Function.Injective ρ)
    (ω : L → ℝ) (x : K × K × K → E) :
    wick3 ω (c.triple.pad x) = wick3 (fun k => ω (ρ k)) x :=
  wick (hc.prod (hc.prod hc)) h (by intro _ a; fin_cases a <;> rfl) ω x

end

/-! ### Mask costs are preserved -/

variable [Freq] [MaskTheory] {P I J X : Hy Type} {m : Family (Mask I)} {n : Family (Mask J)}
variable {x : Bool} {c : Family (PadCode I J)}

-- Pad approximate bounds via outer product with the unit at home.

theorem approximate {a : Family (P × I → Arr X)}
    (hc : Ev (c.Respects m n)) (h : ApproxOpen subpow m x a) :
    ApproxOpen subpow n x (fun k => c.pad (fun i => a (k.1, i)) k.2) := by
  intro ε hε
  obtain ⟨v, hv, near⟩ := h ε hε
  have hu : MaskOBd subpow n (unit c.home) 1 :=
    .of_ball (.of_ball (.of_forall (ball_unit 1 _)))
  have hprod := hv.outer hu.const
  simp only [one_mul] at hprod
  refine ⟨_, hprod.pull (fun k => ((c.read k.1, k.2), c.mark k.1)) ?_ ?_, ?_⟩
  · apply Ev.of_forall
    intro _ a b h
    injection h with h m
    injection h with h e
    exact Prod.ext (c.sep h m) e
  · exact hc.mono fun h _ _ => Prod.ext (Prod.ext (h.read ..) rfl) (h.mark ..)
  filter_upwards [near] with _ h
  intro p j
  change Ball 1 (c.pad _ j - fun z => v p (c.read j, z) * unit c.home (c.mark j)) |ε|
  rw [pad]
  split
  · next e =>
    simp only [e, unit_self, mul_one]
    exact h _ _
  · next e =>
    simp only [unit_of_ne e, mul_zero]
    change Ball 1 (0 - 0 : Arr X) |ε|
    rw [sub_self]
    exact Ball.zero.mono (abs_nonneg _)

omit [Freq] [MaskTheory] in
theorem map {ι κ E F : Type} [Zero E] [Zero F] (c : PadCode ι κ)
    (f : E → F) (hz : f 0 = 0) (a : ι → E) (j : κ) :
    c.pad (fun i => f (a i)) j = f (c.pad a j) := by
  rw [pad, pad]
  split
  · rfl
  · exact hz.symm

/-- Padding preserves a mask cost. -/
theorem mc [Testable (P × I)] {r : Prop} {α b : ℝ} {u : Family (P → I → Tensor)}
    (hc : Ev (c.Respects m n)) (hu : MC m x r α u b) :
    MC n x r α (fun p => c.pad (u p)) b := by
  refine ⟨hu.bill.scale, hu.bill.tame, ?_, ?_⟩
  · intro k
    by_cases e : Ev (c.mark k.2 = c.home)
    · exact (hu.bundle k.1 (c.read k.2)).congr (e.mono fun h => (ite_eq_left h).symm)
    · exact CBundle.zero.congr ((ev_not.mpr e).mono fun h => (ite_eq_right h).symm)
  intro j t
  have cost := hu.bill.cost j t
  have pay := approximate hc ((masked.accept_iff le_rfl).mp cost.2)
  refine ⟨cost.1, Tariff.congr _ pay.accept (.of_forall ?_)⟩
  intro
  refine funext fun k => c.map (fun w : Tensor =>
    (Npow b)⁻¹ • vanalyze (fun z : V 3 => Cyl.spot j (fun y i => (w y i : ℂ)) (tx t z))) ?_ _ _
  simp only [Pi.zero_apply, Complex.ofReal_zero]
  change (Npow b)⁻¹ • vanalyze (fun z => (Cyl.spot j 0) (tx t z)) = 0
  rw [map_zero]
  change (Npow b)⁻¹ • vanalyze 0 = 0
  rw [map_zero, smul_zero]

end PadCode
end

/-! ## The return estimates for a general pair of fields

This portion follows the post-insertion return proof in
`Stat/D/Err/{Engine,Scene,Finale}`. But instead of returning within
the construction for a *single* engine, we'll apply the operation to
differences of fields — of two constructions run at possibly different
nominal frequencies. To isolate the inputs from the rest of the return,
here is a small interface with the fields (before realization).
-/

/-- Pair of fields: the direction r and the insertion H (both degrees). -/
structure Duo (K : Type) where
  r : K × K → Tensor
  h : K → Tensor
  g : K × K × K → Tensor

namespace Duo

/-! ### Exact constructions and readings -/

section
variable {K J : Type}

instance : Sub (Duo K) where
  sub x y := ⟨x.r - y.r, x.h - y.h, x.g - y.g⟩

def pad (x : Duo K) (c : PadCode K J) : Duo J :=
  ⟨c.pair.pad x.r, c.pad x.h, c.triple.pad x.g⟩

variable [Fintype K]

def extract (e : Engine K) (M : ℝ) (d : Core) (u : Parts) : Duo K :=
  ⟨e.r M d u, e.H1 M d u, e.H3 M d u⟩

variable (ω : K → ℝ)

def R (x : Duo K) := wick2 ω x.r
def H (x : Duo K) := wick1 ω x.h + wick3 ω x.g

theorem R_extract (e : Engine K) (M : ℝ) (d : Core) (u : Parts) :
    (extract e M d u).R ω = (e.scene M d u ω).r M :=
  (e.image_r ..).symm

theorem H_extract (e : Engine K) (M : ℝ) (d : Core) (u : Parts) :
    (extract e M d u).H ω = (e.scene M d u ω).H := rfl

theorem R_sub (x y : Duo K) : (x - y).R ω = x.R ω - y.R ω :=
  map_sub (wick2 ω) x.r y.r

theorem H_sub (x y : Duo K) : (x - y).H ω = x.H ω - y.H ω := by
  unfold H
  rw [add_sub_add_comm, ← map_sub, ← map_sub]
  rfl

section
variable [Fintype J] {c : PadCode J K} {ρ : J → K}
variable (hc : c.Copies ρ) (hρ : Function.Injective ρ)
include hc hρ

theorem R_pad (x : Duo J) : (x.pad c).R ω = x.R (ω ∘ ρ) :=
  PadCode.wick_pair hc hρ _ _

theorem H_pad (x : Duo J) : (x.pad c).H ω = x.H (ω ∘ ρ) :=
  congrArg₂ (· + ·) (PadCode.wick_one hc hρ _ _) (PadCode.wick_triple hc hρ _ _)

end

variable (d : Core) (x : Duo K)

-- Quadratic to be contracted (first / third refer to the degree of H).

def first (a : K) (b : K × K) := Q d (x.h a) (x.r b)
def third (a : K × K) (b : K × K × K) := Q d (x.r a) (x.g b)

-- Source by degree, as in Engine.wLoad.

def load1 (k : K) :=
  (2 : ℝ) • (cross12₁ (x.first d) k + cross23₁ (x.third d) k)

def load3 (k : K × K × K) :=
  (2 : ℝ) • (cross12₃ (x.first d) k + cross23₃ (x.third d) k)

def load5 (k : K × K × K × K × K) :=
  (2 : ℝ) • cross23₅ (x.third d) k

theorem load [WickTheory] :
    (2 : ℝ) • Q d (x.R ω) (x.H ω) =
      wick1 ω (x.load1 d) + wick3 ω (x.load3 d) + wick5 ω (x.load5 d) := by
  rw [R, H, map_add, Q_comm, wick_mul12, wick_mul23]
  unfold load1 load3 load5 first third wick1 wick3 wick5
  simp only [wick_smul, wick_add, ← smul_add]
  congr 1
  abel

/-- Mixed return wave (defined with the sign needed for `bend`). -/
def returnWave (e : Engine K) (w : Tensor) :=
  e.solve d w ((2 : ℝ) • Q d (x.R ω) (x.H ω))

end

/-! ### Exact echo and polynomial behavior -/

section
variable {K J : Type} {n : ℕ} {j : ℤ} {X Y : Parts → Duo K}

structure Tracks (n : ℕ) (j : ℤ) (X : Parts → Duo K) : Prop where
  r (k : K × K) : Tracked n j 4 (fun u => (X u).r k)
  h (k : K) : Tracked n j 5 (fun u => (X u).h k)
  g (k : K × K × K) : Tracked n j 5 (fun u => (X u).g k)

namespace Tracks

theorem sub (hx : Tracks n j X) (hy : Tracks n j Y) :
    Tracks n j (fun u => X u - Y u) where
  r k := (hx.r k).sub (hy.r k)
  h k := (hx.h k).sub (hy.h k)
  g k := (hx.g k).sub (hy.g k)

theorem tracked_pad {a : ℕ} {f : Parts → K → Tensor}
    (hf : ∀ k, Tracked n j a (fun u => f u k)) (c : PadCode K J) (k : J) :
    Tracked n j a (fun u => c.pad (f u) k) := by
  unfold PadCode.pad
  split
  · exact hf _
  · exact .mono .zero (Nat.zero_le _)

theorem pad (hx : Tracks n j X) (c : PadCode K J) :
    Tracks n j (fun u => (X u).pad c) where
  r := tracked_pad hx.r _
  h := tracked_pad hx.h _
  g := tracked_pad hx.g _

theorem pre {a : ℕ} {f : Parts → Tensor} {ψ : Parts →ₗ[ℝ] Parts}
    (hf : Tracked n j a f) (hψ : ∀ u, ψ (scroll j u) = scroll j (ψ u)) :
    Tracked n j a (fun u => f (ψ u)) :=
  ⟨(hf.poly.comp (.linear ψ)).mono (mul_one _).le, fun u => by rw [hψ, hf.echo]⟩

theorem comp (hx : Tracks n j X) {ψ : Parts →ₗ[ℝ] Parts}
    (hψ : ∀ u, ψ (scroll j u) = scroll j (ψ u)) : Tracks n j (fun u => X (ψ u)) where
  r k := pre (hx.r k) hψ
  h k := pre (hx.h k) hψ
  g k := pre (hx.g k) hψ

variable [Fintype K] {d : Core} {e : Engine K}

theorem extracted (he : e.Law d n j) (M : ℝ) : Tracks n j (extract e M d) :=
  ⟨he.r _, he.H1 _, he.H3 _⟩

variable (hx : Tracks n j X) (he : e.Law d n j)
include hx he

theorem wave {w : Parts → Tensor} (hw : Tracked n j 0 w) (ω : K → ℝ) :
    Tracked n j 7 (fun u => (X u).returnWave ω d e (w u)) :=
  he.solve hw ((he.quad (.wick slots2 ω hx.r)
    ((Tracked.wick slots1 ω hx.h).add (.wick slots3 ω hx.g))).smul 2)

omit [Fintype K] in
theorem first (a b) : Tracked n j 6 (fun u => (X u).first d a b) :=
  he.quad (hx.h a) (hx.r b)

omit [Fintype K] in
theorem third (a b) : Tracked n j 6 (fun u => (X u).third d a b) :=
  he.quad (hx.r a) (hx.g b)

theorem load1 (k) : Tracked n j 6 (fun u => (X u).load1 d k) :=
  ((Tracked.cross12 (hx.first he) k).add (.cross23less (hx.third he) k)).smul 2

theorem load3 (k) : Tracked n j 6 (fun u => (X u).load3 d k) :=
  ((hx.first he k.1 k.2).add (.cross23more (hx.third he) k)).smul 2

omit [Fintype K] in
theorem load5 (k) : Tracked n j 6 (fun u => (X u).load5 d k) :=
  (hx.third he (k.1, k.2.1) k.2.2).smul 2

end Tracks
end

/-! ### Mask estimates -/

section

variable {P : Hy Type}

section
variable [Freq] {K : Hy Type}

/-- The lower field can be treated as a cheap sum of packets with
orders from .46 to below hard. We express this by a closure property:
to check an estimate after an additive map, it's enough to check it on
packets of these prices. This way we can take differences without needing
the decompositions to have matching dyads. -/
def Floats (x y : Bool) (f : Family (P → K × K → Tensor)) : Prop :=
  ∀ {I : Hy Type} [∀ [UIdx], Nonempty I] (A : Family (P → (K × K → Tensor) →+ (I → Tensor))),
    (∀ (α : ℝ) (g : Family (P → K × K → Tensor)), 0.46 ≤ α → α < 1 →
      MC (mask2 x y) true True α g (-1.5 - α - α) →
      White True 1 (fun t => A t (g t)) (-1.5 - 1.19)) →
    White True 1 (fun t => A t (f t)) (-1.5 - 1.19)

/-- Required masks and prices for return on a pair of fields. -/
structure Ready (X : Family (P → Duo K)) : Prop where
  low {x y : Bool} (ne : x ≠ true ∨ y ≠ true) : Floats x y (fun t => (X t).r)
  one : White True 1 (fun t => (X t).h) (-2.5 - 0.46)
  three {z u v : Bool} (ok : z ≠ true ∨ u ≠ v) :
    MC (mask3 z u v) true True 1 (fun t => (X t).g) (-2.5 - 0.46)

variable {X Y : Family (P → Duo K)}

theorem Ready.sub (hx : Ready X) (hy : Ready Y) :
    Ready (fun t => X t - Y t) where
  low ne _ _ A hA := ((hx.low ne A hA).sub (hy.low ne A hA)).congr
    (.of_forall (funext fun _ => (map_sub ..).symm))
  one := hx.one.sub hy.one
  three ok := (hx.three ok).sub (hy.three ok)

def padHom {ι κ : Type} (c : PadCode ι κ) : (ι → Tensor) →+ (κ → Tensor) where
  toFun := c.pad
  map_zero' := funext fun _ => by rw [PadCode.pad]; split <;> rfl
  map_add' _ _ := funext fun _ => by
    rw [Pi.add_apply, PadCode.pad, PadCode.pad, PadCode.pad]
    split
    · rfl
    · exact (zero_add _).symm

theorem Ready.pad [MaskTheory] [∀ [UIdx], Nonempty K] [∀ [UIdx], Nonempty P]
    {J : Hy Type} (hx : Ready X) (c : Family (PadCode K J)) :
    Ready (fun t => (X t).pad c) where
  low ne _ _ A hA :=
    hx.low ne (fun t => (A t).comp (padHom c.pair)) (fun _ _ h h' hg =>
      hA _ _ h h' (PadCode.mc (.of_forall ((c.one _).prod (c.one _))) hg))
  one := PadCode.mc (.of_forall (c.one _)) hx.one
  three ok := PadCode.mc (.of_forall ((c.one _).prod ((c.one _).prod (c.one _)))) (hx.three ok)

end

variable [∀ [UIdx], Nonempty P]

theorem Ready.move [MaskTheory] {g f : Freq} {K : Hy Type} [∀ [UIdx], Nonempty K]
    {X : Family (P → Duo K)} (h : Peers f g) (hx : Ready X) :
    atFreq[g] Ready X :=
  @Ready.mk _ g _ _ (fun ne _ _ A hA =>
    mc_move h (hx.low ne A (fun _ _ l u hg => mc_move h.symm (hA _ _ l u (mc_move h hg)))))
    (mc_move h hx.one) (fun ok => mc_move h (hx.three ok))

variable [Freq] [Later] [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI] [LPAPI]
  [ExchangeAPI] [MaskTheory]
variable {d : Hy Core}

/-- The fields at an endpoint have the mask prices needed; thus so will
their difference, after moving to a common frequency and noise. -/
theorem ready {π₀ : Plan} {δ : ℝ} {e : Family (Engine NoiseSlot)}
    {U : Family (P → Parts)} (h : Err.Run π₀ δ e d U) :
    Ready (fun t => extract e N d (U t)) where
  low ne _ _ A hA := by
    refine (MC.sum (F := fun j t => A t (e.Z N d (U t) j))
      .one .lower (fun _ (k : Lower _) =>
        hA _ _ k.active.zone.1 (by fees [k.le]) (h.Z k.active (.basic ne)))).congr
      (.of_forall ?_)
    intro
    refine funext fun t => ?_
    change (fun i => ∑ j ∈ lower N, A t (e.Z N d (U t) j) i) = A t (e.r N d (U t))
    rw [show e.r N d (U t) = ∑ j ∈ lower N, e.Z N d (U t) j from funext fun _ =>
      (Finset.sum_apply ..).symm, map_sum]
    exact funext fun _ => (Finset.sum_apply ..).symm
  one := h.H1_solo.white.wave.mono (by fees)
  three ok := ok.elim (fun k => (h.H3 _ _ k).wave.wave.mono (by fees))
    (fun k => (h.H3_mix _ _ k).wave.wave.mono (by fees))

-- Return source estimates. Contract `first` or `third` at any appropriate
-- wiring; test on lower packets using Floats, paying the vertex cost
-- at the lower frequency.

namespace Ready

section
variable {i j k c : Type} [Fintype c] (w : Wire i j k c) (d₀ : Core)

def left (f : i → Tensor) : (j → Tensor) →+ (k → Tensor) where
  toFun g := w.run (fun a b => Q d₀ (f a) (g b))
  map_zero' := funext fun _ => by simp [Wire.run]
  map_add' _ _ := funext fun _ => by simp [Wire.run, Finset.sum_add_distrib]

def right (g : j → Tensor) : (i → Tensor) →+ (k → Tensor) where
  toFun f := w.run (fun a b => Q d₀ (f a) (g b))
  map_zero' := funext fun _ => by simp [Wire.run]
  map_add' _ _ := funext fun _ => by simp [Wire.run, Finset.sum_add_distrib]

end

local notation "K" => NoiseSlot
variable {X : Family (P → Duo K)} (hx : Ready X) (hd : Background d)
include hx hd

section
variable {I C : Hy Type} [∀ [UIdx], Nonempty I]
  [∀ [UIdx], Fintype C] [∀ [UIdx], Nonempty C] [Modest C]
variable {x y z u v : Bool}

theorem first {w : Family (Wire K (K × K) I C)}
    (hw : Routing w (mask false) (mask2 x y) (mask false) true true)
    (ne : x ≠ true ∨ y ≠ true) :
    White True 1 (fun t => w.run ((X t).first d)) (-1.5 - 1.19) :=
  hx.low ne (fun t => left w d (X t).h) (fun _ _ l k hg =>
    (hx.one.quad hg hd hw (Span.one.left k) .right).mono (by fees [l, k]))

theorem third {w : Family (Wire (K × K) (K × K × K) I C)}
    (hw : Routing w (mask2 x y) (mask3 z u v) (mask false) true true)
    (ne : x ≠ true ∨ y ≠ true) (ok : z ≠ true ∨ u ≠ v) :
    White True 1 (fun t => w.run ((X t).third d)) (-1.5 - 1.19) :=
  hx.low ne (fun t => right w d (X t).g) (fun _ _ l k hg =>
    (hg.quad (hx.three ok) hd hw (Span.one.right k) .left).mono (by fees [l, k]))

end

-- As in Run.W5, W3, W1, use each cross-wire routing.

theorem load5 :
    White True 1 (fun t => (X t).load5 d) (-1.5 - 1.19) := by
  unfold Duo.load5
  simp only [cross23₅_eq]
  exact (hx.third (x := false) (y := false) (z := false) (u := false) (v := false)
    hd .assoc (by decide) (by decide)).smul 2

theorem load3 :
    White True 1 (fun t => (X t).load3 d) (-1.5 - 1.19) := by
  unfold Duo.load3
  simp only [cross12₃_eq, cross23₃_eq, Finset.sum_apply]
  refine MC.smul (MC.add (hx.first (x := false) (y := false) hd .zip (by decide))
    (MC.fsum .one (fun i => ?_))) 2
  exact hx.third (x := wire23₃bit i) (y := !(wire23₃bit i))
    (z := false) (u := false) (v := false) hd (.of_forall (wire23₃_oriented i))
    (proper (by simp)) (by decide)

theorem load1 :
    White True 1 (fun t => (X t).load1 d) (-1.5 - 1.19) := by
  unfold Duo.load1
  simp only [cross23₁_eq, Finset.sum_apply]
  refine MC.smul (MC.add (MC.cross12 .one (fun i => ?_)) (MC.fsum .one (fun i => ?_))) 2
  · exact hx.first (x := wire12₁bit i true) (y := !(wire12₁bit i true)) hd
      (.of_forall (wire12₁_oriented i true)) (proper (by simp))
  · exact hx.third (x := false) (y := false) hd
      (.of_forall (wire23₁_oriented i)) (by decide) (wire23₁bits_ok i)

end Ready
end

/-! ### High probability -/

end Duo

section
variable [Freq]

theorem log_range : Real.log N ≲ max 1 (Real.log N) :=
  .of_le (Freq.huge.log.pos.mono le_of_lt) (.of_forall (le_max_right ..))

theorem log_small : max 1 (Real.log N) ≲ₛ 1 :=
  .max (.refl _) Freq.huge.log_subpow

/-- From a net to odds by specializing, as in Catalog. -/
theorem odds_fix {X : Hy Type} {D : Hy ℝ} (x : Family X)
    {p : Family X × Family Dice → Prop} (h : ∀ᶠ z in gaussNet NoiseSlot D X, p z) :
    ∀ᶠ ω in odds, p (x, ω) := by
  intro q
  obtain ⟨s, h, hs⟩ := gaussNet.fix x h q
  refine ⟨s, h.mono (fun h => ?_), hs⟩
  exact le_trans h (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (by simp) (Nat.cast_nonneg _))))

/-- Good return on a source, after reading. -/
structure Cashed (d : Hy Core) (δ : ℝ) (w : Hy Tensor) (solve : Hy Unary) (f : Hy Tensor) :
    Prop where
  hard : HardWave d (solve f) (-1.19)
  pay : Paid d 1 (move d w (solve f) - f) (target δ)

variable {d : Hy Core} {δ : ℝ}

variable [PacketAPI]

theorem Cashed.add [Later] [SliceFeeAPI] [Stat.BridgeAPI] {w f g : Hy Tensor} {solve : Hy Unary}
    (hf : Cashed d δ w solve f) (hg : Cashed d δ w solve g) : Cashed d δ w solve (f + g) where
  hard := by simp only [map_add]; exact hf.hard.add hg.hard
  pay := (hf.pay.add hg.pay).congr (.of_forall (by intro; rw [map_add, map_add, add_sub_add_comm]))

variable {P : Hy Type}

/-- Setup for reading the return. The batch `U` occurs here for
parameterizing inputs and echo only; no reference to parts budgets. -/
structure Register (x : Plan) (δ : ℝ) (e : Family (Engine NoiseSlot)) (d : Hy Core)
    (U : Family (P → Parts)) (X : Family (Parts → Duo NoiseSlot)) (w : Hy (Parts → Tensor)) :
    Prop extends Stage x δ e d where
  loops : BatchLoops x.R U
  ready : Duo.Ready (fun t => X (U t))
  bass : Bass δ 1 (fun t => w (U t))
  tracks : Ev (∀ j : ℤ, (x.R : ℤ) ∣ j →
    ∃ n : ℕ, e.Law d n j ∧ Duo.Tracks n j X ∧ Tracked n j 0 w)

namespace Register

variable [MaskTheory] [WickTheory] [∀ [UIdx], Nonempty P]
variable {x : Plan} {e : Family (Engine NoiseSlot)}
  {U : Family (P → Parts)} {X : Family (Parts → Duo NoiseSlot)} {w : Hy (Parts → Tensor)}
variable (h : Register x δ e d U X w)
include h

variable {I : Hy Type} [∀ [UIdx], Fintype I] [∀ [UIdx], Nonempty I]
variable {m : ℕ} {f : Family (Parts → I → Tensor)}

-- White reading on the roster, as in Speaker.hears.

theorem crest (σ : Slots I m) {a : ℝ} {b : ℕ}
    (hf : White True 1 (fun t => f (U t)) a)
    (link : ∀ [UIdx] j n, e.Law d n j → Duo.Tracks n j X → Tracked n j 0 w →
      ∀ i, Tracked n j b (fun u => f u i)) :
    ∀ᶠ (ω : Family Dice) in odds, ∀ t : Family P,
      Crest True 1 (wickEval σ ω (f (U t))) (a + 1.5 * 1) := by
  filter_upwards [odds_fix () (gaussNet.mbill log_range log_small
    (h.reg.huge.pos.mono Nat.cast_pos.mp) (h.reg.small.1.mono subpow_le_poly)
    (card_poly _) σ (fun _ t => f (U t)))] with ω hp
  intro t
  refine Crest.of_stamp (hp ?_ hf t) (Npow.order _) ((Npow.order _).mul (bern_order (Npow.order _)))
  intro k s
  obtain ⟨s', hs⟩ : ∃ s' : Family P,
      Ev (U s' = scroll (k * x.R) (U s)) :=
    ev_exists'.mp (Ev.mono h.loops (fun l => l _ (dvd_mul_left _ _) s))
  refine ⟨s', fun i => ?_⟩
  filter_upwards [h.tracks, hs] with _ tr hs
  obtain ⟨_, he, hx, hw⟩ := tr _ (dvd_mul_left _ k)
  change f (U s') i = _
  rw [hs]
  exact (link _ _ he hx hw i).echo _

variable [Later] [SliceFeeAPI] [Stat.BridgeAPI] [LPAPI] [ExchangeAPI]

/-- Apply the solver to a source of one degree (with the required white
price and echo); read out the prices for the wave and debt. -/
theorem source (σ : Slots I m)
    (hf : White True 1 (fun t => f (U t)) (-1.5 - 1.19))
    (link : ∀ [UIdx] j n, e.Law d n j → Duo.Tracks n j X →
      ∀ i, Tracked n j 6 (fun u => f u i)) :
    ∀ᶠ (ω : Family Dice) in odds, ∀ t : Family P,
      Cashed d δ (w (U t)) (e.solve d (w (U t))) (wickEval σ ω (f (U t))) := by
  obtain ⟨wave, due⟩ := h.response h.bass .one hf.neg
  simp only [pose, map_neg, neg_neg] at wave due
  let z : Family (Parts → I → Tensor) := fun u i => e.solve d (w u) (f u i)
  filter_upwards [
    h.crest (f := z) σ wave.wave (fun _ _ he hx hw i => he.solve hw (link _ _ he hx i)),
    h.crest (f := fun u i => L d (z u i)) σ wave.eqn (fun _ _ he hx hw i =>
      he.lin (he.solve hw (link _ _ he hx i))),
    h.crest (f := fun u i => - f u i + move d (w u) (z u i)) σ due (fun _ _ he hx hw i =>
      let input := link _ _ he hx i
      input.neg.add (he.perturbed hw (he.solve hw input)))]
    with ω val eqn debt
  intro t
  refine ⟨⟨((val t).congr (.of_forall (wick_map ..))).mono (by fees),
    ((eqn t).congr (.of_forall ?_)).mono (by fees)⟩, ?_⟩
  · intro; rw [map_wickEval, map_wickEval]
  refine ((debt t).strip.pay le_rfl (by fees [h.delta])).congr (.of_forall ?_)
  intro
  rw [map_wickEval, map_wickEval, ← wick_sub]
  exact congrArg _ (funext fun _ => (sub_eq_neg_add ..).symm)

/-- The mixed return wave realizes the needed correction, with high probability. -/
theorem correction :
    ∀ᶠ (ω : Family Dice) in odds, ∀ t : Family P,
      Correction d δ (w (U t)) ((X (U t)).R ω) ((X (U t)).H ω)
        ((X (U t)).returnWave ω d e (w (U t))) := by
  filter_upwards [
    h.source (f := fun u => (X u).load1 d) slots1 (h.ready.load1 h.bg)
      (fun _ _ he hx => hx.load1 he),
    h.source (f := fun u => (X u).load3 d) slots3 (h.ready.load3 h.bg)
      (fun _ _ he hx => hx.load3 he),
    h.source (f := fun u => (X u).load5 d) slots5 (h.ready.load5 h.bg)
      (fun _ _ he hx => hx.load5 he)] with ω one three five
  intro t
  have sol : Cashed d δ (w (U t)) (e.solve d (w (U t)))
      ((2 : ℝ) • Q d ((X (U t)).R ω) ((X (U t)).H ω)) := by
    simp only [Duo.load]
    exact ((one t).add (three t)).add (five t)
  exact ⟨sol.hard, sol.pay⟩

end Register
end

/-! ## Readings at one endpoint -/

/-- The key fields in a realized endpoint wave (named as in
`Fund.mix`; `base` is its zero-input leading wave). -/
structure Frame where
  x : Tensor
  A : Tensor
  base : Tensor
  r : Tensor
  H : Tensor

def frame {K : Type} [Fintype K] (n : ℝ) (d : Core) (e : Engine K)
    (ω : K → ℝ) (u : Parts) : Frame where
  x := (e.master n d u).X n ω
  A := (e.master n d u).readA ω
  base := (e.master n d 0).readA ω
  r := (e.scene n d u ω).r n
  H := (e.scene n d u ω).H

section
variable [Freq]

structure Fit (t : Tune) (d : Hy Core) (a : ℝ) (u : Hy Parts) (z : Hy Frame) : Prop where
  stamp : Stamped d t.ag t.δ a u z.x z.A z.base
  pattern : Pattern d z.x z.A z.r z.H

variable [Later] [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI] [WickTheory]
variable {I : Hy Type} {e : Family (Engine NoiseSlot)}

-- Follow Hears.readout but keeping Safe.

theorem hears_safe {μ : Filter (Sample I)} (h : Hears μ e) (ag δ : ℝ) :
    ∀ᶠ x in μ, Concert x.d δ e x.U → Spotlight ag δ x.d e x.u →
      Safe x.d ag δ x.u (x.fields e) ∧
        Crest True 1 ((x.fields e).A - (e.scene N x.d 0 x.g).A) (-1 - δ) := by
  filter_upwards [
    h.readA δ, h.readZ δ, h.readH δ, h.readV δ, h.readW δ,
    h.crossH δ, h.crossZ δ, h.crossV δ]
    with x a z u v w ch cz cv

  intro book light
  refine ⟨?_, (a book).2.1⟩
  exact {
    A := (a book).1
    H := (u book).1
    W := (w book).1
    z hi := (z book).1 hi
    v hi := (v book).1 hi
    mean := light.mean _
    payA := (a book).2.2
    payZ := (z book).2
    payH := (u book).2
    payV := (v book).2
    payW := (w book).2
    crossH := ch book (light.head _ (z book).1)
    crossZ := cz book
    crossV := cv book
  }

variable [LPAPI] [ExchangeAPI] [MaskTheory] [Mass.FirstTheory] [∀ [UIdx], Nonempty I]

/-- Read out at a single endpoint. We retain more than just `Yield`:
notably, prices on the individual waves of the lower packet sum r. -/
theorem Stationed.fits {t : Tune} {d : Hy Core} {P : Hy ℕ} {a : ℝ}
    {B : Hy ℝ} {U : Family (I → Parts)}
    (hs : Stationed t.ag t.δ d P e) (h : Roster t d P B U)
    (hB : HasOrder B a) (ha : Err.Cap t.δ a) :
    ∀ᶠ (ω : Family Dice) in odds, ∀ i : Family I,
      Fit t d a (U i) (frame N d e ω (U i)) := by
  obtain ⟨x, ag, he, hs⟩ := hs
  rw [← he] at h
  have r : Err.Run x t.δ e d U := ⟨hs, h.batch⟩
  have hsafe := hears_safe (Speaker.hears (P := I) hs.law hs.reg log_range log_small) x.ag t.δ
  filter_upwards [odds_fix (d, U) (eventually_audience.mp hsafe)] with ω hp
  intro i
  obtain ⟨safe, hj⟩ := hp hs.mem h.loops i r.concert ⟨(r.visit i).mean, (r.visit i).head⟩
  have play : Play x.divider d t.ag t.δ (U i) (e.scene N d (U i) ω) B a :=
    ⟨hs.angle, hs.bg, hs.delta, ag ▸ safe, h.allowed i, hB, ha⟩
  simp only [frame, Engine.image_X]
  exact ⟨stamped_play play hj, pattern_safe play.safe⟩

end

/-! ## Building the segments -/

section
variable [Freq] {I : Hy Type}

/-- Segment on parts with estimates (at the order of the crop). -/
structure Viable (t : Tune) (d : Hy Core) (P : Hy ℕ) (a : ℝ)
    (U : Family (I → Parts)) (base : Hy Tensor) (X : Hy (ℝ → Parts → Tensor)) : Prop where
  tracks : ∃ n : ℕ, Ev (∀ j : ℤ, (P : ℤ) ∣ j → ∀ s, Tracked n j 7 (X s))
  curve : ∃ k : ℕ, Ev (∀ u, Curve k (fun s => X s u))
  stamp (i : Family I) {s : Hy ℝ} : s ≲ 1 →
    ∃ A : Hy Tensor, Stamped d t.ag t.δ a (U i) (X s (U i)) A base

theorem Viable.segment [Later] [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI]
    {t : Tune} {d : Hy Core} {P : Hy ℕ} {a : ℝ} {C : Hy Calendar}
    {U : Hy (Parts → Parts)} {base : Hy Tensor} {X : Hy (ℝ → Parts → Tensor)}
    (h : Viable t d P a U base X)
    (ha : HasOrder (cropFreq N t.beta) a) (hd : Delta t.δ)
    (hall : ∀ y : Hy Y, BudgetY C t d bottomLevel y →
      Ev (U (crop (cropFreq N t.beta) y) = crop (cropFreq N t.beta) y)) :
    Segment C t d P base (fun s y => X s (crop (cropFreq N t.beta) y)) := by
  obtain ⟨n, tr⟩ := h.tracks
  obtain ⟨k, hk⟩ := h.curve
  refine ⟨⟨_, tr.mono fun e s => (e _ (dvd_zero _) s).poly.comp (.linear _)⟩,
          ⟨k, hk.mono fun e _ => e _⟩, ?_, ?_⟩
  · filter_upwards [tr] with _ e j hj s y
    rw [crop_scroll, (e j hj s).echo]
  · intro s y hs hy
    obtain ⟨_, st⟩ := h.stamp (crop (cropFreq N t.beta) y) hs
    exact ⟨_, (st.congr (hall y hy) ((hall y hy).mono fun e => congrArg (X s) e)).yield hd ha⟩

end

/-- Data for the segments (pair of engines and alignment parameters). -/
structure Session (K J : Type) where
  t : Tune
  d : Core
  n : ℝ
  m : ℝ
  e : Engine K
  e' : Engine J
  ρ : K → J

namespace Session

variable {K J : Type} (p : Session K J) [Fintype K] [Fintype J] (ω : J → ℝ)

abbrev route (s : ℝ) := shift p.t p.n p.m s

def left := frame p.n p.d p.e (fun k => ω (p.ρ k))
def right (s : ℝ) (u : Parts) := frame p.m p.d p.e' ω (p.route s u)
def w (u : Parts) := Parts.w p.m (p.route 0 u)

/-- Second segment: just relax the routing. -/
def relax (s : ℝ) (u : Parts) := (p.right ω s u).x

variable [Nonempty K]

/-- Jumps in r,H as random fields. -/
def duo (u : Parts) : Duo J :=
  Duo.extract p.e' p.m p.d (p.route 0 u) -
    (Duo.extract p.e p.n p.d u).pad (PadCode.atomic p.ρ)

def back (u : Parts) := (p.duo u).returnWave ω p.d p.e' (p.w u)

/-- First segment: bend, with the mixed return correction. -/
def bent (s : ℝ) (u : Parts) :=
  bend s (p.left ω u).x (p.right ω 0 u).x (p.back ω u)

theorem readR (h : Function.Injective p.ρ) (u : Parts) :
    (p.duo u).R ω = (p.right ω 0 u).r - (p.left ω u).r := by
  rw [duo, Duo.R_sub, Duo.R_pad ω (PadCode.atomic_copies h) h, Duo.R_extract, Duo.R_extract]
  rfl

theorem readH (h : Function.Injective p.ρ) (u : Parts) :
    (p.duo u).H ω = (p.right ω 0 u).H - (p.left ω u).H := by
  rw [duo, Duo.H_sub, Duo.H_pad ω (PadCode.atomic_copies h) h, Duo.H_extract, Duo.H_extract]
  rfl

theorem bend_curve (x y z : Tensor) : Curve 2 (fun s => bend s x y z) := by
  have h : Curve 1 (fun s => s) := by simpa using Curve.line (0 : ℝ) 1
  have h' : Curve 1 (fun s => 1 - s) := by simpa [sub_eq_add_neg] using Curve.line (1 : ℝ) (-1)
  exact ((h'.smul (.const (n := 1) x)).add (h.smul (.const (n := 1) y))).add
    ((h.smul h').smul (.const (n := 0) z))

structure Law (l : ℕ) (j : ℤ) : Prop where
  left : p.e.Law p.d l j
  right : p.e'.Law p.d l j

namespace Law
variable {p} {l : ℕ} {j : ℤ} (h : p.Law l j)
include h

theorem duo : Duo.Tracks l j p.duo :=
  ((Duo.Tracks.extracted h.right p.m).comp (shift_scroll p.t p.n p.m 0 j)).sub
    ((Duo.Tracks.extracted h.left p.n).pad _)

omit [Fintype K] [Nonempty K] in
theorem relax (s : ℝ) : Tracked l j 7 (p.relax ω s) :=
  Duo.Tracks.pre (h.right.X p.m ω) (shift_scroll _ _ _ _ _)

omit [Fintype K] [Nonempty K] in
theorem curve (u : Parts) :
    Curve ((l + 3) ^ 7 * 1) (fun s => p.relax ω s u) :=
  (h.right.X p.m ω).poly (shift_curve ..)

omit h [Nonempty K] [Fintype K] [Fintype J] in
theorem tracks_w (p : Session K J) (l : ℕ) (j : ℤ) : Tracked l j 0 p.w :=
  Duo.Tracks.pre (Engine.tracked_w ..) (shift_scroll _ _ _ _ _)

theorem bent (s : ℝ) : Tracked l j 7 (p.bent ω s) :=
  (((h.left.X p.n (fun k => ω (p.ρ k))).smul (1 - s)).add ((h.relax ω 0).smul s)).add
    ((h.duo.wave h.right (tracks_w ..) ω).smul _)

end Law
end Session

theorem Stationed.law [Freq] {ag δ : ℝ} {d : Hy Core} {P : Hy ℕ}
    {e : Family (Engine NoiseSlot)} (h : Stationed ag δ d P e) :
    ∃ l : ℕ, Ev (∀ j : ℤ, (P : ℤ) ∣ j → e.Law d l j) := by
  obtain ⟨x, _, he, h⟩ := h
  change _ = @P at he
  rw [← he]
  obtain ⟨l, hl⟩ := h.law
  exact ⟨l, (hl.and h.mem).mono fun h => h.1 _ h.2⟩

theorem law_mono {K : Type} {d : Core} {j : ℤ} {l l' : ℕ} {e : Engine K}
    (h : e.Law d l j) (le : l ≤ l') : e.Law d l' j :=
  { h with
    poly_solve := h.poly_solve.mono le
    poly_mass k := (h.poly_mass k).mono le
    poly_wave k := (h.poly_wave k).mono le }

section
variable {g f : Freq} {t : Tune} {d : Hy Core} {P : Hy ℕ}
local notation "B" => cropFreq f.N t.beta
local notation "ψ" => shift t f.N g.N
variable {e : Family (Engine (@NoiseSlot f _))} {e' : Family (Engine (@NoiseSlot g _))}
  {ρ : Family (@NoiseSlot f _ → @NoiseSlot g _)}
local notation "p" => Session.mk t d f.N g.N e e' ρ
variable {U : Hy (Parts → Parts)} {a : ℝ}

-- Pull the wave estimates back from the second endpoint; because
-- of routing, fog and total parts field agree.

theorem Fit.transfer {u : Hy Parts} {z : Hy Frame} {s : Hy ℝ}
    (hz : atFreq[g] Fit t d a (ψ s u) z)
    (hn : Next f g) (ht : t.Good) (hu : Allowed d t.δ B u) :
    Fit t d a u z := by
  have geo := hn.geometry ht
  exact ⟨Stamped.move hn.peers.symm (atFreq[g] hz.stamp)
      ((geo.and hu.stop).mono fun h => h.1.v s h.2)
      (geo.mono fun h => h.fog_eq s d u),
    Pattern.move hn.peers.symm (atFreq[g] hz.pattern)⟩

-- Change the r,H arguments in a correction by eventual equality.

theorem Correction.congr {w r r' k k' c : Hy Tensor} {δ : ℝ}
    (hc : Correction d δ w r k c) (er : Ev (r = r')) (ek : Ev (k = k')) :
    Correction d δ w r' k' c :=
  ⟨hc.hard, hc.pay.congr ((er.and ek).mono fun h => by rw [h.1, h.2])⟩

variable [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI] [LPAPI] [ExchangeAPI] [MaskTheory] [WickTheory]
variable [@Later g] [@Later f]

/-- High probability of realizing the correction on our batch.
Use the second engine's solver (and its frequency and noise), using
that routing at parameter zero makes the background change w agree.
Prices for this mixed return come from `Register.correction`. -/
theorem return_hp
    (hn : Next f g) (ht : t.Good) (hl : Stationed t.ag t.δ d P e)
    (hr : atFreq[g] Stationed t.ag t.δ d P e') (hu : Roster t d P B U)
    {l : ℕ} (tr : Ev (∀ j : ℤ, (P : ℤ) ∣ j → (p).Law l j))
    (hi : Ev (Function.Injective ρ)) :
    ∀ᶠ (ω : Family (@Dice g)) in @odds g, ∀ i : Hy Parts,
      Correction d t.δ (Parts.w f.N (U i))
        (((p).right ω 0 (U i)).r - ((p).left ω (U i)).r)
        (((p).right ω 0 (U i)).H - ((p).left ω (U i)).H)
        ((p).back ω (U i)) := by
  obtain ⟨x, _, _, hl⟩ := hl
  have left : Err.Run x t.δ e d U := ⟨hl, hu.batch⟩
  have rl := (Duo.ready left).move hn.peers
  have loops := hu.loops
  have vr := hu.moved hn ht
  have geo := hn.geometry ht
  let : Freq := g
  obtain ⟨y, _, he, hr⟩ := hr
  have right : Err.Run y t.δ e' d (fun i => ψ 0 (U i)) := ⟨hr, vr.batch⟩
  change _ = @P at he
  rw [← he] at loops tr
  have reg : Register y t.δ e' d U (p).duo (p).w :=
    ⟨hr, loops, (Duo.ready right).sub (rl.pad (PadCode.atomic ρ)), right.bass_w,
      tr.mono fun h j hj => ⟨l, (h j hj).right, (h j hj).duo, Session.Law.tracks_w ..⟩⟩
  filter_upwards [reg.correction] with ω c
  intro i
  exact Correction.moved hn.peers.symm ((c i).congr
    (hi.mono fun h => (p).readR ω h _) (hi.mono fun h => (p).readH ω h _))
    (geo.mono fun h => h.w _)

variable [Mass.FirstTheory]

/-- Viability of both segments on our batch. -/
theorem viable
    (hn : Next f g) (ht : t.Good) (hl : Stationed t.ag t.δ d P e)
    (hr : atFreq[g] Stationed t.ag t.δ d P e') (hu : Roster t d P B U)
    (hz : ∀ [UIdx], U 0 = 0) (hB : HasOrder B a) (ha : Err.Cap t.δ a)
    (hi : Ev (Function.Injective ρ)) (acc : Accord f g t.δ d P e e' ρ) :
    ∀ᶠ (ω : Family (@Dice g)) in @odds g,
      Viable t d P a U ((p).left ω 0).base ((p).bent ω) ∧
      Viable t d P a U ((p).left ω 0).base ((p).relax ω) := by
  obtain ⟨k, el⟩ := hl.law
  obtain ⟨l, er⟩ := atFreq[g] hr.law
  have tr : Ev (∀ j : ℤ, (P : ℤ) ∣ j → (p).Law (max k l) j) :=
    (el.and er).mono fun h j hj =>
      ⟨law_mono (h.1 j hj) (le_max_left ..), law_mono (h.2 j hj) (le_max_right ..)⟩
  have fund : Fund d t.δ a := by
    obtain ⟨_, _, _, hs⟩ := hl
    exact ⟨hs.bg, ⟨_, hs.angle⟩, hs.delta, ha⟩

  -- Get the two frame estimates (including the batch for relaxing the
  -- routing), leading wave alignment and return, simultaneously.
  have hB' := order_move hn.peers hB
  have vr := hu.moved hn ht
  have rr := hu.relax hn ht
  filter_upwards [
    (tendsto_gauss_inj hi).eventually (hl.fits hu hB ha),
    atFreq[g] hr.fits vr hB' ha,
    atFreq[g] hr.fits rr hB' ha,
    acc _ _ hu.batch (atFreq[g] vr.batch) hu.loops (atFreq[g] vr.loops)
      ((hn.geometry ht).mono fun h _ => (h.controls _).symm),
    return_hp (f := f) (g := g) hn ht hl hr hu tr hi]
    with ω left right soft close pay
  -- Convert alignment to crest price for the difference.
  have near (i : Hy Parts) :
      Crest True 1 (((p).right ω 0 (U i)).A - ((p).left ω (U i)).A) (-1.80) :=
    crest_move hn.peers.symm (atFreq[g] close_crest
      (hard_move hn.peers (atFreq[f] (left i).stamp.hard)) (right i).stamp.hard (close i))

  constructor
  · refine ⟨⟨_, tr.mono fun h j hj => (h j hj).bent ω⟩,
      ⟨_, .of_forall fun _ => Session.bend_curve ..⟩, ?_⟩
    intro i s hs
    have r := Fit.transfer (right i) hn ht (hu.allowed i)
    exact ⟨_, fund.mix hB (hu.allowed i) (left i).stamp r.stamp (left i).pattern r.pattern
      (near i) (pay i) (subpow.of_bound hs)⟩
  · refine ⟨⟨_, tr.mono fun h j hj => (h j hj).relax ω⟩,
      ⟨_, tr.mono fun h => (h _ (dvd_zero _)).curve ω⟩, ?_⟩
    intro i s hs
    -- Transfer, then settle endpoint baseline difference using alignment at zero.
    have r := Fit.transfer (soft (i, s)) hn ht (hu.allowed i)
    refine ⟨_, (r.stamp.congr (.of_forall rfl) ?_).adjust fund.delta ?_⟩
    · exact (leash_eq (f := f) hs).mono fun h => by rw [h]; rfl
    · refine (near 0).congr (.of_forall ?_)
      intro
      rw [hz]
      unfold Session.right
      rw [map_zero]
      rfl

end

/-- Crossing result: use the segments with the actual crop inputs.
Identify all three endpoints exactly. -/
theorem provider [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI] [LPAPI] [ExchangeAPI]
    [MaskTheory] [WickTheory] [Mass.FirstTheory] [YSpaceAPI] :
    API where
  mix := by
    intro f g C t d P e e' ρ hf hc ht hd hp hn hl hr hi acc
    let : Freq := f
    change Next f g at hn
    have hg := hn.peers.later hf
    obtain ⟨U, hu, hz, hall⟩ := obtain_roster hc ht hd hp
    obtain ⟨a, hB, ha⟩ := cut_order ht.ag ht.delta hu.cut
    filter_upwards [viable (f := f) (g := g) hn ht hl hr hu hz hB ha hi acc] with ω h
    have hδ := Err.delta ht.ag ht.delta
    refine ⟨_, _, h.1.segment hB hδ hall, h.2.segment hB hδ hall, ?_⟩
    filter_upwards [hn.geometry ht] with _ geo
    refine ⟨funext fun _ => ?_, funext fun _ => ?_, funext fun y => ?_⟩
    · unfold Session.bent
      rw [bend, sub_zero, one_smul, zero_smul, zero_mul, zero_smul, add_zero, add_zero]
      rfl
    · unfold Session.bent
      rw [bend, sub_self, one_smul, zero_smul, mul_zero, zero_smul, zero_add, add_zero]
      rfl
    · exact congrArg (fun x => x.X g.N ω) (geo.end_master e' d y)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Vacuum.Cross.provider

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Cross
