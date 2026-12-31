module

public import OAI.NumberTheory.Langlands.Digit.Geometry.Ray
import OAI.NumberTheory.Langlands.Digit.Geometry.Distance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Charging simultaneous walks in a digit geometry

A chase for a ray may use a more restrictive lattice at each duration,
hence may not be a ray itself. The squared-distance estimates here allow
charging multiple rays simultaneously against the height budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Digit.Geometry.Chase

open MeasureTheory Set

variable {X : Type} [Lattice X] (g : Geometry X) [g.Laws] {x y z : X}

lemma via_sup (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (px : g.gap x z = 0) (py : g.gap y z = 0) :
    g.gap (x ⊔ y) z = 0 := by
  have h := g.gap_triangle (g.valid_sup hx hy) (g.valid_sup hz hy) hz
  have e : g.gap (z ⊔ y) z = 0 := by rw [sup_comm, g.gap_sup hy hz, py]
  rw [e, add_zero] at h
  exact le_antisymm (h.trans ((g.gap_sup_le hx hz hy).trans_eq px)) (g.gap_nonneg (g.valid_sup hx hy) hz)

lemma via_inf (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (px : g.gap z x = 0) (py : g.gap z y = 0) :
    g.gap z (x ⊓ y) = 0 := by
  have h := g.gap_triangle hz (g.valid_inf hz hy) (g.valid_inf hx hy)
  rw [g.gap_inf hz hy, py, zero_add] at h
  exact le_antisymm (h.trans ((g.gap_inf_le hz hx hy).trans_eq px)) (g.gap_nonneg hz (g.valid_inf hx hy))

variable {g} {s t T r : ℝ} {U V : ℝ → X}

lemma cold (h : g.Window 0 t x) : g.gap x g.std = 0 := by simpa only [g.delta_zero] using h.lo

lemma window_sup (hx : g.Window 0 t x) (hy : g.Window 0 t y) : g.Window 0 t (x ⊔ y) :=
  ⟨g.valid_sup hx.valid hy.valid,
   via_sup g hx.valid hy.valid (g.valid_delta _ g.valid_std) hx.lo hy.lo,
   g.gap_zero_trans (g.valid_delta _ g.valid_std) hx.valid (g.valid_sup hx.valid hy.valid)
     hx.hi (g.gap_of_le hx.valid (g.valid_sup hx.valid hy.valid) le_sup_left)⟩

lemma window_inf (hx : g.Window 0 t x) (hy : g.Window 0 t y) : g.Window 0 t (x ⊓ y) :=
  ⟨g.valid_inf hx.valid hy.valid,
   g.gap_zero_trans (g.valid_inf hx.valid hy.valid) hx.valid (g.valid_delta _ g.valid_std)
     (g.gap_of_le (g.valid_inf hx.valid hy.valid) hx.valid inf_le_left) hx.lo,
   via_inf g hx.valid hy.valid (g.valid_delta _ g.valid_std) hx.hi hy.hi⟩

/-- Control in a window and advance under positive shifts. -/
structure Walk (g : Geometry X) (T : ℝ) (U : ℝ → X) : Prop where
  win {t : ℝ} : 0 ≤ t → t ≤ T → g.Window 0 t (U t)
  move {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T → g.gap (g.delta (t-s) (U s)) (U t) = 0

lemma Walk.inf (u : Walk g T U) (v : Walk g T V) : Walk g T (fun t => U t ⊓ V t) where
  win ht le := window_inf (u.win ht le) (v.win ht le)
  move {s t} hs le ht := by
    rw [g.delta_inf]
    have us := g.valid_delta (t-s) (u.win hs (le.trans ht)).valid
    have vs := g.valid_delta (t-s) (v.win hs (le.trans ht)).valid
    have ut := (u.win (hs.trans le) ht).valid
    have vt := (v.win (hs.trans le) ht).valid
    have w := g.valid_inf us vs
    exact via_inf g ut vt w
      (g.gap_zero_trans w us ut (g.gap_of_le w us inf_le_left) (u.move hs le ht))
      (g.gap_zero_trans w vs vt (g.gap_of_le w vs inf_le_right) (v.move hs le ht))

lemma drift (g : Geometry X) [g.Laws] (hx : g.valid x) (ht : 0 ≤ t) :
    g.gap (g.delta t x) x = 0 := by
  simpa only [g.delta_zero] using g.gap_delta_of_le hx ht

lemma walk_std : Walk g T (fun _ => g.std) where
  win ht _ := g.window_std.mono le_rfl ht
  move _ le _ := drift g g.valid_std (sub_nonneg.mpr le)

/-- Later lattices along a ray are smaller. -/
lemma antitone (u : g.Ray T r U) (hs : 0 ≤ s) (le : s ≤ t) (ht : t ≤ T) :
    g.gap (U t) (U s) = 0 := by
  have us := (u.window ⟨hs,le.trans ht⟩).valid
  have ut := (u.window ⟨hs.trans le,ht⟩).valid
  rw [g.gap_congr_right ut us (g.valid_sup ut (g.valid_delta _ g.valid_std)) (u.rank_clip hs le ht)]
  exact g.gap_of_le ut (g.valid_sup ut (g.valid_delta _ g.valid_std)) le_sup_left

lemma walk_ray (u : g.Ray T r U) : Walk g T U where
  win ht le := u.window ⟨ht,le⟩
  move {s t} hs le ht := by
    have us := (u.window ⟨hs,le.trans ht⟩).valid
    have ut := u.window ⟨hs.trans le,ht⟩
    have gs := g.valid_delta s g.valid_std
    have clip := g.valid_sup ut.valid gs
    have h : g.rank (g.delta (t-s) (U s)) (g.delta (t-s) (U t ⊔ g.delta s g.std)) = 0 := by
      rw [g.rank_delta_delta _ us clip, u.rank_clip hs le ht]
    rw [g.gap_congr_left (g.valid_delta _ us) (g.valid_delta _ clip) ut.valid h, g.delta_sup]
    refine via_sup g (g.valid_delta _ ut.valid) (g.valid_delta _ gs) ut.valid
      (drift g ut.valid (sub_nonneg.mpr le)) ?_
    apply g.gap_zero_trans (g.valid_delta _ gs) (g.valid_delta t g.valid_std) ut.valid _ ut.hi
    exact g.gap_of_le (g.valid_delta _ gs) (g.valid_delta _ g.valid_std) (by
      simpa only [sub_add_cancel] using g.delta_delta_le (t-s) s g.std)

def leg (g : Geometry X) (x y : X) : ℝ :=
  2 * ∫ h in Ioi (0 : ℝ), g.gap (g.delta h x) y

lemma leg_nonneg (hx : g.valid x) (hy : g.valid y) : 0 ≤ leg g x y :=
  mul_nonneg (by norm_num) <| integral_nonneg fun _ => g.gap_nonneg (g.valid_delta _ hx) hy

lemma dSq_legs (hx : g.valid x) (hy : g.valid y) :
    g.dSq x y = leg g x y + leg g y x := by rw [g.dSq_split hx hy, mul_add]; rfl

lemma leg_zero (hx : g.valid x) (hy : g.valid y) (h : g.gap x y = 0) : leg g x y = 0 := by
  have e : EqOn (fun h => g.gap (g.delta h x) y) (fun _ => 0) (Ioi 0) :=
    fun _ t => g.gap_zero_trans (g.valid_delta _ hx) hx hy (drift g hx (le_of_lt t)) h
  rw [leg, setIntegral_congr_fun measurableSet_Ioi e, integral_zero, mul_zero]

lemma leg_le (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) (h : g.gap x y = 0) :
    leg g x z ≤ leg g y z := by
  refine mul_le_mul_of_nonneg_left (integral_mono (g.integrableOn_gap_delta hx hz _)
    (g.integrableOn_gap_delta hy hz _) fun t => ?_) (by norm_num)
  exact g.gap_le_left (g.valid_delta t hx) (g.valid_delta t hy) hz ((g.gap_delta_delta _ hx hy).trans h)

private lemma leg_bound (hx : g.valid x) (hy : g.valid y)
    {L B R K : ℝ} (hB : 0 ≤ B) (hL : B ≤ L)
    (weak : ∀ h ∈ Icc 0 L, g.gap (g.delta h x) y ≤ (L-h)*R)
    (strong : ∀ h ∈ Icc 0 B, g.gap (g.delta h x) y ≤ (L-h)*R-K) :
    leg g x y ≤ L^2 * R - 2 * B * K := by
  let f (h : ℝ) := g.gap (g.delta h x) y
  have e : (∫ h in Ioi L, f h) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ioi
    intro h le
    refine (g.antitone_gap_delta hx hy (le_of_lt le)).trans ?_
    simpa using weak L ⟨hB.trans hL,le_rfl⟩
  have part (a b k : ℝ) (ab : a ≤ b) (h : ∀ t ∈ Icc a b, f t ≤ (L-t)*R-k) :
      (∫ t in Ioi a, f t) - (∫ t in Ioi b, f t) ≤
        ((b-a)*L - (b^2-a^2)/2)*R - (b-a)*k := by
    calc
      _ = ∫ t in a..b, f t := intervalIntegral.integral_Ioi_sub_Ioi'
        (g.integrableOn_gap_delta hx hy _) (g.integrableOn_gap_delta hx hy _)
      _ ≤ ∫ t in a..b, (L-t)*R-k := intervalIntegral.integral_mono_on ab
        ((g.continuous_gap_delta hx hy).intervalIntegrable ..)
        ((by fun_prop : Continuous _).intervalIntegrable ..) h
      _ = _ := by
        rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_sub, integral_id, intervalIntegral.integral_const,
          intervalIntegral.integral_const]
        · simp [smul_eq_mul]
        all_goals apply Continuous.intervalIntegrable; fun_prop
  have tail := part B L 0 hL fun t ht => by rw [sub_zero]; exact weak t ⟨hB.trans ht.1,ht.2⟩
  change 2 * (∫ h in Ioi 0, f h) ≤ _
  linarith only [tail, part 0 B K hB strong, e]

lemma Walk.rebate (u : Walk g T U) {L B R K : ℝ} (hB : 0 ≤ B) (hL : B ≤ L) (hT : L ≤ T)
    (weak : ∀ t ∈ Icc 0 L, g.cost (U t) ≤ t * R)
    (strong : ∀ t ∈ Icc B L, g.cost (U t) ≤ t * R - K) :
    g.dSq g.std (U L) ≤ L^2 * R - 2 * (L-B) * K := by
  have endpt := u.win (hB.trans hL) hT
  have h (t) (ht : t ∈ Icc 0 L) :
      g.gap (g.delta t g.std) (U L) ≤ g.cost (U (L-t)) := by
    have pos := sub_nonneg.mpr ht.2
    have le := sub_le_self L ht.1
    have s := u.win pos (le.trans hT)
    have m := u.move pos le hT
    rw [sub_sub_cancel] at m
    apply (g.gap_le_right (g.valid_delta t g.valid_std) (g.valid_delta t s.valid) endpt.valid m).trans_eq
    rw [g.gap_delta_delta t g.valid_std s.valid, cost, cold s, sub_zero]
  rw [dSq_legs g.valid_std endpt.valid, leg_zero endpt.valid g.valid_std (cold endpt), add_zero]
  refine leg_bound g.valid_std endpt.valid (by linarith) (by linarith)
    (fun t ht => (h t ht).trans (weak _ ⟨sub_nonneg.mpr ht.2, sub_le_self L ht.1⟩)) ?_
  rintro t ⟨t0,t1⟩
  exact (h t ⟨t0, by linarith⟩).trans (strong _ ⟨by linarith,sub_le_self L t0⟩)

lemma pursue (u : g.Ray T r U) (hs : 0 ≤ s) (le : s ≤ t) (ht : t ≤ T)
    (hx : g.valid x) (incl : g.gap x (U s) = 0) :
    g.dSq x (U t) ≤ (t-s)^2 * r + g.dSq g.std x := by
  have ss := u.window ⟨hs,le.trans ht⟩
  have tt := u.window ⟨hs.trans le,ht⟩
  rw [dSq_legs hx tt.valid, dSq_legs g.valid_std hx]
  apply add_le_add
  · refine (leg_le hx ss.valid tt.valid incl).trans ?_
    have h (v) (hv : v ∈ Icc 0 (t-s)) : g.gap (g.delta v (U s)) (U t) ≤ (t-s-v)*r := by
      have va : s ≤ s+v := le_add_of_nonneg_right hv.1
      have vb : s+v ≤ t := by linarith [hv.2]
      have m := (walk_ray u).move hs va (vb.trans ht)
      rw [add_sub_cancel_left] at m
      have vv : s+v ∈ Icc 0 T := ⟨hs.trans va,vb.trans ht⟩
      apply (g.gap_le_left (g.valid_delta v ss.valid) (u.window vv).valid tt.valid m).trans
      rw [g.gap_eq_cost_sub tt.valid (u.window vv).valid (antitone u vv.1 vb ht),
          u.cost ⟨hs.trans le,ht⟩, u.cost vv]
      exact le_of_eq (by ring)
    simpa using leg_bound ss.valid tt.valid (K := 0) (sub_nonneg.mpr le) le_rfl h (by simpa using h)
  · exact (leg_le tt.valid g.valid_std hx (cold tt)).trans
      (le_add_of_nonneg_right (leg_nonneg hx g.valid_std))

end OAI.NumberTheory.Langlands.Digit.Geometry.Chase
