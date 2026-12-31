module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Height for the opening

Filter the rotational profile from layer peaks at the screen height scale,
after lowering a little. For `approx`, subtract a constant at the
filter center and use the bound at order zero with Lipschitzness,
to see the height fits. For `rate`, no such subtraction needed:
even after paying the filter cost once (taking a derivative),
the factor with price `T.sVal` means we are still paying a positive
price (i.e., the result is still small).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Beacon

set_option autoImplicit false

noncomputable section

open Ultra ZoomCalc

variable [Grain] [Peaks] [Peaks.OK]

private theorem lip : ∃ C, LipschitzWith C Peaks.peakR := by
  have go (m : Mount) (h : m.OK) : ∃ C, LipschitzWith C (fun z => m.r |z|) := by
    obtain ⟨c, hc⟩ := h.lips
    refine ⟨Real.toNNReal c, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Real.dist_eq]
    exact (hc ..).trans <| mul_le_mul (Real.le_coe_toNNReal c)
      (abs_abs_sub_abs_le_abs_sub ..) (abs_nonneg _) (by positivity)
  obtain ⟨_, hm⟩ := go _ Peaks.OK.mid
  obtain ⟨_, hw⟩ := go _ Peaks.OK.wall
  exact ⟨_, (hm.max hw).max_const _⟩

private theorem bounds (z : ℝ) : Peaks.peakR z ∈ Set.Icc 0.116 0.24 := by
  have h : Grain.ep ≤ 1/1000 := by
    have t := Grain.tiny
    exact (mul_le_mul (Real.sqrt_le_one.mpr (t.trans (by norm_num))) t
      Grain.pos.le zero_le_one).trans (by norm_num)
  refine ⟨le_max_of_le_right ?_, max_le (max_le (Peaks.OK.mid.upper _) (Peaks.OK.wall.upper _)) ?_⟩
  · linarith [Grain.ep_pos]
  · linarith

variable [Request] [Design] [Block]

private def input : Hy (V 3 → ℝ) :=
  fun n => (Peaks.peakR (n 2) - 6 * stepR (s 270)) * stepR T.sVal

private def widths : Hy (V 3) := fun _ => stepR (s 271)

private def raw : Hy (V 3 → ℝ) := filterRaw 0 widths input

private def zoom : KV 3 → K := shadowZ _ _ raw

private theorem continuous [UIdx] : Continuous input :=
  (((lip.choose_spec.continuous).comp (continuous_apply _)).sub continuous_const).mul continuous_const

omit [Grain] [Peaks] [Peaks.OK] in
private theorem small : Ev (stepR (s 270) ≤ 1/1000) := by
  have hx : 1000 * stepR (s 270) ≲[thin] stepR (s 270) :=
    thin.of_bound (.const_mul 1000 .rfl)
  exact (thin_lt hx (show (0 : ℝ) < s 270 from Nat.cast_pos.mpr (s_pos (by decide)))).mono
    fun h => by rw [stepR_zero] at h; linarith [le_abs_self (1000 * stepR (s 270))]

variable [FilterTheory]

private theorem rate [TransferTheory] :
    RateZ raw (Set.univ : Set (KV 3)) T.sVal (s 271) := by
  refine boxRateZ_const_iff.mp (filterRaw_boxRate (.const _) (.of_forall fun _ => stepR_pos _)
    (.of_forall continuous) (fun _ => .rfl) ?_)
  have h : Ev (∀ z, ‖input z‖ ≤ stepR T.sVal) :=
    small.mono fun k z => by
      rw [input, Real.norm_eq_abs, abs_mul, abs_of_pos (stepR_pos _)]
      obtain ⟨l, u⟩ := bounds (z 2)
      apply mul_le_of_le_one_left (stepR_pos _).le
      rw [abs_le]; constructor <;> linarith [stepR_pos (s 270)]
  intro _ _ _ _ u _
  apply thin.of_bound
  exact .of_abs_le (h.mono fun h => by rw [abs_norm, abs_of_pos (stepR_pos _)]; exact h _)

private theorem approx :
    Ev (∀ n, Peaks.peakR (n 2) - raw n / stepR T.sVal ∈
      Set.Icc (5 * stepR (s 270)) (7 * stepR (s 270))) := by
  obtain ⟨L, hL⟩ := lip
  obtain ⟨C, _, hC⟩ := filterRaw_bound (ι := Fin 3) (S := ℝ) 0
  have hx : (C * L) * stepR (s 271) ≲[thin] stepR (s 271) :=
    thin.of_bound (.const_mul _ .rfl)
  have ht : (s 270 : ℝ) < (s 271 : ℝ) :=
    Nat.cast_lt.mpr ((Slot.lt_step _).trans_le
      (s_step (by decide) (by decide) (by decide)))
  refine (thin_lt hx ht).mono ?_
  intro _ h n
  let a := input n
  let g := fun z => input z - a
  have hg : Continuous g := continuous.sub continuous_const
  have k u (hu : ‖u‖ ≤ 1) :
      ‖g (n + widths * u)‖ ≤ (L * stepR (s 271)) * stepR T.sVal := by
    dsimp [g, a, input]
    rw [← sub_mul, sub_sub_sub_cancel_right, abs_mul,
      abs_of_pos (stepR_pos _)]
    apply mul_le_mul_of_nonneg_right _ (stepR_pos _).le
    rw [← Real.dist_eq]
    apply (hL.dist_le_mul ..).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    rw [Real.dist_eq, add_sub_cancel_left, widths, abs_mul, abs_of_pos (stepR_pos _)]
    exact mul_le_of_le_one_right (stepR_pos _).le (by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm u 2).trans hu)

  have t : |filterRaw 0 widths g n| ≤ stepR (s 270) * stepR T.sVal := by
    have b := hC 0 (σ:=widths) (fun _ => stepR_pos _) hg k 0
    simp [iteratedFDeriv_zero_apply] at b
    apply b.trans
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.le) (stepR_pos _).le
  unfold raw
  rw [show input = fun z => g z + a from funext fun _ => (sub_add_cancel ..).symm,
    filterRaw_add _ _ hg continuous_const, filterRaw_const]
  obtain ⟨lo, hi⟩ := abs_le.mp t
  dsimp [a, input]
  exact ⟨le_sub_comm.mp ((div_le_iff₀ (stepR_pos _)).mpr (by linarith)),
    sub_le_comm.mp ((le_div_iff₀ (stepR_pos _)).mpr (by linarith))⟩

private theorem even [UIdx] (n) : raw (-n) = raw n := by
  apply filterRaw_covariant _ (LinearEquiv.neg ℝ) .id _ continuous continuous
  · intro u _
    change input (-n + widths * -u) = input (n + widths * u)
    rw [mul_neg, ← neg_add]
    simp only [input, Peaks.peakR, Pi.neg_apply, abs_neg]
  · intro u
    simp

private theorem axis [UIdx] (n m : V 3) (h : m 2 = n 2) : raw m = raw n := by
  apply filterRaw_covariant _ (.refl ..) .id (fun _ => rfl) continuous continuous
  intro u _
  change input (m + widths * u) = input (n + widths * u)
  simp only [input, Pi.add_apply, h]

variable [TransferTheory]

private theorem models : Models zoom raw := rate.tame.models_shadowZ

private theorem fits (n : KV 3) :
    Peaks.peakK (n 2) - zoom n / T.sZ ∈ Set.Icc (5 * mon (s 270)) (7 * mon (s 270)) := by
  have k := Reads.rep n
  have p : Reads (Peaks.peakK (n 2)) (Peaks.peakR (_)) :=
    (((Peaks.OK.mid.models (Set.mem_univ _) (k 2).abs).max
      (Peaks.OK.wall.models (Set.mem_univ _) (k 2).abs)).max (.real _))
  have d := p.sub ((models (Set.mem_univ _) k).div (.mon _) (mon_pos T.sVal).ne')
  exact ⟨Reads.le (.mul (.ofNat _) (.mon _)) d (approx.mono fun h => (h _).1),
    d.le (.mul (.ofNat _) (.mon _)) (approx.mono fun h => (h _).2)⟩

omit [Grain] [Peaks] [Peaks.OK] [TransferTheory] [FilterTheory] in
private theorem gap : (s 271 : ℝ) < T.sVal := by
  have h := s_step (p := 300) (q := 400) (by decide) (by decide) (by decide)
  have e : (s 271 : ℝ) < s 300 :=
    Nat.cast_lt.mpr ((Slot.lt_step _).trans_le
      (s_step (by decide) (by decide) (by decide)))
  have hx : 2 ≤ s 300 := by
    have a : 0 < s 271 := s_pos (by decide)
    have := Nat.cast_lt.mp e
    omega
  have g (x : ℕ) (hx : 2 ≤ x) : 2 * x < Slot.step x := by
    refine lt_of_le_of_lt ?_ (Slot.pow_step x)
    calc
      _ ≤ x*x := by gcongr
      _ = x^2 := by rw [pow_two]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hx)
  have t : 2 * (s 300 : ℝ) < s 400 := by exact_mod_cast (g _ hx).trans_le h
  unfold T.sVal T.hVal T.εVal
  linarith

variable [ArcTheory]

private theorem crown : Harbor.CrownHeight raw zoom := by
  have ph (n) : Price T.sVal (zoom n) := rate.price_shadowZ (Set.mem_univ _)
  have hh (n) : Hol zoom (disc (s 271) n) := (rate.mono (Set.subset_univ _)).hol_shadowZ
  have reads (n : KV 3) : Reads n (fun j => rep (n j)) := fun j => .rep _
  have z : 0 ≤ (s 271 : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, fun n _ => ph n, ?_, ?_, models.mono (Set.subset_univ _),
    rate.tame.mono (Set.subset_univ _), ?_⟩

  · intro n _ z
    exact (models (Set.mem_univ _) (reads _)).eq (models (Set.mem_univ _) (reads _))
      (.of_forall (axis _ _ rfl))
  · intro n _
    exact (models (Set.mem_univ _) (reads n).neg).eq (models (Set.mem_univ _) (reads _))
      (.of_forall (even _))
  · intro n _
    have sci (m : ℕ) (b : Bool) (e : ℕ) : Reads (OfScientific.ofScientific m b e : K)
        (OfScientific.ofScientific m b e) := by
      have e : K.real (OfScientific.ofScientific m b e) = OfScientific.ofScientific m b e := by
        erw [NNRatCast.toOfScientific_def, map_nnratCast]
        rfl
      rw [← e]
      exact Reads.real _
    have l : Reads (0.06 : K) 0.06 := sci ..
    have u : Reads (0.24 : K) 0.24 := sci ..
    have p := (models (Set.mem_univ _) (reads n)).div (.mon _) (mon_pos T.sVal).ne'
    have ev : Ev (∀ n, raw n / stepR T.sVal ∈ Set.Icc 0.06 (0.24 - 2 * stepR (s 270))) :=
      (approx.and small).mono fun h n => by
        obtain ⟨⟨_, _⟩, _⟩ := And.intro (h.1 n) h.2
        obtain ⟨_, _⟩ := bounds (n 2)
        constructor <;> linarith [stepR_pos (s 270)]
    exact ⟨(le_div_iff₀ (mon_pos _)).mp (l.le p (ev.mono fun h => (h _).1)),
      (div_le_iff₀ (mon_pos _)).mp (p.le (u.sub (.mul (.ofNat _) (.mon _)))
        (ev.mono fun h => (h _).2))⟩
  · exact ⟨z, ⟨_, models.mono (Set.subset_univ _)⟩, fun n _ => hh n,
      fun n _ => (ph n).high (z.trans_lt gap), fun n _ v hv =>
        ((hh n).price_difZ_disc (fun y _ => ph y) mem_disc_self hv).high
          (by rw [add_zero]; exact sub_pos.mpr gap)⟩

  · exact .of_forall fun n _ =>
      ⟨(filterRaw_contDiff _ (fun _ => stepR_pos _) continuous).contDiffAt,
        fun _ => axis _ _ rfl, even _⟩

variable [Forecast]

@[instance_reducible] public noncomputable def lamp : Beacon where
  heightR := raw
  height := zoom
  good := crown

attribute [local instance] lamp

public theorem lit : Top where
  fits := fits

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Beacon.lamp
  SmoothBranching.ADS.Ext.Relay.Beacon.lit

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Beacon
