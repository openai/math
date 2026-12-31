module
public import OAI.Analysis.Volterra.Picard

/-! # Continuation and maximal solutions

We truncate the nonlinearity outside a ball. With a suitable choice of radius,
we get the following alternative: either there is a solution up to the final time,
or a solution up to a time where it is large in norm (the threshold is arbitrary).
This gives continuation by a priori bounds. We also prove some general lemmas for
comparing maximal solutions, including restart under semigroup hypotheses. We end with
an integral formula API, and short-time existence under quadratic estimates.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section
noncomputable section

open scoped NormEstimates.FastNormed
open Set _root_.MeasureTheory Filter Topology

namespace Volterra

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
variable {a b t B C L M p ε : ℝ}
variable {N : ℝ → X → Y} {u v w : ℝ → X}

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] {K : ℝ → ℝ → Y →L[ℝ] X}

/-! ## Exit alternative -/

section Exit

variable [CompleteSpace X]

private theorem KernelOn.exists_clip (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hv : Traj a b v) (hB : 0 ≤ B) :
    NonlinOn a b (fun t x => N t (clip B x)) ∧
    ∃ u, Solves a b K (fun t x => N t (clip B x)) v u := by
  obtain ⟨L, hL⟩ := hN B hB
  have hL0 := hL.nonneg
  have hn (R) : NonlinBall a b R (L * 2) (fun t x => N t (clip B x)) := by
    refine ⟨by positivity, fun _ => hL.meas _, ?_, fun _ ht _ _ _ _ => hL.lip_clip hB ht _ _⟩
    simp only [clip_eq (by simpa using hB : ‖(0 : X)‖ ≤ B)]
    exact hL.zero.weaken (by linarith)
  refine ⟨fun R _ => ⟨_, hn R⟩, ?_⟩
  obtain ⟨C, hC⟩ := hv.bdd
  let R := C + cost M p (b - a) * (L * B + L)
  obtain ⟨u, hu, -⟩ := hK.exists_ball (hn (max R 0)) hv (le_max_right ..)
    (fun u _ => (hC.add (hK.bound_duhamel (hL.bound_comp
      (show Bound a b B (fun t => clip B (u t)) from fun _ _ => clip_le hB _)))).weaken
      (le_max_left ..))
  exact ⟨u, hu⟩

/-- Exit alternative, for any threshold `B`. -/
theorem KernelOn.exists_or_exit (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hv : Traj a b v) (B : ℝ) :
    (∃ u, Solves a b K N v u) ∨
    ∃ t ∈ Ico a b, ∃ u, Solves a t K N v u ∧ B < ‖u t‖ := by
  obtain ⟨C, hC0, hC⟩ := hv.bdd_nonneg
  let D := max 0 (B + C + 1)
  have hD : B + C < D := (lt_add_one _).trans_le (le_max_right ..)
  obtain ⟨hn, u, hu⟩ := hK.exists_clip hN hv (add_nonneg hC0 (show 0 ≤ D from le_max_left ..))
  -- First crossing for g: continuous even if v has a jump at a.
  let g (t : ℝ) := ‖u t - v t‖
  have hc : ContinuousOn g (Icc a b) := (hu.continuousOn_sub hK hn).norm
  have sol (t : ℝ) (ht : t ≤ b) (hs : ∀ s ∈ Ioo a t, g s < D) : Solves a t K N v u := by
    apply (hu.mono ht).congr_nonlin
    intro s hst
    apply congrArg _ (clip_eq _)
    rw [add_comm]
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (hs s hst).le (hC ⟨hst.1.le, hst.2.le.trans ht⟩))
  by_cases h : ∀ s ∈ Ioo a b, g s < D
  · exact Or.inl ⟨u, sol _ le_rfl h⟩
  push Not at h
  obtain ⟨r, hr, hgr⟩ := h
  let S := {t | t ∈ Icc a b ∧ D ≤ g t}
  have hrS : r ∈ S := ⟨Ioo_subset_Icc_self hr, hgr⟩
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hc) (fun _ ht => ht.1)
  obtain ⟨t, ⟨ht, hgt⟩, hmin⟩ := hS.exists_isLeast ⟨r, hrS⟩
  refine Or.inr ⟨t, ⟨ht.1, (hmin hrS).trans_lt hr.2⟩, u, sol t ht.2 ?_, ?_⟩
  · intro s hs
    exact lt_of_not_ge fun hgs => hs.2.not_ge (hmin ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, hgs⟩)
  · have : B + C < ‖u t‖ + C :=
      hD.trans_le <| hgt.trans <| (norm_sub_le ..).trans (add_le_add le_rfl (hC ht))
    exact lt_of_add_lt_add_right this

/-- Global existence with an a priori estimate. -/
theorem KernelOn.exists_of_prior (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hv : Traj a b v)
    (h : ∃ B, ∀ t ∈ Ico a b, ∀ u, Solves a t K N v u → ‖u t‖ ≤ B) :
    ∃ u, Solves a b K N v u := by
  obtain ⟨B, hB⟩ := h
  refine (hK.exists_or_exit hN hv B).resolve_right ?_
  rintro ⟨t, ht, u, hu, h⟩
  exact h.not_ge (hB t ht u hu)

/-- Upgrade a bounded path to a solution by uniqueness against solutions. -/
theorem KernelOn.upgrade (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hv : Traj a b v) (hu : ∃ B, Bound a b B u)
    (h : ∀ t, t ≤ b → ∀ w, Solves a t K N v w → EqOn u w (Icc a t)) :
    Solves a b K N v u := by
  obtain ⟨B, hu⟩ := hu
  obtain ⟨w, hw⟩ := hK.exists_of_prior hN hv ⟨B, fun t ht w hw =>
    (congrArg norm (h t ht.2.le w hw ⟨ht.1, le_rfl⟩).symm).trans_le (hu (Ico_subset_Icc_self ht))⟩
  exact hw.congr (h b le_rfl w hw)

/-- Global existence given linear growth along solutions. -/
theorem KernelOn.exists_growth_along (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hv : Traj a b v)
    (hC : 0 ≤ C)
    (h : ∀ t ∈ Ico a b, ∀ u, Solves a t K N v u → ‖N t (u t)‖ ≤ C * (1 + ‖u t‖)) :
    ∃ u, Solves a b K N v u := by
  obtain ⟨B, hB⟩ := hv.bdd
  refine hK.exists_of_prior hN hv ⟨_, fun t ht u hu => gronwall_growth
    (J := fun r s => K r s (N s (u s))) (mul_nonneg hK.nonneg hC) hK.order hu.bdd
    (hB.mono le_rfl ht.2.le) (fun _ hr => hu.eqn hr) ?_ (Ico_subset_Icc_self ht)⟩
  intro r hr s hs
  have hst := hs.2.trans_le hr.2
  exact (hK.le hs.1.le hs.2 (hr.2.trans ht.2.le)
    (h s ⟨hs.1.le, hst.trans ht.2⟩ u (hu.mono hst.le))).trans_eq (by ring)

/-- Global existence under linear growth. -/
theorem KernelOn.exists_of_growth (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hv : Traj a b v)
    (h : ∃ C, ∀ t ∈ Icc a b, ∀ x, ‖N t x‖ ≤ C * (1 + ‖x‖)) :
    ∃ u, Solves a b K N v u := by
  obtain ⟨C, hC⟩ := h
  exact hK.exists_growth_along hN hv (le_max_right C _) fun t ht u _ =>
    (hC t (Ico_subset_Icc_self ht) _).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

theorem KernelOn.extend (hK : KernelOn a b M p K)
    (hN : NonlinOn a b N) (hv : Traj a b v)
    (ht : t < b) (hu : Solves a t K N v u) :
    ∃ r ∈ Ioc t b, ∃ w, Solves a r K N v w := by
  obtain ⟨B, hB⟩ := hu.bdd
  rcases hK.exists_or_exit hN hv B with hb | ⟨r, hr, w, hw, he⟩
  · exact ⟨b, ⟨ht, le_rfl⟩, hb⟩
  refine ⟨r, ⟨lt_of_not_ge ?_, hr.2.le⟩, w, hw⟩
  intro hrt
  rw [hw.unique (hK.mono le_rfl hr.2.le) (hN.mono le_rfl hr.2.le)
    (hu.mono hrt) ⟨hr.1, le_rfl⟩] at he
  exact he.not_ge (hB ⟨hr.1, hrt⟩)

end Exit

/-! ## Maximal solution -/

/-- Hypotheses on all finite intervals with a fixed initial time. -/
structure Local (a : ℝ) (K : ℝ → ℝ → Y →L[ℝ] X) (N : ℝ → X → Y) (v : ℝ → X) : Prop where
  kernel (b : ℝ) : ∃ M p, KernelOn a b M p K
  nonlin (b : ℝ) : NonlinOn a b N
  traj (b : ℝ) : Traj a b v

theorem solves_self (a : ℝ) (K : ℝ → ℝ → Y →L[ℝ] X) (N : ℝ → X → Y) (v : ℝ → X) :
    Solves a a K N v (fun _ => v a) := by
  refine ⟨traj_const _, fun t ht => ?_⟩
  obtain rfl := le_antisymm ht.1 ht.2
  simp [pic]

theorem start_le_lifespan : a ≤ life a K N v := by
  unfold life
  apply le_sSup
  exact ⟨a, rfl, le_rfl, _, solves_self ..⟩

theorem Solves.le_lifespan (hu : Solves a b K N v u) : b ≤ life a K N v := by
  rcases le_total b a with h | h
  · exact (EReal.coe_le_coe h).trans start_le_lifespan
  · unfold life
    apply le_sSup
    exact ⟨b, rfl, h, u, hu⟩

theorem exists_of_lt_lifespan (h : b < life a K N v) : ∃ u, Solves a b K N v u := by
  obtain ⟨_, ⟨t, rfl, _, u, hu⟩, ht⟩ := lt_sSup_iff.mp h
  exact ⟨u, hu.mono (EReal.coe_lt_coe_iff.mp ht).le⟩

theorem Solves.eq_solution (hu : Solves a b K N v u)
    (hK : KernelOn a b M p K) (hN : NonlinOn a b N) :
    EqOn u (sol a K N v) (Icc a b) := by
  intro t ht
  have hex : ∃ w, Solves a t K N v w := ⟨u, hu.mono ht.2⟩
  rw [sol, dite_eq_left hex]
  exact (hu.mono ht.2).unique (hK.mono le_rfl ht.2) (hN.mono le_rfl ht.2)
    hex.choose_spec ⟨ht.1, le_rfl⟩

namespace Local

variable (h : Local a K N v)
include h

theorem eq_solution (hu : Solves a b K N v u) :
    EqOn u (sol a K N v) (Icc a b) := by
  obtain ⟨_, _, hK⟩ := h.kernel b
  exact hu.eq_solution hK (h.nonlin b)

theorem solves (hb : b < life a K N v) : Solves a b K N v (sol a K N v) := by
  obtain ⟨u, hu⟩ := exists_of_lt_lifespan hb
  exact hu.congr (h.eq_solution hu).symm

theorem initial : sol a K N v a = v a :=
  (h.eq_solution (solves_self ..) ⟨le_rfl, le_rfl⟩).symm

variable [CompleteSpace X]

theorem lt_lifespan (hu : Solves a b K N v u) : b < life a K N v := by
  obtain ⟨c, hc⟩ := exists_gt b
  obtain ⟨_, _, hK⟩ := h.kernel c
  obtain ⟨r, hr, w, hw⟩ := hK.extend (h.nonlin c) (h.traj c) hc hu
  exact (EReal.coe_lt_coe_iff.mpr hr.1).trans_le hw.le_lifespan

theorem maximal (hu : Solves a b K N v u) :
    b < life a K N v ∧ EqOn u (sol a K N v) (Icc a b) :=
  ⟨h.lt_lifespan hu, h.eq_solution hu⟩

theorem start_lt_lifespan : a < life a K N v := h.lt_lifespan (solves_self ..)

theorem continue_of_bound (B : ℝ)
    (hB : ∀ t ∈ Ico a b, t < life a K N v → ‖sol a K N v t‖ ≤ B) :
    b < life a K N v := by
  obtain ⟨_, _, hK⟩ := h.kernel b
  rcases hK.exists_or_exit (h.nonlin b) (h.traj b) B with ⟨u, hu⟩ | ⟨t, ht, u, hu, he⟩
  · exact h.lt_lifespan hu
  · rw [h.eq_solution hu ⟨ht.1, le_rfl⟩] at he
    exact (he.not_ge (hB t ht (h.lt_lifespan hu))).elim

end Local

/-! ## Comparing equations -/

section

/-- Pulling a continuous linear map through an interval integral, allowing
the integrands to agree only in the interior. -/
theorem map_integral [CompleteSpace X] [CompleteSpace Y]
    (hab : a ≤ b) (F : X →L[ℝ] Y) {g : ℝ → Y}
    (hi : IntervalIntegrable u volume a b)
    (he : ∀ s ∈ Ioo a b, F (u s) = g s) :
    F (∫ s in a..b, u s) = ∫ s in a..b, g s :=
  (F.intervalIntegral_comp_comm hi).symm.trans (integral_congr_Ioo hab fun {s} => he s)

theorem Bound.map (h : Bound a b B u) (F : X →L[ℝ] Y) :
    Bound a b (‖F‖ * B) (fun t => F (u t)) :=
  fun _ ht => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h ht) (norm_nonneg _))

theorem Traj.map (h : Traj a b u) (F : X →L[ℝ] Y) :
    Traj a b (fun t => F (u t)) := by
  obtain ⟨_, hB⟩ := h.bdd
  exact ⟨F.continuous.comp_continuousOn h.cont, _, hB.map F⟩

variable [CompleteSpace X]

section Map

variable {X' Y' : Type} [NormedAddCommGroup X'] [NormedAddCommGroup Y']
  [NormedSpace ℝ X'] [NormedSpace ℝ Y'] [CompleteSpace X']
  {K' : ℝ → ℝ → Y' →L[ℝ] X'} {N' : ℝ → X' → Y'} {v' : ℝ → X'}

theorem Solves.map (hu : Solves a b K N v u)
    (hK : KernelOn a b M p K) (hN : NonlinOn a b N) (F : X →L[ℝ] X')
    (hv : ∀ t ∈ Icc a b, F (v t) = v' t)
    (he : ∀ t ∈ Icc a b, ∀ s ∈ Ioo a t,
      F (K t s (N s (u s))) = K' t s (N' s (F (u s)))) :
    Solves a b K' N' v' (fun t => F (u t)) := by
  refine ⟨hu.toTraj.map F, ?_⟩
  intro t ht
  change F (u t) = _
  rw [hu.eqn ht, pic, map_add, hv t ht, pic]
  exact congrArg (v' t + ·)
    (map_integral ht.1 F (hK.integrable_nonlin hN hu.toTraj ht) (he t ht))

theorem Local.compare (h : Local a K N v) (h' : Local a K' N' v')
    (F : X →L[ℝ] X')
    (hv : ∀ t, a ≤ t → F (v t) = v' t)
    (he : ∀ t s, a < s → s < t → ∀ x, F (K t s (N s x)) = K' t s (N' s (F x))) :
    life a K N v ≤ life a K' N' v' ∧
    ∀ t, a ≤ t → t < life a K N v → F (sol a K N v t) = sol a K' N' v' t := by
  have map (t : ℝ) (ht : t < life a K N v) :
      Solves a t K' N' v' (fun s => F (sol a K N v s)) := by
    obtain ⟨_, _, hK⟩ := h.kernel t
    exact (h.solves ht).map hK (h.nonlin _) F (fun _ hrs => hv _ hrs.1)
      (fun _ _ _ hs => he _ _ hs.1 hs.2 _)
  constructor
  · by_contra! hlt
    obtain ⟨t, ht', ht⟩ := EReal.exists_between_coe_real hlt
    exact ht'.not_ge (map t ht).le_lifespan
  · exact fun t hat ht => h'.eq_solution (map t ht) ⟨hat, le_rfl⟩

end Map

section Restart

/-- Semigroup-style assumptions to restart at `s`, with a new nonlinearity
`N'` agreeing with the time shift of `N` up to horizon `t`. -/
structure CanRestart (s t : ℝ) (K : ℝ → ℝ → Y →L[ℝ] X) (v : ℝ → X)
    (N N' : ℝ → X → Y) (S : ℝ → X →L[ℝ] X) : Prop where
  free (r) (hr : 0 ≤ r) : S r (v s) = v (s + r)
  kernel (r q) (hr : 0 ≤ r) (hq : q < s) (y) :
    S r (K s q y) = K (s + r) q y
  shift (r q) (hq : q < r) : K (s + r) (s + q) = K r q
  nonlin (r) (hr : r ∈ Ioo 0 t) : N (s + r) = N' r

variable {s : ℝ} {N' : ℝ → X → Y} {S : ℝ → X →L[ℝ] X}

omit [CompleteSpace X] in
private theorem CanRestart.pic_tail (hR : CanRestart s t K v N N' S)
    {r} (hr : r ∈ Icc 0 t) :
    S r (u s) + duhamel s K (fun q => N q (u q)) (s + r) =
      pic 0 K N' (fun q => S q (u s)) (fun q => u (s + q)) r := by
  refine congrArg (S r (u s) + ·) ?_
  calc
    _ = ∫ q in 0..r, K (s + r) (s + q) (N (s + q) (u (s + q))) := by
      rw [intervalIntegral.integral_comp_add_left
        (fun q => K (s + r) q (N q (u q))) s, add_zero]
      rfl
    _ = _ := integral_congr_Ioo hr.1 fun q hq => by
      simp only [hR.shift r q hq.2, hR.nonlin q ⟨hq.1, hq.2.trans_le hr.2⟩]

/-- Split a Picard iterate, given just integrability and the equation at `s`. -/
theorem CanRestart.pic_split (hR : CanRestart s t K v N N' S)
    (hs : a ≤ s) {r} (hr : r ∈ Icc 0 t)
    (eqn : u s = pic a K N v u s)
    (hi : IntervalIntegrable (fun q => K s q (N q (u q))) volume a s)
    (hi' : IntervalIntegrable (fun q => K (s + r) q (N q (u q))) volume a (s + r)) :
    pic a K N v u (s + r) =
      pic 0 K N' (fun q => S q (u s)) (fun q => u (s + q)) r := by
  have head : S r (u s) = v (s + r) + ∫ q in a..s, K (s + r) q (N q (u q)) := by
    rw [eqn, pic, map_add, hR.free r hr.1]
    exact congrArg (v (s + r) + ·) (map_integral hs (S r) hi
      (fun q hq => hR.kernel r q hr.1 hq.2 _))
  rw [pic, duhamel_split hi' hs (le_add_of_nonneg_right hr.1), ← add_assoc, ← head]
  exact hR.pic_tail hr

theorem Solves.restart (hu : Solves a (s + t) K N v u)
    (hK : KernelOn a (s + t) M p K) (hN : NonlinOn a (s + t) N)
    (hs : a ≤ s) (hR : CanRestart s t K v N N' S) :
    Solves 0 t K N' (fun r => S r (u s)) (fun r => u (s + r)) := by
  have hmem (r) (hr : r ∈ Icc 0 t) : s + r ∈ Icc a (s + t) :=
    ⟨hs.trans (le_add_of_nonneg_right hr.1), add_le_add le_rfl hr.2⟩
  constructor
  · obtain ⟨_, hB⟩ := hu.bdd
    refine ⟨hu.cont.comp (continuousOn_const.add continuousOn_id) ?_, _,
      fun r hr => hB (hmem r hr)⟩
    exact fun r hr => ⟨hs.trans_lt (lt_add_of_pos_right s hr.1), add_le_add le_rfl hr.2⟩
  intro r hr
  have hs' : s ∈ Icc a (s + t) := ⟨hs, le_add_of_nonneg_right (hr.1.trans hr.2)⟩
  exact (hu.eqn (hmem r hr)).trans (hR.pic_split hs hr (hu.eqn hs')
    (hK.integrable_nonlin hN hu.toTraj hs') (hK.integrable_nonlin hN hu.toTraj (hmem r hr)))

theorem Solves.evolve (hu : Solves a (s + t) K N v u)
    (hK : KernelOn a (s + t) M p K) (hN : NonlinOn a (s + t) N)
    (hs : a ≤ s) (hR : CanRestart s t K v N N' S) {r} (hr : r ∈ Icc 0 t) :
    u (s + r) = S r (u s) + ∫ q in s..s + r, K (s + r) q (N q (u q)) :=
  ((hu.restart hK hN hs hR).eqn hr).trans (hR.pic_tail hr).symm

/-- Lifespan and solution compatibility when restarting at `s`. -/
theorem Local.restart (h : Local a K N v)
    (h' : Local 0 K N' (fun r => S r (sol a K N v s)))
    (hs : a ≤ s) (hs' : s < life a K N v)
    (hR : CanRestart s t K v N N' S) :
    let v' := fun r => S r (sol a K N v s)
    (↑(s + t : ℝ) < life a K N v ↔ t < life 0 K N' v') ∧
    (0 ≤ t → ↑(s + t : ℝ) < life a K N v →
      sol a K N v (s + t) = sol 0 K N' v' t) := by
  intro v'
  have restarted (r) (hr : r ≤ t) (hlt : ↑(s + r : ℝ) < life a K N v) :
      Solves 0 r K N' v' (fun q => sol a K N v (s + q)) := by
    obtain ⟨_, _, hK⟩ := h.kernel (s + r)
    exact (h.solves hlt).restart hK (h.nonlin _) hs
      { free := hR.free
        kernel := hR.kernel
        shift := hR.shift
        nonlin := fun _ hq => hR.nonlin _ ⟨hq.1, hq.2.trans_le hr⟩ }
  refine ⟨⟨fun hlt => h'.lt_lifespan (restarted t le_rfl hlt), ?_⟩,
    fun ht hlt => h'.eq_solution (restarted t le_rfl hlt) ⟨ht, le_rfl⟩⟩
  intro ht
  obtain ⟨B, hB⟩ := (h.solves hs').bdd
  obtain ⟨C, hC⟩ := (h'.solves ht).bdd
  apply h.continue_of_bound (max B C)
  intro q hq hlt
  rcases le_total q s with hqs | hsq
  · exact (hB ⟨hq.1, hqs⟩).trans (le_max_left ..)
  · obtain ⟨r, hr, rfl⟩ := exists_nonneg_add_of_le hsq
    have hrt : r ≤ t := le_of_add_le_add_left hq.2.le
    refine (congrArg norm (h'.eq_solution (restarted r hrt hlt) ⟨hr, le_rfl⟩)).trans_le ?_
    exact (hC ⟨hr, hrt⟩).trans (le_max_right ..)

end Restart

end

/-! ## Moving an integral identity -/

section

variable {T : ℝ}

/-- A (bounded) path `u` is given by a free term `v` plus an integral.
Useful when passing between two solution concepts or comparing a
solution with its image under a symmetry. The path need not be known
continuous, nor even measurable. -/
structure Formula (T : ℝ) (u v : ℝ → X) (G : ℝ → ℝ → X) : Prop where
  bdd : ∃ B, Bound 0 T B u
  integrable : ∀ ⦃t⦄, t ∈ Icc 0 T → IntervalIntegrable (G t) volume 0 t
  eqn : ∀ ⦃t⦄, t ∈ Icc 0 T → u t = v t + ∫ s in (0 : ℝ)..t, G t s

variable {G : ℝ → ℝ → X}

theorem Formula.congr (h : Formula T u v G) {v' G'}
    (hv : ∀ t ∈ Icc 0 T, v t = v' t)
    (hG : ∀ t ∈ Icc 0 T, ∀ s ∈ Ioo 0 t, G t s = G' t s) :
    Formula T u v' G' := by
  refine ⟨h.bdd, fun t ht => (h.integrable ht).congr_ae ?_, fun t ht => ?_⟩
  · rw [uIoc_of_le ht.1]
    exact (ae_restrict_Ioo ..).mono (hG t ht)
  · rw [h.eqn ht, hv t ht, integral_congr_Ioo ht.1 (v := G' t) (fun _ => hG t ht _)]

theorem Formula.scale {r : ℝ} (h : Formula (r * T) u v G) (hr : 0 < r) :
    Formula T (fun t => u (r * t)) (fun t => v (r * t)) (fun t s => r • G (r * t) (r * s)) := by
  have hm {t} (ht : t ∈ Icc 0 T) : r * t ∈ Icc 0 (r * T) :=
    ⟨mul_nonneg hr.le ht.1, mul_le_mul_of_nonneg_left ht.2 hr.le⟩
  refine ⟨h.bdd.imp fun _ hb _ ht => hb (hm ht), fun t ht => ?_, fun t ht => ?_⟩
  · have hi := (h.integrable (hm ht)).comp_mul_left (c := r)
    rw [zero_div, mul_div_cancel_left₀ _ hr.ne'] at hi
    exact hi.smul r
  · rw [h.eqn (hm ht), intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_mul_left, mul_zero]

theorem Solves.formula (h : Solves 0 T K N v u) (hK : KernelOn 0 T M p K)
    (hN : NonlinOn 0 T N) :
    Formula T u v (fun t s => K t s (N s (u s))) :=
  ⟨h.bdd, fun _ => hK.integrable_nonlin hN h.toTraj, fun _ ht => h.eqn ht⟩

theorem Solves.unique_formula (h : Solves 0 T K N v u) (hK : KernelOn 0 T M p K)
    (hN : NonlinOn 0 T N) {w}
    (hw : Formula T w v (fun t s => K t s (N s (w s)))) :
    EqOn u w (Icc 0 T) :=
  h.unique_of_integrable hK hN hw.bdd (fun _ ht => hw.integrable ht) (fun _ ht => hw.eqn ht)

theorem Formula.solves [CompleteSpace X]
    (hu : Formula T u v (fun t s => K t s (N s (u s))))
    (hK : KernelOn 0 T M p K) (hN : NonlinOn 0 T N) (hv : Traj 0 T v) :
    Solves 0 T K N v u := by
  apply hK.upgrade hN hv hu.bdd
  intro t ht w hw
  have h : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  exact (hw.unique_of_integrable (hK.mono le_rfl ht) (hN.mono le_rfl ht)
    (hu.bdd.imp (fun _ hb => hb.mono le_rfl ht))
    (fun _ hr => hu.integrable (h hr)) (fun _ hr => hu.eqn (h hr))).symm

variable [CompleteSpace X] [CompleteSpace Y]

theorem Formula.move (h : Formula T u v G) (A : ℝ → X →L[ℝ] Y)
    {M} (hA : Bound 0 T M A) :
    Formula T (fun t => A t (u t)) (fun t => A t (v t)) (fun t s => A t (G t s)) := by
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨B, hb⟩ := h.bdd
    exact ⟨M * B, fun t ht => ((A t).le_opNorm _).trans (mul_le_mul (hA ht)
      (hb ht) (norm_nonneg _) ((norm_nonneg _).trans (hA ht)))⟩
  · obtain ⟨h₁, h₂⟩ := h.integrable ht
    exact ⟨(A t).integrable_comp h₁, (A t).integrable_comp h₂⟩
  · rw [h.eqn ht, map_add, (A t).intervalIntegral_comp_comm (h.integrable ht)]

theorem Formula.map (h : Formula T u v G) (A : X →L[ℝ] Y) :
    Formula T (fun t => A (u t)) (fun t => A (v t)) (fun t s => A (G t s)) :=
  h.move (fun _ => A) (fun _ _ => le_refl ‖A‖)

theorem Formula.prod (h : Formula T u v G)
    {w z : ℝ → Y} {H} (h' : Formula T w z H) :
    Formula T (fun t => (u t, w t)) (fun t => (v t, z t)) (fun t s => (G t s, H t s)) := by
  have hi {t} (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => (G t s, H t s)) volume 0 t := by
    obtain ⟨h₁, h₂⟩ := h.integrable ht
    obtain ⟨h₁', h₂'⟩ := h'.integrable ht
    exact ⟨h₁.prodMk h₁', h₂.prodMk h₂'⟩
  refine ⟨?_, fun _ => hi, fun t ht => ?_⟩
  · obtain ⟨B, hb⟩ := h.bdd
    obtain ⟨C, hc⟩ := h'.bdd
    exact ⟨max B C, fun _ ht => max_le_max (hb ht) (hc ht)⟩
  · rw [h.eqn ht, h'.eqn ht]
    refine Prod.ext (congrArg (v t + ·) ?_) (congrArg (z t + ·) ?_)
    · exact (ContinuousLinearMap.fst ℝ X Y).intervalIntegral_comp_comm (hi ht)
    · exact (ContinuousLinearMap.snd ℝ X Y).intervalIntegral_comp_comm (hi ht)

end

/-! ## Estimates: stability and quadratic short-time existence -/

variable {A T : ℝ}

/-- Stability from a residual bound on an approximate solution. -/
theorem Local.near [CompleteSpace X] (h : Local a K N v)
    (hK : KernelOn a b M p K) (hN : NonlinBall a b (B + 1) L N)
    (hw : Traj a b w) (hB : Bound a b B w)
    (hr : Bound a b ε (w - pic a K N v w))
    (hε : gain (M * L) p (b - a) * ε ≤ C) (hC : C ≤ 1) :
    b < life a K N v ∧ Bound a b C (w - sol a K N v) := by
  obtain ⟨-, u, hu, -, hD, -⟩ := hK.exists_near hN (h.traj b) hw hB hr.swap
    (add_le_add le_rfl (hε.trans hC))
  refine ⟨h.lt_lifespan hu, ((hD.weaken hε).congr ?_).swap⟩
  intro t ht
  simp [h.eq_solution hu ht]

/-- Existence for short time or small data, assuming the Picard integrand
has a quadratic bound. -/
theorem KernelOn.short [CompleteSpace X]
    (hK : KernelOn a b M p K) (hN : NonlinOn a b N)
    (hv : Traj a b v) (hab : a ≤ b) (hB : Bound a b B v)
    (hA : 0 ≤ A)
    (h : ∀ t ∈ Icc a b, ∀ s ∈ Ioo a t, ∀ x, ‖K t s (N s x)‖ ≤ A * (t - s) ^ p * ‖x‖ ^ 2)
    (hsmall : cost A p (b - a) * B ≤ 1 / 4) :
    Solves a b K N v (sol a K N v) ∧ Bound a b (2 * B) (sol a K N v) ∧
    Bound a b (cost A p (b - a) * (2 * B) ^ 2) (sol a K N v - v) := by
  have hB' := hB.nonneg hab
  have h2 : 0 ≤ 2 * B := by positivity
  have hpic (u : ℝ → X) (hu : Bound a b (2 * B) u) :
      Bound a b (cost A p (b - a) * (2 * B) ^ 2) (pic a K N v u - v) := by
    intro t ht
    rw [Pi.sub_apply, pic, add_sub_cancel_left]
    refine norm_integral_le_cost_of_mem hK.order ht hA (sq_nonneg _) ?_
    intro s hs
    refine (h t ht s hs (u s)).trans ?_
    have := sub_pos.mpr hs.2
    gcongr
    exact hu ⟨hs.1.le, hs.2.le.trans ht.2⟩
  obtain ⟨_, hL⟩ := hN _ h2
  have hball (u) (hu : Bound a b (2 * B) u) :
      Bound a b (2 * B) (pic a K N v u) := by
    intro t ht
    refine (norm_le_norm_sub_add _ (v t)).trans ((add_le_add (hpic u hu ht) (hB ht)).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hsmall hB']
  obtain ⟨u, hu, hbu⟩ := hK.exists_ball hL hv h2 hball
  have he := (hu.eq_solution hK hN).symm
  refine ⟨hu.congr he, hbu.congr he, (hpic u hbu).congr ?_⟩
  intro t ht
  rw [Pi.sub_apply, Pi.sub_apply, he ht, ← hu.eqn ht]

variable [CompleteSpace X] {𝕜 : Type} [NontriviallyNormedField 𝕜]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

theorem exists_small_cost (A D p : ℝ) :
    ∃ δ > 0, ∀ {T R : ℝ}, 0 ≤ T → 0 ≤ R → T ^ (p + 1) * R ≤ δ →
      cost D p T * (A * R) ≤ 1 / 4 := by
  let C := max 1 (D / (p + 1) * A)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨(1 / 4) / C, by positivity, fun {T R} _ _ h => ?_⟩
  calc
    _ = T ^ (p + 1) * R * (D / (p + 1) * A) := by rw [cost]; ring
    _ ≤ T ^ (p + 1) * R * C := mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
    _ ≤ 1 / 4 := (le_div_iff₀ hC).mp h

variable (Q : X →L[𝕜] X →L[𝕜] Y)

theorem quad_short (hK : KernelOn 0 T M p K) (hT : 0 ≤ T)
    (hv : Traj 0 T v) (hb : Bound 0 T B v)
    (hs : cost (M * ‖Q‖) p T * B ≤ 1 / 4) :
    let u := sol 0 K (fun _ x => Q x x) v
    Solves 0 T K (fun _ x => Q x x) v u ∧ Bound 0 T (2 * B) u ∧
    Bound 0 T (cost (M * ‖Q‖) p T * (2 * B) ^ 2) (u - v) := by
  have h := hK.short (quadraticOn _ _ Q) hv hT hb (mul_nonneg hK.nonneg (norm_nonneg Q))
  rw [sub_zero] at h
  refine h (fun t ht s hs x => ?_) hs
  refine (hK.le hs.1.le hs.2 ht.2 (Q.le_opNorm₂ x x)).trans ?_
  exact le_of_eq (by ring)

end Volterra

end

end

end OAI.Analysis
