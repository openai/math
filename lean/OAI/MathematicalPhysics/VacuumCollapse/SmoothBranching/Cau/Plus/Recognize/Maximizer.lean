module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Existence of Maximizers

For §§ Gf2–3 and §3 "Exhaustion in a continuous extension".

In a strongly causal region, if a nonempty diamond is contained in a compact
subset, we can join its endpoints by a longest geodesic. We don't need
lengths of rough curves: optimize among broken causal geodesics. In
particular comparison with a timelike C¹ path will give a lower bound for
the speed; see `exists_fast`.

* Locally we have the bound by radial separation with equality attainable,
  from the first variation formula.
* Compactness: with a finite cover one needs only boundedly many local
  steps to realize any feasible length bound. Each passage through a small
  set followed by exit from a larger one effectively removes a member
  of the cover (no return).
* No kink in an optimizer, by the first variation formula. By working with
  **squared** radial separation here we handle the null case in the same proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize

set_option autoImplicit false

noncomputable section

open Lor Set Filter
open scoped Topology Matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {N : Mfd 4} {g : Lor N} {U W : Set N} {x y z : N}
variable {p q : Tangent N} {a b c d : ℝ}

/-- Proper speed. -/
@[expose] public def speed (g : Lor N) (p : Tangent N) := √(-g.normSq p)

public lemma speed_nonneg : 0 ≤ speed g p := Real.sqrt_nonneg _

public lemma speed_pos : 0 < speed g p ↔ g.normSq p < 0 :=
  Real.sqrt_pos.trans neg_pos

public lemma sq_speed (h : g.IsCausal p) : speed g p ^ 2 = -g.normSq p :=
  Real.sq_sqrt (neg_nonneg.mpr h.1)

public lemma speed_smul (ha : 0 ≤ a) : speed g (a • p) = a * speed g p := by
  simp only [speed, normSq, Tangent.smul_base, Tangent.smul_vec, bil_smul_left, bil_smul_right]
  rw [← mul_assoc, ← sq, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

public lemma speed_flow [GeoAPI] (hg : g.Regular 2 U) (ha : g.Lives U p a) :
    speed g (g.flow U p a) = speed g p :=
  congrArg (fun u => √(-u)) (ha.normSq_flow hg)

public lemma continuousOn_speed (hg : g.GoodOn U) :
    ContinuousOn (speed g) {p | p.base ∈ U} :=
  hg.continuousOn_bil_self.neg.sqrt

/-! ### Local length bound -/

def gap (g : Lor N) (U : Set N) (x y : N) : ℝ := speed g (g.log U x y)

lemma continuousOn_gap (hn : g.Normal U) :
    ContinuousOn (Function.uncurry (gap g U)) (U ×ˢ U) :=
  (continuousOn_speed hn.toGoodOn).comp
    (fun _ h => (hn.continuousAt_log h.1 h.2).continuousWithinAt)
    (fun _ h => h.1)

lemma gap_eq : gap g U x y = √(-2 * g.world U x y) := by
  rw [world, neg_mul, mul_div_cancel₀ _ two_ne_zero]
  rfl

/-- C¹ causal path of at least given speed. -/
public structure Fast (g : Lor N) (f : ℝ → N) (I : Set ℝ) (c : ℝ) : Prop where
  cd : ∀ t ∈ I, CdAt line N 1 f t
  causal : ∀ t ∈ I, g.causal (f t) (vel N f t)
  lower : ∀ t ∈ I, c ≤ speed g ⟨f t, vel N f t⟩

variable {f : ℝ → N} {I J : Set ℝ}

public lemma Fast.mono (h : Fast g f I c) (hs : J ⊆ I) : Fast g f J c :=
  ⟨fun _ ht => h.cd _ (hs ht), fun _ ht => h.causal _ (hs ht), fun _ ht => h.lower _ (hs ht)⟩

public lemma Fast.causalOn [PathCalc] (h : Fast g f I c) : g.CausalOn f I :=
  .of_vel h.cd h.causal

public lemma Fast.timelikeOn (h : Fast g f I c) (hg : g.GoodOn U) (hm : MapsTo f I U)
    (hc : 0 < c) : g.TimelikeOn f I :=
  .of_vel h.cd fun _ ht => (hg.good _ (hm ht)).time_of_causal (h.causal _ ht)
    (speed_pos.mp (hc.trans_le (h.lower _ ht)))

public lemma fast_pos [GeoAPI] (hg : g.Regular 2 U) (hp : g.IsCausal p) :
    Fast g (g.pos U p) (g.life U p) (speed g p) where
  cd _ ht := Lives.cdAt_path_one ht hg
  causal _ ht := by rw [(Lives.hasVelAt_pos ht hg).vel]; exact Lives.isCausal ht hg hp
  lower _ ht := by rw [(Lives.hasVelAt_pos ht hg).vel]; exact (speed_flow hg ht).ge

section Local
variable [NormalAPI]

lemma gap_quad (hn : g.Normal U) (h : g.Causal U x y) :
    g.world U x y = -(gap g U x y ^ 2) / 2 := by
  rw [gap, sq_speed ((hn.causal_iff h.left_mem h.right_mem).mp h), neg_neg]
  rfl

lemma deriv_world (hn : g.Normal U) (ha : f a ∈ U) (hz : z ∈ U)
    {v} (hv : HasVelAt N f v a) :
    HasDerivAt (fun t => g.world U (f t) z)
      (-bil (g.mat (f a)) (g.log U (f a) z).vec v) a := by
  rw [← hn.world_jac ha hz]
  exact hasVelAt_line_iff.mp (((hn.world_cdAt ha hz).hasJacAt le_rfl).comp_hasVelAt a hv)

lemma gap_deriv (hn : g.Normal U) (h : Fast g f I c) (ha : a ∈ I)
    (hc : g.Causal U (f a) z) (ht : g.Chron U (f a) z) :
    ∃ d ≤ -c, HasDerivAt (fun t => gap g U (f t) z) d a := by
  simp only [gap_eq]
  have hpos : 0 < -2 * g.world U (f a) z :=
    mul_pos_of_neg_of_neg (by norm_num) ((hn.world_neg_iff hc).mpr ht)
  refine ⟨_, ?_, ((deriv_world hn hc.left_mem hc.right_mem
    ((h.cd _ ha).hasVelAt le_rfl)).const_mul (-2)).sqrt hpos.ne'⟩
  rw [div_le_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hpos)), ← gap_eq,
    neg_mul, neg_mul, neg_le_neg_iff, mul_comm c, mul_assoc,
    mul_le_mul_iff_right₀ zero_lt_two]
  have hb := (hn.good _ hc.left_mem).sqrt_mul_le
    ((hn.causal_iff hc.left_mem hc.right_mem).mp hc) (h.causal _ ha)
  exact le_trans (mul_le_mul_of_nonneg_left (h.lower _ ha) speed_nonneg) hb

/-- Length comparison against the radial separation to a point in the future.
Includes the reverse triangle inequality for broken geodesics. -/
lemma gap_drop [PathCalc] [PushAPI] (hn : g.Normal U) (hab : a ≤ b)
    (h : Fast g f (Icc a b) c) (hm : MapsTo f (Icc a b) U)
    (hz : g.Causal U (f b) z) :
    c * (b - a) + gap g U (f b) z ≤ gap g U (f a) z := by
  by_cases hi : 0 < c ∨ g.Chron U (f b) z
  · let D := fun t => gap g U (f t) z
    have hcont : ContinuousOn D (Icc a b) :=
      (continuousOn_gap hn).comp (f := fun t => (f t, z))
        (h.causalOn.continuousOn.prodMk continuousOn_const)
        (fun _ ht => ⟨hm ht, hz.right_mem⟩)
    have hd (t) (ht : t ∈ interior (Icc a b)) :
        ∃ d ≤ -c, HasDerivAt D d t := by
      have hmem := interior_subset ht
      rw [interior_Icc] at ht
      have hs := Icc_subset_Icc hmem.1 (le_refl b)
      have hc := h.causalOn.causal_of_le hm hmem.2 hs
      have hu := (hn.toRegular.of_le (k' := 1) (by decide)).pushUp
      refine gap_deriv hn h hmem (hc.trans hz) ?_
      exact hi.elim (fun hp => hu.left
        ((h.timelikeOn hn.toGoodOn hm hp).chron_of_lt hm ht.2 hs) hz) (hu.right hc)
    suffices D b - D a ≤ -c * (b - a) by
      change c * _ + D b ≤ D a
      linarith only [this]
    refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont ?_ ?_
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
    · intro t ht
      obtain ⟨_, -, hd⟩ := hd t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hb, hd⟩ := hd t ht
      rwa [hd.deriv]
  · push Not at hi
    rw [← hn.world_neg_iff hz] at hi
    rw [gap_eq, Real.sqrt_eq_zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (not_lt.mp hi.2)), add_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg hi.1 (sub_nonneg.mpr hab)).trans speed_nonneg

end Local

/-! ### Feasible journeys -/

/-- Feasible duration in `U`: a broken future causal geodesic of at least this
proper length (only keeping nonnegative durations). -/
public inductive Feasible (g : Lor N) (U : Set N) : N → N → ℝ → Prop where
  | edge {p : Tangent N} {d : ℝ} (hl : g.Lives U p 1) (hp : g.IsCausal p)
      (hn : 0 ≤ d) (hd : d ≤ speed g p) : Feasible g U p.base (g.exp U p) d
  | trans {x y z : N} {c d : ℝ} : Feasible g U x y c → Feasible g U y z d → Feasible g U x z (c + d)

namespace Feasible

public lemma nonneg (h : Feasible g U x y d) : 0 ≤ d := by
  induction h with
  | edge _ _ hn => exact hn
  | trans _ _ ih ih' => exact add_nonneg ih ih'

variable [GeoAPI]

lemma edge_pos (hg : g.Regular 2 U) (hl : g.Lives U p a) (hp : g.IsCausal p) (ha : 0 ≤ a)
    (hn : 0 ≤ d) (hd : d ≤ a * speed g p) :
    Feasible g U p.base (g.pos U p a) d := by
  rw [← hl.exp_smul hg]
  exact edge hl.smul_one (hp.smul ha) hn (by rwa [speed_smul ha])

lemma path (hg : g.Regular 2 U) (ha : g.Lives U p a) (hb : g.Lives U p b)
    (hp : g.IsCausal p) (hab : a ≤ b) (hn : 0 ≤ d) (hd : d ≤ (b - a) * speed g p) :
    Feasible g U (g.pos U p a) (g.pos U p b) d := by
  unfold pos
  rw [← ha.flow_sub hg hb]
  exact edge_pos hg (ha.sub hg hb) (ha.isCausal hg hp) (sub_nonneg.mpr hab)
    hn (by rwa [speed_flow hg ha])

variable [PathCalc]

public lemma causal (h : Feasible g U x y d) (hg : g.Regular 2 U) :
    g.Causal U x y := by
  induction h with
  | edge hl hp => exact hl.causal_exp hg hp
  | trans _ _ ih ih' => exact ih.trans ih'

end Feasible

@[expose] public def between (g : Lor N) (U : Set N) (x y : N) : Set N :=
  {z | g.Causal U x z ∧ g.Causal U z y}

lemma between_left (hz : g.Causal U y z) : between g U x y ⊆ between g U x z :=
  fun _ hp => ⟨hp.1, hp.2.trans hz⟩

lemma between_right (hx : g.Causal U x y) : between g U y z ⊆ between g U x z :=
  fun _ hp => ⟨hx.trans hp.1, hp.2⟩

namespace Feasible
variable [GeoAPI] [PathCalc]

lemma restrict (h : Feasible g U x y d) (hg : g.Regular 2 U) (hw : W ⊆ U)
    (hsub : between g U x y ⊆ W) : Feasible g W x y d := by
  induction h with
  | @edge p _ hl hp hn hd =>
    have hs : g.Lives W p 1 := by
      apply hl.restrict hg
      intro t ht
      have hl' := hl.of_mem ht
      rw [uIcc_of_le zero_le_one] at ht
      exact hsub ⟨hl'.causal hg hp ht.1, hg.causal_pos hp hl' hl ht.2⟩
    rw [exp, hs.pos_mono hg hw]
    exact edge hs hp hn hd
  | trans h h' ih ih' =>
    exact (ih ((between_left (h'.causal hg)).trans hsub)).trans
      (ih' ((between_right (h.causal hg)).trans hsub))

variable [NormalAPI] [PushAPI]

lemma le_gap_plus (h : Feasible g U x y d) (hn : g.Normal U) (hz : g.Causal U y z) :
    d + gap g U y z ≤ gap g U x z := by
  induction h with
  | @edge p _ hl hp _ hd =>
    have hs := hl.uIcc_subset
    rw [uIcc_of_le zero_le_one] at hs
    have h := gap_drop hn zero_le_one ((fast_pos hn.toRegular hp).mono hs)
      (mapsTo_pos.mono_left hs) hz
    rw [sub_zero, mul_one, pos_zero] at h
    exact le_trans (add_le_add_left hd _) h
  | trans _ h' ih ih' =>
    rw [add_assoc]
    exact le_trans (add_le_add_right (ih' hz) _) (ih ((h'.causal hn.toRegular).trans hz))

lemma le_gap (h : Feasible g U x y d) (hn : g.Normal U) : d ≤ gap g U x y :=
  le_trans (le_add_of_nonneg_right speed_nonneg)
    (h.le_gap_plus hn (.refl (h.causal hn.toRegular).right_mem))

omit [PathCalc] [PushAPI] in
lemma of_gap (hg : g.Regular 2 U) (hn : g.Normal W) (hs : W ⊆ U)
    (h : g.Causal W x y) (hd : 0 ≤ d) (hd' : d ≤ gap g W x y) :
    Feasible g U x y d := by
  have hl := hn.lives_log h.left_mem h.right_mem
  have hy : g.exp U (g.log W x y) = y :=
    (hl.pos_mono hg hs).trans (hn.exp_log h.left_mem h.right_mem)
  exact hy ▸ edge (hl.mono hs)
    ((hn.causal_iff h.left_mem h.right_mem).mp h) hd hd'

public lemma of_fast (hg : g.Regular 2 U) (hab : a < b) (h : Fast g f (Icc a b) c)
    (hm : MapsTo f (Icc a b) U) (hc : 0 ≤ c) : Feasible g U (f a) (f b) (c * (b - a)) := by
  refine chain_Icc_of_local (fun s t => Feasible g U (f s) (f t) (c * (t - s))) hab ?_ ?_
  · intro s t u hs ht
    rw [show c * (u - s) = c * (t - s) + c * (u - t) by ring]
    exact hs.trans ht
  intro t ht
  obtain ⟨W, hn, hw, hsub⟩ := hg.exists_normal (hm ht) univ_mem
  refine ⟨Icc a b ∩ f ⁻¹' W, inter_mem self_mem_nhdsWithin
    ((h.causalOn.continuousOn _ ht).preimage_mem_nhdsWithin (hn.isOpen.mem_nhds hw)),
    fun s u hsu hs => ?_⟩
  have hp := h.mono (hs.trans inter_subset_left)
  have mh : MapsTo f (Icc s u) W := fun _ hz => (hs hz).2
  have he := hp.causalOn.causal hsu.le mh
  apply of_gap hg hn (hsub.trans inter_subset_left) he (mul_nonneg hc (sub_nonneg.mpr hsu.le))
  exact le_trans (le_add_of_nonneg_right speed_nonneg)
    (gap_drop hn hsu.le hp mh (.refl he.right_mem))

end Feasible

/-! ### Compactness -/

lemma Feasible.exit [GeoAPI] (h : Feasible g U x y d) (hg : g.Regular 2 U)
    (ho : IsOpen W) (hx : x ∈ W) (hy : y ∉ W) :
    ∃ z ∈ frontier W, ∃ c e, Feasible g U x z c ∧ Feasible g U z y e ∧ d = c + e := by
  induction h with
  | @edge p d hl hp hn hd =>
    have hs := hl.uIcc_subset
    rw [uIcc_of_le zero_le_one] at hs
    have hc : ContinuousOn (g.pos U p) (Icc 0 1) :=
      fun _ ht => (Lives.continuousAt_path (hs ht) hg).continuousWithinAt
    obtain ⟨t, ⟨ht, ht'⟩, hz, -⟩ := firstExit hc zero_le_one ho (by rwa [pos_zero]) hy
    have ha := ht.le
    have hb := sub_nonneg.mpr ht'
    have hr := hs ⟨ha, ht'⟩
    exact ⟨_, hz, _, _,
      edge_pos hg hr hp ha (mul_nonneg ha hn) (mul_le_mul_of_nonneg_left hd ha),
      path hg hr hl hp ht' (mul_nonneg hb hn) (mul_le_mul_of_nonneg_left hd hb),
      by ring⟩
  | @trans _ z _ _ _ h h' ih ih' =>
    by_cases hz : z ∈ W
    · obtain ⟨_, hw, _, _, h₁, h₂, rfl⟩ := ih' hz hy
      exact ⟨_, hw, _, _, h.trans h₁, h₂, (add_assoc ..).symm⟩
    · obtain ⟨_, hw, _, _, h₁, h₂, rfl⟩ := ih hx hz
      exact ⟨_, hw, _, _, h₁, h₂.trans h', add_assoc ..⟩

def stays (g : Lor N) (U S K : Set N) :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → between g U a b ⊆ K

def small (g : Lor N) (U S : Set N) :=
  ∃ W K : Set N, g.Normal W ∧ W ⊆ U ∧ IsCompact K ∧ K ⊆ W ∧ stays g U K W ∧
    S ⊆ interior K ∧ stays g U S (interior K)

lemma exists_small [GeoAPI] (hg : g.Regular 2 U) (hs : g.StronglyCausal U) (hx : x ∈ U) :
    ∃ S ∈ 𝓝 x, small g U S := by
  obtain ⟨W, hn, hw, hwU⟩ := hg.exists_normal hx univ_mem
  have hW := hn.isOpen.mem_nhds hw
  obtain ⟨A, ha, hA⟩ := hs hx _ hW
  obtain ⟨K, hc, hk, hK⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hW ha))
  have hsub := hK.trans interior_subset
  have hk' := isOpen_interior.mem_nhds hk
  obtain ⟨S, hs', hS⟩ := hs hx _ hk'
  exact ⟨_, inter_mem hk' hs', W, K, hn, hwU.trans inter_subset_left,
    hc, hsub.trans inter_subset_left, fun _ hy _ hz _ h => hA (hsub hy).2 (hsub hz).2 h.1 h.2,
    inter_subset_left, fun _ hy _ hz _ h => hS hy.2 hz.2 h.1 h.2⟩

section Compact

public lemma eventually_exists_iff_exists_fn {ι α : Type} {L : Filter ι} [L.NeBot] {P : ι → α → Prop} :
    (∀ᶠ i in L, ∃ a, P i a) ↔ ∃ f : ι → α, ∀ᶠ i in L, P i (f i) := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.mono fun _ h => ⟨_, h⟩⟩
  obtain ⟨_, a, -⟩ := h.exists
  have : Nonempty α := ⟨a⟩
  exact ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

variable {ι : Type} {l : Ultrafilter ι} {X Y : ι → N} {D : ι → ℝ} {K : Set N}

public lemma causal_limit (hg : g.GoodOn U) (ho : IsOpen U)
    {L : Filter ι} [L.NeBot] {P : ι → Tangent N}
    (ht : Tendsto P L (𝓝 p)) (hp : p.base ∈ U) (hc : ∀ᶠ i in L, g.IsCausal (P i)) :
    g.IsCausal p := by
  by_contra hn
  have h := (hg.isOpen_not_causal ho).mem_nhds (x := p) ⟨hp, hn⟩
  obtain ⟨i, hi, -, hni⟩ := (hc.and (ht.eventually h)).exists
  exact hni hi

variable [GeoAPI] [PathCalc] [NormalAPI] [PushAPI]

lemma local_limit (hg : g.Regular 2 U) (hn : g.Normal W) (hw : W ⊆ U)
    (hc : IsCompact K) (hsub : K ⊆ W) (hstay : stays g U K W)
    (ht : Tendsto X l (𝓝 x)) (ht' : Tendsto Y l (𝓝 y))
    (hx : ∀ᶠ i in l, X i ∈ K) (hy : ∀ᶠ i in l, Y i ∈ K)
    (hf : ∀ᶠ i in l, Feasible g U (X i) (Y i) (D i)) :
    ∃ d, Feasible g U x y d ∧ Tendsto D l (𝓝 d) := by
  have hx' := hsub (hc.isClosed.mem_of_tendsto ht hx)
  have hy' := hsub (hc.isClosed.mem_of_tendsto ht' hy)
  have hs : ∀ᶠ i in l, Feasible g W (X i) (Y i) (D i) := by
    filter_upwards [hf, hx, hy] with i h hi hi'
    exact h.restrict hg hw (hstay hi hi')
  have tt := ht.prodMk_nhds ht'
  have hlim := ((continuousOn_gap hn).continuousAt
      ((hn.isOpen.prod hn.isOpen).mem_nhds (x := (x, y)) ⟨hx', hy'⟩)).tendsto.comp tt
  change Tendsto (fun i => gap g W (X i) (Y i)) l (𝓝 (gap g W x y)) at hlim
  obtain ⟨d, hd, td⟩ := compact_lim_uIcc (tendsto_const_nhds (x := 0)) hlim (x := D)
    (hs.mono fun _ h => mem_uIcc.mpr (.inl ⟨h.nonneg, h.le_gap hn⟩))
  rw [uIcc_of_le (show 0 ≤ gap g W x y from speed_nonneg)] at hd
  refine ⟨d, .of_gap hg hn hw ((hn.causal_iff hx' hy').mpr ?_) hd.1 hd.2, td⟩
  apply causal_limit hn.toGoodOn hn.isOpen
    ((hn.continuousAt_log hx' hy').tendsto.comp tt) hx'
  refine hs.mono fun _ h => ?_
  have he := h.causal hn.toRegular
  exact (hn.causal_iff he.left_mem he.right_mem).mp he

/-- A limit passage if finitely many small patches cover every relevant diamond. -/
lemma cover_limit {α : Type} (hg : g.Regular 2 U)
    (S : α → Set N) (F : Finset α) (hf : ∀ j ∈ F, small g U (S j))
    (ht : Tendsto X l (𝓝 x)) (ht' : Tendsto Y l (𝓝 y))
    (h : ∀ᶠ i in l, Feasible g U (X i) (Y i) (D i))
    (hsub : ∀ᶠ i in l, between g U (X i) (Y i) ⊆ ⋃ j ∈ F, S j) :
    ∃ d, Feasible g U x y d ∧ Tendsto D l (𝓝 d) := by
  classical
  induction F using Finset.strongInductionOn generalizing x X D with
  | _ F ih =>
    -- Fix one member of the cover at the initial end.
    obtain ⟨j, hj, hx⟩ : ∃ j ∈ F, ∀ᶠ i in l, X i ∈ S j := by
      apply (Ultrafilter.eventually_exists_mem_iff F.finite_toSet).mp
      filter_upwards [h, hsub] with i hi hc
      have he := hi.causal hg
      simpa only [exists_prop, Finset.mem_coe] using mem_iUnion₂.mp (hc ⟨.refl he.left_mem, he⟩)
    obtain ⟨W, K, hn, hw, hc, hk, hs, hi, hh⟩ := hf j hj
    have hxk := hx.mono fun _ hx => interior_subset (hi hx)
    by_cases hy : ∀ᶠ i in l, Y i ∈ interior K
    · exact local_limit hg hn hw hc hk hs ht ht' hxk (hy.mono fun _ hy => interior_subset hy) h
    -- When we have to stop at the frontier we can drop j for the remainder.
    have he : ∀ᶠ i in l, ∃ z a b, z ∈ K ∧
        Feasible g U (X i) z a ∧ Feasible g U z (Y i) b ∧ D i = a + b ∧
        between g U z (Y i) ⊆ ⋃ k ∈ F.erase j, S k := by
      filter_upwards [h, hsub, hx, Ultrafilter.eventually_not.mpr hy]
        with i ht₀ hcov hx₀ hy₀
      obtain ⟨z, hz, a, b, ha, hb, he⟩ := ht₀.exit hg isOpen_interior (hi hx₀) hy₀
      rw [isOpen_interior.frontier_eq] at hz
      refine ⟨z, a, b, closure_minimal interior_subset hc.isClosed hz.1, ha, hb, he, ?_⟩
      intro p hp
      have hca := ha.causal hg
      obtain ⟨k, hkF, hkS⟩ := mem_iUnion₂.mp (hcov (between_right hca hp))
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨?_, hkF⟩, hkS⟩
      rintro rfl
      exact hz.2 (hh hx₀ hkS ⟨hca, hp.1⟩)
    simp only [eventually_exists_iff_exists_fn, eventually_and] at he
    obtain ⟨Z, A, B, hz, hleft, hright, hadd, hsub'⟩ := he
    obtain ⟨z, _, tz⟩ := compact_lim hc hz
    obtain ⟨_, ha, ta⟩ := local_limit hg hn hw hc hk hs ht tz hxk hz hleft
    have hlt := Finset.erase_ssubset hj
    obtain ⟨_, hb, tb⟩ := ih _ hlt (fun k h' => hf k (hlt.1 h')) tz hright hsub'
    exact ⟨_, ha.trans hb, (ta.add tb).congr' (EventuallyEq.symm hadd)⟩

/-- Compactness of feasible durations. -/
public lemma compact_feasible (hg : g.Regular 2 U) (hs : g.StronglyCausal U)
    (hc : IsCompact K) (hk : K ⊆ U) (hxy : between g U x y ⊆ K) :
    IsCompact {d | Feasible g U x y d} := by
  choose! S hmem hsmall using fun z (hz : z ∈ K) => exists_small hg hs (hk hz)
  obtain ⟨F, hf, hcov⟩ := hc.elim_nhds_subcover S hmem
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro l h
  obtain ⟨d, hd, td⟩ := cover_limit hg S F (fun j hj => hsmall j (hf j hj))
    tendsto_const_nhds tendsto_const_nhds
    (show ∀ᶠ i in l, Feasible g U x y (id i) from h) (.of_forall (fun _ => hxy.trans hcov))
  exact ⟨d, hd, tendsto_id'.mp td⟩

end Compact

/-! ### No kink at an optimizer -/

public lemma cone_rigid {n} {C : Cone n} (hg : C.Good)
    {v w} (hv : C.causal v) (hw : C.causal w) (hne : v ≠ 0)
    (he : -bil C.g v w = √(-bil C.g v v) * √(-bil C.g w w)) :
    ∃ r ≥ (0 : ℝ), w = r • v := by
  rcases hv.1.lt_or_eq with h | h
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, w = r • v := by
      by_contra hn
      have hh := hg.cauchy_lt h hn
      rw [← neg_sq, he, mul_pow, Real.sq_sqrt (neg_nonneg.mpr hv.1),
        Real.sq_sqrt (neg_nonneg.mpr hw.1), neg_mul_neg] at hh
      exact lt_irrefl _ hh
    exact ⟨r, hg.nonneg_of_causal_smul hv hne hw, rfl⟩
  · rw [h, neg_zero, Real.sqrt_zero, zero_mul, neg_eq_zero] at he
    exact hg.eq_smul hv hne hw he

section Corner

variable [GeoAPI] [PathCalc] [NormalAPI] [PushAPI]

/--
At a putative kink of an optimizer (input `maximal`), freeze a target a
little way along the second edge. Radial separation to this target
is *exactly affine* just before the kink. An upper bound by maximality;
a lower bound from `gap_drop`. Differentiating its square at the kink
detects the relative angle, even for null legs.
-/
lemma align (hg : g.Regular 2 U) (hp : g.IsCausal p) (hq : g.IsCausal q)
    (h₁ : g.Lives U p 1) (h₂ : g.Lives U q 1) (he : g.pos U p 1 = q.base)
    (maximal : ∀ d, Feasible g U p.base (g.exp U q) d → d ≤ speed g p + speed g q) :
    -bil (g.mat q.base) q.vec (g.flow U p 1).vec = speed g p * speed g q := by
  obtain ⟨W, hn, hqW, hs⟩ := hg.exists_normal h₂.base_mem univ_mem
  have hw := hs.trans inter_subset_left
  have hz : g.Lives W q 0 := hn.toRegular.lives_zero hqW
  obtain ⟨s, hsW, hs', hs₁⟩ : ∃ s, g.Lives W q s ∧ 0 < s ∧ s < 1 :=
    ((hz.eventually_time hn.toRegular).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  let f := g.pos U p
  have he' : f 1 = q.base := he
  have hy : f 1 ∈ W := he'.symm ▸ hqW
  let z := g.pos W q s
  have htail : Feasible g U z (g.exp U q) ((1 - s) * speed g q) :=
    (show g.pos U q s = z from hsW.pos_mono hg hw) ▸
      Feasible.path hg (hsW.mono hw) h₂ hq hs₁.le
        (mul_nonneg (sub_nonneg.mpr hs₁.le) speed_nonneg) le_rfl
  have hc : g.Causal W (f 1) z := he'.symm ▸ hsW.causal hn.toRegular hq hs'.le
  have hlog : g.log W (f 1) z = s • q := he'.symm ▸ hn.log_pos hsW
  have hgap : gap g W (f 1) z = s * speed g q := by rw [gap, hlog, speed_smul hs'.le]
  let m := speed g p
  let r := s * speed g q
  let Q := fun t => -((m * (1 - t) + r)^2) / 2
  have hQ : (fun t => g.world W (f t) z) =ᶠ[𝓝[≤] 1] Q := by
    have ha : f ⁻¹' W ∈ 𝓝[≤] 1 :=
      mem_nhdsWithin_of_mem_nhds ((h₁.continuousAt_path hg).preimage_mem_nhds
        (hn.isOpen.mem_nhds hy))
    obtain ⟨l, hl, hlW⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp ha
    filter_upwards [Icc_mem_nhdsLE hl, Icc_mem_nhdsLE zero_lt_one] with t ht ht'
    have hpath : Icc t 1 ⊆ g.life U p := fun _ h =>
      h₁.of_mem (mem_uIcc.mpr (.inl ⟨ht'.1.trans h.1, h.2⟩))
    have hm : MapsTo f (Icc t 1) W := fun _ h => hlW ⟨ht.1.trans h.1, h.2⟩
    have hf := (fast_pos hg hp).mono hpath
    have htz : g.Causal W (f t) z := (hf.causalOn.causal ht.2 hm).trans hc
    suffices gap g W (f t) z = speed g p * (1 - t) + s * speed g q by
      rw [gap_quad hn htz, this]
    apply le_antisymm
    · have hstart : Feasible g U p.base (f t) (t * speed g p) :=
        .edge_pos hg (hpath (left_mem_Icc.mpr ht.2)) hp ht'.1 (mul_nonneg ht'.1 speed_nonneg) le_rfl
      have hstep : Feasible g U (f t) z (gap g W (f t) z) :=
        .of_gap hg hn hw htz speed_nonneg le_rfl
      linarith only [maximal _ (hstart.trans (hstep.trans htail))]
    · rw [← hgap]
      exact gap_drop hn ht.2 hf hm hc
  -- Compare derivatives at the kink.
  have hQ' : HasDerivAt Q (m * r) 1 := by
    have hd := (((hasDerivAt_id' (1 : ℝ)).const_sub 1).const_mul m).add_const r
    convert! (hd.pow 2).neg.div_const 2 using 1
    ring
  have hq' := hQ'.hasDerivWithinAt.congr_of_eventuallyEq hQ
    (hQ.self_of_nhdsWithin self_mem_Iic)
  have hder := deriv_world hn hy hsW.pos_mem (h₁.hasVelAt_pos hg)
  have h := (uniqueDiffWithinAt_Iic 1).eq_deriv _ hder.hasDerivWithinAt hq'
  rw [hlog, he', Tangent.smul_vec, bil_smul_left] at h
  apply mul_left_cancel₀ hs'.ne'
  rw [mul_neg, h, mul_left_comm s]

def realizes (g : Lor N) (U : Set N) (x y : N) (d : ℝ) :=
  ∃ p, p.base = x ∧ g.exp U p = y ∧ speed g p = d ∧ g.Lives U p 1 ∧ g.IsCausal p

lemma glue (hg : g.Regular 2 U) (hxy : realizes g U x y c) (hyz : realizes g U y z d)
    (hmax : ∀ e, Feasible g U x z e → e ≤ c + d) :
    realizes g U x z (c + d) := by
  obtain ⟨p, rfl, rfl, rfl, hl, hp⟩ := hxy
  obtain ⟨q, he, rfl, rfl, hl', hq⟩ := hyz
  by_cases hv : p.vec = 0
  · have hz : speed g p = 0 := by simp [speed, normSq, hv, bil_zero_left]
    rw [hz, zero_add]
    have h0 : p = ⟨p.base, 0⟩ := Tangent.ext rfl hv
    have he0 : g.exp U p = p.base := by rw [h0]; exact hg.exp_zero hl.base_mem
    exact ⟨q, he.trans he0, rfl, rfl, hl', hq⟩
  have hgq := hg.good _ hl'.base_mem
  let r := g.flow U p 1
  have he' : q.base = r.base := he
  obtain ⟨t, ht, hr⟩ : ∃ t ≥ (0 : ℝ), q.vec = t • r.vec := by
    have hc : (g.cone q.base).causal r.vec :=
      he'.symm ▸ (hl.isCausal hg hp)
    refine cone_rigid hgq hc hq (hl.flow_vec_ne_zero hg hv) ?_
    have hs : √(-bil (g.cone q.base).g r.vec r.vec) = speed g p := by
      rw [he']
      exact speed_flow hg hl
    rw [hs, hgq.bil_comm]
    exact align hg hp hq hl hl' he.symm hmax
  have hqr : q = t • r := Tangent.ext he' hr
  rw [hqr] at hl' ⊢
  rw [hg.lives_smul, mul_one] at hl'
  have hpos := add_nonneg (zero_le_one' ℝ) ht
  have hl'' := hl.add hg hl'
  refine ⟨(1 + t) • p, rfl, ?_, ?_, hl''.smul_one, hp.smul hpos⟩
  · rw [hl''.exp_smul hg, hl'.exp_smul hg, pos, hl.flow_add hg hl']
  · have hs : speed g r = speed g p := speed_flow hg hl
    rw [speed_smul hpos, speed_smul ht, hs, add_mul, one_mul]

lemma realize_max (hg : g.Regular 2 U) (h : Feasible g U x y d)
    (hmax : ∀ e, Feasible g U x y e → e ≤ d) : realizes g U x y d := by
  induction h with
  | @edge p _ hl hp _ hd =>
    exact ⟨p, rfl, rfl, le_antisymm (hmax _ (.edge hl hp speed_nonneg le_rfl)) hd, hl, hp⟩
  | trans h h' ih ih' =>
    refine glue hg (ih (fun _ hf => ?_)) (ih' (fun _ hf => ?_)) hmax
    · exact le_of_add_le_add_right (hmax _ (hf.trans h'))
    · exact le_of_add_le_add_left (hmax _ (h.trans hf))

/-- Existence of a maximizing geodesic. -/
public theorem exists_longest (hg : g.Regular 2 U) (hs : g.StronglyCausal U)
    (hxy : g.Causal U x y) {K : Set N} (hc : IsCompact K) (hk : K ⊆ U)
    (h : between g U x y ⊆ K) :
    ∃ p, p.base = x ∧ g.exp U p = y ∧ g.Lives U p 1 ∧ g.IsCausal p ∧
      ∀ d, Feasible g U x y d → d ≤ speed g p := by
  have hf : Feasible g U x y 0 := hg.causal_induction (fun a b => Feasible g U a b 0)
    (fun h₁ h₂ => zero_add (0 : ℝ) ▸ h₁.trans h₂)
    (fun _ hp hl => .edge hl hp le_rfl speed_nonneg) hxy
  obtain ⟨d, hd, hmax⟩ := (compact_feasible hg hs hc hk h).exists_isMaxOn
    ⟨0, hf⟩ continuousOn_id
  obtain ⟨p, hx, hy, rfl, hl, hp⟩ := realize_max hg hd fun _ he => hmax he
  exact ⟨p, hx, hy, hl, hp, fun _ he => hmax he⟩

/-- In particular fast timelike travel is also possible by geodesic. -/
public theorem exists_fast (hg : g.Regular 2 U) (hs : g.StronglyCausal U)
    (hab : a < b) (h : Fast g f (Icc a b) c) (hm : MapsTo f (Icc a b) U) (hc : 0 < c)
    {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U) (hsub : between g U (f a) (f b) ⊆ K) :
    ∃ p, p.base = f a ∧ g.exp U p = f b ∧ g.Lives U p 1 ∧ g.Time p ∧
      c * (b - a) ≤ speed g p := by
  have hf := Feasible.of_fast hg hab h hm hc.le
  obtain ⟨p, hx, hy, hl, hp, hmax⟩ := exists_longest hg hs (hf.causal hg) hK hKU hsub
  have hb := hmax _ hf
  exact ⟨p, hx, hy, hl,
    (hg.good _ hl.base_mem).time_of_causal hp
      (speed_pos.mp ((mul_pos hc (sub_pos.mpr hab)).trans_le hb)), hb⟩

end Corner

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize
