module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Finite blocks and chamber damping

This implements the finite-block argument as in Za4.3:
extract a two-sided trapped limit from failure of strict estimates
on segments, in such a way that strict growth rate improvement is
impossible along its negative-time tail.

We start with the abstract estimate (`uniform_of_windows`), also useful
for physical flows. Then specialize to subadditive chamber scores
built from frequency and projective phase derivatives.

We also check invariance under germ equality, and change spatial
coordinates (with optional time reversal, also treated separately).
Here we track frequencies using the time-independent spatial cotangent
map induced by the coordinate change.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped RealArith
open Ultra Real _root_.Set _root_.Filter
open scoped Topology

/-! ## The long-block criterion

`q` should be the measured cost minus desired growth.
In the interior (both margins unlimited), a bounded suffix must have
definite negative excess; this is where one will invoke the strict rate
on the limiting trapped ray. This and local bounds suffice for *uniform*
negative growth modulo a bounded constant.
-/

def SubaddFrom (a b : ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ s ∈ Icc a t, q a t ≤ q a s + q s t

def Windows (a b : Hy ℝ) (q : Hy (ℝ → ℝ → ℝ)) : Prop :=
  ∀ (t : Hy ℝ), Ev (t ∈ Icc a b) →
    (∀ (s : Hy ℝ), Ev (s ∈ Icc a t) → ∀ (d : ℝ), Near (𝓝 d) (t - s) →
      ∃ C : ℝ, Ev (q s t ≤ C)) ∧
    (Near atTop (t - a) → Near atTop (b - t) →
      ∃ d : ℝ, 1 ≤ d ∧ Ev (q (t - d) t ≤ -1))

section
variable {a b : Hy ℝ} {q : Hy (ℝ → ℝ → ℝ)} {n ε : Hy ℝ}

private theorem Windows.long (hw : Windows a b q)
    (hn : Near atTop n) (hε : Near (𝓝 0) ε)
    (s t : Hy ℝ) (ht : Ev (t ∈ Icc a b)) (hs : Ev (s ∈ Icc a t))
    (h : Ev (n ≤ q s t + ε * (t - s))) : Near atTop (t - s) := by
  refine near_atTop.mpr fun d => ?_
  by_contra hd
  have hK : Ev (t - s ∈ Icc 0 d) := by
    filter_upwards [ev_not.mpr hd, hs] with i h hs
    exact ⟨sub_nonneg.mpr hs.2, le_of_not_ge h⟩
  obtain ⟨d', -, hd'⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (ultra.map (fun _ : UIdx => t - s)) hK
  have hm := hε.tendsto.mul (show Near (𝓝 d') (t - s) from hd').tendsto
  rw [zero_mul] at hm
  have hm' : Ev (ε * (t - s) < 1) := hm.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨C, hC⟩ := (hw t ht).1 s hs d' hd'
  apply ev_const.mp
  filter_upwards [h, near_atTop.mp hn (C + 1), hC, hm'] with i h h' hc hm
  exact (h'.trans h).not_gt (add_lt_add_of_le_of_lt hc hm)

private theorem almost_first {a b n : ℝ} {p : ℝ → ℝ} (hab : a ≤ b) (hb : n ≤ p b) :
    ∃ t ∈ Icc a b, n ≤ p t ∧ ∀ s ∈ Icc a t, s ≤ t - 1 → p s < n := by
  let S := {t | t ∈ Icc a b ∧ n ≤ p t}
  have hne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hbd : BddBelow S := ⟨a, fun _ h => h.1.1⟩
  obtain ⟨t, ⟨ht, hn⟩, ht'⟩ := exists_lt_of_csInf_lt hne (lt_add_one (sInf S))
  refine ⟨t, ht, hn, fun s hs hs' => lt_of_not_ge fun he => ?_⟩
  have hl := csInf_le hbd (show s ∈ S from ⟨⟨hs.1, hs.2.trans ht.2⟩, he⟩)
  exact (hl.trans hs').not_gt (sub_lt_iff_lt_add.mpr ht')

private theorem Windows.no_cross (hw : Windows a b q)
    (hn : Near atTop n) (hε : Near (𝓝 0) ε)
    (hab : Ev (a ≤ b)) (hs : Ev (SubaddFrom a b q))
    (h : Ev (2 * n ≤ q a b + ε * (b - a))) : False := by
  -- Within one unit of first crossing halfway
  let p : Hy (ℝ → ℝ) := fun t => q a t + ε * (t - a)
  have eh : Ev (∃ t ∈ Icc a b, n ≤ p t ∧
      ∀ s ∈ Icc a t, s ≤ t - 1 → p s < n) := by
    filter_upwards [h, hab, near_atTop.mp hn 0] with i h hb hn
    exact almost_first hb ((show n ≤ 2 * n by rarith [hn]).trans h)
  obtain ⟨t, ht'⟩ := ev_exists.mp eh
  have ht := ht'.left
  have hb := ht'.right.left
  have hf := ht'.right.right

  -- Both margins are unlimited
  have hl := hw.long hn hε a t ht (ht.mono fun hx => ⟨le_rfl, hx.1⟩) hb
  have hm : ∀ d : ℝ, 0 ≤ d → Ev (t - d ∈ Icc a t) := fun d hd =>
    (near_atTop.mp hl d).mono (fun h => ⟨le_sub_comm.mp h, sub_le_self _ hd⟩)
  have hr' : Near atTop (b - (t - 1)) := by
    have h₁ := hm 1 zero_le_one
    apply hw.long hn hε _ _ (hab.mono fun hx => ⟨hx, le_rfl⟩)
      ((h₁.and ht).mono fun hx => ⟨hx.1.1, hx.1.2.trans hx.2.2⟩)
    filter_upwards [hs, hf, ht, h₁, h] with i hs hf ht hm h
    specialize hf _ hm le_rfl
    specialize hs b ⟨ht.1.trans ht.2, le_rfl⟩ (t - 1) ⟨hm.1, hm.2.trans ht.2⟩
    dsimp only [p] at hf
    rarith [h, hf, hs]
  have hr : Near atTop (b - t) :=
    near_atTop.mpr fun d => (near_atTop.mp hr' (d + 1)).mono (fun h => by rarith [h])

  -- A window ending at t has strictly negative cost
  obtain ⟨d, hd, hq⟩ := (hw t ht).2 hl hr
  have he : Ev (ε * d < 1) :=
    (hε.tendsto.mul_const d).eventually (gt_mem_nhds (by simp))
  apply ev_const.mp
  filter_upwards [he, hq, hs, hf, ht, hm d (zero_le_one.trans hd), hb] with i he hq hs hf ht hm hb
  specialize hf _ hm (by rarith [hd])
  specialize hs _ ht _ hm
  dsimp only [p] at hf hb
  rarith [he, hq, hs, hf, hb]

theorem uniform_of_windows {E : Type} [Nonempty E]
    (P : Hy (ℝ → E → ℝ → Prop)) (q : Hy (ℝ → E → ℝ → ℝ → ℝ))
    (h : ∀ (a : Hy ℝ) (e : Hy E) (b : Hy ℝ), Ev (a ≤ b) → Ev (P a e b) →
      Ev (SubaddFrom a b (q a e)) ∧ Windows a b (q a e)) :
    ∃ δ > 0, ∃ C : ℝ, Ev (∀ a e b, a ≤ b → P a e b → q a e a b + δ * (b - a) ≤ C) := by
  by_contra! hh
  let Bad : Hy (ℕ → Prop) := fun n =>
    ∃ a e b, a ≤ b ∧ P a e b ∧ 2 * n ≤ q a e a b + (n + 1 : ℝ)⁻¹ * (b - a)
  have hb (n : ℕ) : Ev (Bad n) := by
    filter_upwards [ev_not.mpr <| hh (n + 1 : ℝ)⁻¹ (by positivity) (2 * n)] with i hn
    push Not at hn
    obtain ⟨a, e, b, hab, hP, h₁⟩ := hn
    exact ⟨a, e, b, hab, hP, h₁.le⟩
  obtain ⟨n, hn, hb⟩ := overspill Bad hb
  obtain ⟨a, ha⟩ := ev_exists.mp hb
  obtain ⟨e, he⟩ := ev_exists.mp ha
  obtain ⟨b, hb⟩ := ev_exists.mp he
  obtain ⟨hs, hw⟩ := h a e b hb.left hb.right.left
  have ht : Near atTop (fun [UIdx] => (n : ℝ)) := tendsto_natCast_atTop_atTop.comp hn
  exact hw.no_cross ht ((tendsto_atTop_add_const_right _ 1 ht).inv_tendsto_atTop)
    hb.left hs hb.right.right

end

section
/-! ## Combining frequency and derivative costs -/

/-- Always charge absolute log-frequency change. Optionally also
charge log-positive parts of forward and reverse derivative measures. -/
def charge (full : Bool) (x A B : ℝ) : ℝ :=
  if full then max |x| (log (max 1 (max A B))) else |x|

variable {full : Bool} {x A B C : ℝ}

theorem charge_nonneg : 0 ≤ charge full x A B := by
  unfold charge
  split
  · exact (abs_nonneg _).trans (le_max_left ..)
  · exact abs_nonneg _

theorem charge_le :
    charge full x A B ≤ C ↔ |x| ≤ C ∧ (full = true → A ≤ exp C ∧ B ≤ exp C) := by
  have hpos : 0 < max 1 (max A B) := zero_lt_one.trans_le (le_max_left ..)
  cases full
  · simp [charge]
  simp only [charge, ↓reduceIte, max_le_iff, log_le_iff_le_exp hpos, true_implies]
  exact and_congr_right fun h => and_iff_right (one_le_exp ((abs_nonneg _).trans h))

theorem charge_rev :
    charge full (-x) B A = charge full x A B := by
  simp only [charge, abs_neg, max_comm B A]

theorem charge_sub {x₁ x₂ A₁ A₂ B₁ B₂ : ℝ}
    (hx : x = x₁ + x₂) (hA : A ≤ A₂ * A₁) (hB : B ≤ B₁ * B₂)
    (hA₁ : 0 ≤ A₁) (hB₂ : 0 ≤ B₂) :
    charge full x A B ≤ charge full x₁ A₁ B₁ + charge full x₂ A₂ B₂ := by
  have h₁ := charge_le.mp (le_refl (charge full x₁ A₁ B₁))
  have h₂ := charge_le.mp (le_refl (charge full x₂ A₂ B₂))
  rw [charge_le, hx, exp_add]
  refine ⟨(abs_add_le ..).trans (add_le_add h₁.1 h₂.1), fun hf => ⟨?_, ?_⟩⟩
  · rw [mul_comm]
    exact hA.trans (mul_le_mul (h₂.2 hf).1 (h₁.2 hf).1 hA₁ (exp_pos _).le)
  · exact hB.trans (mul_le_mul (h₁.2 hf).2 (h₂.2 hf).2 hB₂ (exp_pos _).le)

theorem near_charge {x' A' B' : Hy ℝ}
    (hx : Near (𝓝 x) x') (hA : full = true → Near (𝓝 A) A')
    (hB : full = true → Near (𝓝 B) B') :
    Near (𝓝 (charge full x A B)) (charge full x' A' B') := by
  cases full
  · exact hx.tendsto.abs
  · exact hx.tendsto.abs.max ((tendsto_const_nhds.max
      ((hA rfl).tendsto.max (hB rfl).tendsto)).log
        (zero_lt_one.trans_le (le_max_left ..)).ne')

end

/-! ## Chamber blocks -/

namespace Chamber
open Bichar
open scoped FastInstances FastInstances.Normed

variable {full : Bool}

def tube (K : Set (V 3)) : Set (V 4) := {z | sp z ∈ K}

/-- Ray segment confined over K, unit initial momentum. -/
structure Block (g : Met) (K : Set (V 3)) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  through : Through g (tube K) s e t
  unit : rad e.2 = 1

variable {g : Met} {K : Set (V 3)} {s t u : ℝ} {e : Phase}

theorem block_normed (h : Through g (tube K) s e t) :
    Block g K s (normed e) t :=
  ⟨through_normed.mpr h, rad_normed h.lives.start.2⟩

theorem block_shift (r : ℝ) :
    Block (shift r g) K s e t ↔ Block g K (s + r) e (t + r) := by
  have he := through_shift (s := s) (t := t) (g := g) (e := e)
    (U := tube K) (W := tube K) r (by simp [tube, sp_add])
  exact ⟨fun h => ⟨he.mp h.through, h.unit⟩, fun h => ⟨he.mpr h.through, h.unit⟩⟩

namespace Block
variable (h : Block g K s e t)
include h

theorem lives : Lives g s e t := h.through.lives

theorem start : e.1 ∈ K := by simpa [tube] using h.through.start

theorem self : pRay g s e s = e := (pRay_self ..).trans (normed_eq h.unit)

theorem sub (hu : u ∈ uIcc s t) : Block g K s e u :=
  ⟨h.through.sub hu, h.unit⟩

theorem rev : Block g K t (pRay g s e t) s :=
  ⟨h.through.p_rev, h.lives.rad_pRay⟩

theorem change (hu : Block g K s e u) : Block g K t (pRay g s e t) u :=
  ⟨h.through.p_iff.mpr hu.through, h.lives.rad_pRay⟩

end Block

def gain (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : ℝ :=
  ‖phaseD (pRay g) s e t‖

def score (full : Bool) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : ℝ :=
  charge full (log (mult g s e t)) (gain g s e t) (gain g t (pRay g s e t) s)

theorem Block.score_rev (h : Block g K s e t) :
    score full g t (pRay g s e t) s = score full g s e t := by
  rw [score, h.lives.mult_p_rev, h.lives.p_back, normed_eq h.unit, log_inv, charge_rev, score]

theorem gain_shift (r : ℝ) :
    gain (shift r g) s e t = gain g (s + r) e (t + r) := by simp only [gain, phaseD, pRay_shift]

theorem score_shift (r : ℝ) :
    score full (shift r g) s e t = score full g (s + r) e (t + r) := by
  rw [score, mult_shift, gain_shift, gain_shift, pRay_shift, score]

theorem gain_comp (h : Lives g s e t) (hu : Lives g s e u) :
    gain g s e u ≤ gain g t (pRay g s e t) u * gain g s e t := by
  rw [gain, ← h.p_comp_phaseD hu]
  exact ContinuousLinearMap.opNorm_comp_le ..

theorem score_sub (h : Lives g s e t) (hu : Lives g s e u) :
    score full g s e u ≤ score full g s e t + score full g t (pRay g s e t) u := by
  refine charge_sub ?_ (gain_comp h hu) ?_ (norm_nonneg _) (norm_nonneg _)
  · rw [← h.mult_p_comp hu, log_mul h.mult_pos.ne' (h.p_iff.mpr hu).mult_pos.ne']
  · rw [h.p_comp hu, ← hu.p_comp h]
    exact gain_comp (hu.p_iff.mpr h) hu.p_rev

def Rate (full : Bool) (ν : ℝ) (g : Met) (K : Set (V 3)) : Prop :=
  ∃ b ∈ Ioo 0 ν, ∃ C : ℝ, ∀ s e t, Block g K s e t →
    score full g s e t ≤ C + b * |t - s|

variable {ν : ℝ}

theorem freq_iff_rate : Freq ν g K ↔ Rate false ν g K := by
  constructor
  · rintro ⟨b, hb, C, h⟩
    exact ⟨b, hb, C, fun _ _ _ ht => h ht.through⟩
  · rintro ⟨b, hb, C, h⟩
    refine ⟨b, hb, C, fun s e t ht => ?_⟩
    rw [← mult_normed]
    exact h s _ t (block_normed ht)

theorem calm_iff_rate : Calm ν g K ↔ Rate true ν g K := by
  constructor
  · rintro ⟨b, hb, C, h⟩
    refine ⟨b, hb, C, fun s e t ht =>
      charge_le.mpr ⟨h.freq ht.through, fun _ => ⟨h.phase ht.through ht.unit, ?_⟩⟩⟩
    rw [abs_sub_comm]
    exact h.phase ht.rev.through ht.rev.unit
  · rintro ⟨b, hb, C, h⟩
    refine ⟨b, hb, C, ⟨fun s e t ht => ?_, fun s e t ht he =>
      ((charge_le.mp (h s e t ⟨ht, he⟩)).2 rfl).1⟩⟩
    rw [← mult_normed]
    exact (charge_le.mp (h s _ t (block_normed ht))).1

theorem rate_of_le (hν : 0 < ν) {b : ℝ} (hb : b < ν) (C : ℝ)
    (h : ∀ s e t, s ≤ t → Block g K s e t →
      score full g s e t ≤ C + b * (t - s)) :
    Rate full ν g K := by
  obtain ⟨b', hb', hb''⟩ := exists_between (max_lt hν hb)
  replace hb' := max_lt_iff.mp hb'
  refine ⟨b', ⟨hb'.1, hb''⟩, C, fun s e t ht => ?_⟩
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_right hb'.2.le (abs_nonneg _)) C)
  rcases le_total s t with hl | hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact h _ _ _ hl ht
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl), ← ht.score_rev]
    exact h _ _ _ hl ht.rev

theorem Rate.shift (h : Rate full ν g K) (r : ℝ) :
    Rate full ν (Bichar.shift r g) K := by
  obtain ⟨b, hb, C, h⟩ := h
  refine ⟨b, hb, C, fun s e t ht => ?_⟩
  rw [score_shift]
  exact (add_sub_add_right_eq_sub t s r) ▸ h _ _ _ ((block_shift _).mp ht)

theorem Rate.pos (h : Rate full ν g K) : 0 < ν := by
  obtain ⟨_, hb, _⟩ := h
  exact hb.1.trans hb.2

/-- Rate test only on entirely trapped rays, on their negative tail.
The constants and strict gap can even depend on the ray. -/
def Test (full : Bool) (ν : ℝ) (g : Met) (K : Set (V 3)) : Prop :=
  ∀ s e, (∀ t, Block g K s e t) → ∃ b < ν, ∃ C : ℝ,
    ∀ d : ℝ, 1 ≤ d → score full g s e (s - d) ≤ C + b * d

theorem Rate.test (h : Rate full ν g K) : Test full ν g K := by
  obtain ⟨b, hb, C, h⟩ := h
  intro s e ht
  refine ⟨b, hb.2, C, fun d hd => ?_⟩
  simpa [abs_of_nonneg (zero_le_one.trans hd)] using h _ _ _ (ht (s - d))

/-! ## Chamber stability criterion -/

/-- Compact trap comparison and finite-cost convergence. -/
def Tracks (full : Bool) (K : Set (V 3)) (gi : Hy Met) (g : Met) : Prop :=
  ∀ ⦃si : Hy ℝ⦄ ⦃ei : Hy Phase⦄ ⦃ti : Hy ℝ⦄ ⦃s : ℝ⦄ ⦃e : Phase⦄ ⦃t : ℝ⦄,
    Near (𝓝 s) si → Near (𝓝 e) ei → Near (𝓝 t) ti → Ev (Block gi K si ei ti) →
    Block g K s e t ∧ Near (𝓝 (score full g s e t)) (score full gi si ei ti)

/-- Freeze a model near time t. -/
def Frozen (full : Bool) (K : Set (V 3)) (gi : Hy Met) (t : Hy ℝ) (ν : ℝ) : Prop :=
  ∃ (r : Hy ℝ) (x : ℝ) (g : Met), Near (𝓝 x) (t - r) ∧
    Tracks full K (shift r gi) g ∧ Test full ν g K

/-- It suffices to test at ends of time. Split blocks at zero. -/
def Ends (full : Bool) (K : Set (V 3)) (gi : Hy Met) (t : Hy ℝ) (ν : ℝ) : Prop :=
  ∃ (r : Hy ℝ) (x : ℝ) (g : Met), Near (𝓝 x) (t - r) ∧
    Tracks full K (shift r gi) g ∧ (Near atTop |t| → Test full ν g K)

theorem Frozen.ends {gi : Hy Met} {t : Hy ℝ} (h : Frozen full K gi t ν) :
    Ends full K gi t ν := by
  obtain ⟨r, x, g, hx, a, b⟩ := h
  exact ⟨r, x, g, hx, a, fun _ => b⟩

/-- w has increments with slope ≥ ν in the shadow on bounded suffixes ending at t. -/
def Lower (w : Hy (ℝ → ℝ)) (t : Hy ℝ) (ν : ℝ) : Prop :=
  ∀ ⦃s : Hy ℝ⦄, Ev (s ≤ t) → ∀ d : ℝ, Near (𝓝 d) (t - s) →
    ∀ b < ν, Ev (b * (t - s) ≤ w t - w s)

-- score backward directly for every suffix

private def excess (full : Bool) (g : Met) (w : ℝ → ℝ) (a : ℝ) (e : Phase) (s t : ℝ) :=
  score full g t (pRay g a e t) s - (w t - w s)

private theorem Block.subadd {w : ℝ → ℝ} (h : Block g K s e t) :
    SubaddFrom s t (excess full g w s e) := by
  intro u hu v hv
  have h₁ := h.sub (mem_uIcc.mpr (.inl hu))
  have h₂ := h₁.sub (mem_uIcc.mpr (.inl hv))
  have h₃ := score_sub (full := full) (h₁.change h₂).lives h₁.rev.lives
  rw [h₁.lives.p_comp h₂.lives] at h₃
  unfold excess
  rarith [h₃]

private theorem blocks_center {gi : Hy Met}
    {a b t : Hy ℝ} {ei : Hy Phase}
    (hK : IsCompact K) (h : Ev (Block gi K a ei b)) (ht : Ev (t ∈ Icc a b))
    (hf : Ends full K gi t ν) :
    ∃ (g : Met) (x : ℝ) (e : Phase), (Near atTop |t| → Test full ν g K) ∧
      ∀ (s : Hy ℝ), Ev (s ∈ Icc a b) → ∀ d : ℝ, Near (𝓝 d) (t - s) →
        Block g K x e (x - d) ∧ Near (𝓝 (score full g x e (x - d)))
          (score full gi t (pRay gi a ei t) s) := by
  obtain ⟨r, x, g, hx, htr, hg⟩ := hf
  have ht' : Ev (Block gi K a ei t) :=
    (h.and ht).mono fun h => h.1.sub (mem_uIcc.mpr (.inl h.2))
  have hmem : Ev (pRay gi a ei t ∈ K ×ˢ {y | rad y = 1}) :=
    ht'.mono fun h => ⟨h.rev.start, h.rev.unit⟩

  obtain ⟨e, -, he⟩ := (hK.prod (isCompact_rad_eq 1)).ultrafilter_le_nhds'
    (ultra.map (fun _ : UIdx => pRay gi a ei t)) hmem
  have he' : Near (𝓝 e) (pRay gi a ei t) := he
  refine ⟨g, x, e, hg, fun s hs d hd => ?_⟩
  have hs' : Near (𝓝 (x - d)) (s - r) :=
    (hx.tendsto.sub hd.tendsto).congr' (Eventually.of_forall fun _ => by rarith)
  have hb : Ev (Block (shift r gi) K (t - r) (pRay gi a ei t) (s - r)) := by
    filter_upwards [ht', h, hs] with i ht h hs
    rw [block_shift, sub_add_cancel, sub_add_cancel]
    exact ht.change (h.sub (mem_uIcc.mpr (.inl hs)))
  simpa only [score_shift, sub_add_cancel] using htr hx he' hs' hb

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.exists_large_duration {b b' : ℝ} (h : b < b') (C : ℝ) :
    ∃ d : ℝ, 1 ≤ d ∧ C + b * d + 1 < b' * d := by
  obtain ⟨d, h₁, h₂⟩ := exists_gt (max 1 ((C + 1) / (b' - b))) |>.imp (fun _ => max_lt_iff.mp)
  exact ⟨d, h₁.le, by rarith [(div_lt_iff₀ (sub_pos.mpr h)).mp h₂]⟩

private theorem windows {gi : Hy Met} {w : Hy (ℝ → ℝ)}
    (hK : IsCompact K)
    (hf : ∀ t, ∃ ν, Ends full K gi t ν ∧ Lower w t ν)
    (a : Hy ℝ) (ei : Hy Phase) (b : Hy ℝ) (side : Ev (0 ≤ a ∨ b ≤ 0))
    (h : Ev (Block gi K a ei b)) :
    Windows a b (excess full gi w a ei) := by
  intro t ht
  obtain ⟨ν, hf', hl⟩ := hf t
  obtain ⟨g, x, e, hg, center⟩ := blocks_center hK h ht hf'
  constructor
  · intro s hs d hd
    have hs' : Ev (s ∈ Icc a b) :=
      (hs.and ht).mono fun h => ⟨h.1.1, h.1.2.trans h.2.2⟩
    obtain ⟨v, hv⟩ := exists_lt ν
    have htend := (center s hs' d hd).2.tendsto.sub (hd.tendsto.const_mul v)
    refine ⟨score full g x e (x - d) - v * d + 1, ?_⟩
    filter_upwards [htend.eventually (ge_mem_nhds (lt_add_one _)),
      hl (hs.mono fun h => h.2) d hd v hv]
      with i h l
    exact (sub_le_sub_left l _).trans h

  · intro h₁ h₂
    have hm (d : ℝ) : Ev (t - d ∈ Icc a b) := by
      filter_upwards [near_atTop.mp h₁ d, near_atTop.mp h₂ (-d)] with i ha hb
      exact ⟨by rarith [ha], by rarith [hb]⟩
    have hd (d : ℝ) : Near (𝓝 d) (t - (t - d)) := by
      simp only [sub_sub_cancel, Near]
      exact tendsto_const_nhds
    have hall (u : ℝ) : Block g K x e u := by
      simpa using (center (t - (x - u)) (hm _) _ (hd _)).1
    have inf : Near atTop |t| := by
      refine near_atTop.mpr fun d => ?_
      filter_upwards [near_atTop.mp h₁ d, near_atTop.mp h₂ d, side] with i ha hb hs
      rcases hs with ha' | hb'
      · exact ha.trans ((sub_le_self _ ha').trans (le_abs_self _))
      · exact hb.trans ((sub_le_sub_right hb' _).trans (by rw [zero_sub]; exact neg_le_abs _))
    obtain ⟨r, hr, C, hbd⟩ := hg inf x e hall
    obtain ⟨v, hrv, hv⟩ := exists_between hr
    obtain ⟨d, hd₁, hd'⟩ := exists_large_duration hrv C
    have hgood : score full g x e (x - d) - v * d < -1 := by rarith [hbd d hd₁, hd']
    refine ⟨d, hd₁, ?_⟩
    have hlo := hl (Ev.of_forall (sub_le_self t (zero_le_one.trans hd₁))) d (hd d) v hv
    have htend := (center (t - d) (hm d) d (hd d)).2.tendsto.sub ((hd d).tendsto.const_mul v)
    filter_upwards [htend.eventually (ge_mem_nhds hgood), hlo] with i h l
    exact (sub_le_sub_left l _).trans h

/-- Transfer criterion. Pay the increments of w; at end windows its local
slope must suffice as a strict trapped rate in some comparison model. -/
theorem rate_transfer_ends {gi : Hy Met} {w : Hy (ℝ → ℝ)}
    (hK : IsCompact K) (hν : 0 < ν)
    (hf : ∀ t, ∃ v, Ends full K gi t v ∧ Lower w t v)
    (hw : Ev (∃ C, ∀ s t, w t - w s ≤ C + ν * (t - s))) :
    Ev (Rate full ν gi K) := by
  obtain ⟨δ, hδ, D, hd⟩ :=
    uniform_of_windows (fun a e b => Block gi K a e b ∧ (0 ≤ a ∨ b ≤ 0))
      (excess full gi w) (fun a e b _ h =>
        ⟨h.mono (fun h => h.1.subadd), windows hK hf a e b h.right h.left⟩)
  filter_upwards [hw, hd] with i hw hd
  obtain ⟨C, hw⟩ := hw
  have half {s e t} (hle : s ≤ t) (side : 0 ≤ s ∨ t ≤ 0) (h : Block gi K s e t) :
      score full gi s e t ≤ C + D + (ν - δ) * (t - s) := by
    specialize hd s e t hle ⟨h, side⟩
    dsimp only [excess] at hd
    rw [h.score_rev] at hd
    rarith [hd, hw s t]
  refine rate_of_le hν (sub_lt_self ν hδ) (max (C + D) (C + D + (C + D)))
    (fun s e t hle h => ?_)
  by_cases side : 0 ≤ s ∨ t ≤ 0
  · exact (half hle side h).trans (add_le_add_left (le_max_left ..) _)
  push Not at side
  have h₀ := h.sub (mem_uIcc.mpr (.inl ⟨side.1.le, side.2.le⟩))
  refine (score_sub h₀.lives h.lives).trans ((add_le_add
    (half side.1.le (.inr le_rfl) h₀) (half side.2.le (.inl le_rfl) (h₀.change h))).trans ?_)
  rarith [le_max_right (C + D) (C + D + (C + D))]

/-- Variant testing everywhere. -/
theorem rate_transfer {gi : Hy Met} {w : Hy (ℝ → ℝ)}
    (hK : IsCompact K) (hν : 0 < ν)
    (hf : ∀ t, ∃ v, Frozen full K gi t v ∧ Lower w t v)
    (hw : Ev (∃ C, ∀ s t, w t - w s ≤ C + ν * (t - s))) :
    Ev (Rate full ν gi K) := by
  exact rate_transfer_ends hK hν (fun t => (hf t).imp fun _ h => ⟨h.1.ends, h.2⟩) hw

theorem rate_transfer_ends_const {gi : Hy Met}
    (hK : IsCompact K) (hν : 0 < ν)
    (hf : ∀ t, Ends full K gi t ν) :
    Ev (Rate full ν gi K) := by
  refine rate_transfer_ends (w := fun t => ν * t) hK hν (fun t =>
    ⟨_, hf t, fun s hs _ _ _ hb => hs.mono fun h => ?_⟩)
      (Ev.of_forall ⟨0, by simp [mul_sub]⟩)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr h)

theorem rate_transfer_ends_lattice {gi : Hy Met} {p : ℝ}
    (hK : IsCompact K) (hν : 0 < ν) (hp : 0 < p)
    (hf : ∀ j : Hy ℤ, ∃ g,
      Tracks full K (shift (j • p) gi) g ∧ (Near atTop |j| → Test full ν g K)) :
    Ev (Rate full ν gi K) := by
  apply rate_transfer_ends_const hK hν
  intro t
  have hj : Ev (∃ j : ℤ, t - j • p ∈ Icc 0 p) := by
    apply Ev.of_forall
    intro i
    obtain ⟨j, h⟩ := (existsUnique_sub_zsmul_mem_Ico hp t 0).exists
    rw [zero_add] at h
    exact ⟨j, h.1, h.2.le⟩
  obtain ⟨j, hj⟩ := ev_exists.mp hj
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (ultra.map (fun _ : UIdx => t - j • p)) hj
  obtain ⟨g, hg⟩ := hf j
  refine ⟨j • p, x, g, hx, hg.1, fun h => hg.2 (near_atTop.mpr fun n => ?_)⟩
  filter_upwards [hj, near_atTop.mp h (n * p + p)] with i hj hi
  have h : (n : ℝ) ≤ (|j| : ℤ) := by
    apply le_of_mul_le_mul_right _ hp
    rw [Int.cast_abs, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp, ← zsmul_eq_mul p j]
    have hh := abs_sub_abs_le_abs_sub t (j • p)
    rw [abs_of_nonneg hj.1] at hh
    rarith [hi, hh, hj.2]
  exact_mod_cast h

theorem rate_transfer_const {gi : Hy Met}
    (hK : IsCompact K) (hν : 0 < ν)
    (hf : ∀ t, Frozen full K gi t ν) :
    Ev (Rate full ν gi K) := by
  exact rate_transfer_ends_const hK hν fun t => (hf t).ends

theorem rate_transfer_lattice {gi : Hy Met} {p : ℝ}
    (hK : IsCompact K) (hν : 0 < ν) (hp : 0 < p)
    (hf : ∀ j : Hy ℤ, ∃ g,
      Tracks full K (shift (j • p) gi) g ∧ Test full ν g K) :
    Ev (Rate full ν gi K) := by
  exact rate_transfer_ends_lattice hK hν hp fun j => (hf j).imp fun _ h => ⟨h.1, fun _ => h.2⟩

theorem Tracks.congr {gi gi' : Hy Met} (h : Tracks full K gi g) (he : Ev (gi = gi')) :
    Tracks full K gi' g := by
  intro si ei ti s e t hs he' ht hbl
  obtain ⟨hb, hc⟩ := h hs he' ht (by
    filter_upwards [he, hbl] with i he hb
    rwa [he])
  refine ⟨hb, hc.tendsto.congr' ?_⟩
  filter_upwards [he] with i he
  rw [he]

theorem rate_transfer_periodic {gi : Hy Met} {p : ℝ}
    (hK : IsCompact K) (hν : 0 < ν) (hp : 0 < p) (he : Ev (shift p gi = gi))
    (hf : Tracks full K gi g) (ht : Test full ν g K) :
    Ev (Rate full ν gi K) := by
  apply rate_transfer_lattice hK hν hp
  intro j
  refine ⟨g, hf.congr ?_, ht⟩
  filter_upwards [he] with i hi
  have h : Function.Periodic (fun t => shift t gi) p :=
    fun t => by simp only [← shift_shift, hi]
  simpa using (h.zsmul j 0).symm

/-! ## Germ invariance -/

private theorem ev_phase {U : Set (V 4)}
    (ht : Through g U s e t) (ho : IsOpen U) :
    ∀ᶠ y in 𝓝 e, Through g U s y t :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    (ht.eventually ho)

variable {h : Met}

private theorem congr_one
    (he : ∀ z ∈ tube K, h =ᶠ[𝓝 z] g) (ht : Through g (tube K) s e t) :
    Through h (tube K) s e t ∧ mult h s e t = mult g s e t ∧
      phaseD (pRay h) s e t = phaseD (pRay g) s e t := by
  obtain ⟨ht', hr⟩ := ht.congr he
  refine ⟨ht', by simp only [mult, hr], ?_⟩
  let U := {z | h =ᶠ[𝓝 z] g}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr (fun _ hz => eventually_eventually_nhds.mpr hz)
  have ht'' : Through g U s e t := ht.mono he
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [ev_phase ht'' ho] with y hy
  exact congrArg normed (hy.congr (fun _ h => h)).2

theorem freqBound_congr (he : ∀ z ∈ tube K, h =ᶠ[𝓝 z] g) {b C : ℝ}
    (hf : FreqBound b C h K) :
    FreqBound b C g K := by
  intro s e t ht
  obtain ⟨ht', hm, -⟩ := congr_one he ht
  rw [← hm]
  exact hf ht'

theorem calmBound_congr (he : ∀ z ∈ tube K, h =ᶠ[𝓝 z] g) {b C : ℝ}
    (hf : CalmBound b C h K) :
    CalmBound b C g K := by
  refine ⟨freqBound_congr he hf.freq, fun s e t ht hu => ?_⟩
  obtain ⟨ht', -, hd⟩ := congr_one he ht
  rw [← hd]
  exact hf.phase ht' hu

/-! ## Time-slice isometries

A pure spatial change, with possible reversal of time.
-/

structure Slice where
  φ : V 3 → V 3
  ψ : V 3 → V 3
  left : Function.LeftInverse ψ φ
  sign : ℝ
  abs_sign : |sign| = 1

namespace Slice
open scoped _root_.Matrix

variable (S : Slice)
def lift (z : V 4) : V 4 := tx (S.sign * z 0) (S.φ (sp z))

structure Good (g h : Met) (z : V 4) : Prop where
  source : Regular g z
  target : Regular h (S.lift z)
  cd : ContDiffAt ℝ 2 S.φ (sp z)
  cdb : ContDiffAt ℝ 1 S.ψ (S.φ (sp z))
  eqn : g =ᶠ[𝓝 z] fun y => pull (h (S.lift y)) (jacmat S.lift y)

def change : Change := ⟨S.lift, fun _ => 1, S.sign⟩

theorem sq_sign : S.sign ^ 2 = 1 := by rw [← sq_abs, S.abs_sign, one_pow]

variable {S} {z : V 4}

namespace Good
variable (hz : S.Good g h z)
include hz

theorem cd_lift : ContDiffAt ℝ 2 S.lift z :=
  (contDiffAt_const.mul (contDiff_apply ℝ ℝ _).contDiffAt).tx
    (hz.cd.comp z (spCLM 3).contDiff.contDiffAt)

theorem jac (v : V 4) :
    S.change.jac z *ᵥ v = tx (S.sign * v 0) (fderiv ℝ S.φ (sp z) (sp v)) := by
  have hd := (hz.cd.differentiableAt (by decide)).hasFDerivAt.comp z (spCLM 3).hasFDerivAt
  have hd' := (txCLE 3).hasFDerivAt.comp z
    (((hasFDerivAt_apply 0 z).const_mul S.sign).prodMk hd)
  rw [Change.jac, jacmat_mulVec]
  exact DFunLike.congr_fun hd'.fderiv v

theorem toAt : S.change.At g h z := by
  refine ⟨hz.source, hz.target, hz.cd_lift, contDiffAt_const, zero_lt_one, S.sq_sign, ?_, ?_⟩
  · filter_upwards [hz.eqn] with y hy
    simp only [hy, Change.metric, Change.frame, Change.jac, change, one_smul]
  · obtain ⟨v, hv⟩ := hz.source.sliced.good.exists_time
    refine ⟨v, hv, ?_⟩
    rw [hz.jac, tx_zero, ← mul_assoc]
    change 0 < S.sign * S.sign * v 0
    rw [← pow_two, S.sq_sign, one_mul]
    exact hv.2

theorem eventually : ∀ᶠ y in 𝓝 z, S.Good g h y := by
  have hs : ContinuousAt sp z := (spCLM 3).continuous.continuousAt
  filter_upwards [hz.source.eventually, hz.cd_lift.continuousAt.eventually hz.target.eventually,
    hs.eventually (hz.cd.eventually (by decide)),
    (hz.cd.continuousAt.comp hs).eventually (hz.cdb.eventually (by decide)),
    eventually_eventually_nhds.mpr hz.eqn]
    with y h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

theorem back_dot (q v : V 3) :
    S.change.back h z q ⬝ᵥ v = S.sign * (q ⬝ᵥ fderiv ℝ S.φ (sp z) v) := by
  have hx : ∀ x : V 4, sp x ⬝ᵥ v = x ⬝ᵥ tx 0 v := by intro; simp [dot_tx]
  rw [Change.back, hx, smul_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    hz.jac, dot_tx, tx_zero, mul_zero, mul_zero, zero_add, sp_tx, sp_wav]
  rfl

theorem back_coord (q : V 3) (i : Fin 3) :
    S.change.back h z q i = S.sign * (q ⬝ᵥ fderiv ℝ S.φ (sp z) (Pi.single i 1)) := by
  simpa using hz.back_dot q (Pi.single i 1)

theorem push_eq [ChangeAPI] {z' : V 4} (hz' : S.Good g h z') (he : sp z = sp z') (p : V 3) :
    S.change.push g z p = S.change.push g z' p := by
  have hb : S.change.back h z = S.change.back h z' := by
    funext q i
    rw [hz.back_coord, hz'.back_coord, he]
  rw [← hz'.toAt.push_back (S.change.push g z p), ← hb, hz.toAt.back_push]

end Good

variable (S)
def region (g h : Met) : Set (V 4) := {z | S.Good g h z ∧ S.Good g h (tx 0 (sp z))}

theorem isOpen_region : IsOpen (S.region g h) :=
  isOpen_iff_mem_nhds.mpr fun _ hz => hz.1.eventually.and <|
    (continuousAt_const.tx (spCLM 3).continuous.continuousAt).eventually hz.2.eventually

theorem time (x : V 3) : S.change.time (tx s x) = S.sign * s := by
  simp [Change.time, change, lift]

def out (g : Met) (e : Phase) : Phase :=
  (S.φ e.1, S.change.push g (tx 0 e.1) e.2)

def go (g : Met) (e : Phase) : Phase :=
  normed (S.out g e)

def back (h : Met) (e : Phase) : Phase :=
  normed (S.ψ e.1, S.change.back h (tx 0 (S.ψ e.1)) e.2)

variable {S}

theorem at_zero (hz : tx s e.1 ∈ S.region g h) : S.Good g h (tx 0 e.1) := by
  simpa using hz.2

variable [ChangeAPI]

theorem phase (hz : tx s e.1 ∈ S.region g h) : S.change.phase g s e = S.out g e :=
  Prod.ext (by simp [Change.phase, change, lift, out])
    (hz.1.push_eq (at_zero hz) (by simp) _)

section
variable (hz : S.Good g h (tx 0 e.1))
include hz

theorem out_ne (he : e.2 ≠ 0) : (S.out g e).2 ≠ 0 := hz.toAt.push_ne he

theorem out_scale (he : e.2 ≠ 0) :
    S.out g (normed e) = rescale (rad e.2)⁻¹ (S.out g e) :=
  Prod.ext rfl (hz.toAt.push_smul (inv_pos.mpr (rad_pos_iff.mpr he)).le _)

theorem go_normed (he : e.2 ≠ 0) :
    S.go g (normed e) = S.go g e := by
  rw [go, out_scale hz he, normed_rescale (inv_pos.mpr (rad_pos_iff.mpr he)), go]

theorem rad_go (he : e.2 ≠ 0) : rad (S.go g e).2 = 1 :=
  rad_normed (out_ne hz he)

theorem back_go (he : e.2 ≠ 0) : S.back h (S.go g e) = normed e := by
  let r := (rad (S.out g e).2)⁻¹
  have hr : 0 < r := inv_pos.mpr (rad_pos_iff.mpr (out_ne hz he))
  change normed (S.ψ (S.φ e.1), S.change.back h (tx 0 (S.ψ (S.φ e.1)))
    (r • S.change.push g (tx 0 e.1) e.2)) = _
  rw [S.left, hz.toAt.back_smul hr.le, hz.toAt.back_push]
  exact normed_rescale hr e

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

theorem cd_out (he : e.2 ≠ 0) : ContDiffAt ℝ 1 (S.out g) e := by
  have hc : ContDiffAt ℝ 2 S.φ e.1 := by simpa using hz.cd
  have hd := hz.toAt.cd_push (k := 1) hz.cd_lift (hz.source.cd.of_le (by decide)) he
  have hi : ContDiffAt ℝ 1 (fun y => (tx 0 y.1, y.2)) e :=
    (contDiffAt_const.tx contDiffAt_fst).prodMk contDiffAt_snd
  exact ((hc.of_le (by decide)).comp e contDiffAt_fst).prodMk
    (hd.comp (f := fun y => (tx 0 y.1, y.2)) e hi)

theorem cd_go (he : e.2 ≠ 0) : ContDiffAt ℝ 1 (S.go g) e :=
  (cd_normed (out_ne hz he)).comp e (cd_out hz he)

theorem cd_back (he : e.2 ≠ 0) : ContDiffAt ℝ 1 (S.back h) (S.go g e) := by
  let a := S.go g e
  have ha : a.2 ≠ 0 := rad_pos_iff.mp (one_pos.trans_eq (rad_go hz he).symm)
  have hz' : S.Good g h (tx 0 (S.ψ a.1)) := by
    change S.Good g h (tx 0 (S.ψ (S.φ e.1)))
    rwa [S.left]
  have hc : ContDiffAt ℝ 1 S.ψ a.1 := by simpa [a, go, out] using hz.cdb

  have hi := hc.comp a contDiffAt_fst
  have hd := hz'.toAt.cd_back (k := 1) hz'.cd_lift (hz'.target.cd.of_le (by decide)) ha
  have hb := hi.prodMk (hd.comp (f := fun y => (tx 0 (S.ψ y.1), y.2)) a
    ((contDiffAt_const.tx hi).prodMk contDiffAt_snd))
  exact (cd_normed (hz'.toAt.back_ne ha)).comp a hb

end

section
variable {U : Set (V 4)}

theorem map (ht : Through g U s e t) (hu : U ⊆ S.region g h) :
    Through h (S.lift '' U) (S.sign * s) (S.go g e) (S.sign * t) := by
  rw [go, through_normed, ← phase (hu ht.start)]
  simpa only [time] using! ht.map (fun _ hz => (hu hz).1.toAt)

variable (ht : Through g (S.region g h) s e t)
include ht

theorem out_ray :
    ray h (S.sign * s) (S.out g e) (S.sign * t) = S.out g (ray g s e t) := by
  rw [← phase ht.start, ← phase ht.finish]
  simpa only [time] using ht.ray_map (fun _ hz => hz.1.toAt)

theorem go_pRay :
    pRay h (S.sign * s) (S.go g e) (S.sign * t) = S.go g (pRay g s e t) := by
  rw [go, pRay_normed, pRay, out_ray ht, pRay,
    go_normed (at_zero ht.finish) ht.lives.finish.2, go]

theorem back_pRay :
    S.back h (pRay h (S.sign * s) (S.go g e) (S.sign * t)) = pRay g s e t := by
  rw [go_pRay ht, back_go (at_zero ht.p_rev.start) ht.p_rev.lives.start.2,
    normed_eq ht.lives.rad_pRay]

theorem phase_deriv :
    phaseD (pRay g) s e t =
      fderiv ℝ (S.back h) (S.go g (pRay g s e t)) ∘L
        (phaseD (pRay h) (S.sign * s) (S.go g e) (S.sign * t) ∘L fderiv ℝ (S.go g) e) := by
  have h₁ := ((cd_go (at_zero ht.start) ht.lives.start.2).differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := phaseD_deriv (map ht (Subset.refl _)).lives.p_cd1
  have h₃ := ((cd_back (at_zero ht.p_rev.start)
    ht.p_rev.lives.start.2).differentiableAt one_ne_zero).hasFDerivAt
  rw [← go_pRay ht] at h₃ ⊢
  refine ((h₃.comp (f := fun y => pRay h (S.sign * s) (S.go g y) (S.sign * t))
    e (h₂.comp e h₁)).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [ev_phase ht S.isOpen_region] with y hy
  exact (back_pRay hy).symm

end

def fee (S : Slice) (g : Met) (e : Phase) := log (rad (S.out g e).2)

theorem log_mult (ht : Through g (S.region g h) s e t) (he : rad e.2 = 1) :
    log (mult g s e t) =
      log (mult h (S.sign * s) (S.go g e) (S.sign * t)) -
        S.fee g e + S.fee g (pRay g s e t) := by
  have h₀ := rad_pos_iff.mpr ht.lives.finish.2
  have h₁ := rad_pos_iff.mpr (out_ne (at_zero ht.start) ht.lives.start.2)
  have h₂ := rad_pos_iff.mpr (out_ne (at_zero ht.finish) ht.lives.finish.2)
  rw [go, mult_normed, mult, he, one_div, log_inv, mult, out_ray ht, log_div h₁.ne' h₂.ne',
    fee, fee, pRay, out_scale (at_zero ht.finish) ht.lives.finish.2,
    rescale, rad_smul, abs_of_pos (inv_pos.mpr h₀), log_mul (inv_ne_zero h₀.ne') h₂.ne', log_inv]
  rarith

private theorem bounds (hK : IsCompact K) (hr : tube K ⊆ S.region g h) :
    ∃ D : ℝ, ∀ e : Phase, e.1 ∈ K → rad e.2 = 1 →
      |S.fee g e| ≤ D ∧ ‖fderiv ℝ (S.go g) e‖ ≤ exp D ∧
        ‖fderiv ℝ (S.back h) (S.go g e)‖ ≤ exp D := by
  let f (e : Phase) := max |S.fee g e| (max ‖fderiv ℝ (S.go g) e‖
    ‖fderiv ℝ (S.back h) (S.go g e)‖)
  have hc : ContinuousOn f (K ×ˢ {v | rad v = 1}) := by
    rintro e ⟨he, hv⟩
    have he' : e.2 ≠ 0 := rad_pos_iff.mp (one_pos.trans_eq (show rad e.2 = 1 from hv).symm)
    have hz := (hr (show tx 0 e.1 ∈ tube K by simpa [tube])).1
    have hg := cd_go hz he'
    refine ContinuousAt.continuousWithinAt (ContinuousAt.sup (ContinuousAt.abs ?_)
      ((hg.continuousAt_fderiv one_ne_zero).norm.sup
        (((cd_back hz he').continuousAt_fderiv one_ne_zero).comp hg.continuousAt).norm))
    exact (continuous_rad.continuousAt.comp (cd_out hz he').continuousAt.snd).log
      (rad_pos_iff.mpr (out_ne hz he')).ne'
  obtain ⟨D, hD⟩ := (hK.prod (isCompact_rad_eq 1)).bddAbove_image hc
  refine ⟨D, fun e he hv => ?_⟩
  have hd : f e ≤ D := hD (mem_image_of_mem _ ⟨he, hv⟩)
  have hle : D ≤ exp D := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  exact ⟨(max_le_iff.mp hd).1, max_le_iff.mp ((max_le_iff.mp hd).2.trans hle)⟩

theorem rate {L : Set (V 3)} (hh : Rate full ν h L)
    (hg : ∀ z ∈ tube K, S.Good g h z) (hm : MapsTo S.φ K L) (hK : IsCompact K) :
    Rate full ν g K := by
  obtain ⟨b, hb, C, hh⟩ := hh
  have hr : tube K ⊆ S.region g h :=
    fun _ hz => ⟨hg _ hz, hg _ (by simpa [tube] using hz)⟩
  have him : S.lift '' tube K ⊆ tube L := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [tube, lift] using hm hz
  obtain ⟨D, hD⟩ := bounds hK hr
  have key (s : ℝ) (e : Phase) (t : ℝ) (ht : Block g K s e t) :
      |log (mult g s e t)| ≤ 2 * D + C + b * |t - s| ∧
      (full = true → gain g s e t ≤ exp (2 * D + C + b * |t - s|)) := by
    have hu := ht.through.mono hr
    have hb := hh _ _ _ ⟨(map ht.through hr).mono him,
      rad_go (at_zero hu.start) ht.lives.start.2⟩
    rw [← mul_sub, abs_mul, S.abs_sign, one_mul] at hb
    obtain ⟨hl, hd⟩ := charge_le.mp hb

    obtain ⟨hf₁, h₁, -⟩ := hD _ ht.start ht.unit
    obtain ⟨hf₂, -, h₂⟩ := hD _ ht.rev.start ht.rev.unit
    constructor
    · rw [log_mult hu ht.unit]
      refine (abs_add_le ..).trans ((add_le_add
        ((abs_sub ..).trans (add_le_add hl hf₁)) hf₂).trans ?_)
      rarith
    · intro hfull
      rw [show 2 * D + C + b * |t - s| = D + ((C + b * |t - s|) + D) by rarith,
        exp_add, exp_add (C + _) D, gain, phase_deriv hu]
      refine (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul h₂ ?_
        (norm_nonneg _) (exp_pos _).le)
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul (hd hfull).1 h₁
        (norm_nonneg _) (exp_pos _).le)
  refine ⟨b, hb, 2 * D + C, fun s e t ht => ?_⟩
  obtain ⟨hl, hd⟩ := key _ _ _ ht
  refine charge_le.mpr ⟨hl, fun hf => ⟨hd hf, ?_⟩⟩
  rw [abs_sub_comm]
  exact (key _ _ _ ht.rev).2 hf

end Slice

theorem Rate.spatial [ChangeAPI] {L : Set (V 3)} (hh : Rate full ν h L)
    (φ ψ : V 3 → V 3)
    (hφ : ∀ x ∈ K, ContDiffAt ℝ 2 φ x)
    (hψ : ∀ x ∈ K, ContDiffAt ℝ 1 ψ (φ x))
    (hl : Function.LeftInverse ψ φ)
    (hm : MapsTo φ K L) (hK : IsCompact K)
    (he : let f := fun z : V 4 => tx (z 0) (φ (sp z))
      ∀ z ∈ tube K, Regular g z ∧ Regular h (f z) ∧
        g =ᶠ[𝓝 z] fun y => pull (h (f y)) (jacmat f y)) :
    Rate full ν g K := by
  let S : Slice := ⟨φ, ψ, hl, 1, abs_one⟩
  have eq : S.lift = fun z => tx (z 0) (φ (sp z)) := by
    ext; simp [Slice.lift, S]
  refine Slice.rate (S := S) hh (fun z hz => ?_) hm hK
  obtain ⟨hg, hr, he⟩ := he z hz
  exact ⟨hg, by rw [eq]; exact hr, hφ _ hz, hψ _ hz, by rw [eq]; exact he⟩

end Chamber

open Bichar Chamber

def reverseTime (z : V 4) : V 4 := tx (-z 0) (sp z)

def reversePhase (e : Phase) : Phase := (e.1, -e.2)

private def revSlice : Slice := ⟨id, id, fun _ => rfl, -1, by simp⟩

private theorem lift_revSlice : revSlice.lift = reverseTime := by
  funext z
  simp [revSlice, Slice.lift, reverseTime]

section
variable [ChangeAPI] {g h : Met} {K : Set (V 3)} {s t : ℝ} {e : Phase}

private theorem phase_revSlice (hz : revSlice.Good g h (tx s e.1)) :
    revSlice.change.phase g s e = reversePhase e := by
  have hb : revSlice.change.back h (tx s e.1) (-e.2) = e.2 := by
    funext i
    rw [hz.back_coord]
    simp [revSlice]
  refine Prod.ext
    (by simp [Change.phase, Slice.change, lift_revSlice, reverseTime, reversePhase]) ?_
  change revSlice.change.push g (tx s e.1) e.2 = -e.2
  have hh := hz.toAt.push_back (-e.2)
  rwa [hb] at hh

theorem through_reverse
    (he : ∀ z : V 4, sp z ∈ K → Regular g z ∧ Regular h (reverseTime z) ∧
      g =ᶠ[𝓝 z] fun y => pull (h (reverseTime y)) (jacmat reverseTime y))
    (ht : Through g {z | sp z ∈ K} s e t) :
    Through h {z | sp z ∈ K} (-s) (reversePhase e) (-t) ∧
      ray h (-s) (reversePhase e) (-t) = reversePhase (ray g s e t) := by
  rw [← lift_revSlice] at he
  have hg : ∀ z : V 4, sp z ∈ K → revSlice.Good g h z := by
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := he z hz
    exact ⟨h₁, h₂, contDiffAt_id, contDiffAt_id, h₃⟩
  have hu := ht.map (fun z hz => (hg z hz).toAt)
  have hr := ht.ray_map (fun z hz => (hg z hz).toAt)
  rw [phase_revSlice (hg _ ht.finish)] at hr
  rw [phase_revSlice (hg _ ht.start), Slice.time, Slice.time,
    show revSlice.sign = -1 from rfl, neg_one_mul, neg_one_mul] at hu hr
  refine ⟨hu.mono ?_, hr⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa [Slice.change, lift_revSlice, reverseTime] using hz

theorem Freq.reverse_time {ν : ℝ} (hh : Freq ν h K)
    (he : ∀ z : V 4, sp z ∈ K → Regular g z ∧ Regular h (reverseTime z) ∧
      g =ᶠ[𝓝 z] fun y => pull (h (reverseTime y)) (jacmat reverseTime y)) :
    Freq ν g K := by
  obtain ⟨b, hb, D, hh⟩ := hh
  refine ⟨b, hb, D, fun s e t ht => ?_⟩
  obtain ⟨hu, hr⟩ := through_reverse he ht
  have hx := hh hu
  rw [mult, hr, show -t - -s = -(t - s) by rarith, abs_neg] at hx
  simpa [mult, reversePhase] using hx

end

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

def reverseMet (h : Met) : Met :=
  fun z => pull (h (reverseTime z)) (jacmat reverseTime z)

theorem reverse_involutive : Function.Involutive reverseTime :=
  fun z => by simp [reverseTime]

def reverseCLE : V 4 ≃L[ℝ] V 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := reverseTime
      invFun := reverseTime
      left_inv := reverse_involutive
      right_inv := reverse_involutive
      map_add' := by
        intro x y
        simp only [reverseTime, Pi.add_apply, neg_add, ← tx_add, sp_add]
      map_smul' := by
        intro c x
        simp [reverseTime, ← tx_smul, sp_smul] }

theorem reverse_jac (z v : V 4) :
    jacmat reverseTime z *ᵥ v = reverseTime v := by
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun reverseCLE.hasFDerivAt.fderiv v

theorem reverse_jac_const (z y : V 4) : jacmat reverseTime z = jacmat reverseTime y :=
  Matrix.ext_of_mulVec_single (fun _ => by rw [reverse_jac, reverse_jac])

variable {h : Met} {z : V 4}

theorem sliced_reverse (hs : Sliced (h (reverseTime z))) :
    Sliced (reverseMet h z) := by
  have hi : (jacmat reverseTime z).det ≠ 0 := mulVec_injective_iff_det_ne.mp
    (fun _ _ he => reverse_involutive.injective (by simpa only [reverse_jac] using he))
  exact hs.pull_of_zero hi (fun v hv => by rw [reverse_jac]; simp [reverseTime, hv])

theorem regular_reverse (hr : Regular h (reverseTime z)) :
    Regular (reverseMet h) z := by
  have hc : ContDiffAt ℝ 2 reverseTime z := reverseCLE.contDiff.contDiffAt
  constructor
  · apply (hr.cd.comp z hc).pull
    rw [show jacmat reverseTime = fun _ => jacmat reverseTime z from
      funext fun _ => reverse_jac_const _ _]
    exact contDiffAt_const
  · filter_upwards [hc.continuousAt.eventually hr.sliced_near] with y hy
    exact sliced_reverse hy

theorem period_reverse {p : ℝ} (hp : Function.Periodic h (tx p 0)) :
    Function.Periodic (reverseMet h) (tx p 0) := by
  intro z
  have e : reverseTime (z + tx p 0) = reverseTime z - tx p 0 := by
    simp [reverseTime, sp_add, ← tx_sub]
    rw [add_comm, ← sub_eq_add_neg]
  rw [reverseMet, reverseMet, reverse_jac_const _ z, e, hp.sub_eq]

theorem temporal_rad_reverse {σ : ℝ} (hr : Regular h (reverseTime z))
    (ht : (Cone.ofSlice (h (reverseTime z))).temporal
      (σ • grad (fun y => rad (sp y)) (reverseTime z))) :
    (Cone.ofSlice (reverseMet h z)).temporal
      ((-σ) • grad (fun y => rad (sp y)) z) := by
  intro v hv hn
  have hc := ((regular_reverse hr).sliced.causal_iff).mp hv
  rw [reverseMet, bil_pull, reverse_jac] at hc
  have hc' : (Cone.ofSlice (h (reverseTime z))).causal (- reverseTime v) :=
    hr.sliced.causal_iff.mpr ⟨by simpa [bil_neg_neg] using hc.1, by simpa [reverseTime] using hc.2⟩
  have hn' : -reverseTime v ≠ 0 := neg_ne_zero.mpr ((map_ne_zero_iff _ reverseCLE.injective).mpr hn)
  specialize ht _ hc' hn'
  let f (y : V 4) := rad (sp y)
  have he : f ∘ reverseCLE = f := by
    funext y
    change rad (sp (reverseTime y)) = _
    simp [reverseTime, f]
  have hd : fderiv ℝ f z v = fderiv ℝ f (reverseTime z) (reverseTime v) := by
    have h := reverseCLE.comp_right_fderiv (f := f) (x := z)
    rw [he] at h
    exact DFunLike.congr_fun h v
  rw [smul_dotProduct, grad_dot, map_neg, smul_eq_mul, mul_neg, ← neg_mul] at ht
  rw [smul_dotProduct, grad_dot, smul_eq_mul, hd]
  exact ht

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping
