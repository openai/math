module

public import OAI.NumberTheory.BSD.C05.Var.Call.Control

/-!
# The charged call game

* Raw calls and their exposures
* The discretized game at positive shift
* Convergence to the raw game
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter hiding map_inf map_sup map_bot
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

open Tick
universe v

/-- Data for both raw and discretized calls. The charge points come
with degree matrices and sequences of presentations recovering both. -/
structure Game (C : Canvas P) where
  drop : C.Drop
  tilt : C.Tilt
  D : P.Swatch
  pd : P.PD D
  J : Type v
  [fin : Fintype J]
  pt : J → C.L
  a : J → ℝ
  nn : 0 ≤ a
  m : J → P.Swatch
  recover : ℕ → J → C.Cut
  lim_pt (j) : Tendsto (fun n => C.cut (recover n j)) atTop (𝓝 (pt j))
  lim_d (j) : Tendsto (fun n => C.d (recover n j)) atTop (𝓝 (m j))

attribute [instance] Game.fin

namespace Game

open Canvas

variable {C : Canvas P} (G : Game C)
variable {X Y : P.Swatch}

lemma dir : Dir (fun _ => G.D) G.D := .const G.pd.nonneg

/-! ### The raw game -/

def award (t : ℝ) (w : C.L) : ℝ :=
  Degree.receipt G.pt G.a w - t * len w

def raw (X : P.Swatch) (t : ℝ) (U : C.Cut) : ℝ :=
  X ⬝ₘ C.d U + G.award t (C.cut U)

/-- Underlying scalar degree. -/
def scalar (X : P.Swatch) : Degree C.L :=
  (C.draft.view X).fee G.pt G.a

/-- At PSD X, supremum of raw scores. -/
def H (X : P.Swatch) := (G.scalar X).call

lemma le_H (hX : 0 ≤ X) (t U) : G.raw X t U ≤ G.H X t := by
  rw [raw, award, ← add_sub_assoc]
  exact C.draft.le_call_fee G.pt G.a hX U t

lemma H_le (hX : 0 ≤ X) {t b} (h : ∀ U, G.raw X t U ≤ b) : G.H X t ≤ b := by
  refine C.draft.call_fee_le G.pt G.a hX fun U => ?_
  rw [add_sub_assoc]
  exact h U

/-- A strike exposing a cut and matrix. -/
structure Exposes (t : ℝ) (w : C.L) (m : P.Swatch) : Prop where
  eqn : G.H G.D t = G.D ⬝ₘ m + G.award t w
  near (U : Tick → C.Cut) :
    ((fun τ => G.raw G.D t (U τ)) ⇝ G.H G.D t) → (fun τ => C.cut (U τ)) ⇝ w
  greatest (U : Tick → C.Cut) (m' : P.Swatch) :
    ((fun τ => C.cut (U τ)) ⇝ w) → ((fun τ => C.d (U τ)) ⇝ m') → m' ≤ m

lemma continuous_award (t) : Continuous (G.award t) :=
  (Degree.continuous_receipt ..).sub (continuous_const.mul continuous_id.len)

lemma award_has_lim (t) (w : Tick → C.L) : ∃ a, (fun τ => G.award t (w τ)) ⇝ a := by
  obtain ⟨b,hb⟩ := exists_lim (f := fun τ => Degree.receipt G.pt G.a (w τ))
    ⟨_, Eventually.of_forall fun _ => Degree.receipt_nonneg ..⟩
    ⟨_, Eventually.of_forall fun _ => Degree.receipt_monotone _ _ le_top⟩
  obtain ⟨l,hl⟩ := len_has_lim w
  exact ⟨_, hb.sub (hl.const_mul t)⟩

lemma award_lip (t) (x y : C.L) :
    G.award t x - G.award t y ≤ (Degree.volumeFee G.a + |t|) * dist x y := by
  rw [award, award, sub_sub_sub_comm, dist_eq_d1, add_mul, ← mul_sub, sub_eq_add_neg]
  apply add_le_add
  · exact (Degree.receipt_diff_le ..).trans
      (mul_le_mul_of_nonneg_left (gap_le_d1 ..) (Degree.volumeFee_nonneg _))
  · apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_d1 ..) (abs_nonneg _)

lemma award_close {t a} {x y : Tick → C.L} (hy : (fun τ => G.award t (y τ)) ⇝ a)
    (h : (fun τ => dist (x τ) (y τ)) ⇝ 0) :
    (fun τ => G.award t (x τ)) ⇝ a := by
  have hl := h.const_mul (Degree.volumeFee G.a + |t|)
  rw [mul_zero] at hl
  refine hy.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun τ => ?_) hl)
  rw [dist_comm, Real.dist_eq]
  refine abs_le'.mpr ⟨G.award_lip .., ?_⟩
  rw [neg_sub, dist_comm]
  exact G.award_lip ..

/-! ### Capture consequences -/

variable {x y : Tick → P.Swatch} {U : Tick → C.Cut} {t : ℝ}

/-- A tame limit, after perturbing the presentations by rank o(1),
is dominated by a raw score limit. -/
lemma raw_limit (hx : Dir x X) (hX : P.PD X) {l a}
    (hl : (fun τ => C.dq τ (x τ) (U τ)) ⇝ l)
    (ha : (fun τ => G.award t (C.cut (U τ))) ⇝ a) :
    ∃ (V : Tick → C.Cut) (b : ℝ),
      ((fun τ => dist (C.cut (V τ)) (C.cut (U τ))) ⇝ 0) ∧
      ((fun τ => G.raw X t (V τ)) ⇝ b) ∧ l + a ≤ b ∧ b ≤ G.H X t := by
  obtain ⟨V,m,hd,hm,hb⟩ := capture_lim_zero G.drop hx hX (U := U) ⟨l,hl⟩
  have hraw := (dot_lim (tconst X) hm).add (G.award_close ha hd)
  exact ⟨V,_,hd,hraw,add_le_add (hb.le hl) le_rfl,
    le_of_tendsto hraw (Eventually.of_forall fun _ => G.le_H hX.nonneg _ _)⟩

lemma dq_award_ub (hx : Dir x X) (hX : P.PD X) (t) (U : Tick → C.Cut) :
    UB (fun τ => C.dq τ (x τ) (U τ) + G.award t (C.cut (U τ))) (G.H X t) := by
  obtain ⟨a,ha⟩ := G.award_has_lim t (fun τ => C.cut (U τ))
  have : UB (fun τ => C.dq τ (x τ) (U τ)) (G.H X t - a) := by
    refine UB.of_lower_case fun c hc => ?_
    obtain ⟨l,hl⟩ := C.tame_of hx U ⟨c,hc⟩
    obtain ⟨_,_,_,_,h₁,h₂⟩ := G.raw_limit hx hX hl ha
    exact (UB.of_lim hl).relax (le_sub_iff_add_le.mpr (h₁.trans h₂))
  simpa only [sub_add_cancel] using this.add (UB.of_lim ha)

namespace Exposes

variable {G} {w : C.L} {m : P.Swatch}

lemma diff_ub (he : G.Exposes t w m)
    (hx : Dir x X) (hy : Dir y Y) (hpd : P.PD (Y-X)) (hu : C.Tame y U)
    (hw : (fun τ => C.cut (U τ)) ⇝ w) :
    UB (fun τ => C.dq τ (y τ) (U τ) - C.dq τ (x τ) (U τ)) ((Y-X) ⬝ₘ m) := by
  obtain ⟨V,m',hd,hm,hb⟩ := capture_lim G.drop hx hy hpd hu
  have hle := he.greatest V m'
    (hw.congr_dist (hd.congr (fun _ => dist_comm ..))) hm
  exact hb.relax (P.dot_mono_right hpd.nonneg hle)

lemma dq_ub (he : G.Exposes t w m) (hx : Dir x X) (hX : P.PD X)
    (hw : (fun τ => C.cut (U τ)) ⇝ w) :
    UB (fun τ => C.dq τ (x τ) (U τ)) (X ⬝ₘ m) := by
  refine UB.of_lower_case fun c hc => ?_
  simpa only [dq_zero, sub_zero] using he.diff_ub (Dir.const le_rfl) hx (by simpa)
    (C.tame_of hx U ⟨c,hc⟩) hw

end Exposes

/-! ### Game at positive scale -/

def gift (τ : Tick) (j : G.J) := G.recover τ.stage j

def mass (τ : Tick) := C.r (τ.s • G.D)

def d (τ : Tick) := C.dq τ G.D

/-- Receipt with masses at end. -/
def prize (τ : Tick) (U : C.Cut) := ∑ j, G.a j * G.mass τ (U ⊓ G.gift τ j)

/-- Discrete score. -/
def score (τ : Tick) (t : ℝ) (U : C.Cut) :=
  G.d τ U + (G.prize τ U - t * G.mass τ U)

lemma score_gap (τ t δ U) : G.score τ t U = G.score τ (t + δ) U + δ * G.mass τ U := by
  unfold score
  ring

section at_tick
variable {τ : Tick}
variable (hs : C.Small (τ.s • G.D))
include hs

lemma prize_le (U) : G.prize τ U ≤ Degree.volumeFee G.a * G.mass τ U := by
  rw [Degree.volumeFee_eq G.nn, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (C.r_mono hs.dom inf_le_left) (G.nn j)

lemma prize_mono : Monotone (G.prize τ) :=
  fun _ _ h => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (C.r_mono hs.dom (inf_le_inf_right _ h)) (G.nn j)

lemma prize_split (U V) :
    G.prize τ U + G.prize τ V ≤ G.prize τ (U ⊓ V) + G.prize τ (U ⊔ V) := by
  unfold prize mass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add, ← mul_add, ← C.r_split hs.dom, inf_inf_inf_comm,
    inf_idem]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (C.r_mono hs.dom
    (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)))) (G.nn j)

lemma score_split (t U V) :
    G.score τ t U + G.score τ t V ≤ G.score τ t (U ⊓ V) + G.score τ t (U ⊔ V) := by
  unfold score d mass
  linarith only [dq_split hs.dom U V, congrArg (t * ·) (C.r_split hs.dom U V),
    G.prize_split hs U V]

lemma score_cross {δ : ℝ} (hδ : 0 ≤ δ) (t U V) :
    G.score τ t U + G.score τ (t+δ) V ≤
      G.score τ t (U ⊔ V) + G.score τ (t+δ) (U ⊓ V) := by
  rw [G.score_gap τ t δ U, G.score_gap τ t δ (U ⊔ V)]
  have h : G.mass τ U ≤ G.mass τ (U ⊔ V) := C.r_mono hs.dom le_sup_left
  linarith only [G.score_split hs (t+δ) U V, mul_le_mul_of_nonneg_left h hδ]

lemma score_bot (t) : G.score τ t ⊥ = 0 := by
  simp [score, prize, mass, d, dq_bot hs.dom, C.r_bot hs.dom]

end at_tick

/-- Required radius of the strike interval at positive scales. -/
def swing := G.D ⬝ₘ C.gauge + Degree.volumeFee G.a

lemma score_right {τ : Tick} (hs : C.Small (τ.s • G.D)) {B} (h : G.swing ≤ B) (U) :
    G.score τ B U ≤ G.score τ B ⊥ := by
  have h₁ := mul_le_mul_of_nonneg_right h (C.r_nonneg hs.dom U)
  have h₂ := G.prize_le hs U
  rw [G.score_bot hs]
  simp only [score, swing, mass, d] at *
  linarith only [h₁,h₂,dq_le hs U]

lemma score_left {τ : Tick} (hs : C.Small (τ.s • G.D)) {B} (h : G.swing ≤ B) (U) :
    G.score τ (-B) U ≤ G.score τ (-B) ⊤ := by
  have hb : G.D ⬝ₘ C.gauge ≤ B :=
    (le_add_of_nonneg_right (Degree.volumeFee_nonneg G.a)).trans h
  have h₁ := mul_le_mul_of_nonneg_right hb
    (sub_nonneg.mpr (C.r_mono hs.dom (show U ≤ ⊤ from le_top)))
  unfold score mass d
  linarith only [h₁, G.prize_mono hs (show U ≤ ⊤ from le_top), dq_sub_le hs U]

/-- Properties of the chosen cuts at one scale. We index beyond the last
mesh point for convenience. -/
structure Policy (R : Rail) (τ : Tick) (u : ℕ → C.Cut) : Prop where
  small : C.Small (τ.s • G.D)
  first : u 0 = ⊤
  last : u τ.n = ⊥
  anti : Antitone u
  approx (i U) :
    G.score τ (R.t τ i) U ≤ G.score τ (R.t τ i) (u i) + R.gap τ * τ.s^2

/-- Choices of mesh cuts as scale varies. -/
structure Strategy (R : Rail) where
  u : Tick → ℕ → C.Cut
  policy : ∀ᶠ τ in ν, G.Policy R τ (u τ)

lemma strategy_exists (R : Rail) (h : G.swing ≤ R.B) : Nonempty (G.Strategy R) := by
  have ev : ∀ᶠ τ in ν, ∃ u, G.Policy R τ u := by
    filter_upwards [G.dir.small C] with τ hs
    obtain ⟨u,h₁,h₂,h₃,h₄⟩ := monotone_mesh (fun i => G.score τ (R.t τ i)) τ.n_pos
      (fun U => by rw [R.t_first]; exact G.score_left hs h U)
      (fun U => by rw [R.t_last]; exact G.score_right hs h U)
      (fun i U V => by rw [R.t_step]; exact G.score_cross hs (R.gap_pos τ).le _ U V)
      (mul_pos (R.gap_pos τ) (pow_pos τ.pos 2))
    exact ⟨u,hs,h₁,h₂,h₃,h₄⟩
  obtain ⟨u,hu⟩ := ev_choose ev
  exact ⟨⟨u,hu⟩⟩

/-! ### Positive-scale limits -/

abbrev Tame (U : Tick → C.Cut) := C.Tame (fun _ => G.D) U

lemma gift_lim (j) : (fun τ => C.cut (G.gift τ j)) ⇝ G.pt j :=
  (G.lim_pt j).comp stage_lim

lemma gift_dq_lim (hx : Dir x X) (hX : P.PD X) (j) :
    (fun τ => C.dq τ (x τ) (G.gift τ j)) ⇝ (X ⬝ₘ G.m j) :=
  C.dq_recover hX hx (G.lim_d j)

lemma gift_d_lim (j) :
    (fun τ => G.d τ (G.gift τ j)) ⇝ (G.D ⬝ₘ G.m j) :=
  G.gift_dq_lim G.dir G.pd j

lemma tame_gift (j) : G.Tame (fun τ => G.gift τ j) :=
  ⟨_,G.gift_d_lim j⟩

lemma tame_meet (hu : G.Tame U) (j) : G.Tame (fun τ => U τ ⊓ G.gift τ j) :=
  Canvas.Tame.inf hu (G.tame_gift j) G.dir

lemma prize_diff (hu : G.Tame U) :
    (fun τ => G.prize τ (U τ) - Degree.receipt G.pt G.a (C.cut (U τ))) ⇝ 0 := by
  have h (j) :
      (fun τ => G.a j * G.mass τ (U τ ⊓ G.gift τ j) -
        G.a j * len (C.cut (U τ) ⊓ G.pt j)) ⇝ 0 := by
    have hd : (fun τ => len (C.cut (U τ ⊓ G.gift τ j)) - len (C.cut (U τ) ⊓ G.pt j)) ⇝ 0 := by
      refine squeeze_zero_norm (fun τ => ?_) (tendsto_iff_dist_tendsto_zero.mp (G.gift_lim j))
      rw [Real.norm_eq_abs, map_inf, dist_eq_d1]
      exact (abs_sub_le_d1 ..).trans (d1_inf_left_le ..)
    have hg := ((Canvas.Tame.r_diff (G.tame_meet hu j)).add hd).const_mul (G.a j)
    simpa only [mass, sub_add_sub_cancel, mul_sub, add_zero, mul_zero] using hg
  simpa only [Finset.sum_sub_distrib, Finset.sum_const_zero, prize, Degree.receipt_eq _ G.nn] using
    tendsto_finsetSum Finset.univ (fun j _ => h j)

lemma score_limit {t' : Tick → ℝ} (ht : t' ⇝ t) {l a}
    (hl : (fun τ => G.d τ (U τ)) ⇝ l)
    (ha : (fun τ => G.award t (C.cut (U τ))) ⇝ a) :
    (fun τ => G.score τ (t' τ) (U τ)) ⇝ (l+a) := by
  have hu : G.Tame U := ⟨l,hl⟩
  obtain ⟨b,hb⟩ := len_has_lim (fun τ => C.cut (U τ))
  have hm : (fun τ => G.mass τ (U τ)) ⇝ b := Canvas.Tame.r_lim hu hb
  have hr : (fun τ => Degree.receipt G.pt G.a (C.cut (U τ))) ⇝ (a + t*b) := by
    simpa [award] using ha.add (hb.const_mul t)
  have hp : (fun τ => G.prize τ (U τ)) ⇝ (a+t*b) := by
    simpa using (G.prize_diff hu).add hr
  simpa [score] using hl.add (hp.sub (ht.mul hm))

lemma score_fixed_lim {t' : Tick → ℝ} (ht : t' ⇝ t) (U : C.Cut) :
    (fun τ => G.score τ (t' τ) U) ⇝ G.raw G.D t U :=
  G.score_limit (U := fun _ => U) ht (C.dq_const G.pd.nonneg U) (tconst _)

variable {G} {R : Rail}

namespace Strategy

variable (σ : G.Strategy R) {j : Tick → ℕ}

lemma err_lim (R : Rail) : (fun τ => R.gap τ * τ.s^2) ⇝ 0 := by
  simpa using R.gap_lim.mul (s_lim.pow 2)

lemma tame (ht : (fun τ => R.t τ (j τ)) ⇝ t) :
    G.Tame (fun τ => σ.u τ (j τ)) := by
  let U τ := σ.u τ (j τ)
  obtain ⟨m, _, hm⟩ := has_lim (f := fun τ => G.mass τ (U τ)) isCompact_Icc
    (σ.policy.mono fun _ h => ⟨C.r_nonneg h.small.dom _, h.small.r_le _⟩)
  apply C.tame_of G.dir
  obtain ⟨b,hb⟩ := exists_lt (t*m - Degree.volumeFee G.a * m - 0)
  refine ⟨b,?_⟩
  filter_upwards [(((ht.mul hm).sub (hm.const_mul (Degree.volumeFee G.a))).sub
    (err_lim R)).eventually_const_le hb, σ.policy] with τ h hσ
  have he := hσ.approx (j τ) ⊥
  rw [G.score_bot hσ.small, score] at he
  change b ≤ G.d τ (σ.u τ (j τ))
  dsimp only [U] at h
  linarith only [he,h,G.prize_le hσ.small (σ.u τ (j τ))]

/-- Convergence to the raw game at any converging mesh strikes, and
shadowing by a sequence of near-optimal raw plays on nearby cuts. -/
lemma converges (ht : (fun τ => R.t τ (j τ)) ⇝ t) :
    ((fun τ => G.d τ (σ.u τ (j τ)) + G.award t (C.cut (σ.u τ (j τ)))) ⇝ G.H G.D t) ∧
    ∃ V : Tick → C.Cut, ((fun τ => dist (C.cut (V τ)) (C.cut (σ.u τ (j τ)))) ⇝ 0) ∧
      ((fun τ => G.raw G.D t (V τ)) ⇝ G.H G.D t) := by
  obtain ⟨l,hl⟩ := σ.tame ht
  obtain ⟨a,ha⟩ := G.award_has_lim t (fun τ => C.cut (σ.u τ (j τ)))
  have h₁ : G.H G.D t ≤ l+a := by
    apply G.H_le G.pd.nonneg
    intro U
    have hlim := (G.score_limit ht hl ha).add (err_lim R)
    rw [add_zero] at hlim
    exact le_of_tendsto_of_tendsto (G.score_fixed_lim ht U) hlim
      (σ.policy.mono fun τ h => h.approx (j τ) U)
  obtain ⟨V,b,hV,hb,h₂,h₃⟩ := G.raw_limit G.dir G.pd hl ha
  refine ⟨?_,V,hV,?_⟩
  · rw [h₁.antisymm (h₂.trans h₃)]
    exact hl.add ha
  · rwa [← h₃.antisymm (h₁.trans h₂)]

lemma exposure {w m} (he : G.Exposes t w m) (ht : (fun τ => R.t τ (j τ)) ⇝ t) :
    ((fun τ => C.cut (σ.u τ (j τ))) ⇝ w) ∧
    ((fun τ => G.d τ (σ.u τ (j τ))) ⇝ (G.D ⬝ₘ m)) := by
  obtain ⟨h,V,hV,hraw⟩ := σ.converges ht
  have hw := (he.near V hraw).congr_dist hV
  refine ⟨hw,?_⟩
  rw [he.eqn] at h
  simpa only [Function.comp_def, add_sub_cancel_right] using
    h.sub (((G.continuous_award t).tendsto w).comp hw)

end Strategy

/-! ### The local spectator inequality -/

variable {τ : Tick} {u : ℕ → C.Cut}

/-- Restrict each mesh optimizer to a single cut V (the spectator image
in application). Potential numerator as measured on these intersections.
A correction of one mesh gap on the mass term allows a sharp one-step
increment bound; after dividing by s this correction is still negligible. -/
def surplus (G : Game C) (R : Rail) (τ : Tick) (u : ℕ → C.Cut)
    (V : C.Cut) (L : ℝ) (i : ℕ) : ℝ :=
  G.score τ (R.t τ i) (V ⊓ u i) - L * G.score τ (R.t τ i) (u i) -
    L * R.gap τ * G.mass τ (u i)

lemma Policy.surplus_le (h : G.Policy R τ u) (V) {L : ℝ} (hp : 0 ≤ L) (i) :
    G.surplus R τ u V L i - G.surplus R τ u V L (i+1) ≤
      R.gap τ * (G.mass τ (V ⊓ u i) - L * G.mass τ (u i) + (1+L)*τ.s^2) := by
  have hs := G.score_split h.small (R.t τ (i+1)) (V ⊓ u i) (u (i+1))
  rw [inf_assoc, inf_eq_right.mpr (h.anti (Nat.le_succ i))] at hs
  have h₁ := h.approx (i+1) ((V ⊓ u i) ⊔ u (i+1))
  have h₂ := h.approx i (u (i+1))
  rw [G.score_gap _ _ (R.gap τ) (u (i+1)), ← R.t_step] at h₂
  unfold surplus
  rw [G.score_gap _ _ (R.gap τ) (V ⊓ u i), ← R.t_step]
  linarith only [hs,h₁,mul_le_mul_of_nonneg_left h₂ hp]

end Game
end OAI.NumberTheory.BSD.C05.Variation
