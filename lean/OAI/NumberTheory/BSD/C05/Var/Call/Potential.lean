module

public import OAI.NumberTheory.BSD.C05.Var.Call.Table
public import OAI.NumberTheory.BSD.C05.Var.Call.Euler
import OAI.NumberTheory.BSD.Prob.Degree.Call

/-!
# The spectator potential

* Realization by restricting discrete calls. Evolution bound, and its
  limit version (a call integral).
* Endpoint values, from recovery and Euler mixed difference.
* Squeeze to pin the start-table gain at exposed strikes.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter hiding map_inf map_sup map_bot
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

open Tick Canvas

namespace Game

variable {C : Canvas P} (G : Game C) {i : P.I}

lemma H_continuous (X) : Continuous (G.H X) :=
  (G.scalar X).continuous_call

/-- Integral contribution from -B to x. -/
def allow (R : Rail) (p : Param P i) (x : ℝ) :=
  ∫ t in -R.B..x, p.2 * (G.H (G.plus p) t - G.H G.D t)

lemma allow_left (R : Rail) (p : Param P i) : G.allow R p (-R.B) = 0 :=
  intervalIntegral.integral_same

/-- Euler plus charges. -/
def base (Y : P.Swatch) := C.euler G.D Y + ∑ j, G.a j * (Y ⬝ₘ G.m j)

lemma base_smul (c : ℝ) (Y) : G.base (c • Y) = c * G.base Y := by
  rw [base, base, Biform.smul_right, mul_add, Finset.mul_sum]
  simp_rw [Paint.dot_smul_left, mul_left_comm c (G.a _)]

/-- Potential floor at the first strike. -/
def need (R : Rail) (Y : P.Swatch) := G.base Y + R.B * (Y ⬝ₘ C.d ⊤)

lemma need_smul (R : Rail) (c : ℝ) (Y) : G.need R (c • Y) = c * G.need R Y := by
  rw [need, need, base_smul, Paint.dot_smul_left, mul_add, mul_left_comm R.B]

namespace Table

variable {G} {R : Rail} {K : Tick → Set (Param P i)} {σ : G.Strategy R}
  (T : Table σ K)

/-- The charge contribution of finish-table gains. -/
def extra (τ : Tick) (p : Param P i) (U : C.Cut) :=
  ∑ k, G.a k * T.Δ₁ τ p (U ⊓ G.gift τ k)

/-- Potential at a mesh node, using shear b. -/
def pot (τ : Tick) (p : Param P i) (b : P.axis i → ℝ) (j : ℕ) :=
  let U := σ.u τ j
  (T.Δ₁ τ p U - T.Δ₀ τ (G.advance b τ p) U) / τ.s -
      G.cost b * len (C.cut U) +
    T.extra τ p U - R.t τ j * T.Δ₁ τ p U -
    p.2 * (R.gap τ / τ.s) * G.mass τ U

/-- Potential indexed by strike. -/
def Ψ (τ : Tick) (p : Param P i) (b : P.axis i → ℝ) (x : ℝ) :=
  T.pot τ p b (R.ix x τ)

lemma pot_zero (τ p j) :
    T.pot τ p 0 j =
      (T.Δ₁ τ p (σ.u τ j) - T.Δ₀ τ p (σ.u τ j)) / τ.s +
      T.extra τ p (σ.u τ j) - R.t τ j * T.Δ₁ τ p (σ.u τ j) -
      p.2 * (R.gap τ / τ.s) * G.mass τ (σ.u τ j) := by
  simp [pot, advance_zero, cost]

lemma pot_change (τ p b j) :
    T.pot τ p b j = T.pot τ p 0 j -
      (T.Δ₀ τ (G.advance b τ p) (σ.u τ j) - T.Δ₀ τ p (σ.u τ j)) / τ.s -
      G.cost b * len (C.cut (σ.u τ j)) := by
  rw [pot_zero]
  dsimp only [pot]
  ring

/-! ### Realization -/

/-- The shear is realized by a single presentation V on the selected cuts. -/
def Mode (τ : Tick) (p : Param P i) (b : P.axis i → ℝ) (V : C.Cut) :=
  ∀ U ∈ σ.cuts τ,
    T.start τ (scale τ (G.advance b τ p)) U = len (C.cut (V ⊓ U)) ∧
    T.finish τ (scale τ p) U = G.mass τ (V ⊓ U)

lemma mode {τ p b} (h : T.Valid τ) (hp : p ∈ K τ) (hq : G.advance b τ p ∈ K τ) :
    ∃ V, T.Mode τ p b V := by
  obtain ⟨V,hv⟩ := h.realize ⟨p,hp,rfl⟩ ⟨_,hq,rfl⟩ _ (G.shear_scale τ p b)
  refine ⟨V,fun U hu => ?_⟩
  rw [len_cut]
  exact hv U hu

namespace Mode

variable {T} {τ : Tick} {p : Param P i} {b : P.axis i → ℝ} {V : C.Cut}
  (h : T.Mode τ p b V)
include h

lemma finish {U} (hu : U ∈ σ.cuts τ) :
    T.Δ₁ τ p U = (G.mass τ (V ⊓ U) - p.2 * G.mass τ U) / τ.s := by
  rw [Δ₁, (h _ hu).2]

lemma rate {U} (hu : U ∈ σ.cuts τ) :
    (T.Δ₁ τ p U - T.Δ₀ τ (G.advance b τ p) U) / τ.s - G.cost b * len (C.cut U) =
      (G.d τ (V ⊓ U) - p.2 * G.d τ U) / τ.s := by
  rw [h.finish hu, Δ₀, (h _ hu).1, advance_snd]
  unfold d dq mass
  field_simp [τ.pos.ne']
  ring

lemma prize_part {j} (hj : j ≤ τ.n) :
    T.extra τ p (σ.u τ j) = (G.prize τ (V ⊓ σ.u τ j) - p.2 * G.prize τ (σ.u τ j)) / τ.s := by
  rw [extra, prize, prize, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.finish (σ.meet_cuts hj k), inf_assoc, ← mul_div_assoc, mul_sub, mul_left_comm _ p.2]

lemma value {j} (hj : j ≤ τ.n) :
    T.pot τ p b j = G.surplus R τ (σ.u τ) V p.2 j / τ.s := by
  dsimp only [pot]
  rw [h.rate (σ.u_cuts hj), h.prize_part hj, h.finish (σ.u_cuts hj)]
  unfold surplus score
  ring

variable (hσ : G.Policy R τ (σ.u τ))
include hσ

lemma last : T.Ψ τ p b R.B = 0 := by
  rw [Ψ, Rail.ix_right, h.value le_rfl, surplus, hσ.last, inf_bot_eq, G.score_bot hσ.small]
  simp [mass, C.r_bot hσ.small.dom]

lemma step (hp : 0 ≤ p.2) {j} (hj : j < τ.n) :
    (T.pot τ p b j - T.pot τ p b (j+1)) / R.gap τ ≤
      T.Δ₁ τ p (σ.u τ j) + (1+p.2)*τ.s := by
  rw [h.value hj.le, h.value hj, ← sub_div, div_right_comm,
    h.finish (σ.u_cuts hj.le), div_add' _ _ _ τ.pos.ne']
  refine div_le_div_of_nonneg_right ?_ τ.pos.le
  rw [div_le_iff₀' (R.gap_pos τ), mul_assoc (1+_), ← sq]
  exact hσ.surplus_le V hp j

end Mode

/-! ### March along a strike interval -/

variable {p : Tick → Param P i} {p₀ : Param P i} (hp : G.Track K p p₀)
include hp

lemma last : ∀ᶠ τ in ν, T.Ψ τ (p τ) 0 R.B = 0 := by
  filter_upwards [T.spec, σ.policy, hp.mem] with τ h hσ hpτ
  obtain ⟨V,hV⟩ := T.mode (b := 0) h hpτ (by rwa [advance_zero])
  exact hV.last hσ

lemma march {x y} (hx : x ∈ R.span) (hy : y ∈ R.span) (hxy : x ≤ y) {b}
    (hq : ∀ᶠ τ in ν, G.advance b τ (p τ) ∈ K τ) :
    UB (fun τ => T.Ψ τ (p τ) b x - T.Ψ τ (p τ) b y)
      (G.allow R p₀ y - G.allow R p₀ x) := by
  refine R.integral_bound
    (continuous_const.mul ((G.H_continuous (G.plus p₀)).sub (G.H_continuous G.D)))
    (f := fun τ => T.pot τ (p τ) b) ?_ hx hy hxy
  intro j hj t ht
  have hs := (hp.lim.snd_nhds.const_add 1).mul s_lim
  have hub := (T.flow_ub hp (Eventually.of_forall fun τ => (hj τ).le) ht).add (UB.of_lim hs)
  rw [mul_zero, add_zero] at hub
  refine hub.mono ?_
  filter_upwards [T.spec, σ.policy, hp.mem, hp.pos, hq] with τ h hσ hpτ hpos hqτ
  obtain ⟨V,hV⟩ := T.mode h hpτ hqτ
  exact hV.step hσ hpos (hj τ)

lemma from_first {x} (hx : x ∈ R.span) :
    UB (fun τ => T.Ψ τ (p τ) 0 (-R.B) - T.Ψ τ (p τ) 0 x) (G.allow R p₀ x) := by
  simpa [allow_left] using
    T.march hp R.left_mem hx hx.1 (b := 0) (by simpa [advance_zero] using hp.mem)

/-! ### Top cut: Euler mixed difference -/

lemma start_exact : ∀ᶠ τ in ν, T.Δ₀ τ (p τ) ⊤ = P.probe i (p τ).1 ⬝ₘ C.d ⊤ := by
  filter_upwards [T.spec, hp.mem, hp.ev, hp.dir₀.small C] with τ h hpτ hg hs
  rw [T.exact₀ h hpτ, C.r_top hs.dom, C.r_top C.zero_mem, C.d_top,
    Paint.dot_sum_right, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jump, ← mul_smul, factor_probe, factor_zero, Paint.dot_smul_right]
  field_simp [hg.pos.ne', τ.pos.ne']
  ring

lemma start_lim :
    (fun τ => T.Δ₀ τ (p τ) ⊤) ⇝ (P.probe i p₀.1 ⬝ₘ C.d ⊤) :=
  (dot_lim ((continuous_probe.tendsto _).comp hp.lim.fst_nhds) (tconst (C.d ⊤))).congr'
    (EventuallyEq.symm (T.start_exact hp))

def mixed (τ : Tick) (z : Param P i) :=
  (T.Δ₁ τ z ⊤ - T.Δ₀ τ z ⊤) / τ.s

variable (hk : P.k i = 1)
include hk

omit hp in
lemma price_eval (m X : P.Swatch) (y : P.axis i → ℝ) :
    P.price m X (P.probe i y) =
      (X ⬝ₘ m) * (P.probe i y ⬝ₘ m) -
      ((Herm.outer y).mat * (m i).mat * ((X i).mat * (m i).mat)).trace := by
  classical
  rw [Paint.price_apply, Paint.spark_symm, Paint.spark_apply, Finset.sum_eq_single i]
  · rw [Paint.probe_self, hk, one_mul, mul_assoc]
  · intro j _ hj
    simp [hj]
  · simp

lemma mixed_lim :
    (fun τ => T.mixed τ (p τ)) ⇝ C.euler G.D (P.probe i p₀.1) := by
  rw [euler_apply]
  simp_rw [price_eval hk]
  have hs : Tendsto s ν (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨s_lim, Eventually.of_forall fun τ => τ.pos.ne'⟩
  refine (tendsto_finsetSum Finset.univ (fun j _ =>
    (factor_mixed_lim (C.g j) G.D hs hp.lim hp.good.pos.ne').const_mul (C.w j))).congr' ?_
  filter_upwards [T.spec, T.start_exact hp, hp.mem, hp.dir₁.small C, G.dir.small C]
    with τ h h₀ hpτ h₁ hd
  rw [mixed, h₀, T.exact₁ h hpτ, C.r_top h₁.dom, C.r_top hd.dom, d_top,
    Paint.dot_sum_right, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Paint.dot_smul_right, plus]
  ring

lemma finish_lim :
    (fun τ => T.Δ₁ τ (p τ) ⊤) ⇝ (P.probe i p₀.1 ⬝ₘ C.d ⊤) := by
  have h := (s_lim.mul (T.mixed_lim hp hk)).add (T.start_lim hp)
  rw [zero_mul, zero_add] at h
  exact h.congr fun τ => by rw [mixed, mul_div_cancel₀ _ τ.pos.ne', sub_add_cancel]

omit hk in
lemma extra_top_lb :
    UB (fun τ => -T.extra τ (p τ) ⊤) (-(∑ j, G.a j * (P.probe i p₀.1 ⬝ₘ G.m j))) := by
  simpa only [mul_neg, Finset.sum_neg_distrib, extra, top_inf_eq] using
    UB.sum Finset.univ (fun j _ => (T.gift_lb hp j).mul (tconst (G.a j))
      (Eventually.of_forall fun _ => G.nn j))

omit hk in
lemma gap_cost_lim (R : Rail) (X : Tick → C.Cut) :
    (fun τ => (p τ).2 * (R.gap τ / τ.s) * G.mass τ (X τ)) ⇝ 0 := by
  obtain ⟨a, _, ha⟩ := has_lim (f := fun τ => G.mass τ (X τ)) isCompact_Icc
    ((G.dir.small C).mono fun τ hs => ⟨C.r_nonneg hs.dom _, hs.r_le _⟩)
  simpa using (hp.lim.snd_nhds.mul R.gap_ratio_lim).mul ha

lemma first_lb :
    UB (fun τ => -T.Ψ τ (p τ) 0 (-R.B)) (-(G.need R (P.probe i p₀.1))) := by
  have h := ((((UB.of_lim (T.mixed_lim hp hk).neg).add (T.extra_top_lb hp)).add
    (UB.of_lim ((T.finish_lim hp hk).const_mul R.B).neg)).add
    (UB.of_lim (gap_cost_lim hp R (fun _ => ⊤))))
  rw [add_zero] at h
  rw [need, base, neg_add, neg_add]
  refine h.mono ?_
  filter_upwards [σ.policy] with τ hσ
  rw [Ψ, Rail.ix_left, pot_zero, hσ.first, Rail.t_first, mixed]
  exact (by ring : _ = _).le

lemma ends {a : ℝ}
    (h : UB (fun τ => T.Ψ τ (p τ) 0 (-R.B) - T.Ψ τ (p τ) 0 R.B) a) :
    G.need R (P.probe i p₀.1) ≤ a := by
  have hs := h.add (T.first_lb hp hk)
  rw [← sub_eq_add_neg] at hs
  apply sub_nonneg.mp
  apply hs.nonneg
  filter_upwards [T.last hp] with τ ht
  simp [ht]

lemma at_lb {x} (hx : x ∈ R.span) :
    UB (fun τ => -T.Ψ τ (p τ) 0 x) (G.allow R p₀ x - G.need R (P.probe i p₀.1)) := by
  simpa [sub_eq_add_neg] using (T.from_first hp hx).add (T.first_lb hp hk)

/-! ### Squeeze -/

omit hk hp in
lemma pin_identity (τ p j) :
    T.Δ₀ τ p (σ.u τ j) =
      (1 - τ.s * R.t τ j) * T.Δ₁ τ p (σ.u τ j) +
      τ.s * T.extra τ p (σ.u τ j) + τ.s * -T.pot τ p 0 j -
      τ.s * (p.2 * (R.gap τ / τ.s) * G.mass τ (σ.u τ j)) := by
  rw [pot_zero]
  field_simp [τ.pos.ne']
  ring

omit hk in
lemma extra_ub {x} (hx : x ∈ R.span) :
    UB (fun τ => τ.s * T.extra τ (p τ) (σ.u τ (R.ix x τ))) 0 := by
  have hw (k) : (fun τ => τ.s * G.a k) ⇝ 0 := by simpa using s_lim.mul_const (G.a k)
  have hu (k) := T.scaled_ub hp
    (Eventually.of_forall fun τ => σ.meet_cuts (R.ix_le hx τ) k)
    (G.tame_meet (σ.tame (R.ix_lim hx)) k) (hw k)
    (Eventually.of_forall fun τ => mul_nonneg τ.pos.le (G.nn k))
  simpa only [extra, Finset.mul_sum, mul_assoc, Finset.sum_const_zero] using
    UB.sum Finset.univ (fun k _ => hu k)

/-- At any exposure, the start table sees the exact probe moment. -/
lemma pin {x} (hx : x ∈ R.span) {w m} (he : G.Exposes x w m) :
    (fun τ => T.Δ₀ τ (p τ) (σ.u τ (R.ix x τ))) ⇝ (P.probe i p₀.1 ⬝ₘ m) := by
  have hj : ∀ᶠ τ in ν, R.ix x τ ≤ τ.n := Eventually.of_forall (R.ix_le hx)
  have ht := R.ix_lim hx
  refine UB.squeeze ?_ (T.exposure_lb hp hj ht he)
  have hl : (fun τ => 1 - τ.s * R.t τ (R.ix x τ)) ⇝ 1 := by
    simpa using (s_lim.mul ht).const_sub 1
  have h₁ := (T.exposure_ub hp hj ht he).mul hl (hl.eventually_const_le zero_lt_one)
  have h₂ := (T.at_lb hp hk hx).mul s_lim (Eventually.of_forall fun τ => τ.pos.le)
  have h := ((h₁.add (T.extra_ub hp hx)).add h₂).sub
    (s_lim.mul (gap_cost_lim hp R (fun τ => σ.u τ (R.ix x τ))))
  rw [one_mul, add_zero, zero_mul, add_zero, zero_mul, sub_zero] at h
  exact h.mono (Eventually.of_forall fun τ => (T.pin_identity τ (p τ) _).le)

end Table
end Game
end OAI.NumberTheory.BSD.C05.Variation
