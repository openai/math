module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonSheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Decay criteria

Rates in `Sheet`. Also abstract decay lemma: submultiplicativity, short-block bounds and
existence of a short contracting block everywhere imply quantitative exponential decay.
There is a version by underspill for the bounds: suffice pointwise limited bounds and
existence of a limited contracting block from each point, in the ultrapower.

* `DC.Check` for the pointwise test.
* `Sheet.decay_of_block` to apply the criterion at a fixed geometry.
* `Sheet.ev_decay` to transfer rates in a hyper-sequence of geometries.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
noncomputable section

open scoped RealArith

open Filter Set Ultra
open scoped Topology

/-! ## Elementary time helpers -/

variable {σ : ℝ}

/-- Length when moving by D. -/
lemma span_mv (hσ : |σ| = 1) (s D : ℝ) : σ * (s + σ * D - s) = D := by
  have h : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rarith [h * D]

lemma span_abs (hσ : |σ| = 1) (s t : ℝ) : |σ * (t-s)| = |t-s| := by
  rw [abs_mul, hσ, one_mul]

/-- Induction with uniform progress. -/
lemma span_induction {step : ℝ} (hstep : 0 < step) (p : ℝ → ℝ → Prop)
    (ih : ∀ s t, 0 ≤ σ * (t-s) →
      (∀ u v, 0 ≤ σ * (v-u) → σ * (v-u) ≤ σ * (t-s) - step → p u v) →
      p s t) :
    ∀ s t, 0 ≤ σ * (t-s) → p s t := by
  intro s t h
  obtain ⟨n, hn⟩ := exists_nat_gt (σ * (t-s) / step)
  rw [div_lt_iff₀ hstep] at hn
  induction n generalizing s t with
  | zero =>
    rw [Nat.cast_zero] at hn
    exfalso
    rarith [hn, h]
  | succ n ih' =>
    refine ih _ _ h fun u v h' hl => ih' u v h' ?_
    rw [Nat.cast_succ] at hn
    rarith [hn, hl]

/-- Underspill convenience. -/
lemma underspill {α : Type*} {p : α → Prop} {q : Hy (α → Prop)}
    {l : Filter α} [l.IsCountablyGenerated] [l.NeBot] (hp : ∀ᶠ a in l, p a)
    (h : ∀ a : Hy α, Near l a → Ev (q a)) :
    ∃ a, p a ∧ Ev (q a) := by
  obtain ⟨S, hS, h⟩ := exists_set_of_near q h
  obtain ⟨a, ha, ha'⟩ := (hp.and (eventually_mem_set.2 hS)).exists
  exact ⟨a, ha, h.mono fun h' => h' a ha'⟩

namespace DC

variable {X : Type*}

abbrev Fn (X : Type*) := ℝ → X → ℝ → ℝ
abbrev Domain (X : Type*) := ℝ → X → Prop

/-- Block quantity can be estimated via shorter blocks. No particular action needed. -/
structure Chains (D : Domain X) (f : Fn X) : Prop where
  nonneg (s x t) : D s x → 0 ≤ f s x t
  submul (s x t) : D s x → ∀ u, ∃ y, D u y ∧ f s x t ≤ f s x u * f u y t

structure Cert (D : Domain X) (f : Fn X) (σ L M : ℝ) : Prop where
  short (s x t) : D s x → |t-s| ≤ L → f s x t ≤ M
  block (s x) : D s x → ∃ u, σ * (u-s) ∈ Icc 1 L ∧ f s x u ≤ 1/2

def Bound (D : Domain X) (f : Fn X) (σ C r : ℝ) : Prop :=
  ∀ s x t, D s x → 0 ≤ σ * (t-s) → f s x t ≤ C * Real.exp (-r*σ*(t-s))

variable {L M : ℝ} {D : Domain X} {f : Fn X}

def rate (L : ℝ) : ℝ := Real.log 2 / L

lemma rate_pos (hL : 0 < L) : 0 < rate L :=
  div_pos (Real.log_pos (by norm_num)) hL

lemma bound (hσ : |σ| = 1) (hL : 0 < L) (hM : 0 ≤ M)
    (h : Cert D f σ L M) (hf : Chains D f) :
    Bound D f σ (2*M) (rate L) := by
  let r := rate L
  have hx (t : ℝ) (ht : σ * t ≤ L) : 1/2 ≤ Real.exp (-r*σ*t) := by
    calc
      (1:ℝ)/2 = Real.exp (-(r*L)) := by
        simp only [r, rate, div_mul_cancel₀ _ hL.ne', Real.exp_neg,
          Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hr : 0 < r := rate_pos hL
        rarith [hr * ht])
  intro s x t hd ht
  refine span_induction zero_lt_one
    (fun s t => ∀ x, D s x → f s x t ≤ 2*M * Real.exp (-r*σ*(t-s))) ?_ s t ht x hd
  intro s t htt ih x hd
  rcases le_total (σ * (t-s)) L with hl | hl
  · apply (h.short s x t hd ?_).trans
    · rarith [hM * (hx _ hl)]
    rw [← span_abs hσ, abs_of_nonneg htt]
    exact hl
  obtain ⟨u, ⟨hu, hu'⟩, hhalf⟩ := h.block s x hd
  obtain ⟨y, hy, hi⟩ := hf.submul s x t hd u
  have ih' := ih u t (by rarith [hl, hu']) (by rarith [hu]) y hy
  apply hi.trans
  apply (mul_le_mul (hhalf.trans (hx _ hu')) ih' (hf.nonneg _ _ _ hy)
    (Real.exp_pos _).le).trans
  rw [mul_left_comm, ← Real.exp_add, show -r*σ*(u-s) + -r*σ*(t-u) = -r*σ*(t-s) by rarith]

lemma tail (C : ℝ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → C * Real.exp (-r*t) ≤ ε := by
  have ht : Tendsto (fun t => -r*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
  have hv := (Real.tendsto_exp_atBot.comp ht).const_mul C
  rw [mul_zero] at hv
  obtain ⟨T, h⟩ := eventually_atTop.1 (hv.eventually (ge_mem_nhds he))
  exact ⟨max 1 T, lt_max_of_lt_left zero_lt_one, fun t ht => h t ((le_max_right ..).trans ht)⟩

lemma tail_uniform {ε : ℝ} (hσ : |σ| = 1) (hL : 0 < L) (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ {D : Domain X} {f : Fn X}, Cert D f σ L M → Chains D f →
      ∀ s x t, D s x → T ≤ σ * (t-s) → f s x t ≤ ε := by
  obtain ⟨T, hT, ht⟩ := tail (2*M) (rate_pos hL) he
  refine ⟨T, hT, fun {_ _} hc h s x t hd hl => ?_⟩
  apply (bound hσ hL hM hc h s x t hd (hT.le.trans hl)).trans
  rw [mul_assoc (-_)]
  exact ht _ hl

/-! ## Pointwise test on hyper-arguments -/

structure Check (D : Hy (Domain X)) (f : Hy (Fn X)) (σ : ℝ) : Prop where
  short (s : Hy ℝ) (x : Hy X) : Ev (D s x) →
    ∀ (d₀ : ℝ) (d : Hy ℝ), Near (𝓝 d₀) d →
      ∃ M : ℝ, Ev (f s x (d+s) ≤ M)
  block (s : Hy ℝ) (x : Hy X) : Ev (D s x) →
    ∃ d : ℝ, 1 ≤ σ * d ∧ Ev (f s x (d+s) ≤ 1/2)

variable {D' : Hy (Domain X)} {f' : Hy (Fn X)}

lemma Check.ev_block (hc : Check D' f' σ) :
    ∃ L : ℝ, 0 < L ∧ Ev (∀ s x, D' s x →
      ∃ u, σ * (u-s) ∈ Icc 1 L ∧ f' s x u ≤ 1/2) := by
  apply underspill (eventually_gt_atTop 0)
  intro L hL
  refine ev_forall.2 fun s => ev_forall.2 fun x => ev_imp.2 fun hd => ?_
  obtain ⟨d, h1, h2⟩ := hc.block s x hd
  filter_upwards [near_atTop.mp hL (σ*d), h2] with i hL h
  refine ⟨_, ?_, h⟩
  rw [add_sub_cancel_right]
  exact ⟨h1, hL⟩

lemma Check.ev_short (hc : Check D' f' σ) (L : ℝ) :
    ∃ M : ℝ, 0 < M ∧ Ev (∀ s x t, D' s x → |t-s| ≤ L → f' s x t ≤ M) := by
  apply underspill (eventually_gt_atTop 0)
  intro M hM
  refine ev_forall.2 fun s => ev_forall.2 fun x => ev_forall.2 fun t =>
    ev_imp.2 fun hd => ev_imp.2 fun ht => ?_
  have hd' : Ev (t-s ∈ Icc (-L) L) := ht.mono fun hi => abs_le.mp hi
  obtain ⟨d₀, _, hnear⟩ := near_of_isCompact isCompact_Icc hd'
  obtain ⟨m, hm⟩ := hc.short s x hd d₀ (t-s) hnear
  filter_upwards [hm, near_atTop.mp hM m] with i h hm
  rw [sub_add_cancel] at h
  exact h.trans hm

lemma Check.cert (hc : Check D' f' σ) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ Ev (Cert D' f' σ L M) := by
  obtain ⟨L, hL, hb⟩ := hc.ev_block
  obtain ⟨M, hM, hs⟩ := hc.ev_short L
  refine ⟨L, M, hL, hM, ?_⟩
  filter_upwards [hs, hb] with i hs hb using ⟨hs, hb⟩

lemma Check.bound (hc : Check D' f' σ) (hσ : |σ| = 1)
    (h : Ev (Chains D' f')) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ Ev (Bound D' f' σ C r) := by
  obtain ⟨L, M, hL, hM, hc⟩ := hc.cert
  refine ⟨2*M, rate L, by rarith [hM], rate_pos hL, ?_⟩
  filter_upwards [hc, h] with i hc h using DC.bound hσ hL hM.le hc h

/-- For verifying Check, can pass to a limit at each starting point. -/
lemma check_of_limit
    (h : ∀ (s : Hy ℝ) (x : Hy X), Ev (D' s x) →
      ∃ F : ℝ → ℝ,
        (∃ d, 1 ≤ σ * d ∧ F d < 1/2) ∧
        (∀ (d₀ : ℝ) (d : Hy ℝ), Near (𝓝 d₀) d → Near (𝓝 (F d₀)) (f' s x (d+s)))) :
    Check D' f' σ where
  short s x hd d₀ d hn := by
    obtain ⟨F, _, hF⟩ := h s x hd
    obtain ⟨M, hM⟩ := exists_gt (F d₀)
    exact ⟨M, (hF d₀ d hn).ev (ge_mem_nhds hM)⟩
  block s x hd := by
    obtain ⟨F, ⟨d, h1, hd⟩, hF⟩ := h s x hd
    exact ⟨d, h1, (hF d d tendsto_const_nhds).ev (ge_mem_nhds hd)⟩

/-- A certificate for an internal proxy gives a certificate at any of its standard
freezes (for a time-independent domain). This is useful when there is chaining
for the freezes but not yet available for the proxy. -/
lemma cert_of_proxy {K : X → Prop} (hσ : |σ| = 1)
    (hc : Ev (Cert (fun _ => K) f' σ L M)) (τ : Hy ℝ)
    (h : ∀ s x t, K x → ∀ u : Hy ℝ, Near (𝓝 t) u →
      Near (𝓝 (f s x t)) (f' (s+τ) x (u+τ))) :
    Cert (fun _ => K) f σ L M where
  short s x t hk ht := by
    apply le_of_tendsto (h s x t hk t tendsto_const_nhds).tendsto
    change Ev (f' (s+τ) x (t+τ) ≤ M)
    filter_upwards [hc] with i hc
    apply hc.short _ _ _ hk
    rwa [add_sub_add_right_eq_sub]
  block s x hk := by
    have he : Ev (∃ u, σ * (u-s) ∈ Icc 1 L ∧ f' (s+τ) x (u+τ) ≤ 1/2) := by
      filter_upwards [hc] with i hc
      obtain ⟨t, ht, ht'⟩ := hc.block (s+τ) x hk
      refine ⟨t-τ, ?_, ?_⟩
      · rwa [show t-τ-s = t-(s+τ) by rarith]
      rwa [sub_add_cancel]
    obtain ⟨u, hu⟩ := ev_exists.mp he
    have hi : Ev (u ∈ Icc (s-L) (s+L)) := by
      filter_upwards [hu.left] with i hi
      obtain ⟨h1, h2⟩ := hi
      have ha : |u-s| ≤ L := by
        rw [← span_abs hσ, abs_of_nonneg (by rarith [h1] : 0 ≤ σ*(u-s))]
        exact h2
      obtain ⟨ha, hb⟩ := abs_le.mp ha
      exact ⟨by rarith [ha], by rarith [hb]⟩
    obtain ⟨t, _, hn⟩ := near_of_isCompact isCompact_Icc hi
    exact ⟨t,
      isClosed_Icc.mem_of_tendsto ((hn.tendsto.sub_const s).const_mul σ) hu.left,
      le_of_tendsto (h s x t hk u hn).tendsto hu.right⟩

end DC

namespace Sheet

open Bichar

variable {g : Met} {h : Sheet} {f k : Score}

abbrev sph : DC.Domain (V 3) := fun _ x => rad x = 1

/-- A factor also bounded on short blocks. -/
structure Tame (h : Sheet) (g : Met) (f : Score) : Prop extends h.Factor g f where
  short : ShortBound f

lemma Factor.chains (hf : h.Factor g f) : DC.Chains sph f where
  nonneg := hf.nonneg
  submul s x t hx u := ⟨_, h.rad_step .., hf.submul s x t hx u⟩

lemma Factor.chains_at {q : ℝ → V 3} (hf : h.Factor g f) (hq : h.Orbit g q) :
    DC.Chains (fun s x => x = q s) f where
  nonneg s x t hx := hx.symm ▸ hf.nonneg _ _ _ (hq.rad s)
  submul s x t hx u := by
    subst x
    exact ⟨_, hq.step .., hf.submul _ _ _ (hq.rad s) u⟩

/-! ## Algebra -/

lemma Factor.mul (hf : h.Factor g f) (hk : h.Factor g k) : h.Factor g (f*k) where
  nonneg s x t hx := mul_nonneg (hf.nonneg s x t hx) (hk.nonneg s x t hx)
  submul s x t hx u := by
    have h1 := hf.submul s x t hx u
    have h2 := hk.submul s x t hx u
    apply (mul_le_mul h1 h2 (hk.nonneg _ _ _ hx) ((hf.nonneg _ _ _ hx).trans h1)).trans
    rw [mul_mul_mul_comm]
    exact le_rfl

lemma Factor.sup (hf : h.Factor g f) (hk : h.Factor g k) : h.Factor g (f ⊔ k) where
  nonneg s x t hx := (hf.nonneg s x t hx).trans le_sup_left
  submul s x t hx u := by
    have hu := (hf.nonneg s x u hx).trans (le_max_left _ (k s x u))
    have hy := h.rad_step g s x u
    exact max_le
      ((hf.submul s x t hx u).trans
        (mul_le_mul le_sup_left le_sup_left (hf.nonneg _ _ _ hy) hu))
      ((hk.submul s x t hx u).trans
        (mul_le_mul le_sup_right le_sup_right (hk.nonneg _ _ _ hy) hu))

lemma ShortBound.pos (hf : ShortBound f) (L : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s x t, rad x = 1 → |t-s| ≤ L → f s x t ≤ M := by
  obtain ⟨M, hM⟩ := hf L
  exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one,
    fun s x t hx ht => (hM s x t hx ht).trans (le_max_right ..)⟩

lemma ShortBound.mul (hf : ShortBound f) (hk : ShortBound k)
    (hn : ∀ s x t, rad x = 1 → 0 ≤ k s x t) : ShortBound (f*k) := by
  intro L
  obtain ⟨C, hp, hc⟩ := hf.pos L
  obtain ⟨K, hk⟩ := hk L
  exact ⟨C*K, fun s x t hx ht => mul_le_mul (hc _ _ _ hx ht) (hk _ _ _ hx ht)
    (hn _ _ _ hx) hp.le⟩

lemma ShortBound.sup (hf : ShortBound f) (hk : ShortBound k) : ShortBound (f ⊔ k) := by
  intro L
  obtain ⟨C, hc⟩ := hf L
  obtain ⟨K, hk⟩ := hk L
  exact ⟨max C K, fun s x t hx ht => max_le_max (hc s x t hx ht) (hk s x t hx ht)⟩

lemma Tame.mul (hf : h.Tame g f) (hk : h.Tame g k) : h.Tame g (f*k) :=
  ⟨hf.toFactor.mul hk.toFactor, hf.short.mul hk.short hk.nonneg⟩

lemma Tame.sup (hf : h.Tame g f) (hk : h.Tame g k) : h.Tame g (f ⊔ k) :=
  ⟨hf.toFactor.sup hk.toFactor, hf.short.sup hk.short⟩

lemma tame_one : h.Tame g 1 where
  nonneg _ _ _ _ := zero_le_one
  submul _ _ _ _ _ := (one_mul _).ge
  short _ := ⟨1, fun _ _ _ _ _ => le_rfl⟩

lemma Tame.pow (hf : h.Tame g f) (n : ℕ) : h.Tame g (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact tame_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma Factor.pow (hf : h.Factor g f) (n : ℕ) : h.Factor g (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact tame_one.toFactor
  | succ n ih => rw [pow_succ]; exact ih.mul hf

def exponential (r : ℝ) : Score := fun s _ t => Real.exp (r * (t-s))

lemma tame_exponential (r : ℝ) : h.Tame g (exponential r) where
  nonneg _ _ _ _ := (Real.exp_pos _).le
  submul s x t _ u := by
    unfold exponential
    rw [← Real.exp_add, show r*(u-s)+r*(t-u) = r*(t-s) by rarith]
  short L := by
    refine ⟨Real.exp (|r| * L), fun s x t _ ht => Real.exp_le_exp.mpr ?_⟩
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

lemma Decay.mono (hk : Decay σ k) (hfk : ∀ s x t, rad x = 1 → f s x t ≤ k s x t) :
    Decay σ f := by
  intro ε he
  obtain ⟨T, hT⟩ := hk ε he
  exact ⟨T, fun s x t hx h => (hfk s x t hx).trans (hT _ _ _ hx h)⟩

lemma Decay.sup (hf : Decay σ f) (hk : Decay σ k) : Decay σ (f ⊔ k) := by
  intro ε he
  obtain ⟨S, hS⟩ := hf ε he
  obtain ⟨T, hT⟩ := hk ε he
  refine ⟨max S T, fun s x t hx h => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp h
  exact max_le (hS _ _ _ hx h1) (hT _ _ _ hx h2)

lemma Decay.mul (hf : Decay σ f) (hk : Decay σ k)
    (hn : ∀ s x t, rad x = 1 → 0 ≤ k s x t) : Decay σ (f*k) := by
  intro ε he
  obtain ⟨S, hS⟩ := hf ε he
  obtain ⟨T, hT⟩ := hk 1 zero_lt_one
  refine ⟨max S T, fun s x t hx h => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp h
  exact (mul_le_mul (hS _ _ _ hx h1) (hT _ _ _ hx h2) (hn s x t hx) he.le).trans (mul_one _).le

lemma Decay.pos (hf : Decay σ f) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ s x t, rad x = 1 → T ≤ σ*(t-s) → f s x t ≤ ε := by
  obtain ⟨T, hT⟩ := hf ε he
  exact ⟨max 1 T, lt_max_of_lt_left zero_lt_one,
    fun s x t hx ht => hT _ _ _ hx ((le_max_right ..).trans ht)⟩

variable {q : ℝ → V 3}

lemma Decay.at_orbit (hf : Decay σ f) (hq : h.Orbit g q) : DecayAt σ f q := by
  intro ε he
  obtain ⟨T, hT⟩ := hf ε he
  exact ⟨T, fun s t => hT _ _ _ (hq.rad s)⟩

lemma DecayAt.mul (hf : DecayAt σ f q) (hk : DecayAt σ k q)
    (hn : ∀ s t, 0 ≤ k s (q s) t) : DecayAt σ (f*k) q := by
  intro ε he
  obtain ⟨S, hS⟩ := hf ε he
  obtain ⟨T, hT⟩ := hk 1 zero_lt_one
  refine ⟨max S T, fun s t h => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp h
  exact (mul_le_mul (hS _ _ h1) (hT _ _ h2) (hn s t) he.le).trans (mul_one _).le

/-! ## Criteria -/

lemma decay_of_bound {C r : ℝ} (hb : DC.Bound sph f σ C r) (hr : 0 < r) : Decay σ f := by
  intro ε he
  obtain ⟨T, hT, ht⟩ := DC.tail C hr he
  refine ⟨T, fun s x t hx hl => (hb _ _ _ hx (hT.le.trans hl)).trans ?_⟩
  rw [mul_assoc (-_)]
  exact ht _ hl

lemma decayAt_of_bound {C r : ℝ} (hb : DC.Bound (fun s x => x = q s) f σ C r)
    (hr : 0 < r) : DecayAt σ f q := by
  intro ε he
  obtain ⟨T, hT, ht⟩ := DC.tail C hr he
  refine ⟨T, fun s t hl => (hb _ _ _ rfl (hT.le.trans hl)).trans ?_⟩
  rw [mul_assoc (-_)]
  exact ht _ hl

lemma decay_of_block (hσ : |σ| = 1) (hf : h.Tame g f) {L : ℝ} (hL : 0 < L)
    (hb : ∀ s x, rad x = 1 → ∃ t, σ * (t-s) ∈ Icc 1 L ∧ f s x t ≤ 1/2) :
    Decay σ f := by
  obtain ⟨M, hM, hs⟩ := hf.short.pos L
  exact decay_of_bound (DC.bound hσ hL hM.le ⟨hs, hb⟩ hf.toFactor.chains) (DC.rate_pos hL)

lemma decayAt_of_block (hσ : |σ| = 1) (hf : h.Tame g f) (hq : h.Orbit g q)
    {L : ℝ} (hL : 0 < L)
    (hb : ∀ s, ∃ t, σ * (t-s) ∈ Icc 1 L ∧ f s (q s) t ≤ 1/2) :
    DecayAt σ f q := by
  obtain ⟨M, hM, hs⟩ := hf.short.pos L
  have hc : DC.Cert (fun s x => x = q s) f σ L M := {
    short s x t hx := hx.symm ▸ hs s _ t (hq.rad s)
    block s x hx := hx.symm ▸ hb s
  }
  exact decayAt_of_bound (DC.bound hσ hL hM.le hc (hf.toFactor.chains_at hq)) (DC.rate_pos hL)

lemma Decay.bound (hd : Decay σ f) (hσ : |σ| = 1) (hf : h.Tame g f) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ DC.Bound sph f σ C r := by
  obtain ⟨T, hT⟩ := hd (1/2) (by rarith)
  let L := max 1 T
  have hL : 0 < L := lt_max_of_lt_left zero_lt_one
  obtain ⟨M, hM, hs⟩ := hf.short.pos L
  refine ⟨2*M, DC.rate L, by rarith [hM], DC.rate_pos hL, ?_⟩
  apply DC.bound hσ hL hM.le _ hf.toFactor.chains
  refine ⟨hs, fun s x hx => ⟨s+σ*L, ?_, ?_⟩⟩
  · rw [span_mv hσ]
    exact ⟨le_max_left .., le_rfl⟩
  · exact hT s _ _ hx (by rw [span_mv hσ]; exact le_max_right ..)

lemma DecayAt.bound (hd : DecayAt σ f q) (hσ : |σ| = 1) (hf : h.Tame g f)
    (hq : h.Orbit g q) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ DC.Bound (fun s x => x = q s) f σ C r := by
  obtain ⟨T, hT⟩ := hd (1/2) (by rarith)
  let L := max 1 T
  have hL : 0 < L := lt_max_of_lt_left zero_lt_one
  obtain ⟨M, hM, hs⟩ := hf.short.pos L
  refine ⟨2*M, DC.rate L, by rarith [hM], DC.rate_pos hL, ?_⟩
  apply DC.bound hσ hL hM.le _ (hf.toFactor.chains_at hq)
  refine ⟨fun s x t hx => hx.symm ▸ hs s _ t (hq.rad s),
    fun s x hx => ⟨s+σ*L, ?_, ?_⟩⟩
  · rw [span_mv hσ]
    exact ⟨le_max_left .., le_rfl⟩
  · subst x
    exact hT s _ (by rw [span_mv hσ]; exact le_max_right ..)

/-! ## Window tracking and transfer -/

variable {g' : Hy Met} {h' : Hy Sheet} {f' k' : Hy Score} {τ : Hy ℝ}

/-- Match a standard score in finite windows. -/
def Matches (f' : Hy Score) (τ : Hy ℝ) (f : Score) : Prop :=
  ∀ ⦃s₀ x₀ t₀⦄, rad x₀ = 1 →
    ∀ ⦃s : Hy ℝ⦄ ⦃x : Hy (V 3)⦄ ⦃t : Hy ℝ⦄, Near (𝓝 s₀) s → Near (𝓝 x₀) x →
    Ev (rad x = 1) → Near (𝓝 t₀) t → Near (𝓝 (f s₀ x₀ t₀)) (f' (s+τ) x (t+τ))

lemma Matches.mul (hf : Matches f' τ f) (hk : Matches k' τ k) :
    Matches (f'*k') τ (f*k) := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' ht
  exact (hf hx₀ hs hx hx' ht).tendsto.mul (hk hx₀ hs hx hx' ht).tendsto

lemma Matches.sup (hf : Matches f' τ f) (hk : Matches k' τ k) :
    Matches (f' ⊔ k') τ (f ⊔ k) := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' ht
  exact (hf hx₀ hs hx hx' ht).tendsto.max (hk hx₀ hs hx hx' ht).tendsto

lemma Matches.pow (hf : Matches f' τ f) (n : ℕ) :
    Matches (f'^n) τ (f^n) := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' ht
  exact (hf hx₀ hs hx hx' ht).tendsto.pow n

lemma matches_exponential {r' : Hy ℝ} {r : ℝ} (hr : Near (𝓝 r) r') :
    Matches (exponential r') τ (exponential r) := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' ht
  simp only [exponential, add_sub_add_right_eq_sub]
  exact (hr.tendsto.mul (ht.tendsto.sub hs.tendsto)).rexp

lemma Matches.start (hf : Matches f' τ f) {x₀ : V 3} {x : Hy (V 3)}
    (hx₀ : rad x₀ = 1) (hx : Near (𝓝 x₀) x) (hx' : Ev (rad x = 1))
    (d₀ : ℝ) (d : Hy ℝ) (hd : Near (𝓝 d₀) d) :
    Near (𝓝 (f 0 x₀ d₀)) (f' τ x (d+τ)) := by
  simpa only [zero_add] using hf hx₀ (s₀ := 0) (s := 0) tendsto_const_nhds hx hx' hd

lemma near_angle {x : Hy (V 3)} (hx : Ev (rad x = 1)) :
    ∃ x₀, rad x₀ = 1 ∧ Near (𝓝 x₀) x :=
  near_of_isCompact (isCompact_rad_eq _) hx

lemma check_matches (hσ : |σ| = 1)
    (h : ∀ τ : Hy ℝ, ∃ f, Matches f' τ f ∧ Decay σ f) :
    DC.Check sph f' σ := by
  apply DC.check_of_limit
  intro τ x hx
  obtain ⟨x₀, hx₀, hn⟩ := near_angle hx
  obtain ⟨f, hf, hd⟩ := h τ
  obtain ⟨T, hT⟩ := hd (1/4) (by rarith)
  let d := σ * max 1 T
  have he : σ * d = max 1 T := by simpa using span_mv hσ 0 (max 1 T)
  refine ⟨f 0 x₀, ⟨d, ?_, ?_⟩, hf.start hx₀ hn hx⟩
  · rw [he]; exact le_max_left ..
  · exact lt_of_le_of_lt (hT 0 x₀ d hx₀ (by rw [sub_zero, he]; exact le_max_right ..))
      (by rarith)

lemma ev_decay (hσ : |σ| = 1) (hf : Ev (h'.Factor g' f'))
    (h : ∀ τ : Hy ℝ, ∃ f, Matches f' τ f ∧ Decay σ f) :
    Ev (Decay σ f') := by
  obtain ⟨_, _, _, hr, hb⟩ :=
    (check_matches hσ h).bound hσ (hf.mono fun hm => hm.chains)
  exact hb.mono fun h => decay_of_bound h hr

variable {q' : Hy (ℝ → V 3)}

lemma ev_decayAt (hσ : |σ| = 1) (hf : Ev (h'.Factor g' f')) (hq : Ev (h'.Orbit g' q'))
    (h : ∀ τ : Hy ℝ, ∃ f q, Matches f' τ f ∧ DecayAt σ f q ∧ Near (𝓝 (q 0)) (q' τ)) :
    Ev (DecayAt σ f' q') := by
  have hc : DC.Check (fun s x => x = q' s) f' σ := by
    apply DC.check_of_limit
    intro τ x hx
    obtain ⟨f, q, hf, hd, hn⟩ := h τ
    have hn' : Near (𝓝 (q 0)) x := hn.tendsto.congr' (EventuallyEq.symm hx)
    have hx' : Ev (rad x = 1) := by
      filter_upwards [hx, hq] with i hx hq
      rw [hx, hq.rad]
    have hx₀ : rad (q 0) = 1 :=
      (isCompact_rad_eq 1).isClosed.mem_of_tendsto hn'.tendsto hx'
    obtain ⟨T, hT⟩ := hd (1/4) (by rarith)
    let d := σ * max 1 T
    have he : σ * d = max 1 T := by simpa using span_mv hσ 0 (max 1 T)
    refine ⟨f 0 (q 0), ⟨d, ?_, ?_⟩, hf.start hx₀ hn' hx'⟩
    · rw [he]; exact le_max_left ..
    · exact lt_of_le_of_lt (hT 0 d (by rw [sub_zero, he]; exact le_max_right ..)) (by rarith)
  obtain ⟨_, _, _, hr, hb⟩ := hc.bound hσ
    ((hf.and hq).mono fun h => h.1.chains_at h.2)
  exact hb.mono fun h => decayAt_of_bound h hr

/-! ## Periodic continuous scores -/

/-- Periodicity and continuity on sphere, expressed via Matches. -/
structure Steady (P : ℝ) (f : Score) : Prop where
  period (s x t) : f (s+P) x (t+P) = f s x t
  matches_zero : Matches f 0 f

variable {P : ℝ}

lemma Steady.mul (hf : Steady P f) (hk : Steady P k) : Steady P (f*k) where
  period s x t := congrArg₂ (· * ·) (hf.period s x t) (hk.period s x t)
  matches_zero := hf.matches_zero.mul hk.matches_zero

lemma Steady.sup (hf : Steady P f) (hk : Steady P k) : Steady P (f ⊔ k) where
  period s x t := congrArg₂ max (hf.period s x t) (hk.period s x t)
  matches_zero := hf.matches_zero.sup hk.matches_zero

lemma Steady.pow (hf : Steady P f) (n : ℕ) : Steady P (f^n) where
  period s x t := congrArg (· ^ n) (hf.period s x t)
  matches_zero := hf.matches_zero.pow n

lemma steady_exponential (r : ℝ) : Steady P (exponential r) where
  period s x t := by simp only [exponential, add_sub_add_right_eq_sub]
  matches_zero := matches_exponential tendsto_const_nhds

lemma matches_zero_of_cont
    (hc : ∀ s x t, rad x = 1 →
      ContinuousAt (fun v : ℝ × V 3 × ℝ => f v.1 v.2.1 v.2.2) (s, x, t)) :
    Matches f 0 f := by
  intro s₀ x₀ t₀ hx₀ s x t hs hx hx' ht
  simp only [add_zero]
  exact (hc _ _ _ hx₀).tendsto.comp (hs.tendsto.prodMk_nhds (hx.tendsto.prodMk_nhds ht.tendsto))

lemma joint_zsmul {Y : Type*} {F : ℝ → ℝ → Y}
    (h : ∀ s t, F (s+P) (t+P) = F s t) (n : ℤ) (s t : ℝ) :
    F (s+n•P) (t+n•P) = F s t := by
  have hp : Function.Periodic (fun v : ℝ × ℝ => F v.1 v.2) (P, P) := fun v => h _ _
  exact hp.zsmul n (s, t)

lemma Steady.zsmul (hf : Steady P f) (n : ℤ) (s : ℝ) (x : V 3) (t : ℝ) :
    f (s+n•P) x (t+n•P) = f s x t :=
  joint_zsmul (F := fun s t => f s x t) (fun _ _ => hf.period ..) n s t

lemma recenter (hP : 0 < P) (s : Hy ℝ) :
    ∃ (s₀ : ℝ) (n : Hy ℤ), Near (𝓝 s₀) (s+n•P) := by
  have he : Ev (∃ n : ℤ, s+n•P ∈ Icc 0 (0+P)) := by
    apply Ev.of_forall
    intro i
    obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hP s 0).exists
    exact ⟨n, hn.1, hn.2.le⟩
  obtain ⟨n, hn⟩ := ev_exists.mp he
  obtain ⟨s₀, _, h⟩ := near_of_isCompact isCompact_Icc hn
  exact ⟨s₀, n, h⟩

lemma Steady.near (hf : Steady P f) {s₀ t₀ : ℝ} {x₀ : V 3} (hx₀ : rad x₀ = 1)
    {s t : Hy ℝ} {x : Hy (V 3)} {n : Hy ℤ}
    (hs : Near (𝓝 s₀) (s+n•P)) (hx : Near (𝓝 x₀) x) (hx' : Ev (rad x = 1))
    (ht : Near (𝓝 t₀) (t+n•P)) :
    Near (𝓝 (f s₀ x₀ t₀)) (f s x t) := by
  simpa only [add_zero, hf.zsmul] using hf.matches_zero hx₀ hs hx hx' ht

lemma Steady.short (hf : Steady P f) (hP : 0 < P) : ShortBound f := by
  intro L
  by_contra! h
  have hb : Ev (∃ s x t, rad x = 1 ∧ |t-s| ≤ L ∧ (UIdx.index : ℝ) < f s x t) :=
    Ev.of_forall fun {_} => h _
  obtain ⟨s, h⟩ := ev_exists.mp hb
  obtain ⟨x, h⟩ := ev_exists.mp h
  obtain ⟨t, h⟩ := ev_exists.mp h
  obtain ⟨x₀, hx₀, hx⟩ := near_angle h.left
  have hi : Ev (t-s ∈ Icc (-L) L) := h.right.left.mono fun h => abs_le.mp h
  obtain ⟨d, _, hd⟩ := near_of_isCompact isCompact_Icc hi
  obtain ⟨s₀, n, hs⟩ := recenter hP s
  have ht : Near (𝓝 (d+s₀)) (t+n•P) := by
    have ht : Near (𝓝 (d+s₀)) (t-s+(s+n•P)) := hd.tendsto.add hs.tendsto
    simpa only [← add_assoc, sub_add_cancel] using ht
  obtain ⟨m, hm⟩ := exists_nat_gt (f s₀ x₀ (d+s₀))
  have hb := (hf.near hx₀ hs hx h.left ht).ev (ge_mem_nhds hm)
  obtain ⟨i, hi, hl, hu⟩ := ((ev_index m).and (h.right.right.and hb)).exists_point
  exact (hl.trans_le hu).not_ge (Nat.cast_le.mpr hi)

lemma decay_of_pointwise (hσ : |σ| = 1) (hP : 0 < P)
    (hf : h.Factor g f) (hs : Steady P f)
    (hb : ∀ s x, rad x = 1 → ∃ t, 1 ≤ σ * (t-s) ∧ f s x t < 1/2) :
    Decay σ f := by
  have hc : DC.Check sph f σ := by
    apply DC.check_of_limit
    intro s x hx'
    obtain ⟨s₀, n, hn⟩ := recenter hP s
    obtain ⟨x₀, hx₀, hx⟩ := near_angle hx'
    obtain ⟨t, h1, ht⟩ := hb s₀ x₀ hx₀
    refine ⟨fun d => f s₀ x₀ (d+s₀), ⟨t-s₀, h1, ?_⟩, ?_⟩
    · simpa only [sub_add_cancel] using ht
    intro d₀ d hd
    apply hs.near hx₀ hn hx hx'
    simp only [add_assoc]
    exact hd.tendsto.add hn.tendsto
  obtain ⟨_, _, _, hr, hb⟩ := hc.bound hσ (ev_const.mpr hf.chains)
  exact decay_of_bound (ev_const.mp hb) hr

/-! ## Period test on an orbit -/

lemma Factor.at_submul (hf : h.Factor g f) (hq : h.Orbit g q) (s t u : ℝ) :
    f s (q s) t ≤ f s (q s) u * f u (q u) t := by
  simpa only [hq.step] using hf.submul s _ t (hq.rad s) u

lemma Steady.at_zsmul (hf : Steady P f) (hq : Function.Periodic q P) (n : ℤ) (s t : ℝ) :
    f (s+n•P) (q (s+n•P)) (t+n•P) = f s (q s) t := by
  rw [hq.zsmul, hf.zsmul]

lemma bound_orbit_period (hσ : |σ| = 1) (hP : 0 < P)
    (hf : h.Factor g f) (hs : Steady P f)
    (hq : h.Orbit g q) (hp : Function.Periodic q P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s t : ℝ), |σ * (t-s) - n * P| ≤ P →
      f s (q s) t ≤ C * f 0 (q 0) (σ*P) ^ n := by
  obtain ⟨M, hM, hs'⟩ := (hs.short hP).pos (2*P)
  let b := f 0 (q 0) (σ*P)
  have hsq : σ^2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hz (n : ℕ) (t : ℝ) (ht : |σ*t - n*P| ≤ 2*P) : f 0 (q 0) t ≤ b^n * M := by
    induction n generalizing t with
    | zero =>
      rw [pow_zero, one_mul]
      apply hs' _ _ _ (hq.rad 0)
      simpa only [Nat.cast_zero, zero_mul, sub_zero, abs_mul, hσ, one_mul] using ht
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      apply (hf.at_submul hq 0 t (σ*P)).trans
      apply mul_le_mul_of_nonneg_left _ (hf.nonneg _ _ _ (hq.rad 0))
      obtain ⟨i, hi⟩ : ∃ i : ℤ, i•P = -(σ*P) := by
        rcases abs_eq (by rarith : (0:ℝ) ≤ 1) |>.mp hσ with h | h
        · exact ⟨-1, by simp [h]⟩
        · exact ⟨1, by simp [h]⟩
      rw [← hs.at_zsmul hp i, hi, add_neg_cancel]
      apply ih
      rw [Nat.cast_succ] at ht
      rwa [show σ * (t + -(σ*P)) - n*P = σ*t - (n+1:ℝ)*P by rarith [hsq * P]]
  refine ⟨M*M, mul_pos hM hM, fun n s t hl => ?_⟩
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hP s 0).exists
  rw [← hs.at_zsmul hp i]
  apply (hf.at_submul hq _ _ 0).trans
  have hs0 : |s+i•P| ≤ P := by
    rw [abs_of_nonneg hi.1]
    simpa only [zero_add] using hi.2.le
  rw [mul_assoc, mul_comm M (f 0 _ _ ^ _)]
  apply mul_le_mul (hs' _ _ _ (hq.rad _) ?_) (hz n _ ?_) (hf.nonneg _ _ _ (hq.rad _)) hM.le
  · rw [zero_sub, abs_neg]
    exact hs0.trans (by rarith [hP])
  · rw [show σ * (t+i•P) - n*P = σ * (t-s) - n*P + σ * (s+i•P) by rarith, two_mul]
    apply (abs_add_le ..).trans
    apply add_le_add hl
    rwa [abs_mul, hσ, one_mul]

def BoundedAt (σ : ℝ) (f : Score) (q : ℝ → V 3) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s t, 0 ≤ σ * (t-s) → f s (q s) t ≤ C

lemma BoundedAt.mul (hf : BoundedAt σ f q) (hk : DecayAt σ k q)
    (hn : ∀ s t, 0 ≤ k s (q s) t) :
    DecayAt σ (f*k) q := by
  intro ε he
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨T, hT⟩ := hk _ (div_pos he hC)
  refine ⟨max 0 T, fun s t ht => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp ht
  exact (mul_le_mul (h s t h1) (hT _ _ h2) (hn s t) hC.le).trans
    (mul_div_cancel₀ _ hC.ne').le

lemma boundedAt_of_period (hσ : |σ| = 1) (hP : 0 < P)
    (hf : h.Factor g f) (hs : Steady P f)
    (hq : h.Orbit g q) (hp : Function.Periodic q P)
    (hb : f 0 (q 0) (σ*P) ≤ 1) :
    BoundedAt σ f q := by
  obtain ⟨C, hC, h⟩ := bound_orbit_period hσ hP hf hs hq hp
  refine ⟨C, hC, fun s t hl => ?_⟩
  let n := ⌊σ * (t-s) / P⌋₊
  apply (h n s t ?_).trans
  · exact mul_le_of_le_one_right hC.le (pow_le_one₀ (hf.nonneg _ _ _ (hq.rad 0)) hb)
  have h1 : (n:ℝ)*P ≤ σ * (t-s) := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg hl hP.le))
  have h2 : σ * (t-s) < ((n:ℝ)+1)*P := (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one _)
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  rarith [h2]

lemma decayAt_of_period (hσ : |σ| = 1) (hP : 0 < P)
    (hf : h.Factor g f) (hs : Steady P f)
    (hq : h.Orbit g q) (hp : Function.Periodic q P)
    (hb : f 0 (q 0) (σ*P) < 1) :
    DecayAt σ f q := by
  obtain ⟨C, hC, h⟩ := bound_orbit_period hσ hP hf hs hq hp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (hf.nonneg _ _ _ (hq.rad 0)) hb).const_mul C
  rw [mul_zero] at ht
  have he := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/P))
  obtain ⟨n, hn, hn'⟩ := (he.and (ht.eventually (ge_mem_nhds (by rarith : (0:ℝ) < 1/2)))).exists
  have h1 : 1 ≤ (n:ℝ)*P := (div_le_iff₀ hP).mp hn
  apply decayAt_of_block hσ ⟨hf, hs.short hP⟩ hq (zero_lt_one.trans_le h1)
  intro s
  refine ⟨s + σ*(n*P), ?_, (h n s _ ?_).trans hn'⟩
  · rw [span_mv hσ]
    exact ⟨h1, le_rfl⟩
  rw [span_mv hσ, sub_self, abs_zero]
  exact hP.le

end Sheet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
