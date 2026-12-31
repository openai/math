module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Ultra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Field

/-!
# Blending symbols above U

`Para.blend`: blend over `n > Ktop` by dyadic cutoffs. Near each
point this reduces to a three-point stencil of scales. Work in a
regime (`crisp`) like `rapid` but with full gain per frequency
derivative. To prove a symbol estimate on a blend, we can ask
for `Spray`, requiring the estimate at hot (high-frequency) points
for samples at "chosen" dyadic indices, which include the stencil.
Here "chosen" puts a bound on the rear scale (the one governing
higher physical derivatives in the application).

For use on local coefficient corrections, see `Kick`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

open Solve Filter Topology
open Para (rear blend)
open Torus (br)
open DSS (dySym level)
open DSS.Regime (br_facts)
open scoped Matrix.Norms.Elementwise

variable [Cut]

/-! ## Stencil -/

section
variable [Trial]

@[expose] def first (k : X 4) : ℕ :=
  max (Ktop+1) (DSS.index (max 1 (len k)) - 1)

/-- Pick three dyadic indices to describe a blend locally. -/
@[expose] def pick (k : X 4) (i : Fin 3) : ℕ :=
  first k + i

theorem pick_large (k i) : Ktop < pick k i := by unfold pick first; omega

theorem pick_le {k : X 4} (hk : U ≤ len k) (i) :
    level (pick k i) ≤ 8 * len k := by
  have h1 := U_ge.trans hk
  suffices h : level (first k) ≤ 2 * len k by
    apply le_trans (DSS.level_mono.monotone (show pick k i ≤ first k + 2 by unfold pick; omega))
    rw [DSS.level_succ, DSS.level_succ]
    linarith
  unfold first
  rw [max_eq_right h1]
  rcases max_choice (Ktop+1) (DSS.index (len k) - 1) with e | e
  · rw [e, DSS.level_succ]
    unfold U at hk
    linarith
  rw [e]
  exact le_trans (DSS.level_mono.monotone (Nat.sub_le ..))
    ((DSS.index_le h1).trans (by linarith))

variable {z : Loc}

/-- The low symbols are one from the last stencil index through infinity, and
if the stencil only starts after `Ktop+1`, zero before that start. -/
private theorem stencil :
    ∀ᶠ w : Loc in 𝓝 z,
    (∀ n, first z.2 + 2 ≤ n → DSS.lowSym (level n) w = 1) ∧
    (Ktop+1 < first z.2 →
      ∀ n, n < first z.2 → DSS.lowSym (level n) w = 0) := by
  let p := max 1 (len z.2)
  let m := DSS.index p
  let j := first z.2
  have hj : j = max (Ktop+1) (m-1) := rfl
  have hp := DSS.index_le (show 1 ≤ p from le_max_left ..)
  have hc : ContinuousAt (fun w : Loc => len w.2) z :=
    (continuous_len.comp continuous_snd).continuousAt
  rw [eventually_and]
  constructor
  · have hup : len z.2 < level (j+2) := by
      apply lt_of_lt_of_le _ (DSS.level_mono.monotone (show m+1 ≤ j+2 by omega))
      rw [DSS.level_succ]
      exact lt_of_le_of_lt (le_max_right ..) (DSS.index_large p)
    filter_upwards [hc.eventually (gt_mem_nhds hup)] with w hw n hn
    exact DSS.low_inner (DSS.level_one _) (le_trans (le_of_lt hw) (DSS.level_mono.monotone hn))
  · by_cases h : Ktop+1 < j
    · have hlo : level j < len z.2 :=
        (lt_max_iff.mp (lt_of_lt_of_le (DSS.level_mono (show j < m by omega)) hp)).resolve_left
          (not_lt.mpr (DSS.level_one _))
      filter_upwards [hc.eventually (lt_mem_nhds hlo)] with w hw _ n hn
      apply DSS.low_outer (DSS.level_one _)
      rw [mul_comm, ← DSS.level_succ]
      exact le_trans (DSS.level_mono.monotone hn) (le_of_lt hw)
    · exact Eventually.of_forall fun _ h' => (h h').elim

/-- The cutoffs for the picks sum to the upper-frequency cutoff as a germ. -/
theorem pick_ultra :
    (fun w : Loc => ∑ i, dySym (pick z.2 i) w) =ᶠ[𝓝 z]
    fun w => (ultra U w.2 : ℂ) := by
  let j := first z.2 - 1
  have lo : Ktop+1 ≤ first z.2 := le_max_left ..
  have hj : first z.2 = j+1 := by dsimp [j]; omega
  filter_upwards [stencil (z := z)] with w hw
  have low : DSS.lowSym (level j) w = DSS.lowSym U w := by
    rcases lo.eq_or_lt with h | h
    · rewrite [show j = Ktop by omega]; rfl
    unfold U
    rw [hw.2 h j (by omega), hw.2 h _ (by omega)]
  rw [Fin.sum_univ_three, ultra, Complex.ofReal_sub, Complex.ofReal_one]
  simp only [pick, hj, Fin.val_zero, Fin.val_one, Fin.isValue, Nat.add_zero,
    dySym, Pi.sub_apply]
  rw [low, hw.1 (j+1+1+1) (by omega)]
  unfold DSS.lowSym
  abel

/-- Blend locally given by just the stencil. -/
theorem blend_stencil (a) (z : Loc) :
    blend a =ᶠ[𝓝 z]
      fun w => ∑ i, dySym (pick z.2 i) w • a (pick z.2 i) w := by
  filter_upwards [stencil (z := z)] with w hw
  unfold blend
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (pick z.2)) ?_,
    Finset.sum_image (by
      intro i _ j _ he
      exact Fin.ext (Nat.add_left_cancel he))]
  · simp only [ite_eq_left (pick_large _ _)]
  intro n hn
  simp only [Function.mem_support, ne_eq] at hn
  split at hn
  case isFalse => contradiction
  case isTrue h =>
    cases n with
    | zero => omega
    | succ n =>
      have lo : first z.2 ≤ n+1 := by
        by_contra! he
        have hh := hw.2 (by omega)
        exact hn (by rw [dySym, Pi.sub_apply, hh (n+1) he, hh n (by omega), sub_self, zero_smul])
      have hi : n+1 ≤ first z.2 + 2 := by
        by_contra! he
        exact hn (by rw [dySym, Pi.sub_apply, hw.1 _ he.le, hw.1 n (by omega), sub_self, zero_smul])
      exact Finset.mem_image.mpr
        ⟨⟨n+1-first z.2, by omega⟩, Finset.mem_univ _, Nat.add_sub_of_le lo⟩

theorem blend_eq (a) (z : Loc) :
    blend a z = ∑ i, dySym (pick z.2 i) z • a (pick z.2 i) z :=
  (blend_stencil a z).eq_of_nhds

theorem blend_off (a) (hz : len z.2 < U) :
    blend a =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [((continuous_len.comp continuous_snd).tendsto z).eventually
    (gt_mem_nhds hz)] with w hw
  rw [blend_eq]
  apply Finset.sum_eq_zero
  intro i _
  have hh := pick_large w.2 i
  have low (n) (hn : Ktop ≤ n) :=
    DSS.low_inner (z := w) (DSS.level_one n)
      ((le_of_lt hw).trans (DSS.level_mono.monotone hn))
  generalize pick w.2 i = n at *
  cases n with
  | zero => omega
  | succ n => rw [dySym, Pi.sub_apply, low _ hh.le, low n (by omega), sub_self, zero_smul]

theorem blend_reality (a) (h : ∀ n, Ktop < n → Reality per (a n)) :
    Reality per (blend a) := by
  have hp (ξ : X 4) : pick (-ξ) = pick ξ := by
    funext i
    simp [pick, first, len_neg]
  intro i j
  constructor
  · intro x hx ξ
    simp only [PDO.entry, blend_eq, hp, Matrix.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact ((h _ (pick_large ξ r)).weight
      ⟨DSS.dy_real _, DSS.dy_echo _ _⟩ i j).1 x hx ξ
  · intro ξ x
    simp only [PDO.entry, blend_eq, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    exact ((h _ (pick_large ξ r)).weight
      ⟨DSS.dy_real _, DSS.dy_echo _ _⟩ i j).2 ξ x

theorem blend_add (a b) : blend a + blend b = blend (fun n => a n + b n) := by
  funext z
  simp only [Pi.add_apply, blend_eq, smul_add, Finset.sum_add_distrib]

theorem run_blend (δ i) (a : Bool → ℕ → Loc → Staff) :
    run δ i (fun k => blend (a k)) =
      blend (fun n => run δ i (fun k => a k n)) := by
  cases i
  · rfl
  · rfl
  funext z
  simp only [run, Pi.smul_apply, Pi.sub_apply, blend_eq, ← Finset.sum_sub_distrib,
    ← smul_sub, Finset.smul_sum, smul_comm δ⁻¹ (dySym _ z)]

end

/-! ## The two scales -/

variable [Run]

/-- On-band dyadic indices. -/
@[expose] def Above (n : ℋ ℕ) : Prop := Ev (Ktop < n)

theorem Above.price {n : ℋ ℕ} (hn : Above n) :
    Ev (U ≤ level n) ∧ Ev (0 < level n) :=
  ⟨Ev.mono hn (fun h => DSS.level_mono.monotone h.le),
    .all (lt_of_lt_of_le zero_lt_one (DSS.level_one _))⟩

/-- The rear scale is between `freq` and the previous dyadic. -/
theorem Above.facts {n : ℋ ℕ} (hn : Above n) :
    Ev (freq ≤ level (rear n)) ∧
    Ev (rear n < n) ∧
    N.g.Dom (level (rear n) ^ 2) (freq * level n) ∧
    N.g.Dom (freq * level n) (level (rear n) ^ 2) := by
  have hs : Ev (1 ≤ Real.sqrt (freq * level n)) :=
    .all (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le one_lt_freq.le (DSS.level_one _)))
  have hr : Ev (0 < level (rear n)) := .all (lt_of_lt_of_le zero_lt_one (DSS.level_one _))
  have hlo : Ev (level (rear n) ≤ Real.sqrt (freq * level n)) := hs.mono DSS.index_le
  have hhi : Ev (Real.sqrt (freq * level n) < level (rear n)*2) := .all (DSS.index_large _)
  have hlt : Ev (level (rear n) < level n) := by
    dominance only [hn.price, hr, hlo, N_facts, U_facts, beta_info]
  refine ⟨?_, hlt.mono (fun h => DSS.level_mono.lt_iff_lt.mp h), ?_, ?_⟩
  · dominance only [hn.price, hr, hhi, N_facts, U_facts, beta_info]
  · dominance only [hr, hlo, N_facts, hn.price]
  · dominance only [hr, hhi, N_facts, hn.price]

theorem Above.high {n : ℋ ℕ} (hn : Above n) : Ev (freq ≤ level (rear n)) := hn.facts.1

abbrev crisp : DSS.Regime :=
  { rapid with
    ρ := 1
    lt := by change 1 - β/4 < _; price only [beta_info]
    sum := by dsimp [rapid]; price only [beta_info]
    ρ_le := le_rfl }

/-- Hyperpoints over the frequency band of interest (including the boundary). -/
structure Hot (z : ℋ Loc) : Prop where
  x : Ev (z.1 ≠ 0)
  k : Ev (U ≤ len z.2)

structure Chosen (z : ℋ Loc) (n : ℋ ℕ) : Prop extends Hot z where
  above : Above n
  rear_le : N.g.Dom (level (rear n)) (br z.2 ^ crisp.δ)

namespace Hot

variable {z : ℋ Loc}

theorem price (hz : Hot z) : Ev (U ≤ br z.2) ∧ Ev (1 ≤ br z.2) :=
  ⟨hz.k.mono fun h => h.trans (Torus.len_le_br _), (br_facts z).1⟩

theorem freq_le (hz : Hot z) : N.g.Dom freq (br z.2) := by
  dominance only [hz.price, N_facts, U_facts, beta_info]

theorem chosen (hz : Hot z) (i : Fin 3) : Chosen z (pick z.2 i) := by
  have ha : Above (pick z.2 i) := Ev.all (pick_large _ _)
  refine ⟨hz, ha, ?_⟩
  have h : Ev (level (pick z.2 i) ≤ 8 * br z.2) :=
    hz.k.mono fun h => (pick_le h i).trans (by gcongr; exact Torus.len_le_br _)
  dsimp [crisp, rapid]
  dominance only [h, hz.price, ha.price, ha.facts, beta_info, U_facts, N_facts]

theorem off {y : ℋ Loc} (hy : Ev (y.1 ≠ 0)) (h : ¬ Hot y) :
    Ev (len y.2 < U) := (Ev.not_iff.mpr (show ¬ Ev (U ≤ len y.2) from
      fun hk => h ⟨hy, hk⟩)).mono not_le.mp

end Hot

/-! ## Crisp symbol algebra for the stencil -/

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Radius-scaled x-derivative at fixed relative frequency. -/
@[expose] def px (i : Fin 4) (a : Loc → Y) (w : Loc) :=
  len w.1 • pd (Sum.inl i) a w

/-- Radial-frequency term: add to `px` to get `nx`. -/
@[expose] def rx (i : Fin 4) (a : Loc → Y) (w : Loc) :=
  (w.1 i / len w.1) • ∑ j, w.2 j • pd (Sum.inr j) a w

variable {t : ℝ} {r : ℋ ℝ} {a : ℋ (Loc → Y)}

theorem from_crisp (ha : crisp.S t r a) : rapid.S t r a := by
  intro z hz
  apply (ha z hz).cost
  intro i
  cases i
  · exact .refl
  · dsimp [DSS.Regime.cap, crisp, rapid]
    dominance only [beta_info, br_facts z]

theorem crisp_rx (ha : crisp.S t r a) (i : Fin 4) : crisp.S t r (rx i a) := by
  apply ((crisp.radial i).smul (DSS.Regime.S.sum Finset.univ
    (fun j _ => (crisp.xi.apply j).smul (ha.pdk j)))).mono
    (by change 0+(1+(t-1)) ≤ t; price) _
  dominance only

theorem crisp_sharp (ha : crisp.S t r a) (hp : ∀ i, crisp.S t r (px i a)) :
    Sharp rapid t r a := by
  have h (i) : crisp.S t r (nx i a) := (hp i).add (crisp_rx ha i)
  exact ⟨from_crisp ha, fun i => from_crisp (h i),
    fun i => from_crisp (ha.nk i), fun i j => from_crisp ((h j).nk i)⟩

end

theorem dy_sym {z : ℋ Loc} (hz : Ev (z.1 ≠ 0)) (n : ℋ ℕ) :
    N.g.Sym ⊤ (dySym n) z (crisp.cap z) 1 :=
  (crisp.dy n 0 z hz).mono (by simp only [neg_zero, Real.rpow_zero, mul_one]; exact .refl)

/-- Symbol estimates on chosen samples; sufficient for estimates on blend. -/
@[expose] def Spray (t : ℝ) (r : ℋ ℝ) (a : ℋ (ℕ → Loc → Staff)) : Prop :=
  ∀ (z : ℋ Loc) (n : ℋ ℕ), Chosen z n →
    N.g.Sym ⊤ (a n) z (crisp.cap z) (r * br z.2 ^ t)

namespace Spray

variable {a b : ℋ (ℕ → Loc → Staff)} {t : ℝ} {r : ℋ ℝ}

theorem sym (ha : Spray t r a) : crisp.S t r (blend a) := by
  intro z hz
  by_cases h : Hot z
  · have hs := Gauge.Sym.sum Finset.univ (fun i _ =>
      ((dy_sym hz (pick z.2 i)).smul (ha z _ (h.chosen i))))
    exact (hs.mono (by dominance only)).congr (.all (blend_stencil _ _))
  exact Gauge.Sym.zero.congr ((Hot.off hz h).mono fun h => blend_off _ h)

theorem add (ha : Spray t r a) (hb : Spray t r b) :
    Spray t r (fun n => a n + b n) :=
  fun z n h => (ha z n h).add (hb z n h)

theorem restrict (ha : Spray t r a) (p : ℋ (ℕ → Prop)) [∀ [Cur], DecidablePred p] :
    Spray t r (fun n => if p n then a n else 0) := by
  intro z n h
  dsimp only
  by_cases hp : Ev (p n)
  · exact (ha z n h).congr (g := if p n then a n else 0)
      (hp.mono fun h => by rw [ite_eq_left h])
  exact Gauge.Sym.zero.congr ((Ev.not_iff.mpr hp).mono fun h => by
    rewrite [ite_eq_right h]
    exact EventuallyEq.rfl)

omit [Run] [Cut] in
private theorem dy_pd (z : Loc) (n i) (h : DifferentiableAt ℝ (dySym n) z) :
    pd (Sum.inl i) (dySym n) z = 0 := by
  rw [pd_inl i h]
  cases n <;> simp [dySym, DSS.lowSym]

/-- Blending commutes with `px`. -/
theorem px_eq (ha : Spray t r a) (i) :
    Ev (∀ z : Loc, z.1 ≠ 0 →
      px i (blend a) z = blend (fun n => px i (a n)) z) := by
  refine Ev.forall_imp.mpr fun z hz => ?_
  by_cases h : Hot z
  case neg =>
    evt [Hot.off hz h] with h
    rw [(blend_off _ h).eq_of_nhds, px, pd_congr _ (blend_off a h), pd_const, smul_zero]
  have hd : Ev (∀ j, DifferentiableAt ℝ (a (pick z.2 j)) z ∧
                     DifferentiableAt ℝ (dySym (pick z.2 j)) z) :=
    Ev.forall_finite.mpr fun j =>
      (((ha z _ (h.chosen j)).uc 1 le_top).mono CAt.diff1).and
        (((dy_sym hz _).uc 1 le_top).mono CAt.diff1)
  evt [hd]
  rw [px, pd_congr _ (blend_stencil a z), pd_sum, blend_eq, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_smul _ (hd j).2 (hd j).1, dy_pd _ _ _ (hd j).2, zero_smul, zero_add]
    exact smul_comm ..
  · exact fun j _ => (hd j).2.smul (hd j).1

end Spray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
