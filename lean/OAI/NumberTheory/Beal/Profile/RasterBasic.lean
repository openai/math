/-
Compare Mathlib.MeasureTheory.Integral.Bochner.Basic.
Integral monotonicity via almost-everywhere inequalities.

Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/
module
public import OAI.NumberTheory.Beal.Profile.Raster
public import OAI.NumberTheory.Beal.ProbeCalculus.Partition

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h s t k : ℝ} {f g j : ℝ → ℝ}

def bend (h k : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => max h (f r - k / r)

def line (a b s : ℝ) : ℝ → ℝ :=
  bend a s (fun _ => b)

lemma radial_line (hs : 0 < s) : Radial a (line a b s) :=
  .hinge _ _ hs

lemma radial_bend_pos (hf : Radial a f) (hk : 0 < k) :
    Radial h (bend h k f) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine (Radial.hinge h M hk).of_le ?_ (fun _ _ => le_max_left ..)
    (fun r hr => max_le_max_left _ (sub_le_sub_right (hM r hr) _))
  unfold bend
  exact measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id'))

lemma radial_bend (hf : Radial a f) (hh : a ≤ h) (hk : 0 ≤ k) :
    Radial h (bend h k f) := by
  obtain hk | rfl := hk.lt_or_eq
  · exact radial_bend_pos hf hk
  · unfold bend
    simpa only [zero_div, sub_zero] using hf.raise hh

/-- Two successive bends. -/
lemma bend_bend (hh : a ≤ h) (hk : 0 ≤ k) {r : ℝ} (hr : 0 < r) :
    bend h k (bend a s f) r = bend h (s + k) f r := by
  unfold bend
  rw [← max_sub_sub_right, ← max_assoc, max_eq_left ((sub_le_self a (div_nonneg hk hr.le)).trans hh),
    sub_sub, add_div]

lemma bend_sup (h k : ℝ) (f g : ℝ → ℝ) :
    bend h k (f ⊔ g) = bend h k f ⊔ bend h k g := by
  funext r
  simp only [bend, Pi.sup_apply, ← max_sub_sub_right]
  ac_rfl

lemma bend_shift (h k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    bend (h + t) k (fun r => f r + t) = fun r => bend h k f r + t := by
  funext r; unfold bend
  rw [add_sub_right_comm, max_add_add_right]

/-! ### Bose costs -/

class Spectrum (μ : Measure ℝ) : Prop where
  positive : ∀ᵐ r ∂μ, 0 < r
  tail (l : ℝ) : 0 < l → μ (Ici l) < ∞

variable (μ : Measure ℝ)

/-- Directed profile defect. -/
def cost (f g : ℝ → ℝ) : ℝ :=
  ∫ r, max (f r - g r) 0 ∂μ

lemma cost_nonneg : 0 ≤ cost μ f g := integral_nonneg fun _ => le_max_right ..

@[simp] lemma cost_self (f : ℝ → ℝ) : cost μ f f = 0 := by simp [cost]

lemma cost_shift (f g : ℝ → ℝ) (t : ℝ) :
    cost μ (fun r => f r + t) (fun r => g r + t) = cost μ f g := by simp [cost]

section
variable [Spectrum μ]

lemma integral_congr (h : ∀ r, 0 < r → f r = g r) : ∫ r, f r ∂μ = ∫ r, g r ∂μ :=
  integral_congr_ae (Spectrum.positive.mono h)

lemma cost_congr {F G : ℝ → ℝ}
    (h : ∀ r, 0 < r → max (f r - g r) 0 = max (F r - G r) 0) :
    cost μ f g = cost μ F G :=
  integral_congr μ h

lemma cost_of_le (h : ∀ r, 0 < r → f r ≤ g r) : cost μ f g = 0 := by
  rw [← cost_self μ g]
  exact cost_congr μ fun r hr => by rw [max_eq_right (sub_nonpos.mpr (h r hr)), sub_self, max_self]

lemma integral_le (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ r, 0 < r → f r ≤ g r) : ∫ r, f r ∂μ ≤ ∫ r, g r ∂μ :=
  integral_mono_ae hf hg (Spectrum.positive.mono h)

lemma cost_of_ge (h : ∀ r, 0 < r → g r ≤ f r) :
    cost μ f g = ∫ r, f r - g r ∂μ :=
  integral_congr μ fun r hr => max_eq_left (sub_nonneg.mpr (h r hr))

lemma cost_base (hf : Radial a f) :
    cost μ f (fun _ => a) = ∫ r, f r - a ∂μ :=
  cost_of_ge μ fun _ hr => hf.le hr

lemma integrable_base (hf : Radial a f) :
    Integrable (fun r => f r - a) μ :=
  hf.integrable Spectrum.positive Spectrum.tail

lemma cost_int_of_le (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b) :
    Integrable (fun r => max (f r - g r) 0) μ := by
  apply (integrable_base μ hf).mono'
    ((hf.measurable.sub hg.measurable).max measurable_const).aestronglyMeasurable
  filter_upwards [Spectrum.positive (μ := μ)] with r hr
  change ‖max (f r - g r) 0‖ ≤ f r - a
  rw [Real.norm_of_nonneg (le_max_right ..)]
  exact max_le (sub_le_sub_left (hab.trans (hg.le hr)) _) (sub_nonneg.mpr (hf.le hr))

lemma cost_int (hf : Radial a f) (hg : Radial a g) :
    Integrable (fun r => max (f r - g r) 0) μ :=
  cost_int_of_le μ hf hg le_rfl

lemma cost_triangle (hf : Radial a f) (hg : Radial a g) (hj : Radial a j) :
    cost μ f j ≤ cost μ f g + cost μ g j := by
  rw [cost, cost, cost, ← integral_add (cost_int μ hf hg) (cost_int μ hg hj)]
  apply integral_le μ (cost_int μ hf hj) ((cost_int μ hf hg).add (cost_int μ hg hj))
  exact fun _ _ => max_le
    (le_trans (sub_add_sub_cancel _ _ _).symm.le (add_le_add (le_max_left ..) (le_max_left ..)))
    (add_nonneg (le_max_right ..) (le_max_right ..))

lemma cost_bend_le (hf : Radial a f) (hg : Radial a g) (hh : a ≤ h) (hk : 0 ≤ k) :
    cost μ (bend h k f) (bend h k g) ≤ cost μ f g := by
  apply integral_le μ (cost_int μ (radial_bend hf hh hk) (radial_bend hg hh hk)) (cost_int μ hf hg)
  intro r _
  apply max_le _ (le_max_right ..)
  unfold bend
  rw [← max_sub_sub_right]
  exact max_le
    ((sub_nonpos.mpr (le_max_left ..)).trans (le_max_right ..))
    ((sub_le_sub_left (le_max_right ..) _).trans (by rw [sub_sub_sub_cancel_right]; exact le_max_left ..))

lemma cost_mono_measure (hf : Radial a f) (hg : Radial a g) {ν : Measure ℝ} (h : ν ≤ μ) :
    cost ν f g ≤ cost μ f g :=
  integral_mono_measure h (Eventually.of_forall fun _ => le_max_right ..) (cost_int μ hf hg)

lemma cost_sup_add_inf (hf : Radial a f) (hg : Radial a g) :
    cost μ (f ⊔ g) (fun _ => a) + cost μ (f ⊓ g) (fun _ => a) =
      cost μ f (fun _ => a) + cost μ g (fun _ => a) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  have hi : Radial a (f ⊓ g) := hf.inf hg
  rw [cost_base μ hs, cost_base μ hi, cost_base μ hf, cost_base μ hg,
    ← integral_add (integrable_base μ hs) (integrable_base μ hi),
    ← integral_add (integrable_base μ hf) (integrable_base μ hg)]
  apply integral_congr
  intro r _
  rw [Pi.sup_apply, Pi.inf_apply, sub_add_sub_comm, max_add_min, ← sub_add_sub_comm]

lemma cost_eq_sub (hf : Radial a f) (hg : Radial a g) :
    cost μ f g = cost μ (f ⊔ g) (fun _ => a) - cost μ g (fun _ => a) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  rw [cost_base μ hs, cost_base μ hg,
    ← integral_sub (integrable_base μ hs) (integrable_base μ hg)]
  apply integral_congr
  intro r _
  rw [Pi.sup_apply, sub_sub_sub_cancel_right, ← max_sub_sub_right, sub_self]

end

/-! ### Shape measure -/

section
variable [Bose]

instance : Spectrum (L.μShape I S b) where
  positive := Measure.ae_sum_iff.mpr fun _ =>
    ae_mono (L.bose.μ_le_logHaar _ _) logHaar_ae_pos
  tail l hl := by
    let := Fintype.ofFinite S.D
    rw [μShape, Measure.sum_apply _ measurableSet_Ici, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => L.bose.μ_Ici_lt_top _ _ hl

lemma μ_mono (h : J ≤ I) : L.μ J b ≤ L.μ I b := by
  induction h using Sector.subsector_induction with
  | self => exact le_rfl
  | split v _ _ ih =>
    apply ih.trans
    rcases v with v | v <;> rw [L.bose.μ_split v]
    · intro s; rw [Measure.add_apply]; exact le_self_add
    · intro s; rw [Measure.add_apply]; exact le_add_self

lemma μShape_mono (h : J ≤ I) : L.μShape J S b ≤ L.μShape I S b := by
  let := Fintype.ofFinite S.D
  rw [μShape, μShape, Measure.sum_fintype, Measure.sum_fintype]
  exact Finset.sum_le_sum fun _ _ => μ_mono h

end

/-- Short for a vertical query. -/
abbrev q (L : LocalModel B p) (I : Sector) (S : Shape) (a b s : ℝ) : L.Screen I S :=
  L.query I S (up a) (up b) s

lemma up_le (hh : a ≤ h) : ∀ r ∈ I, temp r (up a) ≤ temp r (up h) := by
  intros; simpa using hh

local notation "Q" => q L I S

section
variable [Bose]

lemma tap_le_q (hs : 0 ≤ s) : Probe.tap (up a) ≤ Q a b s :=
  L.bose.tap_le_query hs

lemma q_floor (hs : 0 ≤ s) (hh : a ≤ h) :
    Q a b s ⊔ Probe.tap (up h) = Q h b s :=
  L.bose.query_floor hs (up_le hh)

lemma q_le_tap (hs : 0 ≤ s) (ha : a ≤ h) (hb : b ≤ h) :
    Q a b s ≤ Probe.tap (up h) :=
  (L.bose.query_le_taps hs).trans
    (sup_le (Probe.tap_mono (up_le ha)) (Probe.tap_mono (up_le hb)))

lemma q_eq_tap (hs : 0 ≤ s) (h : b ≤ a) :
    Q a b s = Probe.tap (up a) :=
  le_antisymm (q_le_tap hs le_rfl h) (tap_le_q hs)

lemma q_mono (hb : b ≤ h) (ht : 0 ≤ t) (hs : t ≤ s) :
    Q a b s ≤ Q a h t :=
  L.bose.query_mono ht hs (up_le hb)

lemma shift_q (hs : 0 ≤ s) (t : ℝ) :
    (Q a b s).shift (up t) = Q (a + t) (b + t) s := by
  unfold q
  rw [L.bose.shift_query hs, up_add, up_add]

lemma res_q (hs : 0 ≤ s) (h : J ≤ I) : (Q a b s).res J = q L J S a b s :=
  L.bose.res_query hs h

lemma cap_q (hs : 0 < s) :
    (Q a b s).cap (up a) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) (line a b s) (fun _ => a)) := by
  let := Fintype.ofFinite S.D
  have he : cost (L.μShape I S 1) (line a b s) (fun _ => a) =
      ∫ r, max (b - a - s / r) 0 ∂L.μShape I S 1 := by
    rw [cost_base _ (radial_line hs)]
    refine integral_congr _ fun r _ => ?_
    unfold line bend
    rw [← max_sub_sub_right, sub_self, sub_right_comm, max_comm]
  unfold q
  rw [he, μShape, Measure.sum_fintype,
    integral_finsetSum_measure (fun _ _ => L.bose.integrable_hinge _ _ _ hs),
    map_sum, L.bose.cap_query S hs.le]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hw : (0 : ℝ) < S.w d := by exact_mod_cast S.pos d
  simpa only [up_sub, add_sub_cancel, div_one, div_div_eq_mul_div, mul_comm s]
    using L.bose.cap_ask I (up a) (b - a) (one_div_pos.mpr hw) hs

lemma defect_q_tap (hs : 0 < s) (hh : a ≤ h) :
    (Q a b s).defect (Probe.tap (up h)) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) (line a b s) (fun _ => h)) := by
  rw [Probe.defect, q_floor hs.le hh, ← Probe.cap, cap_q hs]
  refine congrArg _ (cost_congr _ fun r _ => ?_)
  unfold line bend
  rw [← max_sub_sub_right, ← max_sub_sub_right]
  grind

end

/-! ### Pulls and scalars -/

section
variable {α : Type} {u : Ultrafilter α} {s : Series u}
  {X Y Z : α → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]

lemma probe_ext {P R : Probe s I X}
    (h : ∀ (W : World s) x, W.Has P x ↔ W.Has R x) : P = R :=
  le_antisymm (Probe.le_iff.mpr fun W x => (h W x).mpr) (Probe.le_iff.mpr fun W x => (h W x).mp)

lemma pull_id (P : Probe s I X) (a : Plane) :
    P.pull a (fun i => AddMonoidHom.id (X i)) = P ⊔ Probe.tap a := by
  apply probe_ext
  intro W x
  rw [World.has_pull, World.has_sup]
  exact and_comm

lemma pull_comp (P : Probe s I Z) (a : Plane) (g : ∀ i, Y i →+ Z i)
    (f : ∀ i, X i →+ Y i) (j : ∀ i, X i →+ Z i)
    (h : ∀ᶠ i in u, ∀ x, g i (f i x) = j i x) :
    (P.pull a g).pull a f = P.pull a j := by
  apply probe_ext
  intro W x
  rw [World.has_pull, World.has_pull, World.has_pull, and_congr_right_iff]
  intro hx
  rw [and_iff_right]
  · have he : ∀ᶠ i in u, (fun w => g i (f i (x i w))) = (fun w => j i (x i w)) :=
      h.mono fun _ hi => funext fun _ => hi _
    exact ⟨fun hx => hx.congr he, fun hx => hx.congr (he.mono fun _ => Eq.symm)⟩
  · rw [World.has_tap] at hx ⊢
    exact ⟨hx.1.map _, hx.2.map _⟩

end

structure Score (L : LocalModel B p) (c : B) (k : ℝ) : Prop where
  mem : c ∈ L.O
  av : L.av c = Real.exp (-k)

variable {c d : B}

lemma Score.nonneg (hc : Score L c k) : 0 ≤ k := by
  simpa [hc.av] using L.av_le_one hc.mem

lemma Score.mul (hc : Score L c k) (hd : Score L d t) : Score L (c * d) (k + t) := by
  refine ⟨L.O.mul_mem hc.mem hd.mem, ?_⟩
  rw [map_mul, hc.av, hd.av, neg_add, Real.exp_add]

lemma score_one : Score L 1 0 :=
  ⟨L.O.one_mem, by simp⟩

lemma exists_score (L : LocalModel B p) (hk : 0 < k) : ∃ c, Score L c k := by
  obtain ⟨c, hc⟩ := L.onto _ (Real.exp_pos (-k))
  exact ⟨c, L.mem_O_of_lt (by simpa [hc] using hk), hc⟩

abbrev sc (L : LocalModel B p) (S : Shape) (c : B) (i : ι B) :
    S.X (L.R i) →+ S.X (L.R i) :=
  S.scale (L.red i c)

lemma pull_one (P : L.Screen I S) (a : ℝ) :
    P.pull (up a) (sc L S 1) = P ⊔ Probe.tap (up a) := by
  rw [← pull_id]
  congr 1
  funext i
  ext x
  simp [sc]

lemma pull_sc_mul (hc : Score L c k) (hd : Score L d t) (P : L.Screen I S) (a : ℝ) :
    (P.pull (up a) (sc L S c)).pull (up a) (sc L S d) =
      P.pull (up a) (sc L S (c * d)) := by
  apply pull_comp
  filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd x
  rw [sc, sc, sc, L.red_mul hc hd, S.scale_mul_apply]

lemma pull_sc_raise (hh : a ≤ h) (P : L.Screen I S) (c : B) :
    P.pull (up h) (sc L S c) = P.pull (up a) (sc L S c) ⊔ Probe.tap (up h) :=
  Probe.pull_raise _ _ (up_le hh)

lemma pull_sc_sup_tap (hh : a ≤ h) (P : L.Screen I S) (c : B) :
    (P ⊔ Probe.tap (up a)).pull (up h) (sc L S c) = P.pull (up h) (sc L S c) := by
  rw [Probe.pull_sup, sup_eq_left]
  exact (Probe.pull_mono _ (Probe.tap_mono (up_le hh))).trans
    ((Probe.pull_tap _ _).le.trans (Probe.tap_le_pull ..))

lemma pull_q [Bose] (hc : Score L c k) (hs : 0 ≤ s) :
    (Q a b s).pull (up a) (sc L S c) = Q a b (s + k) :=
  L.bose.pull_query_scale hs hc.mem hc.av

end OAI.NumberTheory.Beal.LocalModel.G
