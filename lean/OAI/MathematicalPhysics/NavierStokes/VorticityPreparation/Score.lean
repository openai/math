module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Pulse
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Tactic.TinyLinarith.SmallLinearGoals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Pulse trains for concatenated and reversed motions

Precise estimates without per-pulse losses. For concatenation we apply
locality of the jets on each (closed!) time slab of activity.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace VorticityPreparation.PotentialSynthesis

/-! ## Slots -/

variable {β : ℝ → ℝ} {a b c P Q : ℝ} {w v : ℝ → R3 → R3}

open _root_.MeasureTheory in
theorem TrainOn.count {s} (h : TrainOn β a b P w s) (hab : a ≤ b) (hP : 0 < P) :
    (s.ncard : ℝ) ≤ P * (b - a) := by
  have fin := h.fin
  let f := fin.toFinset
  have eq : (f : Set Slot) = s := by simp [f]
  rw [← inv_mul_le_iff₀ hP, mul_comm, ncard_eq_toFinset_card s fin]
  calc
    _ = ∑ _i ∈ f, P⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ f, volume.real i.times := Finset.sum_le_sum fun i hi => by
      rw [Slot.times, Real.volume_real_Ioo]
      exact le_max_of_le_left (h.length _ (eq.subset hi))
    _ = volume.real (⋃ i ∈ f, i.times) :=
      (measureReal_biUnion_finset (eq.symm ▸ h.apart) (fun _ _ => measurableSet_Ioo)
        (fun _ _ => measure_Ioo_lt_top.ne)).symm
    _ ≤ volume.real (Ioo a b) := measureReal_mono
      (iUnion₂_subset fun i hi => h.sub i (eq.subset hi)) measure_Ioo_lt_top.ne
    _ = b - a := by rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)]

namespace Pulsed

theorem zero : Pulsed β a b P 0 := by
  use ∅
  constructor <;> simp

/-- A single pulse. -/
theorem single (hβ : Profile β) (hP : 1 ≤ P) (v : R3 → R3) :
    Pulsed β 0 1 P (fun t => β t • v) := by
  refine ⟨{⟨0, 1⟩}, finite_singleton _, pairwiseDisjoint_singleton .., ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨_, rfl, Ioo_subset_Ioo ?_ ?_ (show t ∈ Ioo (1 / 4) (3 / 4) from ?_)⟩
    · change 0 ≤ _; norm_num
    · change _ ≤ 1; norm_num
    by_contra h
    exact ht (by rw [hβ.supp _ h, zero_smul])
  · rintro i rfl; exact Subset.rfl
  · rintro i rfl
    change P⁻¹ ≤ 1 - 0
    simpa using inv_le_one_of_one_le₀ hP
  · rintro i rfl
    obtain ⟨θ, hd, h0, h1⟩ := hβ.primitive
    obtain ⟨u, hu, h⟩ := exists_hasDerivAt_eq_slope θ β zero_lt_one
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    exact ⟨u, hu, fun t _ => by simp [h, h0, h1, Slot.clock]⟩

theorem mono (h : Pulsed β a b P w) (hP : 0 < P) (hQ : P ≤ Q) : Pulsed β a b Q w := by
  obtain ⟨s, h⟩ := h
  exact ⟨s, { h with length := fun i hi => (inv_anti₀ hP hQ).trans (h.length i hi) }⟩

theorem widen (h : Pulsed β a b P w) {a' b'} (ha : a' ≤ a) (hb : b ≤ b') :
    Pulsed β a' b' P w := by
  obtain ⟨s, h⟩ := h
  exact ⟨s, { h with sub := fun i hi => (h.sub i hi).trans (Ioo_subset_Ioo ha hb) }⟩

theorem map (h : Pulsed β a b P w) (L : (R3 → R3) → (R3 → R3))
    (hL : ∀ (c : ℝ) v, L (c • v) = c • L v) :
    Pulsed β a b P (fun t => L (w t)) := by
  obtain ⟨s, h⟩ := h
  have h0 : L 0 = 0 := by simpa using hL 0 0
  refine ⟨s, { h with cover := ?_, pulse := ?_ }⟩
  · exact fun t ht => h.cover t (fun hw => ht ((congrArg L hw).trans h0))
  · intro i hi
    obtain ⟨u, hu, eq⟩ := h.pulse i hi
    exact ⟨u, hu, fun t ht => (congrArg L (eq t ht)).trans (hL ..)⟩

theorem left (k : Pulsed β b c P v) (w : ℝ → R3 → R3) {t} (ht : t ≤ b) :
    (w + v) t = w t := by
  rw [Pi.add_apply, k.rest t (fun h => h.1.not_ge ht), add_zero]

theorem right (h : Pulsed β a b P w) (v : ℝ → R3 → R3) {t} (ht : b ≤ t) :
    (w + v) t = v t := by
  rw [Pi.add_apply, h.rest t (fun h => h.2.not_ge ht), zero_add]

theorem seq (h : Pulsed β a b P w) (k : Pulsed β b c P v) (hab : a ≤ b) (hbc : b ≤ c) :
    Pulsed β a c P (w + v) := by
  have l (t : ℝ) := k.left w (t := t)
  have r (t : ℝ) := h.right v (t := t)
  obtain ⟨s, h⟩ := h
  obtain ⟨d, k⟩ := k
  refine ⟨s ∪ d, h.fin.union k.fin, pairwiseDisjoint_union.mpr ⟨h.apart, k.apart, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj _
    exact disjoint_left.mpr fun _ hw hv => (h.sub i hi hw).2.asymm (k.sub j hj hv).1
  · intro t ht
    rcases le_total t b with ht' | ht'
    · obtain ⟨i, hi, hit⟩ := h.cover t ((l t ht') ▸ ht)
      exact ⟨i, .inl hi, hit⟩
    · obtain ⟨i, hi, hit⟩ := k.cover t ((r t ht') ▸ ht)
      exact ⟨i, .inr hi, hit⟩
  · rintro i (hi|hi)
    · exact (h.sub i hi).trans (Ioo_subset_Ioo le_rfl hbc)
    · exact (k.sub i hi).trans (Ioo_subset_Ioo hab le_rfl)
  · exact fun i hi => Or.elim hi (h.length i) (k.length i)
  · rintro i (hi|hi)
    · obtain ⟨u, hu, p⟩ := h.pulse i hi
      exact ⟨u, hu, fun t ht => by rw [l _ (h.sub i hi ht).2.le, l _ (h.sub i hi hu).2.le, p t ht]⟩
    · obtain ⟨u, hu, p⟩ := k.pulse i hi
      exact ⟨u, hu, fun t ht => by rw [r _ (k.sub i hi ht).1.le, r _ (k.sub i hi hu).1.le, p t ht]⟩

private theorem reparam (h : Pulsed β a b P w) (g : ℝ → ℝ) (hg : Function.Surjective g)
    {a' b'} (sub : ∀ t, g t ∈ Ioo a b → t ∈ Ioo a' b')
    (σ : Slot → Slot) (times : ∀ i t, t ∈ (σ i).times ↔ g t ∈ i.times)
    (charge : ∀ i, P⁻¹ ≤ i.b - i.a →
      Q⁻¹ ≤ (σ i).b - (σ i).a ∧ ∀ t, β (i.clock (g t)) = β ((σ i).clock t)) :
    Pulsed β a' b' Q (w ∘ g) := by
  obtain ⟨s, h⟩ := h
  refine ⟨σ '' s, h.fin.image σ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ ne
    exact disjoint_left.mpr fun t h1 h2 =>
      disjoint_left.mp (h.apart hi hj (mt (congrArg σ) ne)) ((times i t).mp h1) ((times j t).mp h2)
  · intro t ht
    obtain ⟨i, hi, hit⟩ := h.cover (g t) ht
    exact ⟨σ i, mem_image_of_mem _ hi, (times i t).mpr hit⟩
  · rintro _ ⟨i, hi, rfl⟩ t ht
    exact sub t (h.sub i hi ((times i t).mp ht))
  · rintro _ ⟨i, hi, rfl⟩
    exact (charge i (h.length i hi)).1
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨u, hu, p⟩ := h.pulse i hi
    obtain ⟨u, rfl⟩ := hg u
    refine ⟨u, (times i u).mpr hu, fun t ht => ?_⟩
    rw [Function.comp_apply, p _ ((times i t).mp ht), (charge i (h.length i hi)).2]
    rfl

theorem back (h : Pulsed β a b P w) (symm : ∀ t, β (1 - t) = β t) (hP : 0 < P) :
    Pulsed β a b P (fun t => -w (a + b - t)) := by
  have h1 : Pulsed β a b P (fun t => w (a + b - t)) := by
    apply reparam h (fun t => a + b - t) (fun t => ⟨_, sub_sub_cancel _ t⟩) _
      (fun i => ⟨a + b - i.b, a + b - i.a⟩)
    · intro i t
      rw [Slot.times, Slot.times, mem_Ioo, mem_Ioo, and_comm, lt_sub_comm, sub_lt_comm]
    · intro i hi
      dsimp [Slot.clock]
      rw [sub_sub_sub_cancel_left]
      refine ⟨hi, fun t => ?_⟩
      have hp := (inv_pos.mpr hP).trans_le hi
      rw [show (a + b - t - i.a) / (i.b - i.a) = 1 -
        (t - (a + b - i.b)) / (i.b - i.a) by field_simp; ring,
        symm]
    · intro t ht
      exact ⟨by tiny_linarith only [ht.2], by tiny_linarith only [ht.1]⟩
  exact h1.map _ fun c v => (smul_neg c v).symm

end Pulsed

/-- A velocity field rescaled into a time slot. -/
def slotField (w : ℝ → R3 → R3) (a b t : ℝ) : R3 → R3 :=
  (1 / (b - a)) • w ((t - a) / (b - a))

theorem Pulsed.slot (h : Pulsed β 0 1 P w) (hP : 0 < P) (hab : a < b)
    (hq : (b - a)⁻¹ ≤ Q) : Pulsed β a b (P * Q) (slotField w a b) := by
  have hb := sub_pos.mpr hab
  have h1 : Pulsed β a b (P * Q) (fun t => w ((t - a) / (b - a))) := by
    refine h.reparam (fun t => (t - a) / (b - a)) ?_ ?_
      (fun i => ⟨i.a * (b - a) + a, i.b * (b - a) + a⟩) ?_ ?_
    · intro u
      exact ⟨u * (b - a) + a, by simp [hb.ne']⟩
    · intro t ht
      constructor
      · simpa using (lt_div_iff₀ hb).mp ht.1
      · simpa using (div_lt_iff₀ hb).mp ht.2
    · intro i t
      rw [Slot.times, Slot.times, mem_Ioo, mem_Ioo, lt_div_iff₀ hb, div_lt_iff₀ hb,
        lt_sub_iff_add_lt, sub_lt_iff_lt_add]
    · intro i hi
      dsimp [Slot.clock]
      rw [add_sub_add_right_eq_sub, ← sub_mul]
      have hq0 := inv_pos.mpr hb
      have hp := (inv_pos.mpr hP).trans_le hi
      constructor
      · rw [mul_inv]
        exact mul_le_mul hi (by simpa using inv_anti₀ hq0 hq) (inv_nonneg.mpr (hq0.le.trans hq)) hp.le
      · intro t; congr 1; field_simp; ring
  exact h1.map ((1 / (b - a)) • ·) (smul_comm _)

/-! ## Scored motions -/

variable {F G : Motion} {S S' : Set R3} {A A' : Set (R3 → R3)} {ε δ : ℝ}

theorem cost_iff {k z} :
    JetBoundAt k 2 P⁻¹ (Function.uncurry (Motion.refl.velocity - w)) z ε ↔
      JetBoundAt k 2 P⁻¹ (Function.uncurry w) z ε := by
  rw [show Motion.refl.velocity = 0 from funext Motion.velocity_refl, zero_sub]
  change JetBoundAt _ _ _ (-Function.uncurry w) _ _ ↔ _
  exact ⟨fun h => by simpa only [Pi.neg_apply, neg_neg] using h.neg, fun h => h.neg⟩

theorem ScoreOn.cost (h : ScoreOn a b Motion.refl β S A P ε w) (k z) :
    JetBoundAt k 2 P⁻¹ (Function.uncurry w) z ε :=
  cost_iff.mp (h.error k z)

theorem ScoreOn.nonneg (h : ScoreOn a b F β S A P ε w) : 0 ≤ ε :=
  (h.error 0 0).nonneg

theorem ScoreOn.mono (h : ScoreOn a b F β S A P ε w) (hP : 0 < P) (hQ : P ≤ Q) (he : ε ≤ δ) :
    ScoreOn a b F β S A Q δ w :=
  { h with pulsed := h.pulsed.mono hP hQ
           error := fun k z => ((h.error k z).shrink (inv_anti₀ hP hQ)).weaken he }

theorem ScoreOn.subset (h : ScoreOn a b F β S A P ε w) (hs : S ⊆ S') (ha : A ⊆ A') :
    ScoreOn a b F β S' A' P ε w :=
  { h with support := fun t x hx => h.support t x (mt (@hs x) hx)
           allowed := fun t => ha (h.allowed t) }

theorem ScoreOn.refl (ha : 0 ∈ A) (he : 0 ≤ ε) : ScoreOn a b Motion.refl β S A P ε 0 where
  pulsed := .zero
  support _ _ _ := rfl
  solenoidal _ := coordDivergence_op.zero
  allowed _ := ha
  smooth := contDiff_const
  error _ _ := cost_iff.mpr (JetBoundAt.zero.weaken he)

theorem ScoreOn.widen (h : ScoreOn a b F β S A P ε w) {a' b'} (ha : a' ≤ a) (hb : b ≤ b') :
    ScoreOn a' b' F β S A P ε w :=
  { h with pulsed := h.pulsed.widen ha hb }

theorem ScoreOn.slot (h : ScoreOn 0 1 F β S A P ε w) (hP : 0 < P) (hQ : 1 ≤ Q)
    (ha : ∀ r : ℝ, MapsTo (r • ·) A A) (hab : a < b) (hq : (b - a)⁻¹ ≤ Q) :
    ScoreOn a b (F.slot a b) β S A (P * Q) (ε * Q) (slotField w a b) where
  pulsed := h.pulsed.slot hP hab hq
  support t x hx := by simp [slotField, h.support _ _ hx]
  solenoidal t := by
    funext x
    rw [slotField, coordDivergence_op.const_smul_pi, h.solenoidal, Pi.zero_apply, smul_zero]
    rfl
  allowed t := ha _ (h.allowed _)
  smooth := (contDiff_const (c := 1 / (b - a))).smul
    (h.smooth.comp (((contDiff_fst.sub (contDiff_const (c := a))).div_const
      (b - a)).prodMk contDiff_snd))
  error k z := by
    have hb := inv_pos.mpr (sub_pos.mpr hab)
    have g := (JetBoundAt.affineTime (h.error k _) (a := (b - a)⁻¹) (b := -(a / (b - a))) (c := 1)
      (z := z) hP (one_pos.trans_le hQ) (by rwa [abs_of_pos hb]) (by simpa)).const_smul (1 / (b - a))
    have aQ : ‖1 / (b - a)‖ * ε ≤ ε * Q := by
      rw [Real.norm_eq_abs, one_div, abs_of_pos hb, mul_comm]
      exact mul_le_mul_of_nonneg_left hq h.nonneg
    refine (g.weaken aQ).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, Pi.sub_apply, Motion.velocity_slot, slotField, Pi.smul_apply]
    rw [one_smul, smul_sub, sub_div, div_eq_inv_mul p.1, sub_eq_add_neg ((b - a)⁻¹ * p.1)]

theorem ScoreOn.back (h : ScoreOn a b F β S A P ε w) (symm : ∀ t, β (1 - t) = β t) (hP : 0 < P)
    (ha : ∀ v ∈ A, -v ∈ A) :
    ScoreOn a b (F.back a b) β S A P ε (fun t => -w (a + b - t)) where
  pulsed := h.pulsed.back symm hP
  support t x hx := by simp [h.support _ x hx]
  solenoidal t := by
    funext x
    rw [coordDivergence_op.neg_pi, h.solenoidal, Pi.zero_apply, neg_zero]
    rfl
  allowed t := ha _ (h.allowed _)
  smooth := (h.smooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).neg
  error k z := by
    let f := Function.uncurry (F.velocity - w)
    have hz : JetBoundAt k 2 P⁻¹ (fun p => f (a + b - p.1, p.2)) z ε := by
      simpa [f, sub_eq_neg_add] using
        JetBoundAt.affineTime (h.error k _) (a := -1) (b := a + b) (c := 1) (z := z) hP one_pos
          (by simp) (by simp)
    refine hz.neg.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [f, Function.uncurry, Pi.sub_apply, Motion.velocity_back, Pi.neg_apply]
    abel

/-- Scores concatenate at no cost. The wave train is globally smooth
(add); for its error estimate, restrict to one side of the seam. -/
theorem ScoreOn.seq (h : ScoreOn a b F β S A P ε w) (g : ScoreOn b c G β S A P ε v)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : F.IsMove a b) (hg : G.IsMove b c) :
    ScoreOn a c (F.trans G) β S A P ε (w + v) := by
  have split (t : ℝ) (P : (R3 → R3) → Prop) (l : P (w t)) (r : P (v t)) : P ((w + v) t) := by
    rcases le_total t b with ht | ht
    · rwa [g.pulsed.left w ht]
    · rwa [h.pulsed.right v ht]
  refine ⟨h.pulsed.seq g.pulsed hab hbc,
    fun t x hx => split t (fun f => f x = 0) (h.support t x hx) (g.support t x hx),
    fun t => split t (fun f => coordDivergence f = 0) (h.solenoidal t) (g.solenoidal t),
    fun t => split t (· ∈ A) (h.allowed t) (g.allowed t),
    h.smooth.add g.smooth, ?_⟩
  intro k z
  have sm : ContDiff ℝ ∞ (Function.uncurry ((F.trans G).velocity - (w + v))) :=
    (F.trans G).smooth_velocity.sub (h.smooth.add g.smooth)
  rcases le_total z.1 b with hz | hz
  · refine JetBoundAt.onTime (h.error k z) sm (uniqueDiffOn_Iic b) hz fun t ht x => ?_
    simp only [Function.uncurry, Pi.sub_apply, hg.velocity_left F ht, g.pulsed.left w ht]
  · refine JetBoundAt.onTime (g.error k z) sm (uniqueDiffOn_Ici b) hz fun t ht x => ?_
    simp only [Function.uncurry, Pi.sub_apply, hf.velocity_right G ht, h.pulsed.right v ht]

open Motion

/-- The sum of the time-slotted fields, for `j < n`. -/
def chainField (T : ℕ → ℝ) (v : ℕ → ℝ → R3 → R3) (n : ℕ) : ℝ → R3 → R3 :=
  ∑ j ∈ Finset.range n, slotField (v j) (T j) (T (j + 1))

/-- Concatenate scored motions. The resulting wave train can be read
back on each slot of the chain (including seam times). -/
theorem ScoreOn.chain {T : ℕ → ℝ} {f : ℕ → Motion} {v : ℕ → ℝ → R3 → R3} {n}
    (hc : IsChain T f n) (h : ∀ j < n, ScoreOn 0 1 (f j) β S A P ε (v j))
    (hP : 0 < P) (he : 0 ≤ ε) (hQ : 1 ≤ Q)
    (hq : ∀ j < n, (T (j + 1) - T j)⁻¹ ≤ Q)
    (hz : 0 ∈ A) (ha : ∀ r : ℝ, MapsTo (r • ·) A A) :
    ScoreOn (T 0) (T n) (Motion.chain T f n) β S A (P * Q) (ε * Q) (chainField T v n) ∧
    ∀ j < n, ∀ t ∈ Icc (T j) (T (j + 1)), chainField T v n t =
      slotField (v j) (T j) (T (j + 1)) t := by
  induction n with
  | zero =>
    rw [chainField, Finset.range_zero, Finset.sum_empty]
    exact ⟨.refl hz (mul_nonneg he (zero_le_one.trans hQ)), by simp⟩
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have hp := hc.mono hn.le
    obtain ⟨hs, eq⟩ := ih hp (fun j hj => h j (hj.trans hn)) (fun j hj => hq j (hj.trans hn))
    have hlt := hc.lt n hn
    have s := (h n hn).slot hP hQ ha hlt (hq n hn)
    rw [Motion.chain, chainField, Finset.sum_range_succ, ← chainField]
    have hp' : (Motion.chain T f n).IsMove (T 0) (T n) :=
      ⟨fun _ => hp.before, fun _ ht => by rw [hp.after ht, hp.after le_rfl]; exact endpoints_const ..⟩
    refine ⟨hs.seq s (hp.le (Nat.zero_le _) le_rfl) hlt.le hp' ((hc.move n hn).slot hlt), ?_⟩
    intro j hj t ht
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj
    · exact hs.pulsed.right _ ht.1
    · rw [s.pulsed.left _ (ht.2.trans (hp.le hj le_rfl)), eq j hj t ht]

end VorticityPreparation.PotentialSynthesis

/-! ## Velocity costs alone

Just use zero pulses: error = velocity. -/

namespace VorticityPreparation.Motion
open PotentialSynthesis

variable {F G : Motion} {a b c P Q : ℝ}

private theorem silent (a b) :
    ScoreOn a b F 0 univ univ P P 0 ↔ F.VelBound P := by
  constructor
  · intro h
    simpa only [sub_zero, Motion.VelBound] using h.error
  · intro h
    exact { ScoreOn.refl (mem_univ _) (h 0 0).nonneg with error := by rw [sub_zero]; exact h }

theorem VelBound.playBack (h : F.VelBound P) (hP : 0 < P) (a b) :
    (F.back a b).VelBound P := by
  apply (silent a b).mp
  simpa using! ((silent a b).mpr h).back (fun _ => rfl) hP (fun _ _ => trivial)

theorem VelBound.playSlot (h : F.VelBound P) (hP : 0 < P) (hQ : 1 ≤ Q)
    (hab : a < b) (hq : (b - a)⁻¹ ≤ Q) : (F.slot a b).VelBound (P * Q) := by
  apply (silent a b).mp
  have zero : slotField 0 a b = 0 := by funext; simp [slotField]
  simpa only [zero] using ((silent 0 1).mpr h).slot hP hQ (fun _ _ _ => trivial) hab hq

theorem VelBound.playSeq (h : F.VelBound P) (g : G.VelBound P)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : F.IsMove a b) (hg : G.IsMove b c) :
    (F.trans G).VelBound P := by
  apply (silent a c).mp
  simpa only [add_zero] using ((silent a b).mpr h).seq ((silent b c).mpr g) hab hbc hf hg

theorem IsChain.playVel {T : ℕ → ℝ} {f : ℕ → Motion} {n}
    (hc : Motion.IsChain T f n) (h : ∀ j < n, (f j).VelBound P) (hP : 0 < P) (hQ : 1 ≤ Q)
    (hq : ∀ j < n, (T (j + 1) - T j)⁻¹ ≤ Q) : (Motion.chain T f n).VelBound (P * Q) := by
  apply (silent (T 0) (T n)).mp
  have zero : chainField T (fun _ => 0) n = 0 := by
    apply Finset.sum_eq_zero
    intros; funext; simp [slotField]
  simpa only [zero] using (ScoreOn.chain hc (fun j hj => (silent 0 1).mpr (h j hj))
    hP hP.le hQ hq trivial (fun _ _ _ => trivial)).1

end VorticityPreparation.Motion

end

end OAI.MathematicalPhysics.NavierStokes
