module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Zones
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SamplingAndHorizontalDerivatives
import OAI.Analysis.NormEstimates.Triangle
import OAI.Algebra.BigOperators.SumPair
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Packet algebra

Spacetime packets with separate QC and weighted E budgets.
Packaging the fixed-time estimates (Fixed, Rates) uniformly in
time, and adding the time primitive and flat translations.

* `Packet.bilin`: product budgeting both layers.
* `Packet.lowPass`, `Packet.tail`: clip and bill the tail.
* `Packet.shift_custom`: also allowing tiny vertical shifts,
  when the field is zoned.
-/

open OAI.Algebra.BigOperators OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

section Main

open _root_.MeasureTheory

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {p : CostBounds} {c : Camera p} {k M N : ℕ} {w : Weight}
variable {A A' B B' : ℝ} {f f' : ℝ → World → E} {g : ℝ → World → F}

section

variable [CompleteSpace E]

private theorem good_kernel (hf : Good f) (m) :
    Good (fun t (v : World × ℝ) => probeKernel m v.2 • f t (probeShift v.2 v.1)) :=
  (Good.of_contDiff ((kernel_smooth m).comp contDiff_snd)).smul
    (hf.comp (.of_contDiff (probeShift_smooth.comp (contDiff_snd.prodMk contDiff_fst))))

theorem Good.mode (hf : Good f) (m) : Good (fun t => mode m (f t)) :=
  (good_kernel hf m).integral 0 1

theorem Good.lowPass (hf : Good f) (N) : Good (fun t => lowPass N (f t)) :=
  .sum_apply (fun m _ => hf.mode m)

theorem Good.slice (hf : Good f) (b) : Good (fun t => slice (f t) b) :=
  hf.comp (.of_contDiff (contDiff_id.prodMk contDiff_const))

theorem Good.blank {f : ℝ → R3 → E} (hf : Good f) :
    Good (fun t => blank (f t)) :=
  hf.comp (.of_contDiff contDiff_fst)

theorem Good.jac {X D : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {f : ℝ → X × D → E} (hf : Good f) : Good (fun t => jac (f t)) :=
  (hf.fderiv.map ((ContinuousLinearMap.inl ℝ X D).precomp E)).congr fun t v =>
    jac_spatial (hf.smooth t) v

omit [CompleteSpace E] in
/-- Fubini for the time integral vs the probe kernel. Good gives
boundedness on the compact probe interval uniformly in time, and
right-continuity for measurability. -/
private theorem kernel_swap {g : ℝ → ℝ → E} (hg : Good g) (a b : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, ∫ t in Ioc a b, g t s) =
      ∫ t in Ioc a b, ∫ s in Ioc (0 : ℝ) 1, g t s := by
  apply integral_integral_swap
  have hm : StronglyMeasurable (Function.uncurry (fun s t => g t s)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun t => (hg.smooth t).continuous)
      (fun s => (hg.continuousOnR s univ).stronglyMeasurable)
  obtain ⟨M, hM⟩ := hg.bdd₀ (K := Icc (0 : ℝ) 1) isCompact_Icc
  apply Integrable.of_bound hm.aestronglyMeasurable M
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
    fun _ h => hM _ _ (Ioc_subset_Icc_self h.1)

/-- Mode projections commute with time primitives. -/
theorem mode_prim (hf : Good f) (m a b t) :
    mode m (prim a b f t) = prim a b (fun s => mode m (f s)) t := by
  funext v
  simp only [mode, prim, intervalIntegral.integral_of_le left_le_clip,
    intervalIntegral.integral_of_le zero_le_one, ← integral_smul]
  exact kernel_swap ((good_kernel hf m).comp
    (Good.of_contDiff (contDiff_const.prodMk contDiff_id))) _ _

theorem lowPass_prim (hf : Good f) (N a b t) :
    lowPass N (prim a b f t) = prim a b (fun s => lowPass N (f s)) t := by
  funext v
  simp only [lowPass, mode_prim hf]
  exact (intervalIntegral.integral_finsetSum
    (fun m _ => (hf.mode m).intervalIntegrable v _ _)).symm

theorem through_prim (hf : Good f) (ht : ∀ s, Through N (f s)) (a b t) :
    Through N (prim a b f t) := by
  rw [Through, lowPass_prim hf, show (fun s => lowPass N (f s)) = f from funext ht]

theorem ultra_prim (hf : Good f) {a b} (hab : a ≤ b) (ha : 0 ≤ A)
    (hu : ∀ t ∈ Ioc a b, Ultra c k (f t) A) (t) :
    Ultra c k (prim a b f t) ((b - a) * A) := by
  let e := clip a b t
  have he : e ∈ Icc a b := clip_mem hab t
  unfold prim
  simp only [intervalIntegral.integral_of_le left_le_clip]
  refine (Ultra.integral (hf.smoothIntegrand_Ioc a e) (integrable_const A) ?_).weaken ?_
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => hu _ ⟨h.1, h.2.trans he.2⟩
  · rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr he.1), smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right he.2 _) ha

end

theorem lives_prim {U : Set R3} (hf : ∀ t, Lives (f t) U) (a b t) :
    Lives (prim a b f t) U := by
  intro x hx β
  simp [prim, fun s => hf s x hx β]

theorem zoned_prim {U : Set R3} (hf : ∀ t, Zoned (f t) U) (a b t) :
    Zoned (prim a b f t) U := fun _ hx _ _ =>
  intervalIntegral.integral_congr (fun s _ => hf s _ hx _ _)

theorem cyclic_prim (hf : ∀ t, Cyclic (f t)) (a b t) :
    Cyclic (prim a b f t) := fun _ _ _ h =>
  intervalIntegral.integral_congr (fun s _ => hf s _ _ _ h)

section

variable {u : World → E}

theorem Priced.lower_rate {w w' : ℝ → ℕ → ℝ}
    (hf : Priced p k w u B) (hb : 0 ≤ B)
    (hw : ∀ z m, w' z m ≤ w z m) (hpos : ∀ z m, 0 < w' z m) :
    Priced p k w' u B := fun z m b =>
  (hf z m b).weaken (div_le_div_of_nonneg_left hb (hpos _ _) (hw _ _))

theorem Priced.later (hw : Subrate w) {t s} (hf : Priced p k (w t) u B)
    (hb : 0 ≤ B) (ht : t ≤ s) : Priced p k (w s) u B :=
  hf.lower_rate hb (hw.time ht) (hw.pos s)

end

/-- Mode prices for time primitive, with the expected time factor.
Only earlier times contribute, when the weight was at least as strong. -/
theorem priced_prim [CompleteSpace E] (hw : Subrate w) (hf : Good f)
    {a b} (hab : a ≤ b) (hb : 0 ≤ B)
    (hp : ∀ t ∈ Ioc a b, Priced p k (w t) (f t) B) (t) :
    Priced p k (w t) (prim a b f t) ((b - a) * B) := by
  intro z m β
  rw [mode_prim hf, mul_div_assoc]
  have he := clip_mem hab t
  refine (eOn_integral_const ((hf.mode m).slice β) he.1 (A := B / w t z m) ?_).weaken ?_
  · intro r hr
    have hrt : r ≤ t :=
      ((le_max_iff.mp hr.2).resolve_left hr.1.not_ge).trans (min_le_left ..)
    exact (hp r ⟨hr.1, hr.2.trans he.2⟩).later hw hb hrt z m β
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_right he.2 _) (div_nonneg hb (hw.pos ..).le)

namespace Packet

theorem qc_nonneg (hf : Packet c k w N f B A) : 0 ≤ A :=
  (hf.ultra 0).nonneg

theorem smooth (hf : Packet c k w N f B A) (t) : ContDiff ℝ ∞ (f t) :=
  hf.good.smooth t

theorem cont (hf : Packet c k w N f B A) (t) : Continuous (f t) :=
  (hf.smooth t).continuous

theorem congr (hf : Packet c k w N f B A) (h : ∀ t v, f' t v = f t v) :
    Packet c k w N f' B A := by
  rwa [show f' = f from funext fun t => funext (h t)]

theorem weaken (hf : Packet c k w N f B A) (hw : Subrate w) (hb : B ≤ B') (ha : A ≤ A') :
    Packet c k w N f B' A' :=
  ⟨hf.nonneg.trans hb, hf.good, hf.cyclic, hf.through, fun t => (hf.priced t).weaken hw hb,
    fun t => (hf.ultra t).weaken ha⟩

theorem order (hf : Packet c k w N f B A) {j} (hj : j ≤ k) :
    Packet c j w N f B A :=
  ⟨hf.nonneg, hf.good, hf.cyclic, hf.through, fun t => (hf.priced t).order hj,
    fun t => (hf.ultra t).order hj⟩

theorem lower_rate (hf : Packet c k w N f B A) {w'} (hw' : Subrate w')
    (hw : ∀ t z m, w' t z m ≤ w t z m) :
    Packet c k w' N f B A :=
  ⟨hf.nonneg, hf.good, hf.cyclic, hf.through,
    fun t => (hf.priced t).lower_rate hf.nonneg (hw t) (hw'.pos t), hf.ultra⟩

theorem zero : Packet c k w N (0 : ℝ → World → E) 0 0 := by
  refine ⟨le_rfl, .zero, fun _ _ _ _ _ => rfl, fun _ => ?_, fun t z m b => ?_, fun _ => ?_⟩
  · change lowPass N (fun _ => (0 : E)) = _
    funext v
    simp [lowPass]
  · change EOn p k (slice (mode m (fun _ => (0 : E))) b) _ _
    rw [mode_zero_fun, zero_div]
    exact HolderJetOn.zero
  · change Ultra c k (fun _ => (0 : E)) _
    simpa only [norm_zero] using Ultra.const (c := c) (k := k) (0 : E)

variable [CompleteSpace E]

theorem raise (hf : Packet c k w M f B A) (hm : M ≤ N) :
    Packet c k w N f B A :=
  ⟨hf.nonneg, hf.good, hf.cyclic,
    fun t => (hf.through t).weaken (hf.cont t) (hf.cyclic t) hm, hf.priced, hf.ultra⟩

/-- Decrease the weight; only need to check through the bandwidth. -/
theorem lower_rate_through (hf : Packet c k w N f B A) {w'} (hw' : Subrate w')
    (hw : ∀ t z m, m ≤ N → w' t z m ≤ w t z m) :
    Packet c k w' N f B A := by
  refine ⟨hf.nonneg, hf.good, hf.cyclic, hf.through, fun t => ?_, hf.ultra⟩
  refine priced_range hw' hf.nonneg (hf.cont t) (hf.cyclic t) (hf.through t) ?_
  exact fun z m hm b => (hf.priced t z m b).weaken
    (div_le_div_of_nonneg_left hf.nonneg (hw'.pos ..) (hw _ _ _ hm))

/-- Packet from a single harmonic. Only need to pay the weight for `m`. -/
theorem of_waveform (hw : Subrate w) (hb : 0 ≤ B) {m} (hm : m ≤ N)
    (hf : Good f) (yf : ∀ t, Cyclic (f t))
    (wave : ∀ t, Waveform m (f t))
    (h : ∀ t z b, EOn p k (slice (f t) b) (strip p z) (B / w t z m))
    (uf : ∀ t, Ultra c k (f t) A) :
    Packet c k w N f B A := by
  have cf t := (hf.smooth t).continuous
  refine ⟨hb, hf, yf, fun t => (wave t).through (cf t) (yf t) hm, ?_, uf⟩
  intro t z j b
  rw [(wave t).mode_eq j (cf t) (yf t)]
  split
  · subst j
    exact h ..
  · exact HolderJetOn.zero.weaken (div_nonneg hb (hw.pos ..).le)

/-- With no probe, only need to pay QC. -/
theorem no_probe (hw : Subrate w)
    (hf : Good f) (yf : ∀ t, Cyclic (f t))
    (hq : ∀ t s z, f t (probeShift s z) = f t z)
    (uf : ∀ t, Ultra c k (f t) A) :
    Packet c k w N f A A :=
  of_waveform hw (uf 0).nonneg (Nat.zero_le _) hf yf (fun t => (wave_zero_iff _).mpr (hq t))
    (fun t z b => by simpa [hw.zero] using (uf t).eOn z b) uf

/-- A bandwidth-zero packet is independent of the probe angle. -/
theorem quiet (h : Packet c k w 0 f B A) (t s z) : f t (probeShift s z) = f t z := by
  have ht := h.through t
  rw [Through, lowPass_zero, mode_self_iff _ (h.cont t) (h.cyclic t), wave_zero_iff] at ht
  exact ht ..

/-- Packet trivial in angles. Only mode zero survives. -/
theorem of_blank (hw : Subrate w) {f : ℝ → R3 → E}
    (hf : Strong p k f B) (uf : ∀ t, Ultra c k (blank (f t)) A) :
    Packet c k w N (fun t => blank (f t)) B A := by
  refine of_waveform hw hf.nonneg (Nat.zero_le _) hf.good.blank (fun _ => cyclic_blank _)
    (fun _ => (wave_zero_iff _).mpr (fun _ _ => rfl)) ?_ uf
  intro t z b
  rw [hw.zero, div_one]
  exact (hf.sharp t).subset (subset_univ _)

theorem static_blank (hw : Subrate w) {f : R3 → E} (hf : Ultra c k (blank f) A) :
    Packet c k w N (fun _ => blank f) A A :=
  no_probe hw (.of_contDiff hf.smooth) (fun _ => cyclic_blank _) (fun _ _ _ => rfl) (fun _ => hf)

theorem const (hw : Subrate w) (v : E) :
    Packet c k w N (fun _ _ => v) ‖v‖ ‖v‖ :=
  static_blank (f := fun _ => v) hw (Ultra.const v)

theorem add (hf : Packet c k w N f B A) (hf' : Packet c k w N f' B' A') :
    Packet c k w N (f + f') (B + B') (A + A') :=
  ⟨add_nonneg hf.nonneg hf'.nonneg, hf.good.add hf'.good,
    fun t => (hf.cyclic t).add (hf'.cyclic t),
    fun t => (hf.through t).add (hf'.through t) (hf.cont t) (hf'.cont t),
    fun t => (hf.priced t).add (hf'.priced t) (hf.cont t) (hf'.cont t),
    fun t => (hf.ultra t).add (hf'.ultra t)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → World → E} {A B : ι → ℝ}
    (hf : ∀ i ∈ s, Packet c k w N (f i) (B i) (A i)) :
    Packet c k w N (∑ i ∈ s, f i) (∑ i ∈ s, B i) (∑ i ∈ s, A i) := by
  have h := sum_induction₂ (fun f x => Packet c k w N f x.1 x.2)
    zero add (g := fun i => (B i, A i)) hf
  simpa only [Prod.fst_sum, Prod.snd_sum] using h

theorem sum_apply {ι : Type*} {s : Finset ι} {f : ι → ℝ → World → E} {A B : ι → ℝ}
    (hf : ∀ i ∈ s, Packet c k w N (f i) (B i) (A i)) :
    Packet c k w N (fun t v => ∑ i ∈ s, f i t v) (∑ i ∈ s, B i) (∑ i ∈ s, A i) :=
  (sum hf).congr fun _ _ => by simp only [Finset.sum_apply]

theorem map [CompleteSpace F] (L : E →L[ℝ] F) (hf : Packet c k w N f B A) :
    Packet c k w N (fun t v => L (f t v)) (‖L‖ * B) (‖L‖ * A) :=
  ⟨mul_nonneg (norm_nonneg _) hf.nonneg, hf.good.map L, fun t => (hf.cyclic t).map L,
    fun t => (hf.through t).map L (hf.cont t), fun t => (hf.priced t).map L (hf.cont t),
    fun t => (hf.ultra t).map L⟩

theorem map_le [CompleteSpace F] (L : E →L[ℝ] F) (hf : Packet c k w N f B A)
    (hw : Subrate w) {r} (hr : ‖L‖ ≤ r) :
    Packet c k w N (fun t v => L (f t v)) (r * B) (r * A) :=
  (hf.map L).weaken hw (mul_le_mul_of_nonneg_right hr hf.nonneg)
    (mul_le_mul_of_nonneg_right hr hf.qc_nonneg)

theorem const_smul (hf : Packet c k w N f B A) (hw : Subrate w) (a : ℝ) :
    Packet c k w N (a • f) (|a| * B) (|a| * A) :=
  hf.map_le (ContinuousLinearMap.lsmul ℝ ℝ a) hw (ContinuousLinearMap.opNorm_lsmul_apply_le _)

theorem neg (hf : Packet c k w N f B A) (hw : Subrate w) :
    Packet c k w N (-f) B A := by
  simpa only [neg_smul, one_smul, abs_neg, abs_one, one_mul] using hf.const_smul hw (-1)

theorem sub (hf : Packet c k w N f B A) (hf' : Packet c k w N f' B' A') (hw : Subrate w) :
    Packet c k w N (f - f') (B + B') (A + A') := by
  rw [sub_eq_add_neg]
  exact hf.add (hf'.neg hw)

theorem prim (hf : Packet c k w N f B A) (hw : Subrate w) {a b} (hab : a ≤ b) :
    Packet c k w N (prim a b f) ((b - a) * B) ((b - a) * A) :=
  ⟨mul_nonneg (sub_nonneg.mpr hab) hf.nonneg, hf.good.prim a b,
    cyclic_prim hf.cyclic a b, through_prim hf.good hf.through a b,
    priced_prim hw hf.good hab hf.nonneg (fun _ _ => hf.priced _),
    ultra_prim hf.good hab hf.qc_nonneg (fun _ _ => hf.ultra _)⟩

omit [CompleteSpace E] in
/-- Retain a packet from time a onwards (zero before), at no cost. -/
theorem gate (hf : Packet c k w N f B A) (hw : Subrate w) (a : ℝ) :
    Packet c k w N (gate a f) B A := by
  have hz : Packet c k w N (0 : ℝ → World → E) B A := zero.weaken hw hf.nonneg hf.qc_nonneg
  have pick t {P : (World → E) → Prop} (h : P (f t)) (z : P 0) : P (ChamberPackets.gate a f t) :=
    iteInduction (fun _ => h) (fun _ => z)
  exact ⟨hf.nonneg, hf.good.gate a, fun t => pick t (hf.cyclic t) (hz.cyclic t),
    fun t => pick t (hf.through t) (hz.through t),
    fun t => pick t (P := fun u => Priced p k (w t) u B) (hf.priced t) (hz.priced t),
    fun t => pick t (P := fun u => Ultra c k u A) (hf.ultra t) (hz.ultra t)⟩

/-- Strong on every section by summing modes. -/
theorem strong (hf : Packet c k w N f B A) (hV : 0 < p.V) (hw : Subrate w) (b) :
    Strong p k (fun t => slice (f t) b) (2 * ((N + 1 : ℝ) * B)) :=
  ⟨hf.good.slice b, fun t => (hf.priced t).sharp hV hw (hf.through t) hf.nonneg b⟩

/-- Product of packets. Pay polynomial in bandwidth at the
mode-price layer; polynomial in T at QC. No loss of spatial order,
generator depth, generator scale or weight. -/
theorem bilin [CompleteSpace F] [CompleteSpace G] (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Packet c k w M f B A) (hg : Packet c k w N g B' A') (hw : Subrate w) :
    Packet c k w (M + N) (fun t v => L (f t v) (g t v))
      ((M + 1 : ℝ) * ((N + 1 : ℝ) * (4 * ‖L‖ * (B * B'))))
      ((p.T + 1 : ℝ) * (2 * (‖L‖ * (A * A')))) :=
  ⟨by have := hf.nonneg; have := hg.nonneg; positivity,
    hf.good.bilin hg.good L, fun t => (hf.cyclic t).bilin L (hg.cyclic t),
    fun t => (hf.through t).bilin L (hg.through t) (hf.cont t) (hg.cont t)
      (hf.cyclic t) (hg.cyclic t),
    fun t => (hf.priced t).bilin L (hg.priced t) hf.nonneg hg.nonneg hw
      (hf.smooth t) (hg.smooth t) (hf.cyclic t) (hg.cyclic t) (hf.through t) (hg.through t),
    fun t => (hf.ultra t).bilin L (hg.ultra t)⟩

theorem bilin_le [CompleteSpace F] [CompleteSpace G] [p.Ready]
    (L : E →L[ℝ] F →L[ℝ] G) (hf : Packet c k w M f B A) (hg : Packet c k w N g B' A')
    (hw : Subrate w) (hm : M ≤ 1000 * p.M) (hn : N ≤ 1000 * p.M) {r} (hr : ‖L‖ ≤ r) :
    Packet c k w (M + N) (fun t v => L (f t v) (g t v))
      (p.S ^ 3 * r * (B * B')) (p.S ^ 501 * r * (A * A')) := by
  have hm' : (M : ℝ) ≤ 1000 * p.M := by exact_mod_cast hm
  have hn' : (N : ℝ) ≤ 1000 * p.M := by exact_mod_cast hn
  refine (hf.bilin L hg hw).weaken hw ?_ ?_
  · spend [hf.nonneg, hg.nonneg, hr, hm', hn']
  · spend [hf.qc_nonneg, hg.qc_nonneg, hr]

open ContinuousLinearMap

theorem bilin_one [CompleteSpace F] [CompleteSpace G] [p.Ready]
    (L : E →L[ℝ] F →L[ℝ] G) (hf : Packet c k w M f B A) (hg : Packet c k w N g B' A')
    (hw : Subrate w) (hm : M ≤ 1000 * p.M) (hn : N ≤ 1000 * p.M) (hr : ‖L‖ ≤ 1) :
    Packet c k w (M + N) (fun t v => L (f t v) (g t v))
      (p.S ^ 3 * (B * B')) (p.S ^ 501 * (A * A')) := by
  simpa only [mul_one] using hf.bilin_le L hg hw hm hn hr

theorem smul [p.Ready] {g : ℝ → World → ℝ}
    (hg : Packet c k w M g B A) (hf : Packet c k w N f B' A')
    (hw : Subrate w) (hm : M ≤ 1000 * p.M) (hn : N ≤ 1000 * p.M) :
    Packet c k w (M + N) (fun t v => g t v • f t v)
      (p.S ^ 3 * (B * B')) (p.S ^ 501 * (A * A')) :=
  hg.bilin_one (lsmul ℝ ℝ) hf hw hm hn opNorm_lsmul_le

theorem clm [p.Ready] [CompleteSpace F] {g : ℝ → World → E →L[ℝ] F}
    (hg : Packet c k w M g B A) (hf : Packet c k w N f B' A')
    (hw : Subrate w) (hm : M ≤ 1000 * p.M) (hn : N ≤ 1000 * p.M) :
    Packet c k w (M + N) (fun t v => g t v (f t v))
      (p.S ^ 3 * (B * B')) (p.S ^ 501 * (A * A')) :=
  hg.bilin_one (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hf hw hm hn norm_id_le

theorem deriv_spatial (hf : Packet c (k + 1) w N f B A) (hV : 0 < p.V) :
    Packet c k w N (fun t => jac (f t)) ((k + 1 : ℝ) * p.V * B) ((k + 1 : ℝ) * p.V * A) :=
  ⟨by have := hf.nonneg; positivity, hf.good.jac,
    fun t => (hf.cyclic t).deriv_spatial,
    fun t => (hf.through t).deriv_spatial (hf.smooth t),
    fun t => (hf.priced t).deriv_spatial hV (hf.smooth t),
    fun t => (hf.ultra t).deriv_spatial hV⟩

/-- Spatial horizontal derivative. QC still costs the full
spatial derivative loss, but the main price sees the horizontal gain of
`Priced.horizontal`. -/
theorem horizontal [p.Ready] (hf : Packet c (k + 1) w N f B A) (hc : c.FlatOk)
    (hw : Subrate w) (hw' : ∀ t z m, m ≤ N → w t z m ≤ p.x 200)
    (hk : k ≤ 1000) (ha : A ≤ p.x 200 * B) {u : R3} (hu : u 2 = 0) :
    Packet c k w N (fun t => diflat u (f t))
      (p.a 860 * ‖u‖ * B) (‖u‖ * ((k + 1 : ℝ) * p.V * A)) := by
  have h := (hf.deriv_spatial p.V_pos).map_le (apply ℝ E u) hw (norm_clm_apply_le ..)
  refine ⟨by spend [hf.nonneg], h.good, h.cyclic, h.through, ?_, h.ultra⟩
  have hf' := hf.order (Nat.le_succ _)
  exact fun t => (hf'.priced t).horizontal hc (hf'.ultra t) (hf.cyclic t) (hf.through t)
    hw (hw' t) hk ha hu

/-- Clip to a given bandwidth. No loss at the main price. -/
theorem lowPass (hf : Packet c k w N f B A) (hw : Subrate w) (M) :
    Packet c k w M (fun t => lowPass M (f t)) B ((M + 1 : ℝ) * (2 * A)) :=
  ⟨hf.nonneg, hf.good.lowPass M, fun t => (hf.cyclic t).lowPass M,
    fun t => through_lowPass (hf.cont t) (hf.cyclic t) M,
    fun t => (hf.priced t).lowPass (hf.cont t) (hf.cyclic t) hf.nonneg hw M,
    fun t => (hf.ultra t).lowPass M⟩

end Packet

variable [CompleteSpace E]

/-- High-tail estimate from a lower bound r for the weights above
the cutoff. The residual is still through N. All its surviving modes
are high so with unit weights its E price now drops to B/r. -/
theorem Packet.tail (hf : Packet c k w N f B A) (hV : 0 < p.V)
    (hw : Subrate w) (hM : M ≤ N) {r} (hr : 0 < r)
    (hi : ∀ t z m, M < m → r ≤ w t z m) (b) :
    Strong p k (fun t => slice (f t - ChamberPackets.lowPass M (f t)) b)
      (2 * ((N + 1 : ℝ) * (B / r))) := by
  have lo := hf.lowPass hw M
  have res := hf.sub (lo.raise hM) hw
  have hb := div_nonneg hf.nonneg hr.le
  refine ⟨res.good.slice b, fun t =>
    Priced.sharp hV subrate_one (t := t) ?_ (res.through t) hb b⟩
  intro z m β
  rw [div_one]
  simp only [Pi.sub_apply, Pi.sub_def]
  rw [mode_sub _ (hf.cont t) (lo.cont t), mode_lowPass (hf.cont t) (hf.cyclic t)]
  split_ifs with hm
  · simp only [sub_self]
    exact HolderJetOn.zero.weaken hb
  · simp only [sub_zero]
    exact (hf.priced t z m β).weaken (div_le_div_of_nonneg_left hf.nonneg hr
      (hi _ _ _ (not_le.mp hm)))

namespace Nest.Ok

variable {n : Nest} {i : ℝ}

theorem packet (hn : n.Ok c) (hi : i ∈ levels) (hw : Subrate w) (hk : k ≤ 400) :
    Packet c k w N (fun _ => blank (n.cut i)) (p.a 815) (p.a 815) :=
  .static_blank hw ((hn.ultra hi).order hk)

end Nest.Ok

/-- Cutoff: cost `p.a 816` on both the main and QC budgets. -/
theorem Packet.mask [p.Ready] {n : Nest} {i : ℝ}
    (hf : Packet c k w N f B A) (hn : n.Ok c) (hi : i ∈ levels)
    (hw : Subrate w) (hk : k ≤ 400) (hN : N ≤ 1000 * p.M) :
    Packet c k w N (fun t v => n.cut i v.1 • f t v) (p.a 816 * B) (p.a 816 * A) := by
  have h := (hn.packet hi hw hk).smul hf hw (Nat.zero_le _) hN
  rw [Nat.zero_add] at h
  exact h.weaken hw (by spend [hf.nonneg]) (by spend [hf.qc_nonneg])

end Main

/-! ## Translating packets -/

variable {X D E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {p : CostBounds} {c : Camera p} {k n N : ℕ} {w : Weight} {A B : ℝ}

/-- Free change of secondary generator components in the quiet
region: locally the field factors through spatial projection, so we
can test with a string of projected generators. -/
theorem QC.quiet {ι : Type*} {g h : ι → X × D} {f : X × D → E} {s d}
    (hf : QC p k n g f s d A) (he : ∀ i, (h i).1 = (g i).1)
    (hq : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, ∀ b b', f (y, b) = f (y, b')) :
    QC p k n h f s d A := by
  let u := slice f 0
  have hu : ContDiff ℝ ∞ u := smooth_slice hf.smooth _
  have sw : ContDiff ℝ ∞ (Prod.fst : X × D → X) := contDiff_fst
  have eq : ∀ x ∈ s, ∀ b ∈ d, u ∘ Prod.fst =ᶠ[𝓝 (x, b)] f := by
    intro x hx b _
    filter_upwards [continuous_fst.continuousAt (x := (x, b)) (hq x hx)] with z hz
    exact hz 0 z.2
  have H := hf.congr (hu.comp sw) eq
  refine QC.congr (f := u ∘ Prod.fst) ⟨hf.nonneg, hu.comp sw, ?_⟩ hf.smooth
    (fun x hx b hb => (eq x hx b hb).symm)
  intro l hl b hb
  let G := fun i => (g i).1
  have dw (x : X × D) : fderiv ℝ Prod.fst x = ContinuousLinearMap.fst ℝ X D :=
    (ContinuousLinearMap.fst ℝ X D).fderiv
  rw [gdirs_comp h G l sw (fun x i => by rw [dw]; exact he i) hu,
    ← gdirs_comp g G l sw (fun x i => by rw [dw]; rfl) hu]
  exact H.bound l hl b hb

variable {f : World → E}

theorem strip_add (u : R3) (z) :
    MapsTo (fun x => u + x) (strip p z) (strip p (u 2 + z)) := by
  intro x hx
  simpa only [strip, mem_ofPred_eq, PiLp.add_apply, add_sub_add_left_eq_sub] using hx

section

variable [p.Ready]

/-- Lane choice immaterial on a strip as long as correct throughout
the allowed angle-active zone there. -/
theorem qc_lane_iff (hc : c.FlatOk) {z} {U : Set R3} {d : Fin c.lanes} {v : Set Ang}
    (hf : Zoned f U) (closed : IsClosed U) (hw : U ⊆ c.W 1000)
    (lane : ∀ x ∈ strip p z, x ∈ U → d = c.lane (x 2)) :
    QC p k n (c.gen (c.lane z)) f (strip p z) v A ↔ QC p k n (c.gen d) f (strip p z) v A := by
  by_cases h : c.lane z = d
  · rw [h]
  have disj x (hx : x ∈ strip p z) (hu : x ∈ U) : False := by
    rw [lane x hx hu] at h
    exact h (hc.lane (hw hu) ((abs_sub_comm _ _).trans_le (le_trans hx (by spend []))))
  constructor <;> exact fun q =>
    q.quiet (by rintro (_ | _) <;> rfl) fun x hx => hf.evt closed (disj x hx)

/-- Assuming angles can only be active in W: for QC in a strip we
can use the lane of any nearby strip. -/
theorem Ultra.near (hc : c.FlatOk) (hf : Ultra c k f A) (hq : Zoned f (c.W 1000))
    {z z'} (hz : |z' - z| ≤ (p.a 814)⁻¹ / 2) :
    QC p k p.T (c.gen (c.lane z')) f (strip p z) univ A :=
  (qc_lane_iff hc hq (hc.W.closed _) subset_rfl fun x hx hw =>
    hc.lane hw (by
      change |x 2 - z| ≤ 100 * p.V⁻¹ at hx
      rw [abs_sub_comm] at hx
      exact (abs_sub_le _ z _).trans (by spend [hz, hx]))).mp (hf z)

theorem Ultra.shift (hc : c.FlatOk) (hf : Ultra c k f A) (hq : Zoned f (c.W 1000))
    (v : World) (hv : |v.1 2| ≤ (p.a 814)⁻¹ / 2) :
    Ultra c k (fun x => f (v + x)) A := by
  intro z
  refine (hf.near hc hq ?_).shift v (strip_add ..) (mapsTo_univ ..)
  rwa [abs_sub_comm, add_sub_cancel_right]

end

theorem mode_translate (m) (f : World → E) (v) :
    mode m (fun x => f (v + x)) = fun x => mode m f (v + x) := by
  funext x
  simp only [mode, probeShift_offset]
  simp_rw [add_left_comm v]

theorem Through.shift (hf : Through N f) (v) :
    Through N (fun x => f (v + x)) := by
  rw [Through]; funext x
  simp only [lowPass, mode_translate]
  exact congrFun hf (v + x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Cyclic.shift (hf : Cyclic f) (v) :
    Cyclic (fun x => f (v + x)) := by
  intro x a b h
  exact hf (v.1 + x) (v.2 + a) (v.2 + b) fun i => by
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, by rw [Pi.add_apply, Pi.add_apply, hn, add_assoc]⟩

variable {t : ℝ}

theorem Priced.shift_center (hf : Priced p k (w t) f B) (v z m b) :
    EOn p k (slice (ChamberPackets.mode m (fun x => f (v + x))) b) (strip p z)
      (B / w t (v.1 2 + z) m) := by
  rw [mode_translate]
  exact (hf _ m (v.2 + b)).shift (strip_add v.1 z)

section

variable [CompleteSpace E]

theorem Priced.shift (hf : Priced p k (w t) f B) (cf : Continuous f) (yf : Cyclic f)
    (tf : Through N f) (hb : 0 ≤ B) (hw : Subrate w) (v : World)
    (hv : ∀ z m, m ≤ N → w t z m ≤ 2 * w t (v.1 2 + z) m) :
    Priced p k (w t) (fun x => f (v + x)) (2 * B) := by
  refine priced_range hw (by positivity) (cf.comp (continuous_const.add continuous_id))
    (yf.shift v) (tf.shift v) fun z m hm b => (hf.shift_center v z m b).weaken ?_
  pay [hb, hv z m hm, hw.pos t z m, hw.pos t (v.1 2 + z) m]

variable [p.Ready] {g : ℝ → World → E}

/-- Flat translation (tiny vertical component): need weight comparison
for modes up to the bandwidth and angle-independence outside W.
Every shifted strip reads from another strip, with lanes agreeing
where needed by QC. The weight comparison costs a factor 2 only at
the main price. -/
theorem Packet.shift_custom (hc : c.FlatOk) (hf : Packet c k w N g B A)
    (hq : ∀ t, Zoned (g t) (c.W 1000)) (hw : Subrate w)
    (v : World) (hv : |v.1 2| ≤ (p.a 814)⁻¹ / 2)
    (hw' : ∀ t z m, m ≤ N → w t z m ≤ 2 * w t (v.1 2 + z) m) :
    Packet c k w N (fun t x => g t (v + x)) (2 * B) A :=
  ⟨mul_nonneg (by norm_num) hf.nonneg, hf.good.comp ((Good.const v).add Good.id),
    fun t => (hf.cyclic t).shift v, fun t => (hf.through t).shift v,
    fun t => (hf.priced t).shift (hf.cont t) (hf.cyclic t) (hf.through t)
      hf.nonneg hw v (hw' t), fun t => (hf.ultra t).shift hc (hq t) v hv⟩

end

theorem convex_strip (p : CostBounds) (z) : Convex ℝ (strip p z) :=
  (convex_closedBall z (100 * p.V⁻¹)).linear_preimage
    (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).toLinearMap

variable {v : World}
section
omit [NormedSpace ℝ E]

variable {n : Nest} {i : ℝ}

omit [NormedAddCommGroup E] in
/-- Translate a zoning condition, charging a tick of width. -/
theorem Zoned.shift (hf : Zoned f (n i)) (hn : n.Ok c) (hi : i ∈ levels)
    (hv : ‖v.1‖ ≤ (p.a 814)⁻¹) :
    Zoned (fun x => f (v + x)) (n (i + p.tick)) := by
  intro x hx b b'
  refine hf (v.1 + x) (fun h => hx (hn.margin hi h ?_)) (v.2 + b) (v.2 + b')
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm, add_sub_cancel_right]

end

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
