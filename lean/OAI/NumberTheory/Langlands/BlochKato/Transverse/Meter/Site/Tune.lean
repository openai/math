module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Root
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Site
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine.DetectAPI

/-!
# Detection of ordinary probes

A machine that maintains the remaining probe charges exactly.
Queries: all positive divisors e, yes iff positive density. Cutting a
probe by e is again a probe. The live charge (no side) is an infimum
over cutting by n • e; this matches restriction of the expected
density. Therefore the dead charge matches restriction too.

We maintain this invariant only on probes bounded by the barrier,
so it is automatically initialized. At the end, arbitrary probes are
truncated to these using that a no verdict makes the cut costless.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter

open Section Fam MeasureTheory Topology
open Filter hiding map_sup map_inf
open scoped ENNReal

variable {D : DivSys} {F : Fam D}

namespace Site

open Probability.Langlands

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {i : Bool} (s : Site D i μ)

def rateFn (x : F.Generic) (d : D) (z : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (s.ρ z d * rk x)

lemma rate_meas (x : F.Generic) (d) : Measurable (s.rateFn x d) :=
  ((s.measρ d).mul_const _).ennreal_ofReal

def yes (e : D) := {z | 0 < s.ρ z e}

lemma myes (e) : MeasurableSet (s.yes e) :=
  measurableSet_lt measurable_const (s.measρ _)

lemma pos_read (r : LHom D ℝ) (d) : r d⁺ = max (r d) 0 := by
  change r (d ⊔ 0) = _
  rw [map_sup, map_zero]

lemma rate_iInf (x : F.Generic) {d e : D} (hd : 0 ≤ d) (he : 0 ≤ e) (z) :
    (⨅ n : ℕ, s.rateFn x (d - n • e)⁺ z) =
      (s.yes e)ᶜ.indicator (s.rateFn x d) z := by
  by_cases hz : z ∈ s.yes e
  · rw [Set.indicator_of_notMem (show z ∉ (s.yes e)ᶜ by simpa)]
    obtain ⟨n,hn⟩ := exists_nat_gt (s.ρ z d / s.ρ z e)
    refine le_zero_iff.mp ((iInf_le _ n).trans ?_)
    rw [rateFn, pos_read, map_sub, map_nsmul, nsmul_eq_mul,
      max_eq_right (sub_nonpos.mpr (((div_lt_iff₀ hz).mp hn).le))]
    simp
  · rw [Set.indicator_of_mem (show z ∈ (s.yes e)ᶜ from hz)]
    have : s.ρ z e = 0 := le_antisymm (not_lt.mp hz) ((s.ρ z).nonneg he)
    simp [rateFn, pos_read, this, (s.ρ z).nonneg hd]

def query (F : Fam D) (e : Set.Ici (0 : D)) : Test (movement F) :=
  ⟨e.val, fun _ => by rw [cut, ← le_twist_iff]; exact twist_ge e.prop _⟩

def Keeps (t : Set Ω) (g : Sensor (movement F)) : Prop :=
  ∀ (M : F.Model) {x}, F.Actual x → ∀ {d}, 0 ≤ d → ∀ {C : ℝ}, 0 ≤ C → d ≤ C • s.bar →
    g.gap (peek M x d) M = ∫⁻ z in t, s.rateFn x d z ∂s.ν

variable [F.Sound] [BasicAPI] [OrdinaryAPI]

lemma alive (e) {t} {g : Sensor (movement F)} (h : s.Keeps t g) (k : g ≤ root F i) :
    s.Keeps (t ∩ (s.yes e.val)ᶜ) (g.live (query F e)) := by
  intro M x hx d hd C hC bd
  let f := fun n : ℕ => s.rateFn x (d - n • e.val)⁺
  have read (n : ℕ) :
      g.gap ((movement F).cut (n • (query F e).val) (peek M x d)) M =
        ∫⁻ z in t, f n z ∂s.ν := by
    have he : 0 ≤ n • (query F e).val := nsmul_nonneg e.prop n
    rw [cut, peek_gap _ _ _ _ he]
    exact h M hx (posPart_nonneg _) hC ((sup_le (sub_le_self _ he) hd).trans bd)
  have anti : Antitone f := fun m n le z =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((s.ρ z).monotone (posPart_mono (sub_le_sub_left (nsmul_le_nsmul_left e.prop le) _)))
      (rk_nonneg x))
  rw [Sensor.live_gap]
  simp_rw [read]
  rw [← lintegral_iInf (f := f) (fun n => s.rate_meas ..) anti]
  · unfold f
    simp_rw [s.rate_iInf _ hd e.prop]
    rw [lintegral_indicator (s.myes _).compl, Measure.restrict_restrict (s.myes _).compl,
      Set.inter_comm _ t]
  rw [← read]
  exact (k _ _).trans_lt (lt_top_iff_ne_top.mpr (root_ne F _ _ _)) |>.ne

lemma killed (e) {t} {g : Sensor (movement F)} (h : s.Keeps t g) (k : g ≤ root F i) :
    s.Keeps (t ∩ s.yes e.val) (g.dead (query F e)) := by
  intro M x hx d hd C hC bd
  have fin : (g.live (query F e)).gap (peek M x d) M ≠ ⊤ :=
    (((g.live_le ..).trans (k ..)).trans_lt
      (lt_top_iff_ne_top.mpr (root_ne F _ _ _))).ne
  apply (ENNReal.add_right_inj fin).mp
  rw [Sensor.live_add_dead, h _ hx hd hC bd, s.alive e h k _ hx hd hC bd,
    Set.inter_comm t, Set.inter_comm t, ← Measure.restrict_restrict (s.myes _).compl,
    ← Measure.restrict_restrict (s.myes _), add_comm, lintegral_add_compl _ (s.myes _)]

variable [AxisAPI]

variable (F) in
def instrument : Machine Ω (root F i) where
  Q := Set.Ici 0
  yes e := s.yes e.val
  meas _ := s.myes _
  test := query F
  carries := s.Keeps
  live e _ _ _ := s.alive e
  dead e _ _ _ := s.killed e
  root := by
    intro M x hx d hd C hC bd
    rw [root_peek F i M hx hd, Measure.restrict_univ,
      ENNReal.ofReal_mul' (rk_nonneg x), s.rate hd hC bd,
      ← lintegral_mul_const _ (s.meas _).ennreal_ofReal,
      s.weight (s.rate_meas ..).aemeasurable]
    congr 1
    funext z
    rw [rateFn, ← ENNReal.ofReal_mul' (rk_nonneg x), ← ENNReal.ofReal_mul (s.pos z).le,
      ← mul_assoc, s.scale]

lemma probed (M : F.Model) {x} (hx : F.Actual x) {d} (hd : 0 ≤ d)
    {C : ℝ} (hc : 0 ≤ C) (bd : d ≤ C • s.bar) :
    (s.instrument F).Probe s.ν (peek M x d) M (s.rateFn x d) := by
  refine ⟨s.rate_meas .., fun b => ?_, fun _ h _ => h M hx hd hc bd⟩
  by_cases e : b = ⊤
  · left; simp [e]
  right; right
  refine ⟨⟨(rk x • d - b.toReal • s.bar)⁺, posPart_nonneg _⟩, ?_⟩
  ext z
  change (0 < s.ρ z (rk x • d - b.toReal • s.bar)⁺) ↔ b < s.rateFn x d z
  simp [pos_read, barρ, rateFn, ENNReal.lt_ofReal_iff_toReal_lt e, mul_comm]

variable {L : PointLift s.ν} {S : Ω → Sensor (movement F)}

lemma caught (h : (s.instrument F).Reads L S) (z)
    (M : F.Model) {x} (hx : F.Actual x) {d} (hd : 0 ≤ d) :
    (S z).gap (peek M x d) M = ENNReal.ofReal (s.lens L z d * rk x) := by
  obtain ⟨C,hc,hC⟩ := s.boundρ d
  let e := (d - C • s.bar)⁺
  have he : 0 ≤ e := posPart_nonneg _
  have bd : (d-e)⁺ ≤ C • s.bar :=
    sup_le ((sub_le_comm).mpr (le_posPart _)) (smul_nonneg hc s.nonneg)
  have zero (y) : s.ρ y e = 0 := by
    rw [pos_read, map_sub, map_smul, barρ, smul_eq_mul, mul_one]
    exact max_eq_right (sub_nonpos.mpr (le_trans (le_abs_self _) (hC y)))
  have off (P : F.Model) : (S z).gap P (twist (-e) P) = 0 := by
    let q : (s.instrument F).Q := ⟨e,he⟩
    rw [← cut]
    exact h.off z q (show ∀ᶠ y in (L z : Filter Ω), ¬ 0 < s.ρ y e by simp [zero]) P
  rw [Gap.congr_left _ (off _) (Gap.zero _ (le_twist_iff.mp (twist_ge he _))),
    peek_gap _ _ _ _ he]
  apply tendsto_nhds_unique (h.capture (s.probed M hx (posPart_nonneg _) hc bd) z)
  have eq : s.rateFn x (d-e)⁺ = s.rateFn x d := by
    funext y
    rw [rateFn, pos_read, map_sub, zero, sub_zero, max_eq_left ((s.ρ y).nonneg hd), rateFn]
  rw [eq]
  exact ENNReal.tendsto_ofReal ((s.focus L z d).mul_const _)

end Site
end OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter
