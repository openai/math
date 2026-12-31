module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra

/-!
# Generating a color algebra

A pigment (`Pigment.Source`) is a collection of bounded letters and words in
them (products and primitives), with endpoint analyticity. In this file
we show how to generate a hue from these finite operations.

Given such a source, take the linear span, closing under uniform limits and
NI parameter integrals. Product still works: argue first with one
argument among the generators, and then in general, extending one argument
at a time. Primitive closure is by Fubini. Furthermore **any** disc test
on the values that holds for the generators still holds in the resulting
algebra, by uniform closure of analyticity, and integration of analytic
functions of a parameter.

Finally, as a first application we build a color to certify a dwell
bandwidth. The main (word symmetry) application comes later.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.MovingDomain

open Set Analysis.AsymptoticField
open scoped FastCol

namespace Pigment

variable [Scale]

open Filter

structure Raw (a b : 𝓡) (f : 𝓡 × 𝓡 → 𝓡) : Prop where
  ni : ∀ z, ‖z‖ < 1 → NearlyInternalOn (fun t => f (t, z)) (Icc a b)
  bounded : ∃ A : ℝ, ∀ p ∈ hueBox a b, ‖f p‖ ≤ A

def prim (a : 𝓡) (f : 𝓡 × 𝓡 → 𝓡) (p : 𝓡 × 𝓡) :=
  intervalIntegral a p.1 fun t => f (t, p.2)

/-- Finite-word input. No addition, linear closure or limits asked for.
The static discs required as input need only be in the unit ball. -/
structure Source (a b : 𝓡) where
  le : a ≤ b
  gen : (𝓡 × 𝓡 → 𝓡) → Prop
  raw {f} : gen f → Raw a b f
  mul {f g} : gen f → gen g → gen (fun p => f p * g p)
  primitive {f} : gen f → gen (prim a f)
  static {f} : BDisc f 1 → gen (fun p => f p.2)
  ends {f} : gen f → ∀ t ∈ ({a, b} : Set 𝓡), Disc (fun z => f (t, z))

structure Joint (a b : 𝓡) (U : Set 𝓡) (f : 𝓡 → 𝓡 × 𝓡 → 𝓡) : Prop where
  ni : ∀ z, ‖z‖ < 1 → NearlyInternalOn (fun q => f q.1 (q.2, z)) (U ×ˢ Icc a b)
  bounded : ∃ A, ∀ x ∈ U, ∀ p ∈ hueBox a b, ‖f x p‖ ≤ A

variable {a b : 𝓡}

inductive Span (S : Source a b) : (𝓡 × 𝓡 → 𝓡) → Prop
  | basic {f} : S.gen f → Span S f
  | add {f g} : Span S f → Span S g → Span S (fun p => f p + g p)
  | smul (r : 𝓡) {f} : Span S f → Span S (fun p => r * f p)
  | param {c d : 𝓡} {f} (joint : Joint a b (uIcc c d) f)
      (hf : ∀ x ∈ (uIcc c d), Span S (f x)) : Span S (fun p => intervalIntegral c d (fun x => f x p))
  | lim {f : ℕ → 𝓡 × 𝓡 → 𝓡} {g} (hf : ∀ n, Span S (f n))
      (t : TendstoUniformlyOn f g atTop (hueBox a b)) : Span S g

section

variable {S : Source a b} {f g : 𝓡 × 𝓡 → 𝓡}

theorem Span.congr (hf : Span S f) (eq : EqOn g f (hueBox a b)) : Span S g := by
  refine lim (fun _ => hf) (Metric.tendstoUniformlyOn_iff.mpr ?_)
  exact fun ε he => Eventually.of_forall fun _ _ hp => by rwa [eq hp, dist_self]

theorem Raw.bound (hf : Raw a b f) : ∃ A > 0, ∀ p ∈ hueBox a b, ‖f p‖ ≤ A :=
  let ⟨A, h⟩ := hf.bounded
  ⟨max A 1, lt_max_of_lt_right zero_lt_one, fun p hp => (h p hp).trans (le_max_left ..)⟩

theorem Raw.add (hf : Raw a b f) (hg : Raw a b g) : Raw a b (fun p => f p + g p) := by
  obtain ⟨A, h⟩ := hf.bounded
  obtain ⟨B, k⟩ := hg.bounded
  exact ⟨fun _ hz => (hf.ni _ hz).add (hg.ni _ hz),
    A + B, fun _ hp => (norm_add_le ..).trans (add_le_add (h _ hp) (k _ hp))⟩

theorem Raw.mul (hf : Raw a b f) (hg : Raw a b g) : Raw a b (fun p => f p * g p) := by
  obtain ⟨A, ha, h⟩ := hf.bound
  obtain ⟨B, k⟩ := hg.bounded
  exact ⟨fun _ hz => (hf.ni _ hz).mul (hg.ni _ hz),
    A * B, fun _ hp => (norm_mul_le ..).trans (mul_le_mul (h _ hp) (k _ hp) (norm_nonneg _) ha.le)⟩

theorem Raw.const (x : 𝓡) : Raw a b (fun _ => x) :=
  ⟨fun _ _ => .const _, ‖x‖, fun _ _ => le_rfl⟩

section
variable {U : Set 𝓡} {F : 𝓡 → 𝓡 × 𝓡 → 𝓡}

theorem Joint.sectionNI (j : Joint a b U F) {p} (hp : p ∈ hueBox a b) :
    NearlyInternalOn (fun x => F x p) U :=
  (j.ni _ hp.2).comp (NearlyInternalOn.id.prod (NearlyInternalOn.const _)) (fun _ hx => ⟨hx, hp.1⟩)

theorem Joint.mul (j : Joint a b U F) (hf : Raw a b f) :
    Joint a b U (fun x p => f p * F x p) := by
  obtain ⟨A, hA, h⟩ := hf.bound
  obtain ⟨B, k⟩ := j.bounded
  exact ⟨fun _ hz => ((hf.ni _ hz).comp NearlyInternalOn.id.snd (fun _ h => h.2)).mul (j.ni _ hz),
    A * B, fun _ hx _ hp => (norm_mul_le ..).trans
      (mul_le_mul (h _ hp) (k _ hx _ hp) (norm_nonneg _) hA.le)⟩

theorem Joint.raw {c d : 𝓡} (j : Joint a b (uIcc c d) F) :
    Raw a b (fun p => intervalIntegral c d (fun x => F x p)) := by
  obtain ⟨A, h⟩ := j.bounded
  refine ⟨fun z hz => ?_, _, fun p hp => norm_intervalIntegral_le
    (j.sectionNI hp) (fun _ hx => h _ hx _ hp)⟩
  exact NearlyInternalOn.intervalIntegral_const
    ((j.ni z hz).comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) fun _ h => ⟨h.2, h.1⟩)
end

theorem Span.raw (hf : Span S f) : Raw a b f := by
  induction hf with
  | basic h => exact S.raw h
  | add _ _ ih ik => exact ih.add ik
  | smul _ _ ih => exact (Raw.const _).mul ih
  | param j => exact j.raw
  | @lim F g _ t ih =>
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp t 1 zero_lt_one).exists
    obtain ⟨A, h⟩ := (ih n).bounded
    refine ⟨fun z hz => ?_, 1 + A, fun p hp => ?_⟩
    · exact niOn_of_tendstoUniformlyOn (fun n => (ih n).ni _ hz)
        ((t.comp (fun x => (x, z))).mono (fun _ hx => ⟨hx, hz⟩))
    · rw [← sub_add_cancel (g p) (F n p)]
      refine (norm_add_le ..).trans (add_le_add ?_ (h _ hp))
      rw [← dist_eq_norm]
      exact (hn _ hp).le

/-- Any analytic-disc test can be checked on the generators. -/
theorem Span.test {q : 𝓡 → 𝓡 × 𝓡} (maps : ∀ z, ‖z‖ < 1 → q z ∈ hueBox a b)
    (d : ∀ f, S.gen f → Disc (fun z => f (q z)))
    (hf : Span S f) : Disc (fun z => f (q z)) := by
  induction hf with
  | basic h => exact d _ h
  | add _ _ ih ik => exact ih.add ik
  | smul _ _ ih => exact (Disc.const _).mul ih
  | param j _ ih =>
    exact Disc.ci ih (fun _ hz => j.sectionNI (maps _ hz))
  | lim _ t ih =>
    exact Disc.of_tendsto ih fun _ hz => t.tendsto_at (maps _ hz)

theorem Span.bdisc {q : 𝓡 → 𝓡 × 𝓡} (maps : ∀ z, ‖z‖ < 1 → q z ∈ hueBox a b)
    (d : ∀ f, S.gen f → Disc (fun z => f (q z)))
    (hf : Span S f) : ∃ A, BDisc (fun z => f (q z)) A :=
  let ⟨A, h⟩ := hf.raw.bounded
  ⟨A, (hf.test maps d).bdisc fun _ hz => h _ (maps _ hz)⟩

-- Extend in one argument.
theorem Span.right (hf : Raw a b f)
    (hm : ∀ g, S.gen g → Span S (fun p => f p * g p)) (hg : Span S g) :
    Span S (fun p => f p * g p) := by
  induction hg with
  | basic h => exact hm _ h
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | smul r _ ih => exact (ih.smul r).congr fun _ _ => mul_left_comm ..
  | param j _ ih =>
    exact (param (j.mul hf) ih).congr fun p hp => (intervalIntegral_smul (j.sectionNI hp) _).symm
  | lim _ t ih =>
    obtain ⟨A, ha, h⟩ := hf.bound
    refine lim ih (Metric.tendstoUniformlyOn_iff.mpr (fun ε he => ?_))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp t _ (div_pos he ha)] with n hn p hp
    rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_right (h _ hp) dist_nonneg).trans_lt
      ((lt_div_iff₀' ha).mp (hn p hp))

theorem Span.mul (hf : Span S f) (hg : Span S g) : Span S (fun p => f p * g p) := by
  refine right hf.raw (fun _ h => ?_) hg
  exact (right (S.raw h) (fun _ k => basic (S.mul h k)) hf).congr fun _ _ => mul_comm ..

theorem from_start {t : 𝓡} (ht : t ∈ Icc a b) : uIcc a t ⊆ Icc a b := by
  rw [uIcc_of_le ht.1]
  exact Icc_subset_Icc le_rfl ht.2

theorem need {p} (hp : p ∈ hueBox a b) {t} (ht : t ∈ uIcc a p.1) :
    (t, p.2) ∈ hueBox a b :=
  ⟨from_start hp.1 ht, hp.2⟩

theorem Raw.sectionNI (hf : Raw a b f) {p} (hp : p ∈ hueBox a b) :
    NearlyInternalOn (fun t => f (t, p.2)) (uIcc a p.1) :=
  (hf.ni _ hp.2).mono (from_start hp.1)

theorem norm_prim_le {A : ℝ} {p} (hp : p ∈ hueBox a b)
    (ni : NearlyInternalOn (fun t => f (t, p.2)) (uIcc a p.1)) (h : ∀ p ∈ hueBox a b, ‖f p‖ ≤ A) :
    ‖prim a f p‖ ≤ ‖b - a‖ * A := by
  refine (norm_intervalIntegral_le ni (fun _ ht => h _ (need hp ht))).trans
    (mul_le_mul_of_nonneg_right ?_
      ((norm_nonneg _).trans (h p hp)))
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
  exact (sub_le_sub_right hp.1.2 a).trans (le_abs_self _)

theorem Raw.integrate (hf : Raw a b f) : Raw a b (prim a f) := by
  obtain ⟨A, h⟩ := hf.bounded
  exact ⟨fun z hz => NearlyInternalOn.ci ((hf.ni z hz).comp NearlyInternalOn.id.snd fun _ hp =>
    from_start hp.1 hp.2) (NearlyInternalOn.const _) NearlyInternalOn.id,
    _, fun _ hp => norm_prim_le hp (hf.sectionNI hp) h⟩

theorem Joint.integrate {U} {F : 𝓡 → 𝓡 × 𝓡 → 𝓡} (j : Joint a b U F) :
    Joint a b U (fun x => prim a (F x)) := by
  obtain ⟨A, h⟩ := j.bounded
  refine ⟨fun z hz => ?_, ‖b - a‖ * A, fun x hx p hp => norm_prim_le hp ?_ (h x hx)⟩
  · exact NearlyInternalOn.ci
      ((j.ni z hz).comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
      fun _ hp => ⟨hp.1.1, from_start hp.1.2 hp.2⟩) (NearlyInternalOn.const _) NearlyInternalOn.id.snd
  · exact (j.ni _ hp.2).comp ((NearlyInternalOn.const _).prod NearlyInternalOn.id)
      fun _ ht => ⟨hx, from_start hp.1 ht⟩

theorem Span.integrate (hf : Span S f) : Span S (prim a f) := by
  induction hf with
  | basic h => exact basic (S.primitive h)
  | add h k ih ik =>
    exact (ih.add ik).congr fun _ hp => intervalIntegral_add (h.raw.sectionNI hp) (k.raw.sectionNI hp)
  | smul r h ih =>
    exact (ih.smul r).congr fun _ hp => intervalIntegral_smul (h.raw.sectionNI hp) _
  | param j _ ih =>
    exact (param j.integrate ih).congr fun _ hp =>
      intervalIntegral_swap ((j.ni _ hp.2).comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
        fun _ h => ⟨h.2, from_start hp.1 h.1⟩)
  | @lim F g h t ih =>
    refine lim ih (Metric.tendstoUniformlyOn_iff.mpr (fun ε he => ?_))
    have ha : 0 < ‖b - a‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp t _ (div_pos he ha)] with n hn p hp
    have i := (lim h t).raw.sectionNI hp
    have j := (h n).raw.sectionNI hp
    rw [dist_eq_norm, prim, prim, ← intervalIntegral_sub i j]
    refine (norm_prim_le (f := fun p => g p - F n p) hp (i.sub j)
      (fun q hq => (dist_eq_norm ..).symm.trans_le (hn q hq).le)).trans_lt ?_
    exact (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos he ha)).trans_eq
      (mul_div_cancel₀ _ ha.ne')

theorem Span.normalize (A : ℝ)
    (h : ∀ c : 𝓡, ‖c‖ * A ≤ 1 → Span S (fun p => c * f p)) :
    Span S f := by
  have pos : 0 < max A 1 := lt_max_of_lt_right zero_lt_one
  obtain ⟨c, hc⟩ := NormSurj.exists_eq (K := 𝓡) (inv_pos.mpr pos)
  have ne : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ inv_pos.mpr pos)
  have hle := mul_le_mul_of_nonneg_left (le_max_left A 1) (norm_nonneg c)
  refine ((h c (hle.trans ?_)).smul c⁻¹).congr fun _ _ => (inv_mul_cancel_left₀ ne _).symm
  rw [hc, inv_mul_cancel₀ pos.ne']

end

theorem ends (le : a ≤ b) : ({a, b} : Set 𝓡) ⊆ Icc a b :=
  insert_subset (left_mem_Icc.mpr le) (singleton_subset_iff.mpr (right_mem_Icc.mpr le))

def Source.hue (S : Source a b) : Hue a b where
  le := S.le
  glows := Span S
  congr := Span.congr
  ni h := h.raw.ni
  bounded h := h.raw.bounded
  static {_ A} h := Span.normalize A fun c hc =>
    .basic (S.static ((h.const_smul c).weaken hc))
  ends h t ht := h.bdisc (q := fun z => (t, z)) (fun _ hz => ⟨Pigment.ends S.le ht, hz⟩)
    (fun _ hf => S.ends hf t ht)
  add := Span.add
  mul := Span.mul
  prim := Span.integrate
  paramCI h n bd := Span.param ⟨n, _, bd⟩ h
  closed := Span.lim

end Pigment

/-! ## The dwell color

Here the pigment has a particularly simple description. We ask directly
that the tests of interest (temporal discs) pass, and that each fixed
time give a disc in the second variable. -/

namespace DwellTest
variable [Scale]
open Pigment

private structure Calm (a b : 𝓡) (r : ℝ) (f : 𝓡 × 𝓡 → 𝓡) : Prop where
  raw : Raw a b f
  space : ∀ t ∈ Icc a b, Disc (fun z => f (t, z))
  time : ∀ z, ‖z‖ < 1 → ∀ t h : 𝓡, ‖h‖ ≤ r →
    (∀ v, ‖v‖ < 1 → t + v * h ∈ Icc a b) → Disc (fun v => f (t + v * h, z))

variable {a b : 𝓡} {r : ℝ}

private def source (le : a ≤ b) (r : ℝ) : Source a b where
  le := le
  gen := Calm a b r
  raw := Calm.raw
  mul hf hg :=
    ⟨hf.raw.mul hg.raw, fun _ ht => (hf.space _ ht).mul (hg.space _ ht),
      fun _ hz _ _ hh m => (hf.time _ hz _ _ hh m).mul (hg.time _ hz _ _ hh m)⟩
  primitive hf := by
    refine ⟨hf.raw.integrate, ?_, ?_⟩
    · simp only [prim]
      exact fun _ ht => Disc.ci (fun _ hu => hf.space _ (from_start ht hu))
        (fun _ hz => (hf.raw.ni _ hz).mono (from_start ht))
    · simp only [prim]
      exact fun _ hz _ _ hh m => (hf.time _ hz _ _ hh m).primitive
        ordConnected_Icc (hf.raw.ni _ hz) (left_mem_Icc.mpr le) m
  static {f} h :=
    ⟨⟨fun z _ => .const (f z), _, fun _ hp => h.norm_le hp.2⟩,
      fun _ _ => h.disc, fun z _ _ _ _ _ => Disc.const (f z)⟩
  ends hf _ ht := hf.space _ (Pigment.ends le ht)

private theorem test (le : a ≤ b) {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [FiniteDimensional 𝓡 Y] {Y₀} [Model Y Y₀] [ModelVectorSpace Y Y₀] (f : 𝓡 → Y) :
    Glow (source le r).hue (fun p => f p.1) ↔ NearlyInternalOn f (Icc a b) ∧ SlowTime a b r f := by
  constructor
  · intro g
    have hz : ‖(0 : 𝓡)‖ < 1 := by simp
    exact ⟨g.ni hz, fun t h hh m =>
      g.bdisc (fun v => (t + v * h, 0)) (fun _ hg =>
        Span.bdisc (S := source le r) (fun _ hv => ⟨m _ hv, hz⟩)
          (fun _ hf => Calm.time hf _ hz _ _ hh m) hg)⟩
  · rintro ⟨n, time⟩ L
    have n' := n.linear L
    have bound : ∃ r, ∀ t ∈ Icc a b, ‖L (f t)‖ ≤ r := by
      rw [← uIcc_of_le le] at n' ⊢
      exact n'.interval_bounded
    obtain ⟨_, hb⟩ := bound
    refine Span.basic ⟨⟨fun _ _ => n', _, fun _ hp => hb _ hp.1⟩,
      fun t _ => Disc.const (L (f t)), fun _ _ t h hh m => ?_⟩
    obtain ⟨_, d⟩ := time t h hh m
    exact d.disc.map L.toContinuousLinearMap

end DwellTest

theorem Color.exists_dwell [Scale] {a b : 𝓡} (h : a ≤ b) (r w : ℝ) :
    ∃ c : Color, c.launch = a ∧ c.gate = b ∧ c.width = w ∧ c.Dwell r :=
  ⟨⟨a, b, h, w, fun _ => (DwellTest.source h r).hue⟩,
    rfl, rfl, rfl, ⟨fun f _ _ => DwellTest.test (r := r) h f⟩⟩

end PressureFeedback.MovingDomain

end

end OAI.MathematicalPhysics.NavierStokes
