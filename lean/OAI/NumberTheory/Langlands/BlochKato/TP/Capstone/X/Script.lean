module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Prelude
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Power
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Fast
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Scripts of tests
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Amp Concerto Gait
open scoped NNReal ENNReal

namespace Capstone.X

namespace Level

open Analysis.Langlands

theorem band {w : Level} (tiny : w.tiny) : ∃ b : Band, b.v = w.w := by
  cases w with
  | slow => exact ⟨Amp.slow,rfl⟩
  | growth ρ s lo hi rate => exact ⟨fast ρ s ⟨lo,tiny⟩ rate,rfl⟩

theorem dominates (w : Level) : ∃ a : ℝ≥0, ∀ k, Amp.w k ≤ w.w k * a := by
  cases w with
  | slow => exact ⟨1,fun _ => le_of_eq (mul_one _).symm⟩
  | growth ρ s lo hi rate =>
    let b := fast (min ρ 0.00005) s ⟨lt_min lo (by norm_num), min_le_right ..⟩ rate
    obtain ⟨a,h⟩ := b.slow_le
    refine ⟨a,fun k => (h k).trans (mul_le_mul_left ?_ _)⟩
    exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (one_le_pow₀ (one_le_pow₀ (by norm_num))) (min_le_left ..)) rate.le))

theorem gentle (w : Level) : ∀ᶠ k in atTop, w.w k ≤ Amp.w k * 2 ^ ((2^k : ℕ)^12) := by
  cases w with
  | slow =>
    exact .of_forall fun _ => le_mul_of_one_le_right bot_le (one_le_pow₀ (by norm_num))
  | growth ρ s lo hi rate =>
    have e : ∀ᶠ k : ℕ in atTop, Real.exp (s * (((2 : ℝ)^k)^10)) ≤ 2 ^ ((2^k : ℕ)^12) := by
      apply Growth.atTopNat
      intro U _ hu
      growth [rate, hu]
    filter_upwards [e] with k h
    refine le_trans ?_ (le_mul_of_one_le_left bot_le (one_le_w k))
    apply Real.toNNReal_le_iff_le_coe.mpr
    rw [NNReal.coe_pow, NNReal.coe_ofNat]
    apply le_trans _ h
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ rate.le
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (one_le_pow₀ (by norm_num)))
      hi.le).trans_eq (Real.rpow_one _)

end Level

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}
  {O : Orchestra K E} {d : Desk K}
  {x y : ℕ} {η : ℝ} {A : Finset ℕ} {l s : Label K}
  {t : ℕ → ℕ → Set (Label K)}

lemma Span.ltwelve (h : Span η) : η ≤ 0.12 :=
  h.2.trans (by norm_num)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma eligible {e : Studio.Seam K} (h : Span η) (w : White η e) :
    ∃ l : Label K, l.Valid ∧ l.e = e :=
  w.exists_label h.ltwelve

lemma white_anchor (O : Orchestra K E) (d : Desk K) (ne : x ≠ y) (h : Span η) :
    ∃ l ∈ edges η x y, l.lag = 0 ∧ (O.tactus d).booster (x := x) (y := y) l := by
  obtain ⟨l,_,w,b⟩ := d.exists_white_booster y h.1
  exact ⟨l,⟨ne,b.valid,w⟩,b.lag,ne,b⟩

namespace Program

theorem genuine (p : Program η t) (O : Orchestra K E) (d : Desk K) : (O.tactus d).Genuine t :=
  p.legal

theorem boost (p : Program η t) (O : Orchestra K E) (d : Desk K) (ne : x ≠ y) (h : Span η) :
    ∃ l ∈ t x y, (O.tactus d).booster (x := x) (y := y) l := by
  obtain ⟨l,m,z,_,b⟩ := white_anchor O d ne h
  obtain ⟨s,ms,e,zs⟩ := p.now _ _ _ m z
  exact ⟨s,ms,ne,(p.legal _ _ _ ms).2,zs,e ▸ b.heavy⟩

end Program

/-- Shape and small-test consequences at one level (proved for tiny ones). -/
structure Script (O : Orchestra K E) (d : Desk K)
    (w : ℕ → ℝ≥0) (pos : ∀ k, 0 < w k) : Prop where
  sharp (A : Finset ℕ) {t} : (O.tactus d).Genuine t → (O.rate w pos).Ready A t
  predicts {x y : ℕ} {l : Label K} (b : (O.tactus d).booster (x := x) (y := y) l)
    {u u' v} (hu : u ∈ ((O.rate w pos).tune x).tame)
    (hu' : u' ∈ ((O.rate w pos).tune x).tame)
    (hv : v ∈ ((O.rate w pos).tune y).tame)
    (h : O.Eqn x y l u v) (h' : O.Eqn x y l u' v) : u = u'
  shape {x y : ℕ} (ne : x ≠ y) {l s : Label K} (l' : l.Valid) (s' : s.Valid)
    {u v} (hu : u ∈ ((O.rate w pos).tune x).tame) (hv : v ∈ ((O.rate w pos).tune y).tame)
    (h : O.Eqn x y l u v) :
    (s.e ≤ l.e → O.Eqn x y s u v) ∧
    (s.e = l.e.flip → O.Eqn y x s v u)

namespace Script

variable (sco : Script O d Amp.w Amp.w_pos)
    (span : Span η)
    (p : Program η t) {z : O.standard.Score} (hz : O.standard.Solution A t z)
include sco p hz

theorem white (hx : x ∈ A) (hy : y ∈ A) (m : l ∈ edges η x y) :
    O.Eqn x y l (z x) (z y) := by
  have tame := O.standard.stage_eval hz.1
  rcases p.both x y l m with ⟨s,ms,e⟩|⟨s,ms,e⟩
  · exact (sco.shape m.1 (p.legal _ _ _ ms).2 m.2.1 (tame _) (tame _)
      (hz.2.2 _ hx _ hy _ ms)).1 e.le
  · exact (sco.shape (Ne.symm m.1) (p.legal _ _ _ ms).2 m.2.1 (tame _) (tame _)
      (hz.2.2 _ hy _ hx _ ms)).2 e

include span

theorem smaller : O.standard.Solution A (tests (η/3)) z := by
  refine ⟨hz.1,hz.2.1,?_⟩
  intro x hx y hy l m
  obtain ⟨e,w,le⟩ := Label.Allowed.le_white span.1 span.ltwelve m.2
  obtain ⟨s,v,rfl⟩ := eligible span w
  exact (sco.shape m.1 v m.2.1 (O.standard.stage_eval hz.1 _) (O.standard.stage_eval hz.1 _)
    (sco.white p hz hx hy ⟨m.1,v,w⟩)).1 le

omit hz in
theorem same (many : 2 ≤ A.card) (res : (O.tactus d).Result) :
    O.standard.Solution A t z ↔ O.solved A z := by
  constructor
  · intro h
    exact (res.span many (div_pos span.1 (by norm_num : (0:ℝ)<3)) (show (0:ℝ)<0.06 by norm_num) z).mp
      (sco.smaller span p h)
  · rintro ⟨tame,sub,last⟩
    exact ⟨tame,sub,fun _ hx _ hy _ m =>
      last _ hx _ hy _ (O.ok_in d (p.legal _ _ _ m))⟩

end Script

/-- It suffices to have the service results, scripts for tiny bands,
and a lifting result *for selections plentifully boosted*.
-/
theorem recovery_from_scripts
    (res : (O.tactus d).Result)
    (script : ∀ b : Band, Script O d b.v b.pos)
    (lift : ∀ (A : Finset ℕ), 2 ≤ A.card →
      ∀ t, O.standard.Ready A t →
      (∀ x y, x ≠ y → ∃ l ∈ t x y, (O.tactus d).booster (x := x) (y := y) l) →
      ∀ v : Level, (music O v).Ready A t ∧
        ∀ z, (music O v).Solution A t z ↔ O.standard.Solution A t z) :
    Recovery O := by
  have at_level {w} (tiny : Level.tiny w) : Script O d w.w w.pos := by
    obtain ⟨b,eq⟩ := Level.band tiny
    suffices ∀ v pos, b.v = v → Script O d v pos from this _ _ eq
    rintro _ _ rfl
    exact script b
  have slow : Script O d Amp.w Amp.w_pos := script Amp.slow
  constructor
  · exact eligible
  · intro x y ne l s v v' w tiny u z hu hz le h
    exact ((at_level tiny).shape ne v v' hu hz h).1 le
  · intro x y ne l s v v' w tiny u z hu hz eq h
    exact ((at_level tiny).shape ne v v' hu hz h).2 eq
  · intro x y ne η span
    obtain ⟨l,m,z,b⟩ := white_anchor O d ne span
    exact ⟨l,m,z,fun w tiny _ hu _ hu' _ hv => (at_level tiny).predicts b hu hu' hv⟩
  · exact fun A _ tiny _ g => (at_level tiny).sharp A g
  · exact fun A => res.ready A _
  · intro η span A many t p v
    obtain ⟨ready,same⟩ := lift A many t (slow.sharp A (p.genuine O d))
      (fun _ _ ne => p.boost O d ne span) v
    exact ⟨ready,fun z => (same z).trans (slow.same span p many res)⟩
  · exact fun sub many => res.recovers (by norm_num : (0:ℝ)<0.06) sub many
  · exact fun many => res.finite (by norm_num : (0:ℝ)<0.06) many
