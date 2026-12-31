module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalSpec

/-!
# Ordinary localization of increments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands

open Arith
open scoped Ac

variable [GenericKit.{0}] {R : Arith} {v : R.Place} [v.Central] [LengthComplete v.Tors]
  (s : Specialization v) [s.Good] (X : R.Bundle)

/-- Ordinary specialization to the formal bundle. -/
def localize (w : X.Cut) : Sb (gen v.Tors (v.formal X)) :=
  ((gen _).map (s.saturated_spT X w).incl).range

lemma red_localize (w : X.Cut) (d : ℝ) :
    genRed d (localize s X w) = s.spT X w d := by
  rw [localize, genRed_range (s.saturated_spT X w).short.mono]
  exact (s.spT X w d).range_incl

lemma localize_mono : Monotone (localize s X) := by
  intro _ _ le
  rw [← genRed_le_iff]
  intro d
  rw [red_localize, red_localize]
  exact s.spT_mono X d le

lemma rank_localize (w : X.Cut) : rk (localize s X w) = rk w := by
  have r := rk_genRed 1 (localize s X w)
  rw [red_localize, Sb.rk_eq, s.sb_spT, max_eq_left zero_le_one, one_mul, one_mul] at r
  exact r.symm

lemma eval_localize [EvalRank] (e : v.Eval) (w : X.Cut) :
    (genLen e.asLocal).sb (localize s X w) = rk w := by
  let σ := s.saturated_spT X w
  change (genLen e.asLocal).rk ((gen _).map σ.incl) = _
  rw [Length.rk_monic _ σ.short.mono.gen, genLen_gen]
  change e.length.sb (s.spT X w 1) = _
  rw [s.sb_spT_eval, max_eq_left zero_le_one, one_mul]

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {F : AF v.Tors C} (h : F.LocalExact)

lemma sample_localize (w : X.Cut) : h.gcut (localize s X w) = s.spGen h X w :=
  h.gcut_range (s.saturated_spT X w).short.mono

variable {ι : Type} (l : Finset ι) (w : ι → X.Cut)

/-- Rank bound by the global span (ordinary and all pointwise rank readings). -/
lemma span_localize [EvalRank] :
    let U := l.sup (fun i => localize s X (w i))
    rk U ≤ rk (l.sup w) ∧ ∀ e : v.Eval,
      (genLen e.asLocal).sb U ≤ rk (l.sup w) := by
  intro U
  have g : U ≤ localize s X (l.sup w) :=
    Finset.sup_le fun _ hi => localize_mono s X (Finset.le_sup hi)
  exact ⟨(rk_mono g).trans (rank_localize ..).le, fun e =>
    ((genLen e.asLocal).sb_mono g).trans (eval_localize ..).le⟩

omit [LengthComplete v.Tors] in
/-- Sampled variant. -/
lemma span_sample [EvalRank] (e : v.Eval) (k : ∀ Y, len C (F Y) = e.length Y) :
    rk (l.sup fun i => s.spGen h X (w i)) ≤ rk (l.sup w) := by
  apply le_trans _ (s.spGenRank_eval h e k X (l.sup w)).le
  exact rk_mono (Finset.sup_le fun _ hi => s.spGen_mono h X (Finset.le_sup hi))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
