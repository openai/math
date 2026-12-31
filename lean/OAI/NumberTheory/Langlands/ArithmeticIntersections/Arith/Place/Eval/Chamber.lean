module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Red
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.TrialBasic
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Basic facts on evaluated lengths
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : Place R} (e : v.Eval)

theorem mono_len_aux {X Y : R.C} {f : Mor X Y} (hy : v.IsLocal Y) (hf : f.Monic) :
    e.len X ≤ e.len Y := by
  rw [e.len_exact hy ⟨hf, f.exact_range, Sb.proj_epic _⟩]
  exact le_add_of_nonneg_right (e.len_nonneg _)

theorem len_iso_aux {X Y : R.C} (hy : v.IsLocal Y) (f : IsoA X Y) :
    e.len X = e.len Y :=
  (e.mono_len_aux hy f.hom_monic).antisymm
    (e.mono_len_aux (hy.of_monic f.hom_monic) f.symm.hom_monic)

theorem redLen_mono (a b : ℝ) : (e.redLen a b).Mono :=
  fun _ _ q h => e.mono_len_aux (v.isLocal_red_obj q) (Sb.ofLE_monic h)


variable {X Y : R.C}

theorem len_range_aux (hx : v.IsLocal X) {f : Mor X Y} (hf : f.Monic) :
    e.len f.range.obj = e.len X :=
  e.len_iso_aux hx (f.range.incl_monic.iso hf f.range.range_incl)

theorem len_top_aux (hx : v.IsLocal X) :
    e.len (⊤ : Sb X).obj = e.len X := by
  simpa using e.len_range_aux hx (Mor.IsIso.aid X).monic

theorem redLen_top (a b : ℝ) (A : R.B) :
    e.redLen a b (⊤ : (v.redPP a b).pred A) = width a b * R.rank (R.gen A) := by
  rw [redLen_apply]
  refine (e.len_top_aux (v.isLocal_red a b A)).trans ?_
  change R.Bundle at A
  exact (e.len_reduce a b A.obj).trans (congrArg (width a b * ·) (R.rank_iso A.iso))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

end

/-!
# Elementary bounds and continuity in the evaluation
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

universe u w

variable {R : Arith} {v : Place R} (e : v.Eval) (s : Specialization v) (d : ℝ)
variable {C : Ac} {V : C → Type u} {I : Type w} {X : C}
variable (F : AF C R.B) (t : PPTrial V I X)
variable (x : ∀ {Y}, V Y → Sb (R.gen (F Y))) (age : I → ℝ)

theorem trialLen_nonneg : 0 ≤ e.trialLen s d F t x age :=
  e.len_nonneg _

theorem trialLen_le :
    e.trialLen s d F t x age ≤ max d 0 * R.rank (R.gen (F X)) := by
  have w : width (-d) 0 = max d 0 := by simp [width]
  rw [← w, ← e.redLen_top]
  change e.redLen (-d) 0 (s.trial _ _ F t x age) ≤ _
  exact e.redLen_mono _ _ le_top

theorem trialLen_zero (hd : d ≤ 0) : e.trialLen s d F t x age = 0 :=
  le_antisymm ((e.trialLen_le ..).trans_eq (by rw [max_eq_right hd, zero_mul]))
    (e.trialLen_nonneg ..)

theorem continuous_eval_trialLen :
    Continuous (fun e : v.Eval => e.trialLen s d F t x age) :=
  continuous_len ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

end

/-!
# The predicate system observed at a window

At a place, fix an evaluation and a window. We work with predicates on that
window up to distance zero in the evaluation. This gives a ranked PP
system, the *chamber*. (Rank here is length, no renormalization by duration.)

The chamber, quotient map Q, specialization and markers are provided here.
See also ChamberObs, ChamberTensor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : Place R} (e : v.Eval)

variable [RankQuotients.{0}]

def chamber (a b : ℝ) : RankPP R.B :=
  (e.redLen_mono a b).exists_quot.choose

def Q (a b : ℝ) : RankQuot (e.redLen a b) (e.chamber a b) :=
  Classical.choice (e.redLen_mono a b).exists_quot.choose_spec

variable (s : Specialization v) (a b : ℝ) {A : R.B}

def atSp (p : R.gen.pp.pred A) : (e.chamber a b).pred A :=
  e.Q a b (s.ppSp a b p)

theorem Q_ppSp (p : R.gen.pp.pred A) :
    e.Q a b (s.ppSp a b p) = e.atSp s a b p := rfl

def mark (t : ℝ) : (e.chamber a b).toPP.Mark where
  val X := e.Q a b (v.redMark a b t X)
  stable f := by
    rw [← RawPP.Hom.app_map]
    exact (e.Q a b).toHom.mono ((v.redMark a b t).stable f)

theorem Q_redMark (t : ℝ) (X : R.B) :
    e.Q a b (v.redMark a b t X) = e.mark a b t X := rfl

theorem chamber_top (X : R.B) :
    (e.chamber a b).len (⊤ : (e.chamber a b).pred X) = width a b * R.rank (R.gen X) := by
  rw [← (e.Q a b).toHom.app_top, (e.Q a b).len_app, redLen_top]

universe u w

variable {C : Ac} {V : C → Type u} {I : Type w} {X : C}
variable (F : AF C R.B) (t : PPTrial V I X) (x : ∀ {Y}, V Y → Sb (R.gen (F Y))) (age : I → ℝ)

/-- Run a trial in the chamber. -/
def trial : (e.chamber a b).pred (F X) :=
  t.read (S := (e.chamber a b).toRawPP.pull F)
    (fun i => e.atSp s a b (x i)) (fun i => e.mark a b (age i) _)

theorem Q_trial : e.Q a b (s.trial a b F t x age) = e.trial s a b F t x age := by
  unfold trial Specialization.trial
  exact ((e.Q a b).toHom.pull F).app_read_of _ (fun _ => rfl) (fun _ => rfl)

theorem trialLen_eq_len_trial (d : ℝ) :
    e.trialLen s d F t x age = (e.chamber (-d) 0).len (e.trial s (-d) 0 F t x age) := by
  rw [← Q_trial, RankQuot.len_app]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

end

end
