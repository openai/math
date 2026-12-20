module

public import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint
public import OAI.NumberTheory.BSD.C03.Strong.Place
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Functoriality of local evaluation

An exact tensor map preserving rank and degree, linked on places, preserves
the laws of evaluations (with midpoint law as our characterization). Using
a universality theorem, this gives a continuous probability-preserving
surjection from the new space to the old one, preserving all weights of
linked objects.

The universality theorem is a separate gap.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj MeasureTheory Function

namespace OAI.NumberTheory.BSD.AC

variable {A A' : AC}

namespace BarePlace

/-- Universality: any continuous, full-support midpoint representation of
ordinary local length factors through evaluations. -/
class PullEvalGap : Prop where
  universal {A : AC} [A.Tensor] (v : A.BarePlace) [v.IsMonoidal]
    {E : Type 1} [TopologicalSpace E] [T2Space E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] [μ.Regular] [μ.IsOpenPosMeasure]
    (wt : E → A.C.Obj → ℝ)
    (mid : ∀ e, v.MidLaw (wt e))
    (cont : ∀ X, Continuous (fun e => wt e X))
    (bary : ∀ X, ∫ e, wt e X ∂μ = v.ord.wt X) :
    ∃ p : E → v.Eval, Continuous p ∧ MeasurePreserving p μ v.prob ∧ Surjective p ∧
      ∀ e X, (p e).slice.wt X = wt e X

@[simp] theorem pullEval_id [A.Tensor] (v : A.BarePlace) :
    v.pullEval v (.id A.C) = _root_.id :=
  v.pullEval_eq v _ (fun _ _ _ => rfl) continuous_id

end BarePlace

namespace Map.BarePlaceLink

open BarePlace

variable {F : Map A A'} {v : A.BarePlace} {w : A'.BarePlace}
variable {X : A.C.Obj} {Y : A'.C.Obj}
variable (h : F.BarePlaceLink v w)

/-! ## Pulling back weights -/

section
variable [F.PresDegree]
include h

theorem ord_wt_eq_eval_map (l : F.C.Link X Y) :
    v.ord.wt X = w.ord.wt Y := by
  rw [ord_wt, ord_wt, ← A'.degree_iso l.iso, F.degree_obj, h.n_eq]

variable [F.G.Vol]

private theorem killed_iff_pull (l : F.C.Link X Y) (t : ℝ) :
    v.Killed t X ↔ w.Killed t Y := by
  constructor
  · intro hx
    rw [Killed, ← (h.ideal t l).eq, hx.ideal_eq_bot, l.cut_bot]
  · intro hy
    have hx : X.vol = 0 := l.vol.symm.trans hy.vol
    have len := h.ord_wt_eq_eval_map (l.sub (h.ideal t l))
    rw [Slice.wt_sub, Slice.wt_sub, hy.ideal_eq_bot, Slice.len_bot, ord_len] at len
    exact (A.torSlice.len_eq_zero hx).mp
      ((div_eq_zero_iff.mp len).resolve_right v.n_pos.ne')

private theorem local_iff_pull (l : F.C.Link X Y) :
    v.IsLocal X ↔ w.IsLocal Y :=
  exists_congr (h.killed_iff_pull l)

theorem baseLaw_pull {L : A'.C.Obj → ℝ} (hL : w.BaseLaw L) :
    v.BaseLaw (fun X => L (F.C.obj X)) where
  nonneg hx := hL.nonneg ((h.local_iff_pull (F.C.root _)).mp hx)
  short hx _ _ ss := hL.short ((h.local_iff_pull (F.C.root _)).mp hx) (F.C.map_short ss)
  R t B := by
    rw [hL.iso ((F.root B).red h t).iso, hL.R, (F.root B).rank_eq]
  other hx := by
    rw [hL.other ((h.local_iff_pull (F.C.root _)).not.mp hx), ← h.ord_wt_eq_eval_map (F.C.root _)]

variable [A.Tensor] [A'.Tensor] [F.C.Monoidal]

theorem midLaw_pull {L : A'.C.Obj → ℝ} (hL : w.MidLaw L) :
    v.MidLaw (fun X => L (F.C.obj X)) where
  toBaseLaw := h.baseLaw_pull hL.toBaseLaw
  bundle {X} hx B := by
    rw [hL.toBaseLaw.iso (F.C.tensIso X B.obj)]
    exact (hL.bundle ((h.local_iff_pull (F.C.root X)).mp hx) (F.bundle B)).trans
      (congrArg _ (F.root B).rank_eq)
  midpoint {t} ht {X Y} hx hy B f hf := by
    rw [hL.toBaseLaw.iso (F.C.tensIso X Y),
      hL.toBaseLaw.iso (h.red (t/2) (F.C.root X)).iso,
      ← (F.root B).rank_eq]
    exact hL.midpoint ht
      ((h.killed_iff_pull (F.C.root X) t).mp hx)
      ((h.killed_iff_pull (F.C.root Y) t).mp hy)
      (F.bundle B)
      (F.C.map f ∘ₒ ((F.root B).red h t).iso.symm.hom)
      ((F.C.map_surjective hf).comp ((F.root B).red h t).iso.symm.surjective)

/-! ## Functoriality theorem -/

variable [EvalGap] [PullEvalGap] [v.IsMonoidal] [w.IsMonoidal]

private theorem pull_eval_all :
    MeasurePreserving (v.pullEval w F.C) w.prob v.prob ∧
    Surjective (v.pullEval w F.C) ∧
    ∀ e X, (v.pullEval w F.C e).slice.wt X = e.slice.wt (F.C.obj X) := by
  obtain ⟨p, hc, hp, hs, hw⟩ := PullEvalGap.universal v w.prob
    (fun e X => e.slice.wt (F.C.obj X))
    (fun e => h.midLaw_pull e.midLaw)
    (fun X => w.continuous_wt _)
    (fun X => (w.integral_wt _).trans (h.ord_wt_eq_eval_map (F.C.root X)).symm)
  rw [v.pullEval_eq w F.C (fun e X _ => hw e X) hc]
  exact ⟨hp, hs, hw⟩

theorem preserving_pullEval : MeasurePreserving (v.pullEval w F.C) w.prob v.prob :=
  h.pull_eval_all.1

theorem surjective_pullEval : Surjective (v.pullEval w F.C) :=
  h.pull_eval_all.2.1

theorem wt_pullEval_obj (e : w.Eval) (X : A.C.Obj) :
    (v.pullEval w F.C e).slice.wt X = e.slice.wt (F.C.obj X) :=
  h.pull_eval_all.2.2 e X

theorem evalPull : v.EvalPull w F.C (v.pullEval w F.C) :=
  fun e X _ => h.wt_pullEval_obj e X

theorem wt_pullEval (e : w.Eval) (l : F.C.Link X Y) :
    (v.pullEval w F.C e).slice.wt X = e.slice.wt Y :=
  (h.wt_pullEval_obj e X).trans (e.wt_iso l.iso)

theorem len_pullEval (e : w.Eval) (l : F.C.Link X Y) (U : X.Cut) :
    (v.pullEval w F.C e).slice.len U = e.slice.len (l.cut U) :=
  h.wt_pullEval e (l.sub rfl)

theorem gap_pullEval (e : w.Eval) (l : F.C.Link X Y) (U V : X.Cut) :
    (v.pullEval w F.C e).slice.gap U V = e.slice.gap (l.cut U) (l.cut V) := by
  rw [Slice.gap_eq, Slice.gap_eq, h.len_pullEval e l, h.len_pullEval e l, l.cut_inf]

theorem d1_pullEval (e : w.Eval) (l : F.C.Link X Y) (U V : X.Cut) :
    (v.pullEval w F.C e).slice.d1 U V = e.slice.d1 (l.cut U) (l.cut V) := by
  rw [Slice.d1_eq, Slice.d1_eq, h.gap_pullEval e l, h.gap_pullEval e l]

theorem pullEval_comp {A'' : AC} [A''.Tensor] {u : A''.BarePlace} [u.IsMonoidal]
    {G : Map A' A''} [G.PresDegree] [G.G.Vol] [G.C.Monoidal]
    (h' : G.BarePlaceLink w u) :
    v.pullEval u (G.comp F).C = (v.pullEval w F.C) ∘ (w.pullEval u G.C) :=
  v.pullEval_eq _ _
    (fun e X _ => (h.wt_pullEval_obj _ X).trans (h'.wt_pullEval_obj e _))
    ((v.continuous_pullEval w F.C).comp (w.continuous_pullEval u G.C))

end
end Map.BarePlaceLink
end OAI.NumberTheory.BSD.AC
