module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Dial

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AverageMore
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Aggregating dials

If a grid aggregates on closed cuts and has its rough levels tight,
we obtain *scores*, commuting with all dials, by left-continuously
closing the levelwise aggregates. We work with a uniform upper bound
on each separate input score (no lower bound needed to interpolate sums).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections Mixed Filter OrderDual

variable {I : Type} {U : UFrame I} {R : Arith} [R.Coherent] {ι : I → Type}
    {μ : Type} (A : Agg U (fun _ => R) R ι)
    (X : Mixed.Grid (fun _ => R) ι)
    (y : ∀ i j, Cartridge μ (X i j).Cutᵒᵈ)
    (g : Dial μ → ℝ → (A.bundle X).Cutᵒᵈ)

structure Bath : Prop where
  laws : A.Laws
  cut d t : A.Cut X (fun i j => ofDual (((y i j).eval d).ge t)) (ofDual (g d t))
  high d : ∃ t, ∀ᶠ i in U.f, ∀ j, (((y i j).eval d).ge t) = ⊥
  low d : ∃ t, g d t = ⊤

namespace Bath

variable {A X y g} (h : Bath A X y g)
include h

lemma anti (d) : Antitone (g d) := fun _ _ hst =>
  h.laws.le (h.cut d _) (h.cut d _) (.all (.of_forall fun i j =>
    (((y i j).eval d).ge_antitone hst)))

private lemma good : X.Good U := (h.cut (.const 0) 0).good

private lemma bot (d) : ∃ t, g d t = ⊥ := by
  obtain ⟨t, b⟩ := h.high d
  exact ⟨t, h.laws.eq (h.cut d t) (h.laws.top h.good) (.all b)⟩

omit h in
private def Holds (g : Dial μ → ℝ → (A.bundle X).Cutᵒᵈ)
    (d : Dial μ) (f : Score (A.bundle X).Cutᵒᵈ) : Prop :=
  ∀ t, f.gt t ≤ g d t ∧ g d t ≤ f.ge t

private lemma score (d) : ∃ f, Holds g d f := by
  obtain ⟨a, ha⟩ := h.low d
  obtain ⟨b, hb⟩ := h.bot d
  refine ⟨.ofAntitone (g d) (h.anti d)
    (top_unique (le_iSup_of_le a ha.ge))
    (bot_unique (iInf_le_of_le b hb.le)), fun t => ⟨?_, ?_⟩⟩
  · rw [Score.gt_ofAntitone]
    exact iSup₂_le fun _ hst => h.anti d hst.le
  · exact le_iInf₂ fun _ hst => h.anti d hst.le

private lemma eq {d e : Dial μ} {s t}
    (hc : ∀ i j, ((y i j).eval d).ge s = ((y i j).eval e).ge t) :
    g d s = g e t :=
  h.laws.eq (h.cut ..) (h.cut ..) (.all (.of_forall hc))

private lemma const (c) : Holds g (.const c) (.constant c) := by
  intro t
  have e : g (.const c) t = (Score.constant c).ge t := by
    rw [Score.ge_constant]
    split
    · next hc =>
      refine h.laws.eq (h.cut ..) (h.laws.bot h.good) (.all (.of_forall ?_))
      intro i j
      simp [hc]
    · next hc =>
      refine h.laws.eq (h.cut ..) (h.laws.top h.good) (.all (.of_forall ?_))
      intro i j
      simp [hc]
  rw [e]
  exact ⟨Score.gt_le_ge .., le_rfl⟩

open Set

omit h in
private lemma cover (a b : ℝ) {s t : ℝ} (hst : s < t) :
    ∃ D : Finset {p : ℝ × ℝ // s < p.1 + p.2},
      ∀ x y : ℝ, t < x+y → x < a → y < b → ∃ p ∈ D, p.val.1 ≤ x ∧ p.val.2 ≤ y := by
  -- segment x↦(x, t-x)
  let ι := {p : ℝ × ℝ // s < p.1 + p.2}
  let o : ι → Set ℝ := fun p => Ioo p.val.1 (t - p.val.2)
  have hc : Icc (t-b) a ⊆ ⋃ i, o i := by
    intro x _
    exact mem_iUnion.mpr ⟨⟨⟨x-(t-s)/3, t-x-(t-s)/3⟩, by dsimp; linarith⟩, by constructor <;> dsimp <;> linarith⟩

  obtain ⟨D, hD⟩ := isCompact_Icc.elim_finite_subcover o (fun _ => isOpen_Ioo) hc
  refine ⟨D, fun x y hxy hx hy => ?_⟩
  obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.mp (hD (show x ∈ Icc (t-b) a from ⟨by linarith, hx.le⟩))
  exact ⟨p, hp, hpx.1.le, by linarith [hpx.2]⟩

private lemma sup {J : Type} {f : J → ∀ i j, (X i j).Cutᵒᵈ}
    {b : J → (A.bundle X).Cutᵒᵈ} (D : Finset J)
    (hf : ∀ k, A.Cut X (fun i j => ofDual (f k i j)) (ofDual (b k))) :
    A.Cut X (fun i j => ofDual (D.sup (fun k => f k i j))) (ofDual (D.sup b)) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using h.laws.top h.good
  | insert k D _ ih =>
    simp only [Finset.sup_insert]
    exact h.laws.inf (hf k) ih

private lemma plus {d e : Dial μ} {F G} (hf : Holds g d F) (hg : Holds g e G) :
    Holds g (.plus d e) (F + G) := by
  intro t
  constructor
  · rw [Score.gt_add]
    refine iSup₂_le ?_
    rintro ⟨a, b⟩ (hp : t < a+b)
    obtain ⟨v, hv, hb⟩ := exists_between (show t-a < b by linarith)
    obtain ⟨u, hu, ha⟩ := exists_between (show t-v < a by linarith)
    calc F.ge a ⊓ G.ge b
      _ ≤ g d u ⊓ g e v := inf_le_inf ((F.ge_le_gt ha).trans (hf u).1)
        ((G.ge_le_gt hb).trans (hg v).1)
      _ ≤ _ := by
        refine h.laws.le (h.cut ..) (h.laws.sup (h.cut ..) (h.cut ..))
          (.all (.of_forall fun i j => ?_))
        change ((y i j).eval d).ge u ⊓ ((y i j).eval e).ge v ≤
          ((y i j).eval (.plus d e)).ge t
        refine le_trans ?_ (Score.gt_le_ge _ t)
        rw [Cartridge.eval, Score.gt_add]
        exact le_iSup₂_of_le (u, v) (by dsimp; linarith) le_rfl
  · obtain ⟨a, ha⟩ := h.high d
    obtain ⟨b, hb⟩ := h.high e
    rw [Score.ge_eq_iInf_gt]
    refine le_iInf₂ fun s hs => ?_
    obtain ⟨v, hv, hvt⟩ := exists_between hs
    obtain ⟨D, hD⟩ := cover a b hv
    rw [Score.gt_add]
    calc
      _ ≤ D.sup (fun p => g d p.val.1 ⊓ g e p.val.2) := ?_
      _ ≤ _ := Finset.sup_le fun p _ =>
        le_iSup₂_of_le p.val p.prop (inf_le_inf (hf _).2 (hg _).2)
    refine h.laws.le (h.sup (f := fun (p : {p : ℝ × ℝ // s < p.1 + p.2}) i j =>
      (((y i j).eval d).ge p.val.1 ⊓ ((y i j).eval e).ge p.val.2))
      D (fun p => h.laws.sup (h.cut d p.val.1) (h.cut e p.val.2))) (h.cut ..) (.all ?_)
    filter_upwards [ha, hb] with i hi hj j
    let f := (y i j).eval d
    let g' := (y i j).eval e
    change ((y i j).eval (d.plus e)).ge t ≤ D.sup (fun p => f.ge p.val.1 ⊓ g'.ge p.val.2)
    rw [Cartridge.eval]
    refine ((f + g').ge_le_gt hvt).trans ?_
    rw [Score.gt_add]
    refine iSup₂_le ?_
    rintro ⟨u, w⟩ huw
    rcases le_or_gt a u with h | h
    · exact inf_le_left.trans ((f.ge_antitone h).trans ((hi j).le.trans bot_le))
    rcases le_or_gt b w with h' | h'
    · exact inf_le_right.trans ((g'.ge_antitone h').trans ((hj j).le.trans bot_le))
    obtain ⟨p, hp, hu, hw⟩ := hD u w huw h h'
    exact Finset.le_sup_of_le hp (inf_le_inf (f.ge_antitone hu) (g'.ge_antitone hw))

lemma smelt : ∃ c : Cartridge μ (A.bundle X).Cutᵒᵈ,
    ∀ d t, (c.eval d).ge t = ⨅ s < t, g d s := by
  choose F hF using h.score
  let c : Cartridge μ (A.bundle X).Cutᵒᵈ :=
    ⟨fun i x => F (.site i x), fun e => F (.pin e)⟩
  have all d : Holds g d (c.eval d) := by
    induction d with
    | const x => rw [Cartridge.eval]; exact h.const x
    | site | pin => rw [Cartridge.eval]; exact hF _
    | plus _ _ ih jh => rw [Cartridge.eval]; exact h.plus ih jh
    | min d e ih jh =>
      intro t
      have r : g (.min d e) t = g d t ⊓ g e t := by
        refine h.laws.eq (h.cut ..) (h.laws.sup (h.cut ..) (h.cut ..))
          (.all (.of_forall fun i j => ?_))
        rw [Cartridge.eval, Score.ge_inf]
        rfl
      rw [r, Cartridge.eval, Score.gt_inf, Score.ge_inf]
      exact ⟨inf_le_inf (ih _).1 (jh _).1, inf_le_inf (ih _).2 (jh _).2⟩
    | shift a d ih =>
      intro t
      have e : g (.shift a d) t = g d (t-a) := h.eq fun i j => by simp
      rw [e, Cartridge.eval, Score.gt_addConst, Score.ge_addConst]
      exact ih _
    | scale a d ih =>
      intro t
      rw [Cartridge.eval]
      rcases le_or_gt a 0 with ha | ha
      · have e : g (.scale a d) t = g (.const 0) t :=
          h.eq fun i j => by simp [Score.scale_neg_or_zero _ ha, Score.zero_def]
        rw [e, Score.scale_neg_or_zero _ ha]
        exact h.const _ _
      · have e : g (.scale a d) t = g d (t/a) :=
          h.eq fun i j => by simp [Score.ge_scale _ ha]
        rw [e, Score.gt_scale _ ha, Score.ge_scale _ ha]
        exact ih _
  refine ⟨c, fun d t => le_antisymm
    (le_iInf₂ fun s hs => ((c.eval d).ge_le_gt hs).trans (all d s).1) ?_⟩
  rw [Score.ge_eq]
  exact iInf₂_mono fun s _ => (all d s).2

end Bath

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
