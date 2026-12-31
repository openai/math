module

public import OAI.NumberTheory.Langlands.RankEcho.Echo
public import OAI.NumberTheory.Langlands.Score.Score
public import Mathlib.Data.Rat.Encodable

/-! Eventual-exact realization of scores over a countably complete filter. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

namespace Score
variable {L : Type*} [CompleteLattice L]
variable (F : Score L) (s : ℝ)

/-- Closed-level reconstruction from strict lower rationals. -/
theorem ge_from_Q : (⨅ q : {q : ℚ // (q : ℝ) < s}, F.ge q.1) = F.ge s := by
  refine le_antisymm ?_ (le_iInf (fun q => F.ge_antitone q.2.le))
  rw [F.ge_eq s]
  refine le_iInf₂ (fun t ht => ?_)
  obtain ⟨q,hq,hs⟩ := exists_rat_btwn ht
  exact iInf_le_of_le ⟨q,hs⟩ (F.ge_antitone hq.le)

theorem gt_from_Q : (⨆ q : {q : ℚ // s < q}, F.ge q.1) = F.gt s := by
  refine le_antisymm (iSup_le (fun q => F.ge_le_gt q.2)) (iSup₂_le ?_)
  intro t ht
  obtain ⟨q,hs,hq⟩ := exists_rat_btwn ht
  exact le_iSup_of_le ⟨q,hs⟩ (F.ge_antitone hq.le)

theorem ge_from_gt_Q : (⨅ q : {q : ℚ // (q : ℝ) < s}, F.gt q.1) = F.ge s :=
  le_antisymm
    (le_trans (iInf_mono fun _ => F.gt_le_ge _) (F.ge_from_Q s).le)
    (le_iInf (fun q => F.ge_le_gt q.2))

theorem le_from_Q {F G : Score L} (h : ∀ q : ℚ, F.ge q ≤ G.ge q) : F ≤ G := by
  intro t
  rw [← ge_from_Q, ← G.ge_from_Q t]
  exact iInf_mono (fun q => h q.1)

theorem ext_from_Q {F G : Score L} (h : ∀ q : ℚ, F.ge q = G.ge q) : F = G :=
  le_antisymm (le_from_Q (fun q => (h q).le)) (le_from_Q (fun q => (h q).ge))

theorem ext_from_gt_Q {F G : Score L} (h : ∀ q : ℚ, F.gt q = G.gt q) : F = G := by
  refine Score.ext (funext fun t => ?_)
  rw [← ge_from_gt_Q, ← G.ge_from_gt_Q t]
  exact iInf_congr (fun q => h q.1)

theorem top_from_Q : (⨆ q : ℚ, F.ge q) = ⊤ := by
  apply top_unique
  rw [← F.iSup_ge_eq_top]
  refine iSup_le (fun s => ?_)
  obtain ⟨q,hq⟩ := exists_rat_lt s
  exact le_iSup_of_le q (F.ge_antitone hq.le)

theorem bot_from_Q : (⨅ q : ℚ, F.ge q) = ⊥ := by
  apply bot_unique
  rw [← F.iInf_ge_eq_bot]
  refine le_iInf (fun s => ?_)
  obtain ⟨q,hq⟩ := exists_rat_gt s
  exact iInf_le_of_le q (F.ge_antitone hq.le)

/-- Left regularization from rational levels. -/
def fromQ (f : ℚ → L) (ha : Antitone f) (hs : (⨆ q, f q) = ⊤) (hi : (⨅ q, f q) = ⊥) :
    Score L where
  ge s := ⨅ q : {q : ℚ // (q : ℝ) < s}, f q

  ge_eq s := by
    refine le_antisymm (le_iInf₂ ?_) (le_iInf ?_)
    · intro t ht
      exact le_iInf (fun q => iInf_le_of_le ⟨q, q.2.trans ht⟩ le_rfl)
    · intro q
      obtain ⟨t,hq,ht⟩ := exists_between q.2
      exact iInf₂_le_of_le t ht (iInf_le_of_le ⟨q,hq⟩ le_rfl)
  iSup_ge_eq_top := by
    apply top_unique
    rw [← hs]
    refine iSup_le (fun q => le_iSup_of_le (q : ℝ) (le_iInf fun r => ha ?_))
    exact_mod_cast r.2.le
  iInf_ge_eq_bot := by
    apply bot_unique
    rw [← hi]
    refine le_iInf (fun q => ?_)
    obtain ⟨t,ht⟩ := exists_gt (q : ℝ)
    exact iInf_le_of_le t (iInf_le_of_le ⟨q,ht⟩ le_rfl)

end Score

namespace RankEcho
variable {I L M : Type*} [CompleteLattice L] [Ranked L] [RankCC L]
variable [CompleteLattice M] [Ranked M] [RankCC M] {l : Filter I} [CountableInterFilter l]
variable (e : RankEcho l L M)

theorem realize (F : Score L) :
    ∃ G : I → Score M, ∀ t, ∀ᶠ i in l, (G i).ge t = e.rep (F.ge t) i := by
  classical
  let f (i : I) (q : ℚ) := e.rep (F.ge q) i
  let P (i : I) := Antitone (f i) ∧ (⨆ q, f i q) = ⊤ ∧ (⨅ q, f i q) = ⊥
  have ok : ∀ᶠ i in l, P i := by

    filter_upwards [eventually_countable_forall.mpr (fun q : ℚ =>
        eventually_countable_forall.mpr (fun r : ℚ => e.le_iff (F.ge q) (F.ge r))),
      e.iSup (fun q : ℚ => F.ge q), e.iInf (fun q : ℚ => F.ge q), e.top, e.bot]
      with i ord hs hi et eb
    rw [F.top_from_Q, et] at hs
    rw [F.bot_from_Q, eb] at hi
    exact ⟨fun q r h => (ord r q).mpr (F.ge_antitone (by exact_mod_cast h)), hs.symm, hi.symm⟩
  refine ⟨(fun i => if h : P i then Score.fromQ (f i) h.1 h.2.1 h.2.2 else 0), fun t => ?_⟩
  filter_upwards [ok, e.iInf (fun q : {q : ℚ // (q : ℝ) < t} => F.ge q.1)]
    with i ok r
  rw [dite_eq_left ok]
  rw [F.ge_from_Q] at r
  exact r.symm

/-- Realize a score, accurately at each fixed threshold almost everywhere. -/
def score (F : Score L) : I → Score M :=
  (e.realize F).choose

theorem score_ge (F : Score L) (t : ℝ) :
    ∀ᶠ i in l, (e.score F i).ge t = e.rep (F.ge t) i :=
  (e.realize F).choose_spec t

theorem score_gt (F : Score L) (t : ℝ) :
    ∀ᶠ i in l, (e.score F i).gt t = e.rep (F.gt t) i := by
  filter_upwards [e.iSup (fun q : {q : ℚ // t < q} => F.ge q.1),
    eventually_countable_forall.mpr (fun q : ℚ => e.score_ge F q)]
    with i eq h
  rw [← Score.gt_from_Q, ← F.gt_from_Q, eq]
  exact iSup_congr (fun q => h q.1)

theorem score_eq (F : Score L) (G : I → Score M)
    (h : ∀ t, ∀ᶠ i in l, (G i).ge t = e.rep (F.ge t) i) :
    ∀ᶠ i in l, e.score F i = G i := by
  filter_upwards [eventually_countable_forall.mpr (fun q : ℚ =>
    (e.score_ge F q).and (h q))] with i hi
  exact Score.ext_from_Q (fun q => (hi q).1.trans (hi q).2.symm)

theorem score_eq_gt (F : Score L) (G : I → Score M)
    (h : ∀ t, ∀ᶠ i in l, (G i).gt t = e.rep (F.gt t) i) :
    ∀ᶠ i in l, e.score F i = G i := by
  filter_upwards [eventually_countable_forall.mpr (fun q : ℚ =>
    (e.score_gt F q).and (h q))] with i hi
  exact Score.ext_from_gt_Q (fun q => (hi q).1.trans (hi q).2.symm)

end RankEcho
end OAI.NumberTheory.Langlands
