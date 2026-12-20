module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits ScoreSector Filter
open scoped Classical

variable {S J X I : Type}

/-- Finite partition into rectangles. -/
structure Bin (N : Layout J X) (I : Type) where
  code : X → I
  rect (i) : N.Rectangle {x | code x = i}

variable {N : Layout J X} {K : Type} [Field K]
  {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (p : QPrice S v na k)
  (l : J → S) {s : Finset S}

private lemma value_restrict [Finite X] {d : Set X} (hd : N.Rectangle d)
    (T : X → K) :
    p.val (N.map l) (d.indicator T) ≤
      p.val (hd.layout.map l) (T ∘ Subtype.val) := by
  let := Fintype.ofFinite d
  refine p.val_le_of_push (hd.local_val.map l) fun y => ?_
  by_cases hy : y ∈ d
  · rw [Fintype.sum_eq_single (⟨y,hy⟩ : d)]
    · simp [hy]
    · intro x hx
      exact ite_eq_right fun h => hx (Subtype.ext h)
  · rw [Set.indicator_of_notMem hy]
    symm
    refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hy ?_
    exact h ▸ x.property

variable {T : X → K} [Finite X]

private lemma capture [Finite I] (c : Bin N I)
    (hT : T ≠ 0) (hs : s.Nonempty) (hl : (N.map l).supp ⊆ s) :
    ∃ i, T ∘ (Subtype.val : {x | c.code x = i} → X) ≠ 0 ∧
      p.real (N.map l) T ≤
        p.real ((c.rect i).layout.map l) (T ∘ Subtype.val) + p.width s * Real.log (Nat.card I) := by
  let := Fintype.ofFinite I
  have : Nonempty I := ⟨c.code (Function.ne_iff.mp hT).choose⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ
    (fun i => p.val ((c.rect i).layout.map l) (T ∘ Subtype.val)) Finset.univ_nonempty
  have h := p.val_sum_le hs hl fun j =>
    (value_restrict p l (c.rect j) T).trans (himax j (Finset.mem_univ j))
  have hs : ∑ j, {x | c.code x = j}.indicator T = T := by
    funext x
    simp [Set.indicator]
  rw [hs, p.val_eq_real _ hT] at h
  have hi : T ∘ (Subtype.val : {x | c.code x = i} → X) ≠ 0 := by
    intro e
    rw [e, p.val_zero] at h
    simp at h
  rw [p.val_eq_real _ hi, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← Nat.card_eq_fintype_card] at h
  exact ⟨i, hi, h⟩

lemma trial_le (d : Trial N) (hi : Function.Injective d.word)
    (hT : T ≠ 0) (hd : d.read T ≠ 0) :
    p.real (d.M.map l) (d.read T) ≤ d.len * p.real (N.map l) T := by
  have h := (p.val_pull_le (tpi fun _ : d.I => T) (d.local_word.map l) hi).trans
    (p.val_le_real ..)
  rw [show _ ∘ d.word = d.read T from rfl, p.val_eq_real _ hd, WithBot.coe_le_coe,
    Layout.map_pi, p.real_tpi _ (fun _ => hT)] at h
  simpa [Trial.len] using h

variable {n : ℕ}

def Bin.trial [NeZero n] (c : Bin (N.pow n) I) (i : I) : Trial N where
  I := Fin n
  A := {x | c.code x = i}
  M := (c.rect i).layout
  word := Subtype.val
  loc j _ _ _ h := h j

lemma Bin.inj [NeZero n] (c : Bin (N.pow n) I) (i : I) :
    Function.Injective (c.trial i).word := Subtype.val_injective

lemma Bin.len [NeZero n] (c : Bin (N.pow n) I) (i : I) :
    (c.trial i).len = n := Fintype.card_fin _

/-- Amplifying and partitioning, some canonical trial captures the price except a
logarithmic toll. -/
lemma amplify [Finite I] [NeZero n] (c : Bin (N.pow n) I)
    (hT : T ≠ 0) (hs : s.Nonempty) (hl : (N.map l).supp ⊆ s) :
    ∃ i, (c.trial i).read T ≠ 0 ∧
      n * p.real (N.map l) T ≤
        p.real ((c.trial i).M.map l) ((c.trial i).read T)
          + p.width s * Real.log (Nat.card I) := by
  have e : (N.pow n).map l = (N.map l).pow n := Layout.map_pi ..
  obtain ⟨i, hi, hi'⟩ := capture p l c (OAI.NumberTheory.ExtendedRiemannHypothesis.tpow_ne_zero hT n) hs (by
    rw [e]
    exact ((N.map l).supp_pow n).trans hl)
  refine ⟨i, hi, ?_⟩
  refine le_trans (le_of_eq ?_) hi'
  rw [e, tpow, Layout.pow, p.real_tpi _ (fun _ => hT)]
  simp

open Slice in
/-- Full local histograms have subexponential cardinality; so injective
histogram trials approximate price arbitrarily well. -/
lemma amplify_hist [Nonempty S] (hT : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Trial N, Function.Injective d.word ∧ d.Hist ∧ d.read T ≠ 0 ∧
      d.len * p.real (N.map l) T ≤ p.real (d.M.map l) (d.read T) + d.len * ε := by
  let s := insert (Classical.arbitrary S) (N.map l).finite_supp.toFinset
  have : Finite ↥N.supp := N.finite_supp
  obtain ⟨n, hn, hnε⟩ := ((eventually_gt_atTop 0).and
    (eventually_log_types (Bins N) (p.width_nonneg s) hε)).exists
  have : NeZero n := ⟨hn.ne'⟩
  let c : Bin (N.pow n) (Bins N → Fin (n+1)) := ⟨counts N, rectangle_part⟩
  obtain ⟨i, hi, hi'⟩ := amplify p l c hT (s := s) (Finset.insert_nonempty ..) (by simp [s])
  refine ⟨c.trial i, c.inj i, hist_trial i, hi, ?_⟩
  rw [c.len]
  exact le_trans hi' (add_le_add le_rfl hnε)

end OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing
