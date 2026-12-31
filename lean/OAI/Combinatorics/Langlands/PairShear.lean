module

public import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Signed changes of coordinates on pairs of flags

An additive family of scores indexed by an abelian group has the expected
pair laws even after negating a coordinate. This follows by chaining
positive shear changes of variables (and their inverses).

Consequently any upper cut of any family member splits over complementary
cuts of any opposite pair, even in a non-distributive lattice.
-/

public section

noncomputable section

namespace OAI.Combinatorics.Langlands.PairShear

open NumberTheory.Langlands

open MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem swap (A B : Score L) :
    A.pairLaw B = (B.pairLaw A).map Prod.swap := by
  rw [(B.realizes_snd A).pairLaw (B.realizes_fst A), Score.law_pairGrid]
  rfl

variable {M : Type*} [AddCommGroup M] {F : M → Score L}
  (h : ∀ x y, F (x+y) = F x + F y)
include h

/-- Reflection of a pair law. -/
theorem neg (x y : M) :
    (F (-x)).pairLaw (F y) = ((F x).pairLaw (F y)).map (fun p => (-p.1, p.2)) := by
  have ra := (F (x+y)).realizes_fst (F (-x))
  have rb := (F (x+y)).realizes_snd (F (-x))
  have rc := rb.add ra
  rw [← h, neg_add_cancel_left] at rc
  calc
    _ = ((F (x+y)).pairLaw (F y)).map (fun p => (p.2 - p.1, p.2)) := by
      rw [rb.pairLaw rc, ra.pairLaw rc, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]
    _ = _ := by
      have rx := (F x).realizes_fst (F y)
      have ry := (F x).realizes_snd (F y)
      rw [h, (rx.add ry).pairLaw ry, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]

section

variable [Module ℝ M] (hs : ∀ {a : ℝ}, 0 ≤ a → ∀ x, F (a • x) = (F x).scale a)
include hs

theorem scale (x y : M) (a : ℝ) :
    (F (a • x)).pairLaw (F y) = ((F x).pairLaw (F y)).map (fun p => (a*p.1, p.2)) := by
  have main (b : ℝ) (hb : 0 ≤ b) :
      (F (b • x)).pairLaw (F y) = ((F x).pairLaw (F y)).map (fun p => (b*p.1, p.2)) := by
    rw [hs hb, (((F x).realizes_fst (F y)).scale hb).pairLaw ((F x).realizes_snd (F y)),
      Score.law_pairGrid]
  rcases le_total 0 a with ha | ha
  · exact main a ha
  · rw [show a • x = -(-a • x) by simp, neg h, main _ (neg_nonneg.mpr ha),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]

/-- Every real linear combination of a pair follows the corresponding family law. -/
theorem proj (x y : M) (a b : ℝ) :
    ((F x).pairLaw (F y)).map (fun p => a*p.1 + b*p.2) = (F (a • x + b • y)).law := by
  rw [h, (((F (a • x)).realizes_fst (F (b • y))).add
    ((F (a • x)).realizes_snd (F (b • y)))).law, Score.law_pairGrid]
  conv_rhs =>
    rw [scale h hs, swap, scale h hs, swap (F y)]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end

private theorem rk_add (x y : M) (s : ℝ) {t : Set ℝ} (ht : UpperEvent t) :
    let U := ⨆ a ∈ t, (F y).ge a
    rk (U ⊓ (F x).ge s) + rk (U ⊓ (F (-x)).gt (-s)) = rk U := by
  dsimp only
  let A : Set (ℝ × ℝ) := Prod.snd ⁻¹' t
  let B : Set (ℝ × ℝ) := {p | s ≤ p.1}
  let C : Set (ℝ × ℝ) := {p | -s < p.1}
  have hx := (F x).realizes_fst (F y)
  have hy := (F x).realizes_snd (F y)
  have hn := (F (-x)).realizes_fst (F y)
  have hm := (F (-x)).realizes_snd (F y)
  have hA : UpperEvent A := ht.snd
  have hB : UpperEvent B := hx.event_ge _
  have hC : UpperEvent C := hn.event_gt _
  conv_lhs =>
    rhs
    rw [← hm.cut_preimage ht, ← hn.cut_gt, ← Grid.cut_inter _ hA hC,
      Grid.rk_cut _ (hA.inter hC), Score.law_pairGrid, neg h,
      map_measureReal_apply (by fun_prop) (hA.inter hC).meas]
  rw [← hy.cut_preimage ht, ← hx.cut_ge, ← Grid.cut_inter _ hA hB,
    Grid.rk_cut _ (hA.inter hB), Grid.rk_cut _ hA, Score.law_pairGrid]
  have changeVar : (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' (A ∩ C) = A \ B := by
    ext; simp [A, B, C]
  rw [changeVar]
  exact measureReal_inter_add_sdiff hB.meas

omit h [Ranked L] [CutOK L] [AddCommGroup M] in
private theorem upper_Ici (x : M) (s : ℝ) :
    (⨆ a ∈ Ici s, (F x).ge a) = (F x).ge s :=
  le_antisymm (iSup₂_le fun _ h => (F x).ge_antitone h)
    (le_iSup₂_of_le s (show s ∈ Ici s from self_mem_Ici) le_rfl)

theorem disjoint (x : M) (s : ℝ) : Disjoint ((F x).ge s) ((F (-x)).gt (-s)) := by
  have e := rk_add h x x s (.Ici s)
  rw [upper_Ici] at e
  dsimp only at e
  rw [inf_idem] at e
  rw [disjoint_iff]
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_bot]
  exact (add_eq_left.mp e).le

theorem split (x y : M) (s : ℝ) {t : Set ℝ} (ht : UpperEvent t) :
    let U := ⨆ a ∈ t, (F y).ge a
    (U ⊓ (F x).ge s) ⊔ (U ⊓ (F (-x)).gt (-s)) = U := by
  intro U
  refine eq_of_le_of_rk_ge (sup_le inf_le_left inf_le_left) ?_
  have e := rk_sup_add_rk_inf (U ⊓ (F x).ge s) (U ⊓ (F (-x)).gt (-s))
  rw [inf_inf_inf_comm, (disjoint h x s).eq_bot, inf_bot_eq, rk_bot, add_zero] at e
  exact (e.trans (rk_add h x y s ht)).ge

theorem isCompl (x : M) (s : ℝ) : IsCompl ((F x).ge s) ((F (-x)).gt (-s)) := by
  refine ⟨disjoint h x s, codisjoint_iff.mpr ?_⟩
  simpa using split h x x s .univ

theorem split_ge (x y : M) (s t : ℝ) :
    ((F y).ge t ⊓ (F x).ge s) ⊔ ((F y).ge t ⊓ (F (-x)).gt (-s)) = (F y).ge t := by
  simpa only [upper_Ici] using split h x y s (.Ici t)

theorem split_gt (x y : M) (s t : ℝ) :
    ((F y).gt t ⊓ (F x).ge s) ⊔ ((F y).gt t ⊓ (F (-x)).gt (-s)) = (F y).gt t :=
  split h x y s (.Ioi t)

end OAI.Combinatorics.Langlands.PairShear
