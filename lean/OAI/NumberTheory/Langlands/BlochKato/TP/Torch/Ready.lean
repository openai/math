module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Green
public import OAI.NumberTheory.Langlands.Present
public import OAI.NumberTheory.Langlands.RankedDegree

import OAI.NumberTheory.Langlands.RankSubScore
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Width change for ready expressions

A pin-free expression is ready if all its sites are present over the
field of the pencil. Given parent pairing hypotheses, construct the
site cartridge on the child and transport all ready levels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections Toric Filter

variable {μ : Type}

namespace Dial

@[simp] def Ready (F : GField) : Dial μ → Prop
  | .const _ => True
  | .site i x => (site i x).Over F ∧ (Apple.mk x).Over F
  | .pin _ => False
  | .shift _ d => d.Ready F
  | .scale _ d => d.Ready F
  | .min d e => d.Ready F ∧ e.Ready F
  | .plus d e => d.Ready F ∧ e.Ready F

lemma Ready.over {d : Dial μ} {F : GField} (h : d.Ready F) : d.Over F := by
  induction d with
  | const => trivial
  | site => exact h.1
  | pin => exact False.elim h
  | shift _ _ ih | scale _ _ ih => exact ih h
  | min _ _ ih jh | plus _ _ ih jh => exact ⟨ih h.1, jh h.2⟩

lemma Bare.eventually_ready {d : Dial μ} (h : d.Bare) : ∀ᶠ F in atTop, d.Ready F := by
  induction d with
  | const => exact Eventually.of_forall fun _ => trivial
  | site i x => exact ((site i x).eventually_over.and (Apple.eventually_over _))
  | pin => exact False.elim h
  | shift _ _ ih | scale _ _ ih => exact ih h
  | min _ _ ih jh | plus _ _ ih jh => exact (ih h.1).and (jh h.2)

end Dial

variable {L M L' M' : Type}
 [CompleteLattice L] [Ranked L] [CutOK L]
 [CompleteLattice M] [Ranked M] [CutOK M]
 [CompleteLattice L'] [Ranked L'] [CutOK L']
 [CompleteLattice M'] [Ranked M'] [CutOK M']

omit [CutOK L] in
private lemma zero_rank_sub {D : Degree L} (h : ∀ x, D x ≤ 0) (h0 : D ⊤ = 0) :
    IsRankSub {x | D x = 0} := by
  have zi {x y} (hx : D x = 0) (hy : D y = 0) : D (x ⊔ y) = 0 ∧ D (x ⊓ y) = 0 := by
    have hh := D.supermod x y
    rw [hx, hy, add_zero] at hh
    exact ⟨(h _).antisymm (hh.trans (add_le_of_nonpos_right (h _))),
      (h _).antisymm (hh.trans (add_le_of_nonpos_left (h _)))⟩
  refine ⟨D.bot, h0, fun _ _ hx hy => (zi hx hy).1, fun _ _ hx hy => (zi hx hy).2, ?_⟩
  have e : {x | D x = 0} = D ⁻¹' Set.Ici 0 :=
    Set.ext fun x => ⟨fun hx => (show D x = 0 from hx).ge, fun hx => (h x).antisymm hx⟩
  rw [e]
  let := Ranked.metricSpace L
  exact upperSemicontinuous_iff_isClosed_preimage.mp D.usc _

lemma zero_iSup {D : Degree L} (h : ∀ x, D x ≤ 0) (h0 : D ⊤ = 0)
    {I : Sort*} {f : I → L} (hf : ∀ i, D (f i) = 0) :
    D (⨆ i, f i) = 0 :=
  (zero_rank_sub h h0).iSup_mem hf

structure Sparks (P : ScorePair M M') (F : GField)
    (C : Cartridge μ Mᵒᵈ) (C' : Cartridge μ M'ᵒᵈ) (D' : M' → EReal) : Prop where
  marked {d : Dial μ} : d.Ready F → ∀ t,
    Marked P (OrderDual.ofDual ((C.eval d).ge t)) (OrderDual.ofDual ((C'.eval d).ge t))
  clear {d : Dial μ} : d.Ready F → ∀ t,
    D' (OrderDual.ofDual ((C'.eval d).ge t)) = 0

variable {P : ScorePair L L'} {C : Cartridge μ Lᵒᵈ} {F : GField}
 {q : RankProjection L M} {q' : RankProjection L' M'}
 (C₁ : Cartridge μ Mᵒᵈ)

/-- Pencils pass to a child. We return stages `Sparks` for use with finite
pin expressions; no claim here on full pin scores. -/
theorem sparks
    (ker : P.cut (q.comap ⊥) (q'.comap ⊥))
    (fuel : Fuel P C F (q.comap ⊥))
    (blaze : Blazing P C F)
    (proj : ∀ i x, (Dial.site i x).Ready F →
      q.score (C.emit (.site i x)) = C₁.emit (.site i x))
    (mate : ∀ i x, (Dial.site i x).Ready F →
      ∃ y, P.rel (C.emit (.site i x)) y)
    {D : M → EReal} {D' : Degree M'}
    (costs : (P.project q q' ker).Costs D D')
    (nonpos : ∀ x, D' x ≤ 0) (top : D' ⊤ = 0)
    (clean : ∀ d : Dial μ, d.Over F → ∀ t, D ((C₁.emit d).gt t) = 0) :
    ∃ C₁', Sparks (P.project q q' ker) F C₁ C₁' D' := by
  have : Nonempty (Score L') := ⟨0⟩
  choose! y hy using mate
  let C₁' : Cartridge μ M'ᵒᵈ := ⟨fun i x => (q'.score (y i x)).dual, fun _ => 0⟩
  let s := {x | D' x = 0}
  have hs : IsRankSub s := zero_rank_sub nonpos top
  have both {d : Dial μ} (hd : d.Ready F) :
      Boost P C F q q' (C₁.emit d) (C₁'.emit d) ∧ (C₁'.emit d).Over s := by
    induction d with
    | const a =>
      rw [C₁.emit_const, C₁'.emit_const]
      exact ⟨Boost.const ker fuel _, hs.over_constant _⟩
    | pin _ => exact False.elim hd
    | site i x =>
      have e : C₁'.emit (.site i x) = q'.score (y i x) := Score.dual_dual _
      rw [e, ← proj i x hd]
      have rel := hy i x hd
      refine ⟨Boost.proj ker fuel ⟨rel, _, hd.over, rfl⟩, (Score.over_iff_gt hs).mpr fun t => ?_⟩
      have zero := clean _ hd.over t
      rw [← proj i x hd] at zero
      exact (costs ((rel.project ker).gt t)).2.trans (by rw [zero, mul_zero])
    | shift a _ ih =>
      rw [C₁.emit_shift, C₁'.emit_shift]
      exact ⟨(ih hd).1.shift _, (ih hd).2.addConst hs _⟩
    | scale a _ ih =>
      rw [C₁.emit_scale, C₁'.emit_scale]
      exact ⟨(ih hd).1.scale ker fuel _, (ih hd).2.scale hs _⟩
    | min _ _ ih jh =>
      rw [C₁.emit_min, C₁'.emit_min]
      exact ⟨(ih hd.1).1.sup (jh hd.2).1, (ih hd.1).2.sup hs (jh hd.2).2⟩
    | plus _ _ ih jh =>
      rw [C₁.emit_plus, C₁'.emit_plus]
      exact ⟨(ih hd.1).1.add blaze (jh hd.2).1, (ih hd.1).2.add hs (jh hd.2).2⟩
  refine ⟨C₁', ?_, ?_⟩
  · intro d hd t
    simpa [Cartridge.gt_emit] using (both hd).1.gt ker (-t)
  · intro d hd t
    simpa [Cartridge.gt_emit, s] using (Score.over_iff_gt hs).mp (both hd).2 (-t)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
