module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RoomLink

/-!
# Transfer across a RoomLink
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set

namespace BSD.P2
open SharedCat

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

namespace RoomLink

variable {R : X → Y → Prop} (h : RoomLink R) {a c : X} {b d : Y}

include h

variable [CompleteSpace X] [CompleteSpace Y]
variable {M : Type*}
open Score

lemma eval (hc : IsClosed {p : X × Y | R p.1 p.2}) (ht : R ⊤ ⊤)
    {f : M → Score X} {g : M → Score Y}
    (hr : ∀ m t, R ((f m).level t) ((g m).level t)) (e : Term M) :
    ∀ t, R ((e.eval f).level t) ((e.eval g).level t) := by
  induction e with
  | atom => exact hr _
  | const s =>
    intro t
    by_cases h' : t ≤ s <;> simp [h', ht, h.bot]
  | shift _ _ ih => simpa using (fun _ => ih _)
  | scale _ c ih =>
    intro t
    rcases le_or_gt c 0 with hc|hc
    · simp [scale_of_nonpos _ hc]
      split <;> [exact ht; exact h.bot]
    · simp [level_scale _ hc, ih]
  | inf _ _ ih jh =>
    intro t
    exact h.inf (ih t) (jh t)
  | add _ _ ih jh =>
    simp only [Term.eval, level_add]
    intro t
    refine h.iInf hc ht fun a => h.iInf hc ht fun b => ?_
    by_cases hab : a+b<t
    · simp [hab]; exact h.sup (ih a) (jh b)
    · simp [hab, ht]

lemma size_eval (ht : R ⊤ ⊤) {f : M → Score X} {g : M → Score Y}
    (hr : ∀ m t, R ((f m).level t) ((g m).level t)) (e : Term M) (t) :
    size ((e.eval f).level t) = size ((e.eval g).level t) :=
  h.closure_rel.size_eq (h.closure_rel.eval isClosed_closure (subset_closure ht)
    (fun m t => subset_closure (hr m t)) e t)

lemma law {r : Term M → ℝ → ℝ} {x : M → ℝ → X} {y : M → ℝ → Y}
    (hab : R a b) (hr : ∀ m t, R (x m t) (y m t)) (hl : Law r a x) : Law r b y := by
  let u (m : M) (t : ℝ) : Iic b := ⟨y m t, (h.le_iff (hr m t) hab).mp (hl.le m t)⟩
  have valid (m : M) : Score.Valid (u m) := by
    apply valid_of_rank_match _ (hl.scores m)
    · intro t; rw [size_Iic,size_Iic,hl.level]; exact (h.size_eq (hr m t)).symm
    · exact (h.size_eq hab).symm
    · intro s t hst
      apply (h.le_iff (hr m t) (hr m s)).mp
      rw [← hl.level, ← hl.level]
      exact (hl.scores m).antitone hst
  let g m := Score.ofValid _ (valid m)
  refine ⟨g, fun _ _ => rfl, fun e t => ?_⟩
  rw [← hl.size_eval]
  refine ((h.initial a b).size_eval hab ?_ _ _).symm
  intro m t
  rw [hl.level]
  exact hr ..

lemma models {ι : Type} {P : ι → Pencil} {r w} {s : Table P X} {t : Table P Y}
    (hc : ∀ {A}, 0 ≤ A → R (s.cut A) (t.cut A)) (hj : ∀ i x a, R (s.jet i x a) (t.jet i x a))
    (hs : s.Models r w) : t.Models r w where
  sup ha hb := (h.eq_iff (hc (ha.trans le_sup_left)) (h.inf (hc ha) (hc hb))).mp (hs.sup ha hb)
  size_eq ha := (h.size_eq (hc ha)).symm.trans (hs.size_eq ha)
  jet_le i x a := (h.le_iff (hj i x a) (hc le_rfl)).mp (hs.jet_le ..)
  law ha := by
    refine h.law (hc ha) ?_ (hs.law ha)
    intro m a
    cases m with
    | pin d =>
      simp only [Table.raw]
      split_ifs with h'
      · exact hc (add_nonneg ha (smul_nonneg (posPart_nonneg _) h'.2.le))
      · exact hc ha
      · exact h.bot
    | jet i x => exact h.inf (hj _ _ _) (hc ha)

end RoomLink
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
