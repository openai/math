module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Away
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Foundation from positive widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Hub

variable {R : Arith} {x : Hub R} {r : ℝ} {A : Palettes R} {K : Set GField}

theorem works_zero (hm : 0 ≤ r) (hn : x.X.Neutral) (hr : x.X.rank = 0)
    (ha : A.Good K) : x.Works A K r 0 := by
  have hsub : Subsingleton x.X.Cut := by
    apply subsingleton_of_bot_eq_top
    apply eq_of_le_of_rk_ge bot_le
    rw [Sb.rk_bot, Sb.rk_top]
    exact hr.le
  have he (U : x.X.Cut) : R.rank U.obj = 0 := by
    rw [Subsingleton.elim U ⊥]; exact Sb.rk_bot x.X.gen
  refine {
    mult_nonneg := hm
    width_nonneg := le_rfl
    neutral := hn
    rank := hr.trans (mul_zero _).symm
    clear := fun {i} _ => by
      rw [Subsingleton.elim (x.L i) ⊥]
      exact x.X.d_bot
    rank_L := fun hi => by rw [min_eq_left (Ix.degree_nonneg hi), mul_zero, he]
    sup := fun _ _ => Subsingleton.elim ..
    refine := fun _ _ _ _ => Subsingleton.elim ..
    increment := fun _ _ _ _ => le_of_eq (congrArg _ (Subsingleton.elim ..))
    active := ?_
  }
  intro F hF
  let P := x.slot F
  let M := Price.crossLen (A F) x.X P
  have zero (v H f g) : M v H f g = 0 := by
    let := (ha.good hF).spec v
    unfold M Price.crossLen
    rw [Subsingleton.elim (P f) (P g), inf_idem]
    exact ((A F).spec v |>.len_sp ..).trans (by rw [he, mul_zero])

  have bound v f g {b} (hb : 0 ≤ b) : Price.BoundTest r (Price.Fits 0) (M v) f g b := by
    intro k _ _ H hH
    rw [zero]
    have := k.mass_nonneg
    positivity
  have mt v f g b : Price.MatchTest r (Price.Fits 0) (M v) f g b := by
    intro k _ h _ H _ _
    rw [zero, le_antisymm h (k+f).mass_nonneg, mul_zero, mul_zero]
  exact {
    neutral := hn
    rank := hr.trans (mul_zero _).symm
    mult_nonneg := hm
    width_nonneg := le_rfl
    slot_rank := fun f => by rw [he, min_eq_left f.mass_nonneg, mul_zero]
    slot_sup := fun _ _ => Subsingleton.elim ..
    cheap := fun _ h _ _ _ _ hp h' => (h'.not_ge (mul_nonneg hp.le h.le)).elim
    apex := fun v => {
      aligned := fun _ _ g h j _ _ hl _ _ ha hb =>
        bound v _ _ (by have := Price.coeff_nonneg v j g h; positivity)
      separated := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact bound v _ _ le_rfl
      depth := by intro _ _ _ _ _ _ _ _ _ _ _ _; exact mt v _ _ _
    }
    blocks := by intro v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact mt v _ _ _
  }

variable {W : ℝ}

theorem child_neutral (h : x.toNode.Valid r W)
    {i} (hi : 0 ≤ i) : (x.child i).X.Neutral :=
  h.neutral.drop (h.clear hi)

theorem child_rank (h : x.toNode.Valid r W)
    {i w} (hi : Hop W w i) : (x.child i).X.rank = r * w := by
  have p := (len R.G).sb_pull (x.projG i) ⊤
  rw [Mor.pull_top, (x.projG_epic i).range, inf_top_eq, ker_projG h hi.nn,
    (len R.G).sb_top, (len R.G).sb_top] at p
  change x.X.rank = (x.child i).X.rank + R.rank (x.L i).obj at p
  have hid : i.degree ≤ W := sub_nonneg.mp (hi.sub_degree ▸ hi.tgt)
  rw [h.rank, h.rank_L hi.nn, min_eq_right hid] at p
  rw [← hi.sub_degree, mul_sub, p, add_sub_cancel_right]

theorem foundation (h : x.Works A K r W)
    (ha : A.Good K) (hc : ∀ {w i}, Hop W w i → 0 < w →
      (x.child i).Works A K r w ∧ (x.child i).Away A.P K w) :
    x.Foundation A K r W where
  works := h
  away hi hp := (hc hi hp).2
  child {w i} hi := by
    rcases eq_or_lt_of_le hi.tgt with hw|hw
    · subst w
      exact works_zero h.mult_nonneg (child_neutral h.toValid hi.nn)
        ((child_rank h.toValid hi).trans (mul_zero r)) ha
    exact (hc hi hw).1

end Hub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
