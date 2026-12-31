module

public import OAI.NumberTheory.Langlands.ED.Mix.Patch.Sound
public import OAI.NumberTheory.Langlands.ED.Mix.WindowSpan
import OAI.NumberTheory.Langlands.SatArrow

/-! # Lifting patches through rational intervals -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith}

structure IntervalBudget (V : R.Bundle) (L H : V.Cut) (p h f : ℝ) : Prop where
  le : L ≤ H
  low : V.Rational L
  high : V.Rational H
  rank : R.rank H.obj ≤ h
  cost (U : V.Cut) : L ≤ U → U ≤ H → V.d U ≤ ↑(f + p * (h - R.rank U.obj))

structure Elevates (X : Patch R) (V : R.Bundle) (L H : V.Cut) (b d : ℝ) : Prop where
  le : L ≤ H
  nonneg : 0 ≤ b
  rank : R.rank H.obj = X.rank + b
  degree : V.d H = X.d + d
  budget {p h f} : X.Budget p h f → IntervalBudget V L H p (h+b) (f+d)

variable {X : Patch R} {V : R.Bundle}

theorem WindowSpan.elevates (w : WindowSpan V X.V) :
    Elevates X V w.q.lo (w.q.pull X.u) (w.V.rank - X.V.rank) (w.V.deg - X.V.deg) := by
  refine ⟨w.q.lo_le_pull _, w.nonneg, w.rank _, w.degree _, ?_⟩
  intro p h f k
  have rat U (hr : X.V.d U ≠ ⊥) : V.Rational (w.q.pull U) :=
    Bundle.d_ne_bot.mp (by rw [w.degree]; exact EReal.add_ne_bot_iff.mpr ⟨hr,EReal.coe_ne_bot _⟩)
  refine ⟨w.q.lo_le_pull _, rat ⊥ (by simp), rat _ (Bundle.d_ne_bot.mpr k.rat), ?_, ?_⟩
  · rw [w.rank]; exact add_le_add_left k.rank _
  · intro U h₁ h₂
    rw [← w.q.pull_push_of_mem h₁ (h₂.trans (w.q.pull_le_hi _)), w.degree, w.rank,
      add_sub_add_right_eq_sub, add_right_comm f, EReal.coe_add]
    exact add_le_add_left (k.sub _ ((w.q.push_mono h₂).trans_eq (w.q.push_pull _))) _

theorem Elevates.transport {L H : V.Cut} {b d} (k : Elevates X V L H b d)
    {W : R.Bundle} (i : IsoA V.inB W.inB) :
    Elevates X W ((R.gen.map i.hom).push L) ((R.gen.map i.hom).push H) b d := by
  let g := R.gen.map i.hom
  have im : g.Monic := (R.gen.iso i).hom_monic
  have ip : g.Epic := (R.gen.iso i).hom_epic
  have r U : R.rank (g.push U).obj = R.rank U.obj := (len _).sb_push_monic im _
  have e U : W.d (g.push U) = V.d U := V.d_push_sat W (R.obj.iso i).hom_isIso.satMono _
  have rat U (hr : V.Rational U) : W.Rational (g.push U) :=
    Bundle.d_ne_bot.mp (by rw [e]; exact Bundle.d_ne_bot.mpr hr)
  refine ⟨g.push_mono k.le, k.nonneg, (r _).trans k.rank, (e _).trans k.degree, ?_⟩
  intro p h f x
  have t := k.budget x
  refine ⟨g.push_mono k.le, rat _ t.low, rat _ t.high, (r _).trans_le t.rank, ?_⟩
  intro U h₁ h₂
  rw [← ip.push_pull U, e, r]
  exact t.cost _ (g.push_le_iff.mp h₁) ((g.pull_mono h₂).trans_eq (im.pull_push _))

end OAI.NumberTheory.Langlands.ED.Mix
