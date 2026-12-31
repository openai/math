module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Compress
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Passing from tight slotcuts to active readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


abbrev Panel (L : T.Level) (X : B.R.N) :=
  ∀ (x : L.CompactPt) (d : ℝ), (x.read d).pred X

variable (e : Sector m.μ) (t : ℝ)

local notation "W" => m.wire e.tag (e.width t)

/-- Fragment of an arc Walk, also closed under inserting spectators. -/
inductive Pass :
    {X : B.R.N} → L.unary.pred (X ⊗ₒ W) → Panel L X → Prop where
  | wind {X} (a : L.unary.pred X) :
      Pass ((m.arc e.tag).wCut (e.width t) (e.span t) a) (fun x d => (x.read d).sp a)
  | sup {X} {a b : L.unary.pred (X ⊗ₒ W)} {c p} :
      Pass a c → Pass b p → Pass (a ⊔ b) (fun x d => c x d ⊔ p x d)
  | inf {X} {a b : L.unary.pred (X ⊗ₒ W)} {c p} :
      Pass a c → Pass b p → Pass (a ⊓ b) (fun x d => c x d ⊓ p x d)
  | pre {X Y} (f : Mor X Y) {a p} :
      Pass a p → Pass (L.unary.pre (f ▷ₐ W) a) (fun x d => (x.read d).pre f (p x d))

namespace Pass
open _root_.MeasureTheory

variable {m e t}
variable {X} {a : L.unary.pred (X ⊗ₒ m.wire e.tag (e.width t))} {p} (h : m.Pass e t a p)
    (ht : 0 < t)
include h ht

lemma walks (w : (m.arc e.tag).Walk m.μ (e.width t) 0 (e.span t)
    (fun x => x.read (e.span t x))) :
    w.rel a (fun x => p x (e.span t x)) := by
  have v := m.runs.shows e.tag (e.date ht.le)
  induction h with
  | wind b => simpa only [v.gCut_zero] using w.cut b
  | sup _ _ i j => exact w.sup i j
  | inf _ _ i j => exact w.inf i j
  | pre f _ i =>
    have g := w.pre f i
    rwa [v.den_zero,inf_top_eq] at g

lemma rank :
    Integrable (fun x => rk (p x (e.span t x))) m.μ ∧
    rk a = (m.arc e.tag).mult * ∫ x, rk (p x (e.span t x)) ∂m.μ := by
  have v := m.runs.shows e.tag (e.date ht.le)
  obtain ⟨w⟩ := v.walk_zero
  have b := h.walks ht w
  refine ⟨w.integrable b, ?_⟩
  rw [w.rank b,v.den_bot (e.full ht.le),RankPP.rk_bot,add_zero]

lemma le {b : L.unary.pred (X ⊗ₒ m.wire e.tag (e.width t))} {q} (k : m.Pass e t b q)
    (f : ∀ x ∈ e.area, p x t ≤ q x t) : a ≤ b := by
  rw [← sup_eq_right]
  symm
  apply eq_of_le_of_rk_ge le_sup_right
  rw [(h.sup k).rank ht |>.2,(k.rank ht).2]
  apply le_of_eq
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  by_cases hx : x ∈ e.area
  · rw [show e.span t x = t from Set.indicator_of_mem hx _,sup_eq_right.mpr (f x hx)]
  · have z (v : (x.read 0).pred X) : rk v = 0 :=
      le_antisymm (by simpa using (m.runs.good x 0).rk_le v)
        ((x.read 0).rk_bot.ge.trans (rk_mono bot_le))
    rw [show e.span t x = 0 from Set.indicator_of_notMem hx _,z,z]

lemma spectator (U) : m.Pass e t
    (L.unary.pre (tAssoc U X _).hom (L.unary.ten.lcyl U a))
    (fun x d => (x.read d).ten.lcyl U (p x d)) := by
  induction h with
  | wind b =>
    have q := m.runs.shows e.tag (e.date ht.le)
    rw [← L.unary.map_inv, ← q.wCut_lcyl, L.unary.map_inv_hom]
    have := Pass.wind (m := m) (e := e) (t := t) (L.unary.ten.lcyl U b)
    simp_rw [TensorPP.lcyl,sp_iso (m.runs.good _ _), (m.runs.good _ _).sp_cyl] at this
    exact this
  | sup _ _ i j =>
    simp only [TensorPP.lcyl_sup, ← L.unary.map_inv, L.unary.map_sup] at i j ⊢
    exact i.sup j
  | inf _ _ i j =>
    simp only [TensorPP.lcyl_inf,L.unary.pre_inf]
    exact i.inf j
  | pre f _ i =>
    simp only [TensorPP.lcyl_pre, ← L.unary.pre_seq]
    rw [← tAssoc_nat, L.unary.pre_seq]
    exact Pass.pre _ i

end Pass
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
