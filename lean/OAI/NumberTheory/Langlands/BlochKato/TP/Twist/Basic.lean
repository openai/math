module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Anchor

/-!
# Consequences of frame requirements

In particular, dropping all markings lets us read ranks from the anchor test,
and thus upgrade many inclusions to equalities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Grid MPoly

abbrev Stamp (μ : Type) := Base μ × Tw μ

@[simp] lemma cost_zero : cost (0 : Tw μ) = 0 := by simp [cost]

lemma cost_add (t u : Tw μ) : cost (t + u) = cost t + cost u := by simp [cost]

lemma cost_atom {f : Poly μ} {r : ℚ} (hf : Good f) (hr : 0 ≤ r) :
    cost (atom f r) = charge f r := by rw [atom_eq hf hr]; simp [cost]

namespace Frame

variable (F : Frame g mass)

lemma mono {p q : Base μ} (h : p ≤ q) (t) : F.box (p, t) ≤ F.box (q, t) :=
  F.obey (Req.mono h t)

lemma box_inf (p q t) : F.box (p ⊓ q, t) = F.box (p, t) ⊓ F.box (q, t) :=
  le_antisymm (le_inf (F.mono inf_le_left _) (F.mono inf_le_right _))
    (F.obey (Req.meet p q t))

lemma drop (p t) {f : Poly μ} {r : ℚ} (hf : Good f) (hr : 0 ≤ r) :
    F.box (p, t + atom f r) ≤ F.box (p + charge f r, t) :=
  F.obey (Req.drop p t hf hr)

lemma drop_tw (p t u) : F.box (p, t + u) ≤ F.box (p + cost u, t) := by
  induction u using Multiset.induction_on generalizing t with
  | empty => simp
  | cons a u ih =>
    rw [← Multiset.singleton_add, ← atom_eq a.good a.nonneg, ← add_assoc]
    refine (ih _).trans ?_
    rw [cost_add, cost_atom a.good a.nonneg, add_comm (charge ..), ← add_assoc]
    exact F.drop _ _ a.good a.nonneg

lemma bound (p t) : F.box (p, t) ≤ g.piece (p + cost t).full := by
  simpa only [zero_add, F.empty] using F.drop_tw p 0 t

lemma rank_cut (p t a) :
    (F.rect.cut a (F.box (p, t))).rank = mass * vol (p.attach a) := by
  rw [F.rect.cut_eq_inf_piece a (F.bound p t)]
  exact F.anchor p t a

lemma rank (p t) : (F.box (p, t)).rank = mass * vol (p.full (A := A)) := by
  have h := F.anchor p t ⊤
  rw [← Base.full, inf_eq_left.mpr (F.bound p t)] at h
  exact h

lemma split_add (p t) {f : Poly μ} {r s : ℚ} (hf : Good f) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    F.box (p, t + atom f (r + s)) = F.box (p, t + (atom f r + atom f s)) := by
  apply Slice.eq_of_rank_le
  · exact F.obey (Req.add p t hf hr hs)
  · rw [F.rank, F.rank]

lemma split_mul (p t) {f k : Poly μ} {r : ℚ} (hf : Good f) (hk : Good k) (hr : 0 ≤ r) :
    F.box (p, t + atom (f * k) r) = F.box (p, t + (atom f r + atom k r)) := by

  apply Slice.eq_of_rank_le
  · exact F.obey (Req.mul p t hf hk hr)
  · rw [F.rank, F.rank]

lemma marker [Finite μ] (p t) (i : μ) {r : ℚ} (hr : 0 ≤ r) :
    F.box (p, t + atom (MvPolynomial.X i) r) = F.box (p + point i r, t) := by
  apply Slice.eq_of_rank_le
  · exact F.obey (Req.marker p t i hr)
  · rw [F.rank, F.rank, ← vol_point (p.full (A := A)) i r]
    exact le_rfl

lemma scalar (p t) {a : K} {r : ℚ}
    (ha : IsIntegral ℤ a) (hn : a ≠ 0) (hr : 0 ≤ r) :
    F.box (p, t + atom (MvPolynomial.C a) r) =
      F.box (p + spot ((r : ℝ) • Pin.log a), t) := by
  apply Slice.eq_of_rank_le
  · exact F.obey (Req.scalar p t ha hn hr)
  · have hw : Pin.width ((r : ℝ) • Pin.log a) = 0 := by simp [Pin.width_log]
    rw [F.rank, F.rank, ← vol_spot (p.full (A := A)) hw]
    exact le_rfl

lemma atom_one (p t) {r : ℚ} (hr : 0 ≤ r) :
    F.box (p, t + atom 1 r) = F.box (p, t) := by
  simpa [show spot (μ := μ) 0 = 0 from rfl] using F.scalar p t isIntegral_one one_ne_zero hr

lemma atom_zero (p t) {f : Poly μ} (hf : Good f) :
    F.box (p, t + atom f 0) = F.box (p, t) := by
  apply Slice.eq_of_rank_le
  · simpa [charge] using F.drop p t hf (le_refl 0)
  · rw [F.rank, F.rank]

end Frame

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
