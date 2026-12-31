module

public import OAI.NumberTheory.Langlands.EN.PhysicalBasic
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
import OAI.NumberTheory.Langlands.EN.Sparse.SparseShift
import OAI.NumberTheory.Langlands.EN.Shift
import OAI.NumberTheory.Langlands.FinLaw.Entropy
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Tactic.Abel

/-!
# Prediction by masking

Adjoin a fresh uniform coordinate, and mask both a target reading
and its prediction by addition of this coordinate. The pairing of
target with the reading used to predict it is no smaller than
the pairing of the two masked readings. The latter can equally be
compared in coordinates in which instead of the two masked readings
we have the fresh letter and that letter shifted by the prediction
error.

For exponentially reliable prediction the sparse shift bound applies.
This is the first pass, before obtaining the sharp distance bound.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Predict

open Lab FinLaw _root_.Filter

variable {A B C : Lab finiteKit} (G : Geo finiteKit)

variable [AddCommGroup C]

abbrev move (f : A → C) : Gate (A.prod C) (A.prod C) :=
  shear (.ofFinite C) ⟨f, trivial⟩

abbrev mask (f : A → C) : Piece (A.prod C) C :=
  (Piece.snd A C).pull (move f)

lemma indep_left (p : Piece A B) (f : A → C) :
    (unif (A.prod C)).Indep (p.comp (.fst A C)) (mask f) :=
  (Piece.indep_iff ..).mpr
    ((p.prod (.all C)).pull (move f)).map_unif

lemma indep_right (q : Piece A C) :
    (unif (A.prod C)).Indep (mask (fun a => q a)) (Piece.snd A C) := by
  let e : Gate (C.prod C) (C.prod C) :=
    ⟨⟨fun a => (a.2 + a.1, a.2), fun a => (-a.2 + a.1, a.2),
        fun a => Prod.ext (neg_add_cancel_left a.2 a.1) rfl,
        fun a => Prod.ext (add_neg_cancel_left a.2 a.1) rfl⟩, trivial⟩
  exact (Piece.indep_iff ..).mpr ((q.prod (.all C)).relabel e).map_unif

lemma mask_compare [IsCone G] (p : Piece A B) (q : Piece A C) (f : B → C) :
    pairing (tag G (mask (fun a => f (p a)))) (tag G (mask (fun a => q a))) ≤
      pairing (tag G p) (tag G q) := by
  let x := p.comp (.fst A C)
  let u := mask (fun a : A => f (p a))
  let v := mask (fun a : A => q a)
  let z := Piece.snd A C
  let X := p.prod (.all C)
  let Y := q.prod (.all C)
  have hx : coneAdd (tag G x) (tag G u) = tag G X := by
    rw [coneAdd_tag_of_indep _ x u (indep_left p _)]
    refine tag_eq _ _ _ fun a b => ?_
    change (p a.1, a.2 + f (p a.1)) = (p b.1, b.2 + f (p b.1)) ↔
       (p a.1, a.2) = (p b.1, b.2)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    refine and_congr_right fun h => ?_
    rw [h, add_left_inj]
  have hy : coneAdd (tag G v) (tag G z) = tag G Y := by
    rw [coneAdd_tag_of_indep _ v z (indep_right q)]
    refine tag_eq _ _ _ fun a b => ?_
    change (a.2 + q a.1, a.2) = (b.2 + q b.1, b.2) ↔ (q a.1, a.2) = (q b.1, b.2)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    refine and_congr_left fun h => ?_
    rw [h, add_right_inj]
  have hz : pairing (tag G z) (tag G X) = rate G C := by
    rw [pairing_comm, pairing_tag_of_factor _ _ _ (fun _ _ h => congrArg Prod.snd h)]
  have hxy : pairing (tag G x) (tag G v) = 0 :=
    pairing_tag_of_indep _ _ _ (indep_left p _)
  have h₁ := pairing_coneAdd_ge (tag G v) (tag G z) (tag G X)
  have h₂ := pairing_coneAdd_ge (tag G x) (tag G u) (tag G v)
  rw [hz, hy, pairing_comm] at h₁
  rw [hxy, hx, zero_add] at h₂
  refine h₂.trans (le_of_add_le_add_right (h₁.trans_eq ?_))
  rw [pairing_comm, tag_prod, tag_prod, pairing_tens, pairing_self, dist_tag_zero_sq]

lemma compare [IsCone G] (p : Piece A B) (q : Piece A C) (f : B → C) :
    pairing (tag G (Piece.snd A C)) (tag G (mask (fun a => q a - f (p a)))) ≤
      pairing (tag G p) (tag G q) := by
  let g := move (fun a : A => f (p a))
  rw [← pairing_push g.symm, ← tag_pull, ← tag_pull]
  refine le_trans ?_ (mask_compare G p q f)
  apply le_of_eq
  congr 1
  refine tag_congr _ _ _ fun a => ?_
  change a.2 + f (p a.1) + (q a.1 - f (p a.1)) = a.2 + q a.1
  abel

lemma entropy_mask (f : A → C) :
    (unif (A.prod C)).entropy (fun a => (a.2, mask f a)) =
      Real.log (Nat.card C) + (unif A).entropy f := by
  let g (z : C × C) := (z.2, z.2 + z.1)
  have hg : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact Prod.ext (add_left_cancel h) rfl
  change (unif (A × C)).entropy (fun a => g (f a.1, id a.2)) = _
  rw [unif_prod, entropy_comp_of_injective _ _ hg, entropy_prod, entropy_id, shannon_unif, add_comm]

public lemma mask_pair [IsCone G] (p : Piece A B) (q : Piece A C) (f : B → C) :
    ∃ x y : Piece (A.prod C) C,
      (unif (A.prod C)).entropy (fun a => (x a, y a)) =
        Real.log (Nat.card C) + (unif A).entropy (fun a => q a - f (p a)) ∧
      pairing (tag G x) (tag G y) ≤ pairing (tag G p) (tag G q) :=
  ⟨.snd .., _, entropy_mask _, compare G p q f⟩

public theorem exp_predict [IsCone G] {γ : ℝ} (hγ : 0 < γ) (K : ℝ) :
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (A B C : Lab finiteKit)
      (p : Piece A B) (q : Piece A C) (f : B → C),
      (Nat.card C : ℝ) ≤ Real.exp (K*n) →
      (unif A).prob {a | f (p a) ≠ q a} ≤ Real.exp (-γ*n) →
      rate G C ≤ pairing (tag G p) (tag G q) + c := by
  obtain ⟨c, hc⟩ := Sparse.sparse_shift_bound G hγ K
  use c^2/2
  filter_upwards [hc] with n hn A B C p q f hC hp
  let := (Sparse.exists_addGroup C).some
  let d (a : A) := q a - f (p a)
  let x := Piece.snd A C
  have hd : dist (tag G x) (tag G (mask d)) ≤ c := by
    rw [tag_pull, ← dist_push (move d), push_push_symm, tag_snd]
    refine hn A (.ofFinite C) ⟨d, trivial⟩ (0:C) hC ((prob_mono _ ?_).trans hp)
    intro a he e
    exact he (sub_eq_zero.mpr e.symm)
  have hpair : pairing (tag G x) (tag G (mask d)) ≤ _ := compare G p q f
  have := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_eq, dist_tag_zero_sq, dist_tag_zero_sq] at this
  linarith

end OAI.NumberTheory.Langlands.EN.Predict
