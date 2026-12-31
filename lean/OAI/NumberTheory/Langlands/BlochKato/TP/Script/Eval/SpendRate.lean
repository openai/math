module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Spend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Mixed rate bound via one evaluation

Graph argument with charges at source cuts, avoiding any bundles of
isogenous frames. Positive row has to generate after evaluation, but
negative column needs no detectability.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections Arith
open scoped Ac
open bipro

variable {R : Arith}

variable {A B U C : R.Bundle} {I J : Type} [Finite I] [Finite J]

/-- Clear cut arising from a neutral source. -/
lemma clear_back (hb : B.Neutral) {Z} (hz : B.Clear Z) :
    ∃ (X : R.Bundle) (g : Mor X.obj B.obj),
      X.Neutral ∧ (X.map B g).range = Z := by
  unfold Bundle.Clear at hz
  have rat : B.Rational Z := Bundle.d_ne_bot.mp (by rw [hz]; simp)
  refine ⟨Bundle.of (B.sat Z).obj, (B.sat Z).incl, ?_, ?_⟩
  · apply Bundle.neutral_iff.mpr
    rw [rat.d_eq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hz
    exact hb.obj.sub _ hz
  · rw [← Bundle.fiber_range, Sb.range_incl]
    exact rat.isSat.1

variable [R.Coherent] {x : ℝ}
private lemma pool (hx : x ≤ 0)
    (T : I → R.Bundle) (ht : ∀ i, (T i).Neutral)
    (b : ∀ i, J → Mor (T i).obj B.obj)
    (p : ∀ i, Mor (T i).obj C.obj)
    (q : J → Mor C.obj U.obj)
    (f : Mor B.obj U.obj)
    (h : ∀ i j, b i j ≫ₐ f = p i ≫ₐ q j)
    (full : ∀ W, (∀ i, ((T i).map C (p i)).range ≤ W) → W = ⊤) :
    ∃ W, (∀ i, (lift fun j => (T i).map B (b i j)).range ≤ W) ∧
      -x * rk W ≤ C.deg - x * C.rank + Nat.card J * B.kerCost f x := by
  have hn : NeutralObj (bipro fun i => (T i).obj) :=
    (R.neutralObj_nObj _).of_iso (R.nObj.biproIso fun i => (ht i).inN).symm
  let := hn.isBundle
  let D := Bundle.of (bipro fun i => (T i).obj)
  let c : Mor D.obj C.obj := desc p
  let d (j) : Mor D.obj B.obj := desc (fun i => b i j)
  refine ⟨_, ?_, spend (D := D) (C := C) (Bundle.neutral_iff.mpr hn) hx d c f ?_ ?_⟩
  · intro i
    convert Mor.range_seq_le ((T i).map D (incl (fun i => (T i).obj) i)) _
    apply ext_in
    intro j
    rw [lift_proj, Mor.seq_assoc, lift_proj, ← Bundle.map_seq]
    simp only [d, incl_desc]
  · apply Mor.epic_iff_range.mpr (full _ ?_)
    intro i
    have le := Mor.range_seq_le ((T i).map D (incl (fun i => (T i).obj) i)) (D.map C c)
    rwa [← Bundle.map_seq, incl_desc] at le
  · intro j
    have e : d j ≫ₐ f = c ≫ₐ q j := by
      dsimp [d,c]
      apply ext_out
      intro i
      rw [← Mor.seq_assoc, incl_desc, ← Mor.seq_assoc, incl_desc, h]
    rw [e, Mor.ker_seq]
    exact Mor.ker_le_pull ..

lemma spendRate (hx : x ≤ 0) (ha : A.Neutral) (hb : B.Neutral)
    (m : J → I → Mor A.obj B.obj)
    (p : I → Mor A.obj C.obj)
    (q : J → Mor C.obj U.obj)
    (f : Mor B.obj U.obj)
    (h : ∀ i j, m j i ≫ₐ f = p i ≫ₐ q j)
    (full : ∀ W, (∀ i, (A.map C (p i)).range ≤ W) → W = ⊤)
    {Z} (hz : B.Clear Z)
    (zero : Z ≤ (B.map U f).ker) :
    -x * (rate (fun j i => A.map B (m j i)) ⊤ Z + Nat.card J * rk Z) ≤
      C.deg - x * C.rank + Nat.card J * B.kerCost f x := by
  classical
  obtain ⟨X,g,n,rfl⟩ := clear_back hb hz
  let T : I ⊕ J → R.Bundle := Sum.elim (fun _ => A) (fun _ => X)
  have ht (i) : (T i).Neutral := by cases i; exact ha; exact n
  let b : ∀ i, J → Mor (T i).obj B.obj :=
    Sum.rec (fun i j => m j i) (fun k j => if k = j then g else 0)
  let p' : ∀ i, Mor (T i).obj C.obj := Sum.rec p (fun _ => 0)
  have hh (i j) : b i j ≫ₐ f = p' i ≫ₐ q j := by
    cases i with
    | inl i => exact h i j
    | inr k =>
      change (if k = j then g else 0) ≫ₐ f = 0 ≫ₐ q j
      rw [Mor.zero_seq]
      split
      · apply X.map_injective U
        rw [X.map_zero, X.map_seq B]
        exact Mor.range_le_ker_iff.mp zero
      · exact Mor.zero_seq ..
  obtain ⟨W,hW,price⟩ := pool (B := B) (U := U) (C := C) hx T ht b p' q f hh
    (fun V hv => full V fun i => hv (.inl i))
  rw [rate, gap_eq, rk_rep, sub_add_cancel]
  refine (mul_le_mul_of_nonneg_left (rk_mono ?_) (neg_nonneg.mpr hx)).trans price
  apply sup_le
  · rw [Mor.push_le_iff]
    apply Sb.prodPi_le_iff.mpr
    intro i
    rw [← Mor.seq_pull, ← Mor.push_le_iff, Mor.push_top, incl_matrix]
    exact hW (.inl i)
  · apply Sb.prodPi_le_iff.mpr
    intro k
    let jx := (incl (fun _ => B.gen) k)
    have e : X.map B g ≫ₐ jx = lift fun j => X.map B (if k = j then g else 0) := by
      apply ext_in
      intro j
      rw [lift_proj, Mor.seq_assoc]
      split
      · subst j; rw [incl_proj, Mor.seq_aid]
      · rw [incl_proj_ne _ ‹k ≠ j›, Mor.seq_zero, X.map_zero]
    rw [← Mor.push_le_iff, ← Mor.range_seq, e]
    exact hW (.inr k)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
