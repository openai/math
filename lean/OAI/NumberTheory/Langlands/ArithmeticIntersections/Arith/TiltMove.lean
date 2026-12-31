module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltSeq.TiltTrickSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.Sb.SbTensorLength
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Raising a form along a cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P : R.G}

namespace Form

open scoped NNReal

/-- Increase by at most a twist, with full increase on a designated cut. -/
def Step (L M : Form P) (a : ℝ) (X : Sb P) : Prop :=
  ∃ D : R.Twist,
    D.deg = a ∧ L ≤ M ∧ M ≤ D.form +ᵥ L ∧ L.Rational X ∧
    M.d X = L.d X + ↑(a * Ranked.rk X)

/-- A sequence of steps between the two forms, following a prescribed tilt. -/
inductive Walk : Form P → Form P → CutTilt (Sb P) → Prop where
  | nil {L} : Walk L L []
  | cons {L M N J} {a : ℝ≥0} {X} : L.Step M a X → Walk M N J → Walk L N ((a,X) :: J)

private theorem twist_d (D : R.Twist) (L : Form P) (Y : Sb P) :
    (D.form +ᵥ L).d Y = L.d Y + ↑(D.deg * Ranked.rk Y) := by
  conv => lhs; rw [← L.form_rep]
  rw [← Bundle.form_twist, Bundle.d_form, Bundle.d_twist]
  rfl

variable {L M N : Form P}

private theorem exch (h : L ≤ M) (X Y : Sb P) :
    L.d X + M.d Y ≤ M.d (X ⊔ Y) + L.d (X ⊓ Y) := by
  have k := Bundle.Integral.exchange ((L.le_iff M).mp h) X Y
  erw [Mor.aid_push, Mor.aid_pull] at k
  exact k

private theorem cancel_d {X : Sb P} (h : L.d X ≠ ⊥) : AddLECancellable (L.d X) := by
  rw [← EReal.coe_toReal (L.d_ne_top _) h]
  exact EReal.addLECancellable_coe _

variable {a b : ℝ} {X : Sb P}

theorem Step.d_bound (h : L.Step M a X) (Y : Sb P) :
    L.d Y + ↑(a * Ranked.rk (Y ⊓ X)) ≤ M.d Y := by
  obtain ⟨D,rfl,l,u,hX,d⟩ := h
  have mX := d_ne_bot.mpr ((rational_iff_of_le l _).mp hX)
  have em := exch u X (Y ⊓ X)
  rw [sup_eq_left.mpr inf_le_right, inf_eq_right.mpr inf_le_right,
    twist_d _ _ X, ← d, twist_d] at em
  have g := cancel_d mX em
  by_cases hy : L.d Y = ⊥
  · rw [hy, EReal.bot_add]; exact bot_le
  have hi : L.d (Y ⊓ X) ≠ ⊥ := (EReal.add_ne_bot_iff.mp
    (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hy,mX⟩) (exch l Y X))).2
  apply cancel_d hi
  rw [add_left_comm, add_comm _ (M.d Y)]
  have e := exch l Y (Y ⊓ X)
  rw [sup_eq_left.mpr inf_le_left, inf_eq_right.mpr inf_le_left] at e
  exact (add_le_add le_rfl g).trans e

theorem Step.refl (h : L.Rational X) : L.Step L 0 X :=
  ⟨0, by simp, le_rfl, by simp, h, by simp⟩

theorem Step.trans (h : L.Step M a X) (k : M.Step N b X) : L.Step N (a+b) X := by
  obtain ⟨D,rfl,l,u,hX,d⟩ := h
  obtain ⟨E,rfl,l',u',-,d'⟩ := k
  refine ⟨E+D, by rw [Twist.deg_add, add_comm], l.trans l', ?_, hX, ?_⟩
  · rw [Twist.form_add, add_vadd]
    exact u'.trans (vadd_mono le_rfl u)
  · rw [d', d, add_assoc, add_mul, EReal.coe_add]

theorem Walk.d_bound {J} (h : L.Walk M J) (Y : Sb P) :
    L.d Y + ↑(J.bonus Y) ≤ M.d Y := by
  induction h with
  | nil => rw [CutTilt.bonus_nil, EReal.coe_zero, add_zero]
  | cons he _ ih =>
    rw [CutTilt.bonus_cons, EReal.coe_add, ← add_assoc]
    exact (add_le_add (he.d_bound _) le_rfl).trans ih

theorem Walk.map {S : Arith} {Z : S.G} (φ : Form P → Form Z) (f : Sb P → Sb Z)
    (hφ : ∀ {L M : Form P} {a X}, L.Step M a X → (φ L).Step (φ M) a (f X))
    {J} (h : L.Walk M J) :
    (φ L).Walk (φ M) (J.refMap f) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact Walk.cons (hφ he) ih

end Form

open Filter
open scoped Topology

/-- Realizing a rational tilt, remembering the sequence of steps. -/
class HaveStepSeq : Prop where
  exists_seq {R : Arith} [Full R] (v : ℕ → R.Place)
      (h : Pairwise fun i j => (v i).Coprime (v j))
      (P : R.Bundle) (J : CutTilt P.Cut) (hJ : J.Uses P.Rational) :
    ∃ Q : ℕ → Form P.gen,
      (∀ t, Tendsto (fun n => (Q n).rep.degree.profit t)
        atTop (𝓝 ((P.degree + J.degree).profit t))) ∧
      (∀ n, (Q n).rep.degree.total = (P.degree + J.degree).total) ∧
      (∀ n, P.form.Walk (Q n) J)

namespace Form

variable {Q : R.G} {L M : Form P} {X : Sb P} {a : ℝ} (N : Form Q)

private theorem d_rect (h : L.Rational X) :
    (L.tensor N).d (X.tensor ⊤) =
      L.d X * ↑(Ranked.rk (⊤ : Sb Q)) + N.d ⊤ * ↑(Ranked.rk X) := by
  rw [tensor, Bundle.d_form]
  exact Bundle.d_tensor h N.rep.rational_top

theorem Step.tensor (h : L.Step M a X) :
    (L.tensor N).Step (M.tensor N) a ((tRight Q).sub X) := by
  rw [← Sb.tensor_top]
  obtain ⟨D,rfl,l,u,hX,d⟩ := h
  refine ⟨D,rfl,tensor_mono l le_rfl,?_,?_,?_⟩
  · rw [← vadd_tensor]
    exact tensor_mono u le_rfl
  · exact (Bundle.rational_form _ _).mpr (hX.tensor N.rep.rational_top)
  · have hr := (rational_iff_of_le l X).mp hX
    have e : Ranked.rk (X.tensor (⊤ : Sb Q)) = Ranked.rk X * Ranked.rk (⊤ : Sb Q) :=
      X.len_sb_tensor ⊤
    rw [d_rect N hr, d_rect N hX, e, d,
      ← EReal.coe_toReal (L.d_ne_top X) (d_ne_bot.mpr hX), d_top]
    simp only [← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring

end Form

theorem HaveTiltSeq.of_step [HaveStepSeq] : HaveTiltSeq where
  exists_seq v h P J hJ := by
    obtain ⟨Q,hp,ht,hw⟩ := HaveStepSeq.exists_seq v h P J hJ
    refine ⟨Q,hp,ht,?_,?_⟩
    · intro n u
      rw [← Bundle.d_form P]
      exact (hw n).d_bound u
    · intro n B u
      have k := (hw n).map (fun L => L.tensor B.form) _ (fun s => s.tensor B.form)
      have d := k.d_bound u
      nth_rw 1 [← (Q n).form_rep] at d
      rwa [Bundle.tensor_form, Bundle.tensor_form, Bundle.d_form, Bundle.d_form] at d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
