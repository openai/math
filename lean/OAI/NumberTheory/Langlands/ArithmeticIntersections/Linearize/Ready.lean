module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Reference
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Atlas
public import OAI.NumberTheory.Langlands.LMS.GridAPI
public import OAI.NumberTheory.Langlands.LMS.HeightAPI

/-!
# Pricing input on a generic LMS
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C}
  [∀ A, LampOK (G A)] {I : Type} [Fintype I]
  {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}

structure Variation {C : Ac} [Tensor C] [Rows C]
    {G S : LMS C} [∀ A, LampOK (G A)] (R : G.Solar S) : Prop where
  zero {A} (x : G A) : R.J x 0 = 0
  lip {A} {z z' : S A} (hz : IsScalarBound 0 z) (hz' : IsScalarBound 0 z')
      {t : ℝ} (bounds : shift z (-t) ≤ z' ∧ z' ≤ shift z t) (a b : Lamp (G A)) :
    (R.J a.val z' - R.J a.val z) - (R.J b.val z' - R.J b.val z) ≤ t * rdist a b

/-- A family of neutralizing choices of bounded references,
closed under tensoring. -/
structure Tuner (H : G.Height n L R) where
  mute {A} : Ref L A → Prop
  exists_mute (A) : ∃ z : Ref L A, mute z
  mul {A B} {z : Ref L A} {w : Ref L B} : mute z → mute w → mute (z.mul w)
  top {A} {z : Ref L A} (hz : mute z) : H.adjTop .univ z = 0
  nonpos {A} {z : Ref L A} (hz : mute z) (x : G A) : H.adj .univ z x ≤ 0

structure Ready (H : G.Height n L R) : Prop where
  pos (i) : 0 < n i
  laws : H.Laws
  dense (A) :
    letI := Ranked.metricSpace (Lamp (G A))
    Dense {a : Lamp (G A) | H.d a.val ≠ ⊥}
  restrict {A} (z : Ref L A) :
    ∃ D : Degree (Lamp (G A)), ∀ a, D a = H.adj .univ z a.val
  grid : H.Grid
  variation (i) : Variation (R i)

namespace Ready

variable {H : G.Height n L R} (h : Ready H) {A B : Row C}

include h in
theorem adj_zero (x : G A) : H.adj .univ (0 : Ref L A) x = H.d x := by
  simp [LMS.Height.adj, fun i => (h.variation i).zero x]

omit [∀ A, LampOK (G A)] in
theorem adjTop_zero (A) :
    H.adjTop .univ (0 : Ref L A) = H.top A := by
  simp [LMS.Height.adjTop]

omit [∀ A, LampOK (G A)] in
theorem adj_ne_bot_iff (z : Ref L A) (x : G A) :
    H.adj .univ z x ≠ ⊥ ↔ H.d x ≠ ⊥ := by
  rw [LMS.Height.adj, EReal.add_ne_bot_iff, and_iff_left (EReal.coe_ne_bot _)]

def cost (n : I → ℝ) (z w : Ref L A) : ℝ := ∑ i, n i * z.width w i

def charge (n : I → ℝ) (R : ∀ i, G.Solar (L i)) (z : Ref L A) (x : G A) : ℝ :=
  ∑ i, n i * (R i).J x (z i)

include h in
theorem charge_diff (y : Ref L A) (z w : Ref L B) (a b : Lamp (G (A * B))) :
    (charge n R (y.mul w) a.val - charge n R (y.mul z) a.val) -
      (charge n R (y.mul w) b.val - charge n R (y.mul z) b.val) ≤ cost n z w * rdist a b := by
  unfold charge cost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, ← mul_sub, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.variation i).lip
    ((y.mul z).bound i) ((y.mul w).bound i) (z.width_mul_spec w i y) a b) (h.pos i).le

omit [∀ A, LampOK (G A)] in
theorem coe_base_charge (z : Ref L A) {x : G A} (hx : H.d x ≠ ⊥) :
    ↑((H.d x).toReal + charge n R z x) = H.adj .univ z x := by
  rw [EReal.coe_add, EReal.coe_toReal (H.ne_top x) hx]; rfl

end Ready
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
