module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassActive

/-!
# Increment compatibility with changes of units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Glass

open Multiplicative
variable (g : Glass) {F K : GField}

theorem read_refine (h : F ≤ K) (f) :
    g.read (refineSlot h f) = refineSlot h (g.read f) := by
  ext ⟨t,k⟩
  obtain ⟨u,htu⟩ : ∃ r, t = ofAdd r := ⟨_,rfl⟩
  rw [htu, read_apply]
  exact (read_apply g f u (GField.res h k)).symm

def box {L} (B : Box L) : Box L :=
  ⟨B.band.shift g.shift, g.a * B.age, mul_pos g.age_pos B.pos⟩

theorem read_box {L} (B : Box L) :
    g.read (B.profile (G := F.G)) = (g.box B).profile :=
  g.read_bar _ _ .univ _

theorem increment {R : Arith} {x : Hub R} {A S r w}
    (h : x.Works A S r (g.a*w))
    {p} {B : Box 0.54} {t a b}
    (h₁ : B.age * logPrime p < t) (h₂ : t ≤ w)
    (h₃ : a ≤ b) (h₄ : b-a ≤ (t - B.age * logPrime p) * B.band.lower) :
    A.P.sp p (g.d*a) (g.d*b) x.X (x.slot ⊥ (g.read B.profile)) ≤
      A.P.sp p (g.d*a) (g.d*b) x.X (x.L (Finsupp.single p (g.a*t))) := by
  rw [read_box]
  have ha : (g.box B).age = g.a * B.age := rfl
  apply h.increment
  · rw [ha,mul_assoc]
    exact mul_lt_mul_of_pos_left h₁ g.age_pos
  · exact mul_le_mul_of_nonneg_left h₂ g.age_pos.le
  · exact mul_le_mul_of_nonneg_left h₃ g.depth_pos.le
  · have hl : g.a * (g.box B).band.lower = g.d * B.band.lower := g.exp_shift _
    rw [← mul_sub,ha,mul_assoc _ B.age,← mul_sub,mul_right_comm,hl]
    exact (mul_le_mul_of_nonneg_left h₄ g.depth_pos.le).trans_eq (by ring)

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
