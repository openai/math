module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Teich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.TSec.Pitch


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Real

variable {I K : Type} {pens : K → Pencil}

namespace Bend
variable [Finite K] (J : Bend) (u v : TSec pens)

def fee (r : ℚ) (h : ℝ) := (r : ℝ) * (h + J.gap * max u.height v.height)

def flat (r : ℚ) : Box (Option K) :=
  charge (J.fee u v r (log 2)) (u.widths (r * J.gap))

def sharp (r : ℚ) : Box (Option K) :=
  charge (J.fee u v r J.h₂) (u.widths (r * J.gap))

lemma fee_nonneg {r h} (hr : 0 ≤ r) (hh : 0 ≤ h) : 0 ≤ J.fee u v r h := by
  have := u.height_nonneg
  have := J.gap_pos
  unfold fee; positivity

end Bend

open MvPolynomial
variable [Fintype K]

def Melodic (P : Presentation (Coord I K)) (p : I → TSec pens → ℚ → P.Letter) : Prop :=
  ∀ (i) {σ u v : TSec pens}, σ.s = u.s + v.s → ∀ {r : ℚ}, 0 < r →
    ∀ {n} {S : Fin n → Bend}, Interiors S →
    ∃ R : Fin n → P.Letter,
      P.Relates (axis i) (X (p i σ r))
        (∑ j, X (p i u (r * (S j).a)) * X (p i v (r * (S j).b)) * X (R j)) ∧
      ∀ j, P.shift (R j) = onAxis i ((S j).sharp u v r)

def Teich.Harmonic {P : Presentation (Coord I K)} (t : Teich P pens) : Prop :=
  t.height = TSec.height ∧ Melodic P t.principal

lemma Melodic.speech {P : Presentation (Coord I K)} {p : I → TSec pens → ℚ → P.Letter}
    (h : Melodic P p) : Speech P p := by
  intro i σ u v he r ε hr hε
  let H := max u.height v.height + 1
  have hH : 0 < H := by have := u.height_nonneg; unfold H; positivity
  obtain ⟨n,S,hS,tiny⟩ := tiny_interiors (lt_min
    (div_pos (sub_pos.mpr log_two_small) hH)
    (show 0 < (ε:ℝ)/r by positivity))
  obtain ⟨R,rel,shift⟩ := h i he hr hS
  refine ⟨n,_,_,R,rel,fun j => ?_⟩
  rw [show r - r * (S j).a - r * (S j).b = r * (S j).gap by unfold Bend.gap; ring]
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (tiny j)
  refine ⟨mul_nonneg hr.le (S j).a_nonneg, mul_nonneg hr.le (S j).b_nonneg,
    mul_nonneg hr.le (S j).gap_pos.le, ?_, ?_⟩
  · rw [mul_comm]
    exact_mod_cast (le_div_iff₀ (by positivity)).mp h₂
  rw [shift]
  have e := TSec.width_eq_iff.mpr (TSec.weight_eq_add he).1
  rw [show σ.widths = u.widths by funext x k; simp [TSec.widths,e]]
  refine onAxis_mono (charge_mono ?_ le_rfl)
  unfold Bend.fee
  apply mul_le_of_le_one_right (by positivity)
  have := (le_div_iff₀ hH).mp h₁
  have hg : (0:ℝ) < (S j).gap := by exact_mod_cast (S j).gap_pos
  unfold H at this
  linarith [(S j).h₂_le]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
