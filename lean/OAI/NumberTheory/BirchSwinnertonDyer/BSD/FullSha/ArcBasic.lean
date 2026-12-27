module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ShiftDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic

/-!
# Arc relation

Part of our formal proof of finiteness of Sha. Sufficient local relation
between two generic flags targeting depth-sensitive ramification savings.
In the comparison of two branch transfers, the increase in local gain
is bounded using the d₁ distance between the transported flags after
boxing each with the same auxiliary score. When that score satisfies
`Climbs`, `Arc.quick` removes the term proportional to the test depth
divided by the reference scale `κ`.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.P2.SimpleScore

namespace BSD.FullSha

variable {k : Knob} {A : Arith.{u}}

namespace Stage
variable (s : Stage k)

def arcErr : ℝ := s.P ^ (-10 * (k.u : ℝ))
def arcRate : ℝ := s.P ^ (-k.a)

theorem arcErr_pos : 0 < s.arcErr := Real.rpow_pos_of_pos s.P_pos _
theorem arcRate_pos : 0 < s.arcRate := Real.rpow_pos_of_pos s.P_pos _

end Stage

/-- A slope/growth condition on an auxiliary score: moving down by a depth
increases the score at a given rate, up to small additive loss (e.g. discretization).
This condition lets one avoid entirely the scale-ratio term of an arc bound. -/
def Climbs (s : Stage k) (v : Shift A) (κ D : ℝ) {C : A.C}
    (x : SimpleScore (Subobject C)) : Prop :=
  ∀ t ∈ Set.Ico 0 D, ∀ l,
    (v t).onSub (x.level l) ≤ x.level (l + s.arcRate * t / (8 * κ) - s.arcErr)

/-- The two flags are close at all depths up to twice the reference scale `κ`.
Tested after mixing in an arbitrary auxiliary flag supported at the test depth;
a ratio-of-depths term can be removed if that flag climbs. -/
structure Arc (s : Stage k) (v : Shift A) (κ : ℝ) {R : A.C} [Bundle R]
    (f g : SimpleScore (Cut R)) : Prop where
  /-- Bound with a depth-ratio term. -/
  rough (hf : f.Rational) (hg : g.Rational)
    {D : ℝ} (hD : 0 < D) (hd : D ≤ 2 * κ)
    {C : A.C} [Torsion C] (hk : (v D).Kills C) (x : SimpleScore (Subobject C)) :
    (x.box f hf).d₁ (x.box g hg) ≤ deg C * (20 * s.arcErr + s.arcRate * D / κ)
  /-- Ratio-free bound, when the auxiliary score climbs. -/
  quick (hf : f.Rational) (hg : g.Rational)
    {D : ℝ} (hD : 0 < D) (hd : D ≤ 2 * κ)
    {C : A.C} [Torsion C] (hk : (v D).Kills C) (x : SimpleScore (Subobject C))
    (hx : Climbs s v κ D x) :
    (x.box f hf).d₁ (x.box g hg) ≤ deg C * (20 * s.arcErr)

namespace Arc

variable {s : Stage k} {v : Shift A} {κ : ℝ}
variable {R : A.C} [Bundle R] {f g : SimpleScore (Cut R)}

@[symm]
theorem symm (h : Arc s v κ f g) : Arc s v κ g f where
  rough hg hf _ hD hd _ _ hk x := by
    rw [d₁_comm]
    exact h.rough hf hg hD hd hk x
  quick hg hf _ hD hd _ _ hk x hx := by
    rw [d₁_comm]
    exact h.quick hf hg hD hd hk x hx

@[refl]
theorem refl (s : Stage k) (v : Shift A) (κ : ℝ) (f : SimpleScore (Cut R)) :
    Arc s v κ f f where
  rough _ _ _ hD hd _ _ _ _ := by
    rw [d₁_self]
    have hk : 0 < κ := by linarith
    exact mul_nonneg (Torsion.deg_nonneg inferInstance) <| add_nonneg
      (mul_nonneg (by norm_num) s.arcErr_pos.le)
      (div_nonneg (mul_nonneg s.arcRate_pos.le hD.le) hk.le)
  quick _ _ _ _ _ _ _ _ _ _ := by
    rw [d₁_self]
    exact mul_nonneg (Torsion.deg_nonneg inferInstance)
      (mul_nonneg (by norm_num) s.arcErr_pos.le)

theorem move (h : Arc s v κ f g) {R' : A.C} [Bundle R'] (e : R ≅ R') :
    Arc s v κ (e ▶ₐ f) (e ▶ₐ g) := by
  constructor
  · intro hf hg D hD hd C _ hk x
    have hf' : f.Rational := by simpa using hf.slideIso e.symm
    have hg' : g.Rational := by simpa using hg.slideIso e.symm
    have b := h.rough hf' hg' hD hd hk x
    rw [← d₁_move_torsion _ _ (Iso.refl C ⊗ᵢ e), move_box, move_box, move_refl] at b
    exact b
  · intro hf hg D hD hd C _ hk x hx
    have hf' : f.Rational := by simpa using hf.slideIso e.symm
    have hg' : g.Rational := by simpa using hg.slideIso e.symm
    have b := h.quick hf' hg' hD hd hk x hx
    rw [← d₁_move_torsion _ _ (Iso.refl C ⊗ᵢ e), move_box, move_box, move_refl] at b
    exact b

end Arc
end BSD.FullSha

end OAI.NumberTheory.BirchSwinnertonDyer
