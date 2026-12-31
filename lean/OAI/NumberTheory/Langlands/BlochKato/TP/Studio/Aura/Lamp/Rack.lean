module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Choir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force

/-!
# Racking scalar lamps: the marker source and its dimension
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {d J : Type} {A : Aura K} (l : A.Lamp) (C : Choir K d J)

abbrev Rack := ∀ b : C.B, Fin (C.copies b) → l.X

lemma length_rack : A.Z.length (l.Rack C) = C.rank := by
  rw [Point.length_pi]
  simp [Point.length_pi, l.one, Choir.rank]

def cap (ε : ℝ) : ℝ := ε / (C.rank+1)

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] in
lemma cap_pos {ε : ℝ} (h : 0 < ε) : 0 < cap C ε := by unfold cap; positivity

lemma reach {ε : ℝ} (h : 0 < ε)
    {M : Type} [AddCommGroup M] [Module A.Z.R M] (f : l.Rack C →ₗ[A.Z.R] M)
    (indep : ∀ x, f x = 0 → ∀ b k, A.Z.Force (cap C ε) (fun g => g • x b k = 0)) :
    (C.rank : ENNReal) ≤ A.Z.length (LinearMap.range f) + ENNReal.ofReal ε := by
  rw [← length_rack l, ← A.Z.length_range_add_length_ker f]
  gcongr
  apply Point.Force.h_le
  intro x _
  refine ((Point.Force.pi fun b => Point.Force.pi (indep x.val x.property b)).imp ?_).mono ?_
  · intro g hg
    exact Subtype.ext (funext fun b => funext fun k => hg b k)
  · have eq : ∑ b : C.B, ∑ _k : Fin (C.copies b), cap C ε = C.rank * cap C ε := by
      simp [Choir.rank, Finset.sum_mul]
    rw [eq, cap, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp
