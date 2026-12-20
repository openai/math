module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber

/-! # Two boundary maps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx.ShortExact

variable {A : Cx} {B : Cx} {C : Cx}
variable {A' : Cx} {B' : Cx} {C' : Cx}
variable {f : A ⟶ₖ B} {g : B ⟶ₖ C} {f' : A' ⟶ₖ B'} {g' : B' ⟶ₖ C'}
variable {u : A ⟶ₖ A'} {v : B ⟶ₖ B'} {w : C ⟶ₖ C'}

open shift

/-- Boundaries for a fiber and a short exact sequence anticommute. -/
lemma δ_fiber_δ
    {hf : v.comp f = f'.comp u} {hg : w.comp g = g'.comp v}
    (s : ShortExact (fiber.map f f' hf) (fiber.map g g' hg))
    (s' : ShortExact f' g')
    {i j k : ℤ} (hij : i+1=j) (hjk : j+1=k) (x : C'.H i) :
    s.δ hjk (fiber.δ w hij x) = -(fiber.δ u hjk (s'.δ hij x)) := by
  have ht : j + (-1) = i := by omega
  have ht' : k + (-1) = j := by omega
  obtain ⟨x,rfl⟩ := (HEquiv C' ht).surjective x
  have h := s'.HEquiv_δ hjk ht ht' x
  rw [show sign (-1) = -1 by simp, neg_one_smul] at h
  rw [← map_neg, ← h, fiber.δ_HEquiv, fiber.δ_HEquiv, map_neg,
    (s'.shift (-1)).naturality s _ _ _ (fiber.map_ι ..) (fiber.map_ι ..)]

end OAI.NumberTheory.Transcendence.Cx.ShortExact
