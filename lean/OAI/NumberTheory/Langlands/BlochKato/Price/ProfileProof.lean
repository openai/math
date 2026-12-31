module

public import OAI.NumberTheory.Langlands.BlochKato.Price.General
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import OAI.NumberTheory.Langlands.BlochKato.Price.PullWidth

/-!
# Comparable occurring profiles agree on ordinary prices

Auxiliary result for the phase theorem. This is the automatic agreement
that lets us talk simply about upward conditions, even when they're
assumed upward just at fixed ordinary prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

section

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {φ ψ : Profile k I}

omit [IsUltrametricDist k] in
private lemma push_plain_ne {J : Type} {x : Plain k I} (hx : x ≠ 0) (f : I → J) :
    x.push f ≠ 0 := by
  suffices (x.push f).support.Nonempty by simpa using this
  rw [← Plain.pencil_support, Plain.pencil_push, Pencil.support_push]
  simpa using hx

omit [IsUltrametricDist k] in
private lemma spot_inverse_push {J : Type} {x : Plain k I} (hx : x ≠ 0) (f : I → J) :
    (Plain.spot.versus x hx).push f = Plain.spot.versus (x.push f) (push_plain_ne hx f) := by
  simp [Test.push, Plain.versus, ← Plain.pencil_push]

private lemma exact_prices (p : φ.Occurs s) {x : Plain k I} (hx : x.On s) :
    (x = 0 → φ x.test = 0) ∧ ∀ ne : x ≠ 0,
      0 < φ x.test ∧ φ (Plain.spot.versus x ne) = (φ x.test)⁻¹ := by
  obtain ⟨J, t, C, f, hf, rfl⟩ := p
  have h : (x.push f).On t :=
    Plain.push_on.mpr fun m hm => (hx m hm).mono hf
  rw [Profile.cut_of hx.test, Profile.pull, Plain.push_test, C.profile_plain h]
  constructor
  · rintro rfl
    simp [Plain.push, Room.h_zero]
  intro ne
  refine ⟨C.plain_pos h (push_plain_ne ne f), ?_⟩
  rw [Profile.cut_of (Plain.on_spot.versus hx ne), Profile.pull, spot_inverse_push,
    C.profile_inverse h]

/-- Comparable occurring profiles agree on all ordinary prices. -/
theorem Profile.Occurs.ordinary (p : φ.Occurs s) (q : ψ.Occurs s) (le : φ ≤ ψ)
    {x : Plain k I} (hx : x.On s) :
    φ x.test = ψ x.test := by
  obtain h := exact_prices p hx
  obtain g := exact_prices q hx
  by_cases ne : x = 0
  · rw [h.1 ne, g.1 ne]
  obtain ⟨a, b⟩ := h.2 ne
  obtain ⟨c, d⟩ := g.2 ne
  apply le_antisymm (le _)
  rw [← inv_le_inv₀ a c, ← b, ← d]
  exact le _

end

theorem profileAPI : ProfileAPI where
  ordinary := Profile.Occurs.ordinary
  hom F := F.pass.dominates
  attains F _ _ hu h eq := by
    obtain ⟨z, hz, hQ, hP⟩ := h
    exact ⟨fun i => F.map (z i), fun i => F.toHom.lives (hz i),
      (F.eval_price hu.2 z).trans hQ, (F.eval_price hu.1 z).trans (hP.trans eq)⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
