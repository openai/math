module

public import OAI.NumberTheory.Langlands.Permit
public import OAI.NumberTheory.Langlands.BlochKato.AxisFresh

/-!
# Symmetry of grants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {ℓ : Nat.Primes} {Y Z : ALab finiteKit}

lemma stencil_reflects : (C.stencil k).Reflects where
  inv g := map_inv (C.label k) g
  same {a b} := by
    change C.pigment k a⁻¹ = C.pigment k b⁻¹ → C.pigment k a = C.pigment k b
    simp

lemma Pulse.Eligible.reflect {p : Pulse (C.G k) (C.A k) Y Z}
    {d : C.Encoder ℓ} {i T} (h : p.Eligible d i T) :
    p.reflect.Eligible d (!i) T where
  slot := h.slot.check stencil_reflects
  thickness := h.thickness.check
  realizes := by cases i <;> simpa using h.realizes
  free := h.free

namespace Engine

variable {B : Surface (C.G k)} {E : Engine B} {D : ℕ → C.Encoder ℓ} {r : ℕ → ℝ}

lemma Grants.flip (hb : B.score.Sound) {L q} (h : E.Grants D r L Y q) :
    E.flip.Grants D r L Y (E.remote.flipRefs q) where
  positive i := h.positive (!i)
  caps i := h.caps (!i)
  shell i := h.shell (!i)
  lon i := h.lon (!i)
  bill i := h.bill (!i)
  priceMask hp := by
    erw [flip_face _ hb, flip_priceMask _ stencil_reflects, Remote.unflip_slice,
      Remote.unflipRefs_flipRefs]
    exact h.priceMask hp.reflect

lemma Permit.flip (hb : B.score.Sound) (h : E.Permit D r) : E.flip.Permit D r where
  toYieldLaw := h.toYieldLaw.flip hb stencil_reflects
  radius_pos := h.radius_pos
  grants hk _ hL _ hY := by
    obtain ⟨q,hq⟩ := h.grants hk hL hY
    exact ⟨_,hq.flip hb⟩

end Engine
end OAI.NumberTheory.Langlands.BlochKato
