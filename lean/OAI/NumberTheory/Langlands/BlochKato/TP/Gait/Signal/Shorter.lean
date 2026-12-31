module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.BlipOps

/-!
# Signal reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal

open scoped Echo.High

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J] {D : Cadre K}
  {s : Signal K} {r : Echo.Radar K J} {dye : D.Pigment}
  {m m' : ℕ} [NeZero m] [NeZero m'] {t t' : ℝ} {i : J}
  {z : J → (D.tower s.a).Full} {w : J → (D.tower s.b).Full}
  {ε : D.X (.pair m) s.v}

lemma act (h : s.hum r m i z w ε) (g : D.E.M) :
    s.hum r m i (g • z) (g • w) (g • ε) := by
  unfold hum
  simp_rw [Pi.smul_apply,D.E.equivar_linearMap _ g]
  exact Echo.Blip.act h g

lemma stable (h : D.E.Stable (dye.onBox m s.v t)) :
    D.E.Stable {p : (J → (D.tower s.a).Full) × (J → (D.tower s.b).Full) |
       s.beam r dye m t p.1 p.2} := by
  intro g p hp i
  obtain ⟨e, he, b⟩ := hp i
  exact ⟨_, h g he, act b g⟩

lemma reduce (h : s.hum r m i z w ε) (p : m' ∣ m) :
    s.hum r m' i z w ((D.tower s.v).red p ε) := by
  unfold hum
  simp_rw [← (D.tower s.a).red_proj p, ← (D.tower s.b).red_proj p]
  exact Echo.Blip.map (V := .pair m') h (bellPair p)

lemma shorter (h : s.beam r dye m t z w) (p : m' ∣ m)
    (low : Set.MapsTo ((D.tower s.v).red p) (dye.onBox m s.v t) (dye.onBox m' s.v t')) :
    s.beam r dye m' t' z w := by
  intro i
  obtain ⟨ε, he, b⟩ := h i
  exact ⟨_,low he,reduce b p⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal
