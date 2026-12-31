module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StarPower
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsPalette
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteMore

/-!
# Gauge paint limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Filter Topology

variable {Leg : Type} {c : ClockData Leg}
variable {I : Type} {U : UFrame I}

def Paints (U : UFrame I) (r : I → Leg → ℝ) (x : Ramp c I)
    (col : Col → c.Color) : Prop :=
  ∀ a ∈ x.shape, Tendsto (fun j => c.shift (-r j) (x.col a j)) U.f (𝓝 (col a))

namespace Paints

variable {r : I → Leg → ℝ} {col : Col → c.Color} {x : Ramp c I}

lemma mono (h : Paints U r x col) {y} (l : Ramp.LE U.f y x) : Paints U r y col :=
  fun _ ha => (h _ (l.sub ha)).congr'
    ((l.col ha).symm.mono fun _ e => congrArg _ e)

variable [Fintype Leg]

lemma star (h : Paints U r x col) {i} (s : x.Stars U i) :
    ∃ s : c.Star, s.face i ⊆ x.shape ∧ StarPower.Has col s i (col (i, s.hub)) := by
  obtain ⟨s, t, l⟩ := s.shift (-r)
  refine ⟨s, l.sub, ⟨fun j => ?_⟩⟩
  have a (j) : Tendsto (fun k => s.color (t k) j) U.f (𝓝 (col (i, s.name j))) := by
    have hj := s.name_mem_face i j
    apply (h _ (l.sub hj)).congr'
    filter_upwards [(l.col hj).symm] with k e
    exact e.trans (s.nameColor_name _ _)
  exact tendsto_nhds_unique (a j)
    ((s.continuous_color j).continuousAt.tendsto.comp (a none))

lemma spans (h : Paints U r x col) {i G} (s : x.Stars U i) (g : x.shape ⊆ G) :
    Function.Surjective ((StarPower.polar col G).comp (x.shape.route G).vec) := by
  obtain ⟨_, l, c⟩ := h.star s
  exact c.spans l g

end Paints

lemma exists_paints {r : I → Leg → ℝ} {x : Ramp c I}
    (h : ∀ a ∈ x.shape, ∃ b,
      Tendsto (fun j => c.shift (-r j) (x.col a j)) U.f (𝓝 b)) :
    ∃ col, Paints U r x col := by
  choose! col p using h
  exact ⟨col, p⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
