module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Seal
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Hollow
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Pay
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios

/-!
# Chime, given room occurrence

Room occurrence gives occurrence in a phase space. Any other occurrence
in that phase space can be made compatible with the same scalar price,
by simultaneous realization.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price TwoPositions

variable {X : Type} {p : Tensor.Price X ℚ} {D : Room k (Set.univ : Set X)}

-- The quote on marked arrays persists along homomorphisms.
private def extend (s : Seal p D) {E : Room k (Set.univ : Set X)}
    (f : D.Hom E) : Seal p E where
  m := s.m
  sep := s.sep
  quote_eq F a := by
    rw [← s.quote_eq, ← f.preserves]
    symm
    apply E.charge.bill_eq
    apply Pre.bill_lin (f.note_map_mark (s.m F) (fun _ => Set.subset_univ _))
    intro _ _ _ _ _ e
    simp [e]

variable [PhaseAPI]

-- Specialize PhaseAPI.simultaneous to two rooms.
private lemma simultaneous {φ : Profile k X} (h : φ.Space Set.univ)
    {t : Set X} {H : Room k t} (ne : t.Nonempty)
    (lh : H.profile ≤ φ) (ld : D.profile ≤ φ) :
    ∃ E : Room k (Set.univ : Set X), D.Embeds E ∧ H.Embeds E := by
  let r : Bool → Set X := Bool.rec Set.univ t
  let L : ∀ i, Room k (r i) := Bool.rec D H
  obtain ⟨E, -, emb⟩ := PhaseAPI.simultaneous h L
    (Bool.rec h.nonempty ne) (fun _ => Set.subset_univ _) (Bool.rec ld lh)
  exact ⟨E, emb false, emb true⟩

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C] [TensorMeasured C]

public theorem Seal.compatible (s : Seal p D) (hr : Realization) {x y : X} {w : ℝ}
    (occ : Rank.Occurs (C := arithmetic C) (arithmeticRank C) y x w D.profile) :
    ∃ φ : Profile k X, φ.Space Set.univ ∧
      (∀ P : Finset X, P.Nonempty → φ.width P = p.width .trivial P) ∧
      Rank.Occurs (C := arithmetic C) (arithmeticRank C) y x w φ ∧
      ∀ {u v d}, u ≠ v → 0 < d →
        Rank.Occurs (C := arithmetic C) (arithmeticRank C) v u d φ →
          Peak.Full C p u v d := by
  obtain ⟨G, perf, f, -⟩ := PhaseAPI.perfect D ⟨x, trivial⟩
  have le := f.pass.dominates
  refine ⟨G.profile, perf.space, ?_, ⟨occ.1, occ.2.trans le⟩, ?_⟩
  · intro P ne
    rw [G.profile_width (Set.subset_univ _), f.width (Set.subset_univ _), s.width P ne]
  intro u v d ne pos license
  obtain ⟨H, m, -, prof⟩ := paired C hr (x := output v u) (y := input v u) ne.symm rfl pos
  have le' := prof.le.trans license.2
  obtain ⟨E, ⟨i, -⟩, j, -⟩ := simultaneous perf.space ⟨v, by simp⟩ le' le
  obtain ⟨m'⟩ := m.bigger j
  exact @Marked.full _ _ _ _ _ _ _ _ u v d m' (extend s i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
