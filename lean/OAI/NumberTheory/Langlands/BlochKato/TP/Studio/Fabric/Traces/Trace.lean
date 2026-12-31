module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Tracing pair and forest guards

The guard-transfer relation satisfied by one-axis surgery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]

namespace Fabric

/-- What guard and regularity data the consumer can transport. -/
structure Traces (F G : Fabric R (Paint K)) : Prop where
  monic {a b} : 0 ≤ a → F.Monic {a} b → G.Monic {a} b
  crt {a b} : F.CRT a b → G.CRT a b
  forest {L g} : Forest (shortRoad K) L → F.Guard L g → G.Guard L g
  split {i j : ℕ} {e : Seam K} :
    i ≠ j → 0 ≤ e → HasCompactSupport e →
    ∀ {b}, F.Monic {seam i j e} b →
    ∀ {k a}, F.Guard {seam i j e, b} (mark k a) →
    ∀ {g}, F.Guard {seam i j e, b} g → G.Guard {seam i j e, b} g

namespace Traces

variable {F G H : Fabric R (Paint K)}

theorem refl (F : Fabric R (Paint K)) : F.Traces F where
  monic _ h := h
  crt h := h
  forest _ h := h
  split _ _ _ _ _ _ _ _ _ h := h

theorem trans (h : F.Traces G) (k : G.Traces H) : F.Traces H where
  monic ha p := k.monic ha (h.monic ha p)
  crt p := k.crt (h.crt p)
  forest f g := k.forest f (h.forest f g)
  split n a c _ m _ _ p _ q :=
    k.split n a c (h.monic (seam_nonneg a) m)
      (h.split n a c m p p) (h.split n a c m p q)

variable {i j k : ℕ} {e : Seam K} {g : Paint K}

theorem seam_mark (h : F.Traces G) (ne : i ≠ j) (he : 0 ≤ e)
    (hc : HasCompactSupport e) {a : Pole K} (ha : 0 ≤ a)
    (hg : F.Guard {seam i j e, mark k a} g) :
    G.Guard {seam i j e, mark k a} g := by
  apply h.forest _ hg
  rw [Set.pair_comm]
  exact (LoomTree.edge ne he hc (Seam.compact_flip hc)).forest_insert_mark k ha

theorem mark_seam (h : F.Traces G) (ne : i ≠ j) (he : 0 ≤ e)
    (hc : HasCompactSupport e) {a : Pole K} (ha : 0 ≤ a)
    (hg : F.Guard {mark k a, seam i j e} g) :
    G.Guard {mark k a, seam i j e} g := by
  rw [Set.pair_comm] at hg ⊢
  exact h.seam_mark ne he hc ha hg

theorem marks (h : F.Traces G) (ne : i ≠ j) {a b : Pole K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : F.Guard {mark i a, mark j b} g) :
    G.Guard {mark i a, mark j b} g := by
  apply h.forest _ hg
  exact ⟨.cons (.tag i a) (.cons (.tag j b) .nil), by simp [*]⟩

theorem triangle (h : F.Traces G) (ne : i ≠ j) (ne' : i ≠ k) (ne'' : j ≠ k)
    (he : 0 ≤ e) (hc : HasCompactSupport e)
    {f : Seam K} (hf : 0 ≤ f) (hd : HasCompactSupport f)
    (hg : F.Guard {seam i j e, seam i k f} g) :
    G.Guard {seam i j e, seam i k f} g := by
  apply h.forest _ hg
  refine ⟨.cons (.edge j i (turn e)) (.cons (.edge i k f) .nil), ?_, by simp [seam_turn]⟩
  exact ⟨⟨ne.symm, turn_nonneg.mpr he, Seam.compact_flip hc⟩, by simp [ne.symm, ne''],
    ⟨ne', hf, hd⟩, by simp, trivial⟩

theorem split_mark (h : F.Traces G) (ne : i ≠ j) (he : 0 ≤ e)
    (hc : HasCompactSupport e) {b} (hm : F.Monic {seam i j e} b)
    {a} (hg : F.Guard {seam i j e, b} (mark k a)) :
    G.Guard {seam i j e, b} (mark k a) :=
  h.split ne he hc hm hg hg

end Traces

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
