import OAI.Geometry.ExoticSphere.Disk.MatchingRealization
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.BlockMatrices
import OAI.Geometry.Skein.SignedDisk.WebSector.Realization

/-!
Planar strands, bands and turns realize the local boundary color constraints.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open ExoticSphere.Disk.Matching
open WebSector WebSector.Realization
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram

structure LocalColoring (m n k : ℕ) (p : SmoothingType)
    (u : ExoticSphere.Disk.Matching.Coloring Empty) :
    Prop where
  width : u.Width m n
  thin : u.InjectiveBoundary
  fits (s) : Fits k p (u.west s) (u.east s)
  realizes_colors : ∀ {x y}, x.length = m → y.length = n → Fits k p x y →
    ∃ s, u.west s = x ∧ u.east s = y

variable {m n k : ℕ} {p : SmoothingType} {u v : ExoticSphere.Disk.Matching.Coloring Empty}

namespace LocalColoring

lemma pull (g : LocalColoring m n k p u) (h : LocalColoring m n k p v) (s) :
    ∃ t, v.west t = u.west s ∧ v.east t = u.east s :=
  h.realizes_colors (g.width.1 s) (g.width.2 s) (g.fits s)

lemma similar (g : LocalColoring m n k p u) (h : LocalColoring m n k p v) : u.Similar v := by
  choose f w e using g.pull h
  choose b w' e' using h.pull g
  refine ⟨⟨⟨f, b, ?_, ?_⟩, w, e, fun i => i.elim⟩⟩
  · intro s; exact g.thin (by rw [w', w]) (by rw [e', e])
  · intro t; exact h.thin (by rw [w, w']) (by rw [e, e'])

private lemma bag {x : List Bool} (h : x.length = m) :
    ∃ f : Orientations m, x = List.ofFn f := by
  subst m
  exact ⟨x.get, (List.ofFn_get x).symm⟩

lemma through (m k : ℕ) : LocalColoring m m k .straight (.through m) where
  width := Coloring.width_through m
  thin := Coloring.injectiveBoundary_through m
  fits _ := rfl
  realizes_colors := by
    rintro x _ h _ (rfl : x = _)
    obtain ⟨f, rfl⟩ := bag h
    exact ⟨f, rfl, rfl⟩

lemma capCup_localColoring : LocalColoring 2 2 0 .bent Coloring.capCup.erase where
  width := Coloring.capCup_width
  thin := Coloring.capCup_injectiveBoundary
  fits _ := ⟨⟨le_rfl, rfl⟩, ⟨le_rfl, rfl⟩, rfl⟩
  realizes_colors := by
    intro x y l r h
    obtain ⟨a, a', rfl⟩ := List.length_eq_two.mp l
    obtain ⟨b, b', rfl⟩ := List.length_eq_two.mp r
    simp [Fits, Dyad, removePair] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(a, b), rfl, rfl⟩

lemma threeStrandTurn (v : Bool) :
    LocalColoring 3 3 v.toNat .bent (Coloring.capCupThrough v v).erase where
  width := Coloring.capCupThrough_width v v
  thin := Coloring.capCupThrough_injectiveBoundary v v
  fits _ := by
    cases v
    · exact ⟨⟨show 2 ≤ 3 by decide, rfl⟩, ⟨show 2 ≤ 3 by decide, rfl⟩, rfl⟩
    · exact ⟨⟨le_rfl, rfl⟩, ⟨le_rfl, rfl⟩, rfl⟩
  realizes_colors := by
    intro x y l r h
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp l
    obtain ⟨d, e, f, rfl⟩ := List.length_eq_three.mp r
    cases v <;> simp [Fits, Dyad, removePair] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · exact ⟨((a, d), c), rfl, rfl⟩
    · exact ⟨((b, e), a), rfl, rfl⟩

end LocalColoring

variable {a b : BoundaryDegree} {w : Web a b}

lemma HasSmoothingType.localColoring (h : HasSmoothingType k p w.diagram) :
    LocalColoring a.size b.size k p (unmarkedData w) where
  width := Realization.width w _
  thin := (Realization.circleFree w _).mpr h.thin
  fits := h.fits
  realizes_colors := by
    intro x y l r f
    obtain ⟨_, rfl⟩ := LocalColoring.bag l
    obtain ⟨_, rfl⟩ := LocalColoring.bag r
    obtain ⟨⟨s, rfl, rfl⟩⟩ := counts_pos_iff.mp ((h.support ..).mpr f)
    exact ⟨s, rfl, rfl⟩

namespace HasSmoothingType

lemma size (h : HasSmoothingType k .straight w.diagram) : a.size = b.size := by
  obtain ⟨s⟩ : Nonempty (unmarkedData w).color := (tl w _).nonempty
  rw [← h.localColoring.width.1 s, ← h.localColoring.width.2 s]
  exact congrArg List.length (h.fits s)

lemma silhouette_through (h : HasSmoothingType k .straight w.diagram) :
    (unmarkedData w).Similar (.through a.size) :=
  h.localColoring.similar (by rw [← h.size]; exact .through ..)

lemma silhouette_band (h : HasSmoothingType k .straight w.diagram) (l : a.size = 2) :
    (unmarkedData w).Similar .band :=
  h.silhouette_through.trans (by rw [l]; exact Coloring.band_through.symm)

lemma silhouette_bent (h : HasSmoothingType k .bent w.diagram)
    (l : a.size = m) (r : b.size = m) (t : LocalColoring m m k .bent u) :
    (unmarkedData w).Similar u :=
  h.localColoring.similar (by rwa [l, r])

end HasSmoothingType

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
