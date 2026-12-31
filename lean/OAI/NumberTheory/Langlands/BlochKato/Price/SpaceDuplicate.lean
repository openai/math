module

public import OAI.NumberTheory.Langlands.SpaceAlong
public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.Space.PhaseUses

/-!
# Duplicating labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

/-- Geometry and zero-distance lemmas needed for relabelling. -/
class DuplicateAPI : Prop extends GeoAPI where
  double {k I : Type} [NormedField k] [IsUltrametricDist k]
      (a b : I) :
    ∃ φ : Profile k I, φ.Space {a, b} ∧ φ.dist a b = 0
  zero {k I J : Type} [NormedField k] [IsUltrametricDist k]
      {s : Set I} {t : Set J} {φ : Profile k I}
      (h : φ.Space s) {f g : J → I} (hf : Set.MapsTo f t s)
      (hg : Set.MapsTo g t s) (eq : ∀ j ∈ t, φ.dist (f j) (g j) = 0) :
    (φ.pull f).cut t = (φ.pull g).cut t

namespace Profile.Space

variable {k I J L : Type} [NormedField k] [IsUltrametricDist k]
    {s : Set I} {t : Set J} {u : Set L} {φ : Profile k I}
variable [PhaseAPI] [DuplicateAPI]

private theorem duplicate (h : φ.Space s) {x y : I} (hx : x ∉ s) (hy : y ∈ s) :
    ∃ ψ : Profile k I, ψ.Space (insert x s) ∧ ψ.cut s = φ ∧ ψ.dist x y = 0 := by
  obtain ⟨p, hp, e⟩ := DuplicateAPI.double (k := k) x y
  have i : s ∩ {x, y} = {y} := by
    ext
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have agree : φ.cut (s ∩ {x, y}) = p.cut (s ∩ {x, y}) := by
    rw [i]
    exact (GeoAPI.point (k := k) y).unique
      (h.face (by simp [hy]) (by simp)) (hp.face (by simp) (by simp))
  obtain ⟨ψ, hψ, l, r, _⟩ := h.joint hp (by simp [i]) agree
  rw [show s ∪ {x, y} = insert x s by simp [hy]] at hψ
  exact ⟨ψ, hψ, l, by rwa [← r, Profile.cut_dist ψ (by simp) (by simp)] at e⟩

private theorem step (h : φ.Space s)
    (f : J → I) (u : Set J) {x y} (hx : x ∉ u) (hy : y ∈ u) (e : f x = f y)
    (hu : ((φ.pull f).cut u).Space u) :
    ((φ.pull f).cut (insert x u)).Space (insert x u) := by
  obtain ⟨ψ, hψ, l, d⟩ := hu.duplicate hx hy
  let g (i : J) := if i = x then y else i
  have maps : Set.MapsTo g (insert x u) u := by
    rintro i (rfl | hi)
    · simpa [g] using hy
    · exact if a : i = x then by simp [g, a, hy] else by simpa [g, a]
  have fg : f ∘ g = f := by
    funext i
    by_cases a : i = x <;> simp [g, a, e]
  have eq := DuplicateAPI.zero hψ (Set.mapsTo_id _)
    (maps.mono_right (Set.subset_insert _ _)) (by
      intro i hi
      by_cases a : i = x
      · simp [g, a, d]
      · simpa [g, a] using hψ.geo.dist_self hi)
  rw [pull_id, hψ.cut, ← cut_pull_cut ψ maps, l,
    cut_pull_cut _ maps, h.occurs.comp, fg] at eq
  exact eq ▸ hψ

theorem pull_cut (h : φ.Space s) {f : J → I} (hf : Set.MapsTo f t s) (ne : t.Nonempty) :
    ((φ.pull f).cut t).Space t := by
  have aux (p : Finset J) (hp : Active t p) :
      ((φ.pull f).cut p).Space p := by
    induction p using Finset.strongInductionOn with
    | _ p ih =>
      by_cases inj : Set.InjOn f ↑p
      · have n : (p : Set J).Nonempty := hp.1
        have b := h.face (hf.mono_left hp.2).image_subset (n.image f)
        apply (PhaseAPI.phase_iff n).mp
        rw [← cut_pull_cut φ inj.bijOn_image.mapsTo]
        exact b.isPhase.rename inj.bijOn_image n
      · unfold Set.InjOn at inj
        push Not at inj
        obtain ⟨x, hx, y, hy, e, ne⟩ := inj
        have mem : y ∈ p.erase x := Finset.mem_erase.mpr ⟨Ne.symm ne, hy⟩
        have b := ih (p.erase x) (Finset.erase_ssubset hx)
          ⟨⟨y, mem⟩, fun _ hi => hp.2 (Finset.mem_of_mem_erase hi)⟩
        have c := h.step f (p.erase x) (by simp) mem e b
        rwa [← Finset.coe_insert, Finset.insert_erase hx] at c
  refine ⟨ne, cut_cut_of _ (Set.Subset.refl _), fun hp => ?_⟩
  rw [cut_cut_of _ hp.2]
  exact (aux _ hp).isPhase

end Profile.Space

end OAI.NumberTheory.Langlands.BlochKato.Price
