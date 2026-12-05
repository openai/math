module

public import OAI.DifferentialTopology.Handles.SphericalCollars

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X Y : Type}
 [TopologicalSpace M] [CompactSpace M] [T2Space M]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

variable {I : Type} {p q : ℕ}

def upperCapEmbedding (v : capMaps q) (z : I × handleBlock (euclidean p) (euclidean q)) :
    uniformAttachingRegions I (q+1) p := ⟨z.1, v z.2.2, z.2.1⟩
def lowerCapEmbedding (v : capMaps p) (z : I × handleBlock (euclidean p) (euclidean q)) :
    uniformAttachingRegions I (p+1) q := ⟨z.1, v z.2.1, z.2.2⟩

/-- Exact configuration of the attaching regions in the middle.
 'lower' i.e. q+1 surgery from middle to bottom; 'upper' p+1
 surgery from middle to top. -/
def MatchesModel (f : uniformAttachingRegions I (q+1) p → M)
    (g : uniformAttachingRegions I (p+1) q → M)
    (u : capMaps p) (v : capMaps q) :=
  ∀ (i j : I) (x : unitEuclideanSphere (p+1)) (y : unitEuclideanSphere (q+1)) (z : unitEuclideanDisk p) (w : unitEuclideanDisk q),
    f ⟨i, y, z⟩ = g ⟨j, x, w⟩ ↔ i = j ∧ x = u z ∧ y = v w

variable {f : uniformAttachingRegions I (q+1) p → M} {g : uniformAttachingRegions I (p+1) q → M}
 {u : capMaps p} {v : capMaps q} {eu : cylinderHomeomorphisms p} {ev : cylinderHomeomorphisms q}

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
lemma MatchesModel.overlap_condition (h : MatchesModel f g u v) : HasExactIntersection
    (upperCapEmbedding v) (lowerCapEmbedding u) f g := by
  rintro ⟨i, y, z⟩ ⟨j, x, w⟩
  rw [h]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨(i, z, w), rfl, rfl⟩
  rintro ⟨⟨k, r, s⟩, d, e⟩
  have e' := congr_arg (fun z => (z.2 : attachingRegion (euclidean (p+1)) (euclidean q))) e
  have d' := congr_arg (fun z => (z.2 : attachingRegion (euclidean (q+1)) (euclidean p))) d
  obtain ⟨e1, e2⟩ := Prod.mk.inj e'
  obtain ⟨d1, d2⟩ := Prod.mk.inj d'
  dsimp [upperCapEmbedding, lowerCapEmbedding] at *
  subst_vars
  exact ⟨(congr_arg Sigma.fst d).symm.trans (congr_arg Sigma.fst e), rfl, rfl⟩

variable [Finite I]
 {fx : uniformAttachingRegions I p (q+1) → X} {gy : uniformAttachingRegions I q (p+1) → Y}
 {i : M → X → Prop} {j : M → Y → Prop}
 {r : Trace M X} {s : Trace M Y}

def IdentifiesRelations (i : M → X → Prop) (j : M → Y → Prop) (d : X ≃ₜ Y) :=
  ∀ z x y, i z x → j z y → d x = y

omit [T2Space M] in
lemma MatchesModel.trace (h : MatchesModel f g u v)
    (fit : CompatibleCollar 0 u eu) (feet : CompatibleCollar 1 v ev)
    (a : IsSurgeryTrace f fx (attachingFaces _ _) (beltFaces _ _) i r)
    (b : IsSurgeryTrace g gy (attachingFaces _ _) (beltFaces _ _) j s) :
    (∃ d, IdentifiesRelations i j d ∧ (r.reverse •• s).withCylinder = (homeomorphTrace d).withCylinder) ∧
    ∀ [Unique I], ∀ d, IdentifiesRelations i j d → (r.reverse •• s).withCylinder = (homeomorphTrace d).withCylinder := by
  obtain ⟨A, m, x, t, ax, bx, jx, rfl⟩ := a
  obtain ⟨B, o, y, w, ay, by', jy, rfl⟩ := b
  obtain ⟨W, s, r, k⟩ := exists_compactPushout ax.leftInjection ay.leftInjection
  have M (d : X ≃ₜ Y) :
      IdentifiesRelations i j d ↔ IdentifiesOverBase (s ∘ x) (r ∘ y) d := by
    constructor
    · intro e a b p
      obtain ⟨z, u, v⟩ := (k.intersection _ _).mp p
      exact e z _ _ ((jx z _).mp u) ((jy z _).mp v)
    · intro e z a b u v
      exact e a b ((k.intersection _ _).mpr ⟨z, (jx z _).mpr u, (jy z _).mpr v⟩)
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨p₁, e₁⟩ := exists_lower_homeomorph (I := I) (p := p) ev
  obtain ⟨p₂, e₂⟩ := exists_upper_homeomorph (I := I) (q := q) eu
  let f₁ := prodMapRight I (cylinderSlice (handleBlock (euclidean p) (euclidean q)) 1)
  let f₂ := prodMapRight I (cylinderSlice (handleBlock (euclidean p) (euclidean q)) 0)
  have e : GluedEmbeddings f₁ f₂ (s ∘ t ∘ lowerCollarMap ev) (r ∘ w ∘ upperCollarMap eu) := by
    have z := ax.toGluedEmbeddings.panel ay.toGluedEmbeddings k h.overlap_condition
      (k := p₁ ∘ f₁) (e := p₂ ∘ f₂)
      (by simp [f₁, prodMapRight, e₁, lowerCollarMap, feet.face]; intros; rfl)
      (by simp [f₂, prodMapRight, e₂, upperCollarMap, fit.face]; intros; rfl)
    rw [← e₁,← e₂]
    exact z.iso p₁ p₂ (Equiv.refl _) (a' := f₁) (b' := f₂)
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_, _, _, l, hx, hy⟩ := exists_common_surgery_site (lowerCover_of_collar feet bx ax)
    (upperCover_of_pushout fit by' ay) k e
  rw [reverse_trace, compose_via_pushout k]
  constructor
  · obtain ⟨d, o, j⟩ := hasCompatibleHomeomorphism_trace l hx hy
    exact ⟨d, (M d).mpr o, j⟩
  · intro _ d h
    exact trace_eq_of_identifiesOverBase l hx hy ((M d).mp h)

end DifferentialTopology.Handles

end

end

end OAI
