module

public import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing
public import OAI.NumberTheory.EffectiveVojta.Patch.Overlap
public import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding

/-! # Affine and graph equation coverage

* `Patch.encodes_of_span`: any defining equations for a patch (relation
  ideal generators in the ordinary sense) can be used directly (any polynomial codes).
* `Patch.exists_encodes`: existence.
* `graphEqs_of_encodes`: likewise for graph equations, using the relation
  ideal on the overlap where the two coordinate systems are concatenated.
  Thus any ordinary defining equations of the graph in those coordinates
  work, by `encodes_of_span`. Only the point-set interpretation of these
  equations is required by `EqPatch.Encodes` and `GraphEqs`.
* `exists_graphEqs`: existence.

Compare the graph/presentation work with a different coding in
`OAI.NumberTheory.Transcendence.MumfordTate.EffAG`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}

namespace Patch

variable (P : Patch π)

/-- Any defining equations (in any polynomial coding) work. -/
lemma encodes_of_span (α : K) (ps : List Poly)
    (h : Ideal.span {f | f ∈ ps.map (Poly.val · α P.n)} = P.ideal) :
    EqPatch.Encodes (P.n, ps) α P := by
  refine ⟨rfl, fun {F} _ _ xs => ?_⟩
  by_cases hl : xs.length = P.n
  swap
  · refine iff_of_false (fun h => hl h.1) ?_
    rintro ⟨x, -, -, rfl⟩
    exact hl (P.length_coord x)
  obtain ⟨v, rfl⟩ : ∃ v : Fin P.n → F, List.ofFn v = xs := by
    rw [← hl]
    exact ⟨_, List.ofFn_get xs⟩
  simp only [coord, List.ofFn_inj, ← ideal_le_ker_iff]
  rw [← h, Ideal.span_le]
  constructor
  · intro hv f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact RingHom.mem_ker.mpr <| (p.eval_ofFn α v).symm.trans (hv.2 _ hp)
  · intro hs
    refine ⟨hl, fun p hp => (p.eval_ofFn α v).trans (RingHom.mem_ker.mp ?_)⟩
    exact hs (List.mem_map_of_mem hp)

/-- We can always present a patch. -/
lemma exists_encodes [NumberField K] {k : Coeff} {α : K} (hα : k.Represents α) :
    ∃ q : EqPatch, q.Encodes α P := by
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance P.ideal
  obtain ⟨ps, hps⟩ := (Poly.val_surjective hα P.n).list_map s.toList
  refine ⟨_, encodes_of_span P α ps ?_⟩
  rw [hps, show {f | f ∈ s.toList} = ↑s by ext; simp]
  exact hs

end Patch

variable {Y : Scheme.{0}} {ρ : Y ⟶ Sp K} [IsSeparated π]
  (P : Patch π) (Q : Patch ρ) (f : Y ⟶ X) (hf : f ≫ π = ρ) {α : K}

/-- Equations for the overlap (e.g., relation ideal generators) work. -/
lemma graphEqs_of_encodes {e : EqPatch} (he : e.Encodes α (P.overlap Q f hf)) :
    GraphEqs P Q f α e.2 := by
  intro F _ _ x hπ hx ys hl
  have hlen : (P.coord x ++ ys).length = e.1 := by
    rw [List.length_append, P.length_coord, hl, he.1]
    rfl
  refine (and_iff_right hlen).symm.trans <| (he.2 _).trans ?_
  constructor
  · rintro ⟨y, hρ, hy, hcoord⟩
    rw [P.overlap_coord] at hcoord
    obtain ⟨hp, hq⟩ := List.append_inj hcoord (by rw [P.length_coord, P.length_coord])
    refine ⟨y, hy.1, P.pt_ext ?_ hx ?_ hp, hq⟩
    · rw [Scheme.pt.support_pt]
      exact hy.2
    · rw [← Scheme.pt.pt_comp, hf, hρ, hπ]
  · rintro ⟨y, hy, rfl, rfl⟩
    rw [Scheme.pt.support_pt] at hx
    exact ⟨y, by rwa [← hf, Scheme.pt.pt_comp], ⟨hy, hx⟩, P.overlap_coord Q f hf y⟩

include hf in
/-- Graph equations always exist. -/
lemma exists_graphEqs [NumberField K] {k : Coeff} (hα : k.Represents α) :
    ∃ E, GraphEqs P Q f α E := by
  obtain ⟨_, he⟩ := (P.overlap Q f hf).exists_encodes hα
  exact ⟨_, graphEqs_of_encodes P Q f hf he⟩

end OAI.NumberTheory.EffectiveVojta
