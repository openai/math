import OAI.Geometry.Skein.Projection.ConeInsertion
import OAI.Geometry.Skein.SignedMovie.Gauge

/-!
Two realizations of the same closed word have inverse comparison maps. Realization also respects
tensor products.
-/

/-! ## A change of coordinates useful with pairs -/

namespace OAI.Geometry.Skein.SignedMovie.Realizes

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection
open Lee.BasedTangle Lee.Diagram

variable {W X Y Z : FilteredComplex}
    {s : ClosedTangles.RealizedComplex X} {t : ClosedTangles.RealizedComplex Y}
      {p : MovieMap ClosedTangles.emptyBoundary ClosedTangles.emptyBoundary}

/-- This is strict. -/
theorem unique {a b} (h : SignedMovie.Realizes s t p a) (i : SignedMovie.Realizes s t p b) :
    a = b := by
  obtain ⟨l, h, rfl⟩ := h
  obtain ⟨r, i, rfl⟩ := i
  apply congrArg (Gauge.normalize _ _)
  apply FilteredMap.ext (h.degree.trans i.degree.symm)
  cases h; cases i; rename_i e g x y
  exact (e _).trans (x _).symm

theorem endpoints {a} (h : SignedMovie.Realizes s t p a) : p.source = s.word ∧ p.target = t.word :=
  let ⟨_, j, _⟩ := h
  j.ends

def comparison (s : ClosedTangles.RealizedComplex X) (t : ClosedTangles.RealizedComplex Y)
    (e : s.word = t.word) :=
  ((exists_filteredMap s t (p := .identity s.word) rfl e)).choose

theorem realizes_comparison (e : s.word = t.word) :
    SignedMovie.Realizes s t (.identity s.word) (comparison s t e) :=
      (exists_filteredMap _ _ rfl e).choose_spec

theorem change_target {a : FilteredMap W X} {r}
    (h : SignedMovie.Realizes r s p a) (e : s.word = t.word) :
    SignedMovie.Realizes r t p (a.thenMap (comparison s t e)) := by
  have k := h.comp (realizes_comparison e)
  rwa [show p.vcomp (.identity s.word) = p from
    h.endpoints.2 ▸ MovieMap.comp_identity p] at k

@[simp] theorem comparison_refl : comparison s s rfl = .id X :=
  (realizes_comparison rfl).unique (Realizes.id _)

theorem comparison_trans (u : ClosedTangles.RealizedComplex Z) (e : s.word = t.word)
    (f : t.word = u.word) :
    (comparison s t e).thenMap (comparison t u f) = comparison s u (e.trans f) :=
  ((realizes_comparison e).change_target f).unique (realizes_comparison _)

theorem comparison_comp_reverse (e : s.word = t.word) :
    (comparison s t e).thenMap (comparison t s e.symm) = .id X :=
  (comparison_trans s ..).trans comparison_refl

def homologyEquiv (s : ClosedTangles.RealizedComplex X) (t : ClosedTangles.RealizedComplex Y)
    (e : s.word = t.word) :
    Homology X ≃ₗ[ℂ] Homology Y where
  __ := (comparison s t e).homologyMap
  invFun := (comparison t s e.symm).homologyMap
  left_inv := LinearMap.congr_fun (show ((comparison t s e.symm).homologyMap.comp _) =
    LinearMap.id by rw [←FilteredMap.homologyMap_thenMap,comparison_comp_reverse,FilteredMap.homologyMap_id])
  right_inv := LinearMap.congr_fun (show ((comparison s t e).homologyMap.comp _) =
    LinearMap.id by rw [←FilteredMap.homologyMap_thenMap,comparison_comp_reverse,FilteredMap.homologyMap_id])

/-- Exact Künneth, no residual scalar. -/
theorem tensor {a b q} {v : ClosedTangles.RealizedComplex W} {u : ClosedTangles.RealizedComplex Z}
    (h : SignedMovie.Realizes s t p a) (i : SignedMovie.Realizes v u q b) :
    SignedMovie.Realizes (s.pair v) (t.pair u) (p.horizontalComp q) (a.tensor b) := by
  obtain ⟨m, e, rfl⟩ := h
  obtain ⟨n, d, rfl⟩ := i
  refine ⟨_, e.tensor d, ?_⟩
  exact (Gauge.normalize_tensor ..).symm

end

end OAI.Geometry.Skein.SignedMovie.Realizes
