module

public import OAI.NumberTheory.EffectiveVojta.ProjectiveEmbedding

/-!
# Homogeneous coordinates in a projective embedding

`ProjectiveEmbedding.Rep` expresses `PSpace.Rep` in numbered coordinates.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace ProjectiveEmbedding

variable {e : ProjectiveEmbedding π}
variable {R R' : Type} [CommRing R] [CommRing R'] {x : X.pt R} {u u' : Fin e.n → R}

lemma Rep.map (h : e.Rep x u) (r : R →+* R') :
    e.Rep (x.map r) (r ∘ u) := by
  rw [Rep, Scheme.pt.pt_map]
  exact PSpace.Rep.map h r

lemma Rep.unit_smul (h : e.Rep x u) (a : Rˣ) : e.Rep x (a • u) :=
  PSpace.Rep.unit_smul h a

lemma Rep.exists_unit_smul (h : e.Rep x u) (h' : e.Rep x u') :
    ∃ a : Rˣ, a • u = u' := by
  obtain ⟨a, ha⟩ := PSpace.Rep.exists_unit_smul h h'
  refine ⟨a, funext fun i => ?_⟩
  simpa using congrFun ha (e.index i)

lemma Rep.inChart_iff (h : e.Rep x u) (i : Fin e.n) :
    PSpace.InChart (e.j.pt x) (e.index i) ↔ IsUnit (u i) := by
  rw [PSpace.Rep.inChart_iff h, Function.comp_apply, Equiv.symm_apply_apply]

lemma rep_comp {v : e.ι → R} (h : PSpace.Rep (e.j.pt x) v) :
    e.Rep x (v ∘ e.index) := by simpa [Rep, Function.comp_assoc] using h

lemma exists_rep_eq_one (e : ProjectiveEmbedding π) [IsLocalRing R] (x : X.pt R) :
    ∃ u, e.Rep x u ∧ ∃ i, u i = 1 := by
  obtain ⟨i, hi⟩ := PSpace.exists_inChart (e.j.pt x)
  exact ⟨_, rep_comp hi.rep, e.index.symm i, by simpa using hi.normVec_self⟩

lemma exists_rep (e : ProjectiveEmbedding π) [IsLocalRing R] (x : X.pt R) :
    ∃ u, e.Rep x u := by
  obtain ⟨u, hu, _⟩ := e.exists_rep_eq_one x
  exact ⟨u, hu⟩

lemma Rep.exists_isUnit [IsLocalRing R] (h : e.Rep x u) : ∃ i, IsUnit (u i) := by
  obtain ⟨i, hi⟩ := (PSpace.Rep.unimod h).exists_isUnit
  exact ⟨_, hi⟩

end ProjectiveEmbedding

end OAI.NumberTheory.EffectiveVojta
