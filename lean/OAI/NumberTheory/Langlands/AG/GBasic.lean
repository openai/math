module

public import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.QC.Linear
public import OAI.NumberTheory.Langlands.AG.K0.Basic

/-!
# Grothendieck group with support

`G s` for an arbitrary subset of points. Intended for noetherian schemes.
Abbreviation for K0; use e.g. `K0.ext`, `K0.induction`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {s t : Set X.Pt} {M : QC X}

/-- Coherent module supported in s (intended for noetherian schemes). -/
structure QC.CohOn (s : Set X.Pt) (M : QC X) : Prop where
  finite : M.IsFinite
  support : M.smallSupport ⊆ s

lemma QC.CohOn.mono (hm : M.CohOn s) (hst : s ⊆ t) : M.CohOn t :=
  ⟨hm.finite, hm.support.trans hst⟩

lemma QC.CohOn.inter (hs : M.CohOn s) (ht : M.CohOn t) : M.CohOn (s ∩ t) :=
  ⟨hs.finite, Set.subset_inter hs.support ht.support⟩

lemma QC.IsFinite.cohOn (hm : M.IsFinite) : M.CohOn Set.univ :=
  ⟨hm, Set.subset_univ _⟩

lemma QC.CohOn.pull {N : QC Y} {u : Set Y.Pt} (hn : N.CohOn u)
    (f : X ⟶ Y) (hs : ptMap f ⁻¹' u ⊆ s) : ((QC.pull f).obj N).CohOn s := by
  refine ⟨hn.finite.pull _, ?_⟩
  rw [QC.smallSupport_pull]
  exact (Set.preimage_mono hn.support).trans hs

/-- Rational Grothendieck group with support. -/
abbrev G (s : Set X.Pt) := K0 (QC.CohOn s)

namespace G

/-- Unrestricted support. -/
abbrev all (X : Space k) := G (Set.univ : Set X.Pt)

/-- Class of a coherent sheaf. -/
abbrev cl (s : Set X.Pt) (M : QC X) : G s := K0.cl _ M

/-- Relax support. -/
def incl (s t : Set X.Pt) : G s →ₗ[ℚ] G t := K0.incl _ _

lemma incl_cl (hst : s ⊆ t) (hm : M.CohOn s) :
    incl s t (cl s M) = cl t M := K0.incl_cl (fun _ h => h.mono hst) hm

lemma incl_id (s : Set X.Pt) (x : G s) : incl s s x = x := by
  rw [incl, K0.incl_id]; rfl

lemma incl_incl {u : Set X.Pt} (hst : s ⊆ t) (htu : t ⊆ u) (x : G s) :
    incl t u (incl s t x) = incl s u x :=
  LinearMap.congr_fun (K0.incl_comp (fun _ h => h.mono hst) (fun _ h => h.mono htu)) x

/-- Flat pullback. -/
def pull (f : X ⟶ Y) (s : Set X.Pt) (t : Set Y.Pt) : G t →ₗ[ℚ] G s :=
  K0.lift _ (fun N => cl s ((QC.pull f).obj N))

end G

end OAI.NumberTheory.Langlands.AG
