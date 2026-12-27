module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Listener
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.KitImpl

/-!
# Compact forms

* `IsReductive.exists_maxCompact`
* Properties of any maximal compact subgroup `U` of a reductive `M`:
  Zariski density, compact subgroup conjugacy into `U`, conjugacy
  reflection, conjugacy into `U` given unit spectrum and diagonalizability.
* Conjugacy of compact groups into the unitary group and semisimplicity.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

variable {n : Type} [Fintype n] [DecidableEq n] {M U K : Subgroup (GL n ℂ)}

lemma IsReductive.exists_maxCompact (hM : IsReductive M) :
    ∃ U, IsMaxCompact M U := by
  exact CompactKit.exists_maxCompact hM

lemma IsReductive.zdense (hM : IsReductive M) (hU : IsMaxCompact M U) :
    ZDense M (Set.range (Subgroup.inclusion hU.le)) := by
  exact (CompactKit.good hM hU).zdense

lemma IsReductive.conj_compact (hM : IsReductive M) (hU : IsMaxCompact M U)
    (hk : K ≤ M) (hc : IsCompact (K : Set (GL n ℂ))) :
    ∃ g ∈ M, ∀ x ∈ K, g * x * g⁻¹ ∈ U := by
  exact (CompactKit.good hM hU).conj_compact hk hc

lemma IsReductive.conj_eq (hM : IsReductive M) (hU : IsMaxCompact M U)
    {x y : GL n ℂ} (hx : x ∈ U) (hy : y ∈ U)
    (h : ∃ g ∈ M, g * x * g⁻¹ = y) :
    ∃ g ∈ U, g * x * g⁻¹ = y := by
  exact (CompactKit.good hM hU).conj_eq hx hy h

lemma IsReductive.conj_mem (hM : IsReductive M) (hU : IsMaxCompact M U)
    {x : GL n ℂ} (hx : x ∈ M)
    (heig : ⨆ z, Module.End.eigenspace (Matrix.toLin' x.val) z = ⊤)
    (hs : ∀ z ∈ x.val.charpoly.roots, ‖z‖ = 1) :
    ∃ g ∈ M, g * x * g⁻¹ ∈ U := by
  exact CompactKit.conj_mem hM hU hx heig hs

lemma exists_unitary_conjugate (h : IsCompact (K : Set (GL n ℂ))) :
    ∃ g : GL n ℂ, ∀ x ∈ K, (g * x * g⁻¹).val ∈ Matrix.unitaryGroup n ℂ := by
  exact CompactKit.exists_unitary_conjugate h

lemma Rho.semisimple_ofGL_of_compact {G : Type} [Group G] (σ : G →* GL n ℂ)
    (h : IsCompact (Set.range σ)) : (ofGL σ).Semisimple := by
  exact CompactKit.semisimple_ofGL_of_compact σ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
