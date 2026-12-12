module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTile
public import OAI.AlgebraicGeometry.ZilberPink.Period.RankConst
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.TileProperties
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.AlgebraicGeometry.ZilberPink.AG.HolImage
import OAI.AlgebraicGeometry.ZilberPink.Period.Place

/-!
# The amplitude of a motion

An irreducible analytic germ, modeled here by an analytic map
on a small ball, has amplitude at most the flag-orbit rank of
any rational bound on all its Mumford–Tate groups.
Indeed the rank stays constant; now use the pointwise amplitude
rule and analytic propagation.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open AG Set Analytic

variable {ι : Type} [Fintype ι] {T : Tile} {r : ℕ} {X : AffineSystem (T.ipow r)} {j : X.patch}
  (s : T.Spec) (g : X.Good) (t : Tuned T X)
  {U : Set (ι → ℂ)} (h : IsOpen U) (c : IsConnected U)
  {p : (ι → ℂ) → T.Pow r} (a : AnalyticOnNhd ℂ p U) (u : MapsTo p U (X.U j))
  {G : Subgroup (GL X.n ℂ)} (rat : DefinedOver ℚ (SetLike.coe G))
  (le : ∀ z ∈ U, (X.V.fiber (X.lift j (p z))).mt ≤ G)

include s g t h c a u rat le
theorem motion {x} (hx : x ∈ U) :
    T.a (p '' U) ≤ orbitRank (tangent G) (X.V.fiber (X.lift j (p x))).F := by
  let d := orbitRank (tangent G) (X.V.fiber (X.lift j (p x))).F
  have := isConnected_iff_connectedSpace.mp c
  have := cManifold_subtype h
  have := h.locallyCompactSpace
  let f (z : U) := p z
  let Z := {W | T.special r W ∧ dimZ W ≤ d}
  have : Countable Z := ((s.countable _).mono (show Z ⊆ _ from fun _ h => h.1)).to_subtype
  have hol z : HolAt f z := (holAt_iff.mpr (a z z.prop)).comp regAt_subtype_val
  obtain ⟨⟨W,hW,hw⟩,sub⟩ :=
    hol_range_subset_of_iUnion hol (fun w : Z => s.closed w.prop.1) (by
      rintro _ ⟨z,rfl⟩
      have eq := g.section_lift j _ (u z.prop)
      have b : ({p z} : Set _) ⊆ T.base r :=
        singleton_subset_iff.mpr (t.base ▸ eq ▸ X.place_mem_base _)
      refine mem_iUnion.mpr ⟨⟨_,s.sp zi_singleton b,?_⟩,subset_specialClosure _ rfl⟩
      change T.a {p z} ≤ d
      rw [← eq, ← t.rank]
      refine (orbitRank_mono _ (le z z.prop)).trans_eq ?_
      exact g.orbitRank_const ((g.continuousOn j).comp a.continuousOn u).domRestrict
        (fun y => le y y.prop) rat z ⟨x,hx⟩)
  exact (dimZ_mono (s.minimal hW (by rintro _ ⟨z,hz,rfl⟩; exact sub ⟨⟨z,hz⟩,rfl⟩))).trans hw

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
