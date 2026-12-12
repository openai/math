module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneBound
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ResidueHodge
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MonodromyFiltration
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FiltrationSize

/-!
# Settlement

Deligne μ bound at approximate nilpotent orbits,
polynomial in the huge working-height parameter.
For §G7 of the Zilber–Pink manuscript.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

private lemma f_loom : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R}, EntryCorrespondence R →
    ∀ {A A' : Gc i}, GR R A A' → ∀ d : Marks i,
      FR R ☆(loom A d) ☆(loom A' d) := by
  eventually M =>
  intro i _ R r A A' g d p x x' h
  have v := ‡m_v r.ties r.toStrand g.back h
  have t : ∀ a : i.E, ☆((A⁻¹.val *ᵥ x) a) = 0 → ☆((A'⁻¹.val *ᵥ x') a) = 0 :=
    fun a e => r.func (byEnds (v a) : R ☆((A⁻¹.val *ᵥ x) a) _) (by rw [e]; exact r.zero)
  transfer [t]
  rw [loom_mem,loom_mem]
  exact fun u a b => t a (u a b)

private lemma form_basin : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {f : HeightScale} {k}, Crisp f k →
    ∀ {m}, Standard m → ∀ {p : Dc i} {H : Hc i}, ☆(p.Good m H k) →
      ∃ H' t, ResidueFrame f H H' t := by
  eventually M =>
  intro i _ f k c m sm p H h
  obtain ⟨A,A',d,H',g,e⟩ := ‡recover c sm h
  have n := ‡nc_nil h
  refine ⟨_,_,‡basin f H H' (by transfer [e]; exact e.2.2)
    (fun j => byEnds (‡s_weight f.cable sm h j))
    (byEnds (‡f_loom f.cable g d) (by transfer [e]; exact ⟨e.1.symm,e.2.1.symm⟩))
    (b := ☆(p.w-m)) ?_ (sm.add sm) ?_⟩
  · transfer [h,n]
    rw [h.W]; exact strings_bot (nil_arrays n h.rank) (by omega)
  · transfer [h,n]
    rw [h.W]; exact strings_top (nil_arrays n h.rank) (by omega)

end GermGeometry

open GermGeometry OAI.NumberTheory.Transcendence Nonstandard

/-- Deligne bound at approximate nilpotent orbits. -/
public theorem settled : DeligneBound := by
  unfold DeligneBound
  eventually M =>
  intro i m H k sm huge nearOrbit
  obtain ⟨p,h⟩ : ∃ p : Dc i, ☆(p.Good m H k) := by transfer [nearOrbit]; exact nearOrbit
  have := ‡indexWorld
  have fin := (Ix.finite_iff i).mpr (sm.of_le (by transfer [h]; exact h.rank))
  obtain ⟨f,b⟩ := at_scale huge
  have c : Crisp f k := ⟨huge,b⟩
  obtain ⟨H',t,B⟩ := ‡form_basin c sm h
  exact ‡mu_poly c B (d := ☆p.R.L) (sm.of_le (by transfer [h]; exact h.level))
    (by transfer [h]; exact h.fits)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
