module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Antipodal
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Height
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.GramPoles
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Skew
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Exact MHS after residue
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

theorem recover : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {f : HeightScale} {k}, Crisp f k →
    ∀ {m}, Standard m → ∀ {p : Dc i} {H : Hc i}, ☆(p.Good m H k) →
    ∃ (A A' : Gc i) (d : Marks i) (H' : Hc i), GR f.red A A' ∧
      ☆(H.F = loom A d ∧ H'.F = loom A' d ∧ H'.W = H.W) := by
  eventually M =>
  intro i _ f k c m sm p H h
  obtain ⟨A,d,a,b⟩ : ∃ A : Gc i, ∃ d : Marks i, ☆(loom A d = H.F) ∧ ☆(both A ≤ 1) := by
    transfer [h]
    exact bounded_loom h.fits
  obtain ⟨A',g⟩ := ‡g_reduce f A f.σ.one (by transfer [b]; exact b)
  obtain ⟨P',r⟩ := ‡p_reduce f ☆p.R (std_bnd f (‡K_std sm h)) (by transfer [h]; exact h.polar)
  obtain ⟨x,mx,hx⟩ := c.base
  have pos := ‡residue_height c sm h a g r
  have base := pos x mx hx
  have n := brass_out (‡nc_brass sm h) f.cable
  have nil := ‡nc_nil h
  have free := ‡no_poles c r g n (by transfer [nil]; exact nil) d (by
    intro y mem high
    have py := pos y mem high
    transfer [py]; exact py.1)
  have low := ‡pass_lower f.cable g n d
  have skew := ‡pass_skew f.cable r n
  suffices ∃ H' : Hc i, ☆(H.F = loom A d ∧ H'.F = loom A' d ∧ H'.W = H.W) from
    let ⟨H',e⟩ := this
    ⟨_,_,_,_,g,e⟩
  transfer [h,a,nil,base,hx,free,low,skew]
  rw [a] at low
  obtain ⟨H',u,v⟩ := exact_line nil (skew (skew_of_exp _ nil h.iso))
    (Groups.isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩)
    (low h.lowers) base (fun _ ht => free _ (hx.trans ht))
  exact ⟨H',a.symm,u,v.trans (funext h.W).symm⟩

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
