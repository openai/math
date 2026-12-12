module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.RationalEntries
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MatrixResidue
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Height

/-!
# Antipodal at residue heights
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

lemma std_bnd {M : World} [Arith M] (f : HeightScale) {m} (s : Standard m) :
    f.σ.Bnd (m : ★ ℝ) := by
  obtain ⟨n,rfl⟩ := s
  rw [coeNR,map_natCast]; exact f.σ.nat n

private lemma std_pow : ∀ᵂ M, ∀ (f : HeightScale) {x}, f.σ.Bnd x → ∀ {m}, Standard m →
    f.σ.Bnd (x^m) := by
  eventually M =>
  intro f x h m s
  refine Standard.induction ?_ ?_ s
  · convert f.σ.one using 1; transfer; simp
  · intro n _ ih; convert ih.mul h using 1; transfer; exact pow_succ _ _

private lemma high [M : World] [Arith M] {m} (s : Standard m) {k} (h : Huge k) :
    4 * (m : ★ ℝ) ≤ k := by
  obtain ⟨n,rfl⟩ := s
  rw [coeNR,map_natCast]
  exact (Limited.mul (Limited.ofNat _) (Limited.natCast n) |>.lt h).le

scoped instance {n : Type} [Fintype n] [DecidableEq n] :
    Nonempty (OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing n) :=
  ⟨1, by simp [IsHermitian], isUnit_one, 0⟩

theorem residue_height : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {f : HeightScale} {k}, Crisp f k →
    ∀ {m}, Standard m → ∀ {p : Dc i} {H : Hc i}, ☆(p.Good m H k) →
    ∀ {A A' : Gc i} {d : Marks i}, ☆(loom A d = H.F) → GR f.red A A' →
    ∀ {P' : Pc i}, PR f.red ☆p.R P' →
    ∀ y ∈ f.L, k ≤ y → ☆(OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal P' p.w (harp d (line p.nc A' y)).fil) := by
  eventually M =>
  intro i _ f k c m sm p H h A A' d a gA P' r y mem hy
  have ht := (high sm c.huge).trans hy
  obtain ⟨g,S,e,t⟩ : ∃ g S : Gc i, ∃ e : Marks i,
      ☆(‖g.val - 1‖ ≤ Real.exp (-y/2) ∧ both g ≤ 2 ∧
        both S ≤ m * ((8*y)^p.K * p.K) ∧
        let F := loom (g * line p.nc A y) d
        OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame p.R F e S.val ∧ OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal p.R p.w F) := by
    transfer [h,a,ht,hy]
    obtain ⟨g,S,b,u,v,e,t⟩ := at_height h a ht hy
    exact ⟨g,S,e,b,u,v,t⟩
  have err := ‡g_near f g (c.tiny hy) (by transfer [t]; exact ⟨t.1,t.2.1⟩)
  have K := ‡K_std sm h
  obtain ⟨S',s⟩ := ‡g_reduce f S ((std_bnd f sm).mul
    ((‡std_pow f ((f.σ.num 8).mul (f.panel.small mem)) K).mul (std_bnd f K)))
    (by transfer [t]; exact t.2.2.1)
  have n := brass_out (‡nc_brass sm h) f.cable
  have nil := ‡nc_nil h
  have l := ‡g_line f.cable f.i_refl n (by transfer [nil]; exact nil) (f.real_refl mem) gA
  have u := ‡pass_positive f.cable r (‡g_mul f.cable err l) s d e ☆p.w
  transfer [t,u]
  rw [one_mul] at u
  rw [harp_fil]
  exact u t.2.2.2

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
