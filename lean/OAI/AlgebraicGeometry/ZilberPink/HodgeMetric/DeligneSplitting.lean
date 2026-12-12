module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ResidueTails
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.RationalEntries

/-!
# Residue-compatible Deligne splitting environment
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

open Groups

@[expose] def hood {n : Type} [DecidableEq n] [Fintype n] (H : MHS n) (t p : ℤ) :=
  deligneTail H.W (fun j => conjSub (H.F j)) t p

structure ResidueFrame [M : World] [Arith M] {i : Ix} (f : HeightScale) (H H' : Hc i) (t : ★ ℤ) : Prop where
  top : ☆(H.W t = ⊤)
  step (p : ★ ℤ) : SR f.red ☆(H.F p) ☆(H'.F p)
  tail (p : ★ ℤ) : SR f.red ☆(hood H t p) ☆(hood H' t p)

lemma basin : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) (H H' : Hc i),
    ☆(H'.W = H.W) → FR f.red ☆H.W ☆H.W → FR f.red ☆H.F ☆(H'.F) →
    ∀ {b : ★ ℤ}, ☆(H.W b = ⊥) → ∀ {d}, Standard d →
    ☆(H.W (b+d) = ⊤) → ResidueFrame f H H' ☆(b+d) := by
  eventually M =>
  intro i _ f H H' e w h b bot d sd top
  refine ⟨by transfer [top]; exact top, fun p => byEnds (h p), fun p => ?_⟩
  exact byEnds (‡f_tail f w (b := b) (by transfer [bot]; exact bot) sd
    _ _ _ _ h (‡f_conj f.cable h)
    (by transfer; exact H.opposed)
    (by transfer [e]; rw [← e]; exact H'.opposed) p)
    (by transfer [e]; unfold hood; rw [e]; exact ⟨rfl,rfl⟩)

@[expose] def VB [World] {i : Ix} (R : Link) (x : Vc i) : Prop :=
  ∃ x', VR R x x'

lemma basin_split : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {f : HeightScale} {H H' : Hc i} {t},
    ResidueFrame f H H' t → ∀ (q : ★ ℤ) (x : Vc i), VB f.red x →
      ∃ a b : Vc i, VB f.red a ∧ VB f.red b ∧ ☆(a ∈ H.F q ∧ b ∈ hood H t q ∧ a+b=x) := by
  eventually M =>
  intro i _ f H H' t B q x h
  have z := B.top
  obtain ⟨a,b,m,rfl⟩ : ∃ a b : Vc i, ☆(a ∈ H.F q ∧ b ∈ hood H t q) ∧ ☆(a+b) = x := by
    transfer [z]
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp ((H.opposed.sup_tail t q).ge (z.ge
      (show x ∈ (⊤ : Submodule ℂ _) from trivial)))
    exact ⟨a,b,⟨ha.2,hb⟩,e⟩
  obtain ⟨y,r⟩ := h
  obtain ⟨p,s⟩ := ‡s_split f (B.step q) (B.tail q)
    (by transfer; exact (H'.opposed.disjoint_tail t q).eq_bot) a b
    (by transfer [m]; exact m) y r
  exact ⟨a,b,p,s,by transfer [m]; exact ⟨m.1,m.2,rfl⟩⟩

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
