module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Peg
public import OAI.NumberTheory.Langlands.BlochKato.TP.House
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMatch
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Eddy

/-!
# Winding around a Frobenius arc

Lift the scalar cyclone identity through peek, on the contact slot
which is nailed at q on the return end. Via chord we can waive all
ordinary peeking and transport charges here (we specifically use
D-stamps for the latter). The actual prices may differ; for control
of the return price from below we just ask it be nonnegative.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}

namespace Coat.Crew

open ArithmeticGeometry.Langlands

open Armor

theorem restricted_move (c : O.Crew ρ D) {x y E ax cx ay cy l h b r}
    (e : O.Price D x y E ax cx ay cy l h b r)
    {m d} {V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} d)}
    (nn : 0 ≤ d) (v : Tinted m ρ V) {L}
    (i : ((X.pow I).F m).Covers {seam x y E} L)
    (j : ((T.patch x ax cx).F m).Covers {seam x y E} L) :
    ((O.peekAt x ax cx m L).comp
      (((T.move x y E ax cx ay cy r).op m).restrict j)).Matches
    (((((X.F m).powSpokes I).block ((X.F m).powSpokes I) V).restrict i).comp
      (O.peekAt y ay cy m L)) := by
  have h := (c.move e nn v).restrict i
  rw [Op.restrict_comp _ _ i j,Op.restrict_comp _ _ i i] at h
  simpa only [Coat.peekAt,Probe.peekAt,Op.cut,Op.restrict_restrict] using h

theorem wind {S : Shader p Unit} {T : Staff X Unit} {O : Coat S T}
    {ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]} {t}
    (c : O.Crew ρ D) (o : Orchestra X ρ D)
    (k : House X p t)
    (sf : Safe p D) (cycl : ∀ v, ρ v () () = (cyclo ℚ p v : ℤ_[p]))
    {x y E} {E' : Seam K} {ax cx ay cy ay' cy' l h b l' h' b' r s}
    (e : O.Price D x y E ax cx ay cy l h b r)
    (f : O.Price D y x E'.flip ay' cy' ax cx l' h' b' s)
    (step : S.Step ay cy ay' cy') (hs : 0 ≤ s)
    {q : FinPlace ℚ} (off : q.toPlace ∉ D)
    (j : ℕ) (offset : Offset E E' (j * logPrime q.p))
    {m} (storm : Cyclone (X.F m)) {L}
    (cover : ((T.patch y ay' cy').F m).Covered)
    (n : Nailed (X.F m) L y q)
    (n' : Nailed ((T.patch y ay' cy').F m) L y q)
    (ie : (X.F m).Covers {seam x y E} L)
    (if₀ : (X.F m).Covers {seam y x E'.flip} L)
    (je : ((T.patch x ax cx).F m).Covers {seam x y E} L)
    (jf : ((T.patch y ay' cy').F m).Covers {seam y x E'.flip} L) :
    ((((T.move y x E'.flip ay' cy' ax cx s).op m).restrict jf).comp
      (((T.move x y E ax cx ay cy r).op m).restrict je)).Matches
      (q.p.val ^ j • (((T.raise y ay cy ay' cy').op m).cut (Set.empty_subset L))) := by
  obtain ⟨a,ha,U,u⟩ := o.stamp m e.ne e.neat
  obtain ⟨a',ha',V,v⟩ := o.stamp m f.ne f.neat
  let sp := (X.F m).powSpokes Unit
  have k₁ := sp.covers ie
  have k₂ := sp.covers if₀
  have hh := (c.raise y step m).of_putR.cut (Set.empty_subset L)
  rw [Op.cut_comp] at hh
  have nx := n.move (k.chord m) f.ne f.neat if₀
  have cov := (k.loom m).covered
  refine (c.restricted_move e (tariff_nonneg ha zero_le_one) u k₁ je).roundtrip
    (c.restricted_move f (tariff_nonneg ha' zero_le_one) v k₂ jf)
    hh ?block
    (((c.ok y ay' cy').good m).peekAt_inj
      (n'.waive_timer cover sf off (O.cost_nonneg c.pos.le ..)).monic)
    (sp.floating (n.waive_timer cov sf off (O.cost_nonneg c.pos.le ..)).monic.floating)
    (sp.floating (nx.waive_timer cov sf off (O.cost_nonneg c.pos.le ..)).monic.floating)
    (c.due_nn ..)
    (sp.floating (nx.waive_tariff cov off ha zero_le_one).monic.floating)
    (sp.floating (n.waive_tariff cov off ha' zero_le_one).monic.floating)
    (.of_nonpos (by simpa))
  rw [sp.match_iff sp]
  rintro ⟨⟩ ⟨⟩
  rw [sp.entry_comp sp, Fintype.sum_unique,
    sp.entry_restrict _ _ _ if₀ k₂, sp.entry_restrict _ _ _ ie k₁,
    sp.entry_block,sp.entry_block]

  have neat' : Neat E' := by simpa using f.neat.flip
  rw [storm sf o.sound cycl off (o.clips m) e.ne e.neat neat' u v n ie if₀ j offset,
    ← sp.equiv_apply, map_nsmul, sp.equiv_apply, Matrix.smul_apply, sp.entry_id, ite_eq_left rfl]
  exact ((Op.Matches.refl _).pay_left _).nsmul _

end Coat.Crew
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
