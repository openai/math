module

public import OAI.NumberTheory.Langlands.BUP.Cast
public import OAI.NumberTheory.Langlands.BUP.IntegralMatch.IntegerBUP
public import OAI.NumberTheory.Langlands.Price.Factor
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic

/-! # Casting performances with factors -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.BUP.IntegralMatch

open DG _root_.CategoryTheory Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {N : Ac.{0}} [Tensor N] {K : BUP U C} {P : Prices C}
    (t : K.IntegralMatch P)
    {s : ∀ i, Performance (C i) N}
    {r : I → N → ℝ} {w : N → ℝ}
    (f : ∀ i a, (P i).Factor (P i) (fun x => (s i).action x a) (r i a))
    (h : ∀ a, Tendsto (fun i => r i a) U.f (𝓝 (w a)))

include t f h

lemma safe : K.Safe s := by
  have bulk (a) (X : K.pre.Obj) : K.Bulk (fun i => (s i).action (X.1 i) a) := by
    have g := t.bulk.mp X.2
    obtain ⟨p,q,e⟩ := g.band
    refine t.bulk.mpr ⟨⟨p,q,e.mono fun i x => ⟨(f i a).high x.1,(f i a).low x.2⟩⟩,
      w a * DSeries.mass (series U P) X.1 + 1, (((h a).mul g.tendsto_mass).eventually_le_const (lt_add_one _)).mono ?_⟩
    exact fun i x => ((f i a).mass _).trans_le x
  refine ⟨bulk,fun a X n => (t.neg (bulk a X)).mpr ?_⟩
  have m := (h a).mul ((t.neg X.2).mp n)
  rw [mul_zero] at m
  exact m.congr (fun i => ((f i a).mass _).symm)

variable [Stable K.pre] [U.CI] [Law]

lemma factor_cast (k : K.Cast s) (a) :
    t.price.Factor t.price (fun x => k.endgame.action x a) (w a) := by
  let up (X : K.pre.Obj) (i) :
      (k.pre.action X a).1 i ≅ (s i).action (X.1 i) a :=
    ((k.eval i).modData.move X a).symm.untri
  let dn (X : K.pre.Obj) {Y : K.cat.Obj} (e : K.ob X ≅ Y) :
      K.ob (k.pre.action X a) ≅ k.endgame.action Y a :=
    (k.quote.modData.move X a).symm.untri ≪≫ (k.endgame.actor a).h.mapIso e
  constructor
  · exact ge_of_tendsto (h a) (.of_forall fun i => (f i a).nonneg)
  · intro Y
    obtain ⟨X,⟨e⟩⟩ := t.toMatches.valid.exists_rep Y
    have v := (t.toMatches.stamp X).of_iso e
    have p := (t.toMatches.stamp _).of_iso (dn X e)
    refine tendsto_nhds_unique p.tendsto_Z (((h a).ofReal.mul v.tendsto_Z).congr ?_)
    exact fun i => (((P i).Z_iso (up X i)).trans ((f i a).charge _)).symm
  · intro Y
    obtain ⟨X,⟨e⟩⟩ := t.toMatches.valid.exists_rep Y
    have v := (t.toMatches.stamp X).of_iso e
    have p := (t.toMatches.stamp _).of_iso (dn X e)
    refine tendsto_nhds_unique p.tendsto_mass (((h a).mul v.tendsto_mass).congr ?_)
    exact fun i => (((P i).mass_iso (up X i)).trans ((f i a).mass _)).symm
  · intro p Y y
    obtain ⟨X,x,⟨e⟩⟩ := t.raw_high y
    refine t.price.high_iso (t.high (.of_forall fun i => ?_)) (dn X e)
    exact (P i).high_iso ((f i a).high (x i)) (up X i).symm
  · intro p Y y
    obtain ⟨X,x,⟨e⟩⟩ := t.raw_low y
    refine t.price.low_iso (t.low (.of_forall fun i => ?_)) (dn X e)
    exact (P i).low_iso ((f i a).low (x i)) (up X i).symm

end OAI.NumberTheory.Langlands.BUP.IntegralMatch
