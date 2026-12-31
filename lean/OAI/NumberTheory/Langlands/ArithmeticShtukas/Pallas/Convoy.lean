module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Knurl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Hymnal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Diurnal
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Relay

/-!
# Commissioning the annual fleet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas


open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)

open Slot Dawnfold
variable [VelocityKit.{0}] [RankQuotients.{0}] [W.T.SecantLaws]
    [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K] [HaveDiagFlat]

lemma commissioned (A : W.T.Atlas) [A.Valid]
    (hf : ∀ d h, Chorus d (W.still d h) (W.cantata d h))
    (hd : W.Diurnal) :
    ∃ S : W.FarFleet, W.Commissioned S := by
  let L := W.T.levelLock g.S₀
  let b := Bolt.knurl L
  suffices ∀ d, ∃ s : Slip W.remote (W.tree.o d),
      s.Aligns b.tie (W.tree.turn d) ∧
      (∀ k, (W.player d).r.Lags 1 (fun _ : Unit => k) (s.sight k)) ∧
      (∀ a, s.Hot (W.tree.scope d) a) by
    choose s hab lag hot using this
    refine ⟨⟨b.tie, s⟩, hab, lag, hot, ?_⟩
    intro Y Z x hx
    exact .quilted ((Bolt.repeats_knurl L A 1 hx).emb L.unarySub.incl)
  intro d
  have : Subsingleton (Eval (W.player d).C) :=
    inferInstanceAs (Subsingleton (Eval (W.tree.o d).C))

  obtain ⟨s,al,eq⟩ := exists_slip (gear := W.gears) (W.player d) b (W.tree.turn d) (fun _ => rfl)
  refine ⟨s,al,fun k => ?_,fun a => ?_⟩
  · rw [eq]; exact bolt_lags (W.player d) b k
  · obtain ⟨r,supply,admits⟩ := hd d.1 d.2 a
    refine ⟨r,_,supply,admits,?_⟩
    rw [eq]
    exact Bolt.warm_knurl (hf d.1 d.2) L (W.plays d.1 d.2 g.S₀ d.2).good (W.player d).r.still (fun _ => rfl)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
