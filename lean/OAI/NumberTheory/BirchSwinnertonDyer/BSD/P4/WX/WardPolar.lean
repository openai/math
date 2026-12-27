module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TensorRead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros

/-!
# Two-letter tensor rules

For a coefficient map X ⊗ Y → Z, or in reverse:
an identity on de Rham vectors gives the corresponding identity on columns.
See `polar` and `copolar` for the respective directions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ObjLinear

variable {C : Context} (W : WX C) (X Y Z : Primary) (x : W.I) (c : W.α → ℝ)

lemma works_polar (f : X.obj.tensor Y.obj ⟶ Z.obj)
    (hb : W.b.Light) (hc : Lin W.b.u c) :
    W.station.Works .glob 0 (fun i => WOp.polar X Y Z x (c i) f) :=
  let a := fun V : Primary => WW.atom (.plus V) ()
  have ok V : W.Valid (fun i => (a V).focus x (c i)) :=
    .focus hb W.allows (C.model.accepts _) _ hc
  Station.Basic.geo (a X * a Y) (a Z) x hc f.geo ((ok X).mul (ok Y)) (ok Z)

lemma works_copolar (f : Z.obj ⟶ X.obj.tensor Y.obj)
    (hb : W.b.Light) (hc : Lin W.b.u c) :
    W.station.Works .glob 0 (fun i => WOp.copolar X Y Z x (c i) f) :=
  let a := fun V : Primary => WW.atom (.plus V) ()
  have ok V : W.Valid (fun i => (a V).focus x (c i)) :=
    .focus hb W.allows (C.model.accepts _) _ hc
  Station.Basic.geo (a Z) (a X * a Y) x hc f.geo (ok Z) ((ok X).mul (ok Y))

namespace Ward
variable {W x} {ps : List (Cut W.T)} {d : ℝ} (h : W.Ward ps x d)

/-- Carry the second letter as spectator. -/
abbrev carry : W.Rear :=
  .withBg _ (W.voice_ok Y x d h.toHolster.light)

abbrev product (p : Nat.Primes) (u : X.dR p) (v : Y.dR p) :=
  (h.jet Y p).col v ≫ (h.jetRear (h.carry Y) X p).col u

lemma polar (f : X.obj.tensor Y.obj ⟶ Z.obj) (p : Nat.Primes)
    (u : X.dR p) (v : Y.dR p) (w : Z.dR p)
    (hc : Polar.Combines X Y Z p f u v w) :
    h.product X Y p u v ≫ W.evalG0 (.towerPlus _ p) ps
      (fun _ => WOp.polar X Y Z x d f) =
    (h.jet Z p).col w := by
  exact by
    obtain ⟨_, _, k⟩ := h.chamber
    exact k.law_polar p X Y Z f (W.works_polar X Y Z x (fun _ => d) f h.toHolster.light
      (Lin.const ..)) u v w hc

lemma copolar (f : Z.obj ⟶ X.obj.tensor Y.obj) (p : Nat.Primes)
    (w : Z.dR p) {ι : Type*} [Fintype ι] (u : ι → X.dR p) (v : ι → Y.dR p)
    (hd : Polar.Disperses X Y Z p f w u v) :
    (h.jet Z p).col w ≫ W.evalG0 (.towerPlus _ p) ps
      (fun _ => WOp.copolar X Y Z x d f) =
    ∑ i, h.product X Y p (u i) (v i) := by
  exact by
    obtain ⟨_, _, k⟩ := h.chamber
    exact k.law_copolar p X Y Z f (W.works_copolar X Y Z x (fun _ => d) f h.toHolster.light
      (Lin.const ..)) w u v hd

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
