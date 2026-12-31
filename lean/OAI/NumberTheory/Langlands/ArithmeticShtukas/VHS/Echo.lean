module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection

/-!
# An era ferry links literal repeats

Horizontal frames remain fixed through these maneuvers. The record
(independent of era view widths) thus transports literally in the
specializing slot tests, using only the passive junction.
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open Tempest LatticeModifications Filter
open scoped _root_.Topology

variable {B : Backdrop} {P : WireSys B.N} {Ω : Store.{0}}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}
    {x y : Ship Ω P.op} {u : I → x.View} {v : J → y.View} {b : U.Branch V}
    (f : Ferry x u y v b) (s : g.Shop)



private lemma echoWire (b : U.Branch V) (i : I) {X} (p : I → P.pred X) :
    (WireSys.facet (S := P) (P := fun _ => P) (b.over i) (fun _ => .id _)).rel
      (p i) (fun j => p (b.base j)) := by
  change Tendsto (fun j => dist (p i) (p (b.base j))) (b.over i).f (𝓝 0)
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  exact (b.back i).mono fun j hj => by dsimp; rw [hj, dist_self]

variable [Serre.Available.{0}]

lemma echoLink (m : ((B.script S P).theme I).Records) :
    (f.shift s).Links m (fun j => m (b.base j)) where
  tray := .of_forall fun _ => rfl
  reel := .of_forall fun i w _ =>
    echoWire (B := B) (P := P) b i (fun z => (m z).plan w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
