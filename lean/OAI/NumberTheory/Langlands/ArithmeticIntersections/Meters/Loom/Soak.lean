module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.TokenMesh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.FabricTest

/-!
# Loom: nets for textiles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes} {s : ℕ}
variable {X Y K J : Type} [Finite X] [Finite Y]
open PF PF.Charts

abbrev Soak (x : Web ((c.X s).localD p) X) : Prop := Net (X := c.X s) (p := p) (L := X) (fun u => (x u).val)

lemma soak_sup {x y : Web ((c.X s).localD p) X} (h : Soak x) (k : Soak y) : Soak (fun u => x u ⊔ y u) := by
  unfold Soak
  simp only [State.val_sup]
  exact h.mul k

set_option backward.isDefEq.respectTransparency.types false in
lemma soak_bot : Soak (c := c) (s := s) (p := p) (X := X) (fun _ => ⊥) := by
  have h := net_issue (p := p) (L := X) (c.X s) .one
  unfold issue at h
  simp only [Scene.ofTrial_one] at h
  exact h

lemma soak_finset {ι : Type} (a : Finset ι) {x : ι → Web ((c.X s).localD p) X} (h : ∀ i, Soak (x i)) :
    Soak (fun u => ⨆ i ∈ a, x i u) := by
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iSup_of_empty, iSup_bot]
    exact soak_bot
  | insert i a _ ih =>
    simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    exact soak_sup (h _) ih

lemma soak_stack {ι : Type} [Finite ι] {x : ι → Web ((c.X s).localD p) X} (h : ∀ i, Soak (x i)) :
    Soak (fun u => ⨆ i, x i u) := by
  let _ := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, iSup_true] using soak_finset .univ h


lemma soak_record (a : Book c.N) (f : X → Y) :
    Soak (fun u => ((c.X s).localD p u).record a f) := by
  unfold Soak Scene.record
  exact token_mesh _ _ _ _ _ _ _

namespace Fabric

def Wash (x : Textile c p s X K) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] (f : Y → Option X), Soak (x.pad f)

variable {x : Textile c p s X K}

lemma Wash.trim [Finite K] (h : x.Wash) (a) : Soak (x.trim a) :=
  soak_sup (h _) (soak_finset a (fun i => soak_record i _))

lemma Wash.pull (h : x.Wash) (f : Y → X) : (x.pull f).Wash :=
  fun _ _ _ => h _

lemma wash_mark (a) : (mark ((c.X s).localD p) X a).Wash :=
  fun _ _ _ => soak_record a _

lemma Wash.pair {y : Textile c p s X J} (h : x.Wash) (l : y.Wash) :
    (x.pair y).Wash := fun _ _ _ => soak_sup (h _) (l _)

lemma Wash.pile {x y : Textile c p s X Unit} (h : x.Wash) (l : y.Wash) :
    (x.pile y).Wash := fun _ _ _ => soak_sup (h _) (l _)

lemma wash_plain : (plain ((c.X s).localD p) X).Wash := fun _ _ _ => soak_bot

lemma wash_stack {ι : Type} [Finite ι] {x : ι → Textile c p s X Unit} (h : ∀ i, (x i).Wash) :
    (stack x).Wash := fun _ _ _ => soak_stack fun i => h i _

end Fabric
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
