module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom

/-!
# Loom: instructions for padding records and tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom


open Patchwork Measurements Directed
open scoped Ac Classical

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N Ω : Type}
variable {p : Ω → Scene D (RayStar N) good} {w : Finset (Book N)}
variable {X Y K J : Type} [Finite X] [Finite Y]

abbrev Web (p : Ω → Scene D (RayStar N) good) (X : Type) [Finite X] :=
  ∀ u, State (p u).data X

variable (p) in
structure Fabric (X K : Type) [Finite X] where
  tag : X → K
  raw : Web p X
  pad {L : Type} [Finite L] (f : L → Option X) : Web p L

namespace Fabric

structure Tight (x : Fabric p X K) (w : Finset (Book N)) : Prop where
  idle {L I : Type} [Finite L] [Finite I] {f : L → Option X} {g : I → L}
      (e : ∀ i, f (g i) = none) (u) :
    back (p u) ((x.pad f u).pull g) = (p u).record (0,0) id
  run {L I : Type} [Finite L] [Finite I] {f : L → Option X} {g : I → L}
      (a : I → X) (k : K) (e : ∀ i, f (g i) = some (a i)) (e' : ∀ i, x.tag (a i) = k) (u) :
    back (p u) ((x.pad f u).pull g) = back (p u) ((x.raw u).pull a)
  guard {L : Type} [Finite L] (f : L → Option X) (u) :
    Mosaic ((p u).canvas w).guard (x.pad f u)


variable [Finite K]

def trim (x : Fabric p X K) (c : Finset (Book N)) : Web p X :=
  fun u => x.pad some u ⊔ ⨆ a ∈ c, (p u).record a x.tag

lemma stitch {x : Fabric p X K} (h : x.Tight w) (c : Finset (Book N)) (u) :
    Stitch (p u) (Nat.card K) (x.raw u) (x.trim c u) := by
  let e := Finite.equivFin K
  refine ⟨fun a => e (x.tag a), ?_⟩
  intro k I _ g hg
  let T := {t : X // x.tag t = e.symm k}
  let r : I → T := fun i => ⟨g i,e.injective ((hg i).trans (e.apply_symm_apply _).symm)⟩
  let a : T → X := Subtype.val
  have e₁ : (x.trim c u).pull a = (x.pad some u).pull a := by
    rw [trim,State.pull_sup,State.pull_iSup]
    refine sup_eq_left.mpr (iSup_le fun _ => ?_)
    rw [State.pull_iSup]
    refine iSup_le fun _ => ?_
    rw [Scene.pull_record, show (fun t => x.tag (a t)) = fun _ => e.symm k from
      funext (fun i => i.property), Scene.record_const]
    exact bot_le
  have e₂ : ((p u).record (0,0) (id : X → X)).pull a = (p u).record (0,0) id := by
    rw [Scene.pull_record]
    exact (p u).record_eq _ fun _ _ => Subtype.val_injective.eq_iff


  have e₃ : (back (p u) (x.trim c u)).pull a = (back (p u) (x.raw u)).pull a := by
    rw [back,back,State.pull_sup,State.pull_sup,e₂,e₁]
    exact h.run a (e.symm k) (f := some) (g := a) (fun _ => rfl) (fun i => i.property) u
  rw [show g = a ∘ r from rfl,State.pull_comp,State.pull_comp,e₃]

end Fabric

variable (p) in
def Stitchable (w : Finset (Book N)) (a : Book N) : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] (u) (f : X → Y),
    Mosaic ((p u).canvas w).guard ((p u).record a f)

lemma Fabric.Tight.trim_guard [Finite K] {x : Fabric p X K} (h : x.Tight w)
    {c} (hc : ∀ a ∈ c, Stitchable p w a) (u) :
    Mosaic ((p u).canvas w).guard (x.trim c u) :=
  (h.guard some u).sup (.iSup fun a => .iSup fun ha => hc a ha u _)

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
