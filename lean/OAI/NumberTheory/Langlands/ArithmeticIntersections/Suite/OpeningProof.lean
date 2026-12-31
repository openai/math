module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Opening
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Pool.Weave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Returns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.RealizationTheory

/-!
# From BX to simultaneous opening via the Weaver

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

lemma opening_proof [AssemblyAPI] [ReturningAPI] [PaintAPI] [BX.Theory] : Opening := by
  intro _ B _ T
  obtain ⟨C, hb⟩ := BX.Theory.book
  obtain ⟨u⟩ := (inferInstance : Nonempty BX.Basis)
  obtain ⟨b,hb⟩ := hb B T u
  let a := b.archive.marking
  let P : Pool B := {a}
  have hg : P.Gathers := by
    intro I U _ small
    obtain ⟨_,ec⟩ := B.exists_ec
    obtain ⟨r,hd,hl⟩ := hb.archive.home ec U small
    refine ⟨r,hd, fun m hm => ⟨a,rfl,?_⟩⟩
    have : m = fun _ => a := funext fun i => hm i
    rwa [this]
  obtain ⟨m,em,s,d,p,hs,hd,hp,hj⟩ := hg.weave hb.toValid (show a ∈ P from rfl)
  change m = a at em
  subst m
  exact ⟨p,s,d,b.archive,hp,hs,hd,hb.archive,
    (sup_assoc a _ _).trans (congrArg (a ⊔ ·) (sup_comm _ _)) ▸ hj⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
