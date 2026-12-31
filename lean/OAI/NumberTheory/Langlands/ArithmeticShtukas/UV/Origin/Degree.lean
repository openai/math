module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Pledge

/-!
# Joint URI pledge graduation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Notary
open scoped _root_.Topology

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape} {I : Type} {W : I → WireSys B.N}

variable (z : Origin l a) (f : Pose l) (x : ℕ)

variable (r s : Mission.Run W o l (fun _ => a))

/-- Two missions admit grade receipts for each pledge and (at least one)
common receipt. Used for single-mission as well as joint G authorization. -/
structure Degree (U : UFrame I) (w : I → Sigils) : Prop where
  left : z.Grade f x r U w (fun i => z.pledge f x (r i) (w i))
  right : z.Grade f x s U w (fun i => z.pledge f x (s i) (w i))
  common : ∃ p, z.Grade f x r U w p ∧ z.Grade f x s U w p

variable {z f x r s} {U : UFrame I} {w : I → Sigils}

lemma Degree.symm (d : z.Degree f x r s U w) : z.Degree f x s r U w :=
  ⟨d.right,d.left,d.common.imp fun _ h => h.symm⟩

lemma Degree.self (d : z.Degree f x r s U w) : z.Degree f x r r U w :=
  ⟨d.left,d.left,_,d.left,d.left⟩

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
