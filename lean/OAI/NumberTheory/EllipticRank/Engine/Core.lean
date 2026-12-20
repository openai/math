module
public import OAI.NumberTheory.EllipticRank.Engine.Syntax
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

abbrev AlphabetH := Hy Alphabet
variable (s : AlphabetH)
@[internal] def tags : NSA.Obj.{1} := ★(s.Tag)
abbrev Tag : Type 1 := tags s
@[internal] def targets : NSA.Obj.{1} := ★(s.Target)
abbrev Target : Type 1 := targets s
@[internal] def owners : NSA.Obj.{1} := ★(s.Owner)
abbrev Owner : Type 1 := owners s
@[internal] def stores : NSA.Obj.{1} := ★(s.Store)
abbrev Store : Type 1 := stores s
@[internal] def keys : NSA.Obj.{1} := ★(s.Key)
abbrev Key : Type 1 := keys s
@[internal] def claims : NSA.Obj.{1} := ★(s.Claim)
abbrev Claim : Type 1 := claims s
@[internal] def sockets : NSA.Obj.{1} := ★(s.Socket)

/-- Self-embedding of memory; for renaming variables. -/
abbrev Socket : Type 1 := sockets s
@[internal] def ops : NSA.Obj.{1} := ★(s.Op)
abbrev Op : Type 1 := ops s

/-- A system of constraints (claims on expressions). -/
abbrev Guard : Type 1 := HFinset (claims s)
abbrev Board : Type 1 := HFinset (owners s)

variable {s}

@[internal] def coefs (k : Tag s) (a : Target s) : NSA.Obj.{0} := ★(s.Coef k a)
abbrev Coef (k : Tag s) (a : Target s) : Type := coefs k a

@[internal] def sensors (a : Target s) : NSA.Obj.{1} := ★(s.Sensor a)
abbrev Sensor (a : Target s) : Type 1 := sensors a

@[internal] def exprs (a : Target s) : NSA.Obj.{1} := ★(s.Expr a)

/-- A linear expression in variables indexed by keys. -/
abbrev Expr (a : Target s) : Type 1 := exprs a

@[internal] def maps (a b : Target s) : NSA.Obj.{1} := ★(s.WireMap a b)
abbrev WireMap (a b : Target s) : Type 1 := maps a b

open Lean in
local macro "liftAdd" t:term : command => do
  `(
    instance : Zero $t := ⟨★(0)⟩
    instance : Add $t := ⟨fun x y => ★(x+y)⟩
    instance : Neg $t := ⟨fun x => ★(-x)⟩
    instance : Sub $t := ⟨fun x y => ★(x-y)⟩
    instance : AddCommGroup $t where
      nsmul := nsmulRec
      zsmul := zsmulRec
      sub_eq_add_neg := by standardize; exact sub_eq_add_neg
      zero_add := by standardize; exact zero_add
      add_zero := by standardize; exact add_zero
      add_assoc := by standardize; exact add_assoc
      add_comm := by standardize; exact add_comm
      neg_add_cancel := by standardize; exact neg_add_cancel)

section
variable (k : Tag s) (a b : Target s)
liftAdd (Coef k a)
liftAdd (Expr a)
liftAdd (Op s)
liftAdd (WireMap a b)
end
