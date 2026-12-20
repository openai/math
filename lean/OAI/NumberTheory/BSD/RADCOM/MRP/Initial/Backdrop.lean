module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Statement
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Widen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open Sheet

variable {J Λ : Type}

/-- Mid stack and grade stack on kept sectors. Arrows for the slices,
in order coefficient ⊗ site. -/
structure Backdrop (C : Sheet) [Fintype Λ] (keep : Record J → Λ → Prop) where
  mid : (r : Record J) → C.Stack {s // keep r s}
  stack : (r : Record J) → C.Stack {s // keep r s}
  u : Record J → C.Arr
  v : Record J → C.Arr

namespace Backdrop

variable {C : Sheet} [C.Tensor]
  [Fintype J] [Fintype Λ] {keep : Record J → Λ → Prop}
  (b : Backdrop C keep) (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)

/-- Display on all sectors; swap to standard host order. -/
def display [∀ r, DecidablePred (keep r)] : Display t X π where
  Y r := (b.stack r).widen
  slice r :=
    ⟨t.Z * X.total, (b.mid r).total, (b.stack r).total, X.total.swap t.Z ⊚ b.u r, b.v r⟩

variable [C.Rectangle]

/-- A kept sector tensors a site slice with its coefficient. -/
structure Shows (r : Record J) (s : {s // keep r s}) (p : C.Slice) : Prop where
  valid : p.Valid
  host : p.host = t.Z
  hi : p.hi = t.siteHi (π s) r
  lo : p.lo = t.siteLo (π s) r
  mid : (b.mid r).part s = X.part s * p.mid
  obj : (b.stack r).part s = X.part s * p.obj
  u : b.u r ⊚ (b.mid r).inc s = X.inc s * p.i
  v : b.v r ⊚ (b.mid r).inc s = (b.stack r).inc s ⊚ (X.part s).id * p.p

structure Valid : Prop where
  test : t.Valid
  u (r) : b.u r :ₒ (b.mid r).total ⟶ X.total * t.Z
  v (r) : b.v r :ₒ (b.mid r).total ⟶ (b.stack r).total
  kept (r s) : ∃ p, b.Shows t X π r s p
  drop_hi (r s) : ¬ keep r s → t.siteHi (π s) r = ⊥
  drop_lo (r s) : ¬ keep r s → t.siteLo (π s) r = ⊥

end Backdrop
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
