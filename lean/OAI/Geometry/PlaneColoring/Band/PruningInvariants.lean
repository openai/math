module

public import OAI.Geometry.PlaneColoring.Band.ContextTree

/-! Additional static invariants for lexicographic pruning and charging. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes

variable {H : Cover} {s : Score H}

namespace Tree
variable (d : Tree)

/-- Positive answer in the current frame to the question on edge
into context m. -/
def Answer (v : View s) (m : Mark) : Prop :=
  ∃ a b, d.hit m (v.pipe a) ∧ d.hit m (v.pipe b) ∧ (d.twice m → a ≠ b)

def no (i : Ctx) : Bool :=
  !(d.get i).active && !((d.get i).parent == i)

/-- Most recent strictly prior positive mark, or root if none. -/
def prior (i : Ctx) : Mark := (d.get (d.get i).parent).keep

class PriorOK (d : Tree) : Prop where
  prior_anc {i} : d.valid i → d.anc (d.prior i) i
  prior_lt {i} : d.valid i → ((d.get i).active ∨ d.no i) →
    (d.prior i).toNat < i.toNat
  earlier {i m} : d.mark i m → m ≠ i → d.mark (d.prior i) m ∧ (d.prior i).toNat < i.toNat

end Tree

/-- If a no answer could flip to yes in another frame, some positive
answer up to this point must fail in that frame. -/
class PreferredFrames.Optimal {d : Tree} (p : PreferredFrames d s) : Prop where
  flip {v : View s} {j : Ctx} : d.anc j (p.ctx v) → d.no j → d.Answer v j →
    ∃ m, d.mark (d.prior j) m ∧ ¬ d.Answer v m

namespace Tree
variable (d : Tree)

abbrev MaskId := BitVec 24

def covers (k : MaskId) (p : Q) : Bool :=
  d.masks.row (k ++ p.idx).toNat

def charging (t : Ty) (k : MaskId) : Bool :=
  if k.ult 4 then t == 0 else k.ult 14 && t == 1

def complement (k : MaskId) : MaskId := k ^^^ 1

/-- Upon exhibiting a pivot angle with a mask hit, there cannot be
three distinct hits of the complementary mask. -/
class Capacity (d : Tree) (s : Score H) : Prop where
  excludes (v : View s) (k : MaskId) (r a b c : Ang) :
    charging v.ty k → d.covers k (v.pipe r) →
    d.covers (complement k) (v.pipe a) →
    d.covers (complement k) (v.pipe b) →
    d.covers (complement k) (v.pipe c) →
    a ≠ b → a ≠ c → b ≠ c → False

end Tree
end OAI.Geometry.PlaneColoring.Band
