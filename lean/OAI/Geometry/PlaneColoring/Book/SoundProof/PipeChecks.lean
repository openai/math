module

public import OAI.Geometry.PlaneColoring.Book.SoundProof.FrameChecks
public import OAI.Geometry.PlaneColoring.Book.SoundProof.Witness
public import OAI.Geometry.PlaneColoring.Book.AtlasProof.Symmetry

/-!
Checks for Book pipe indices and spines.

* For action by a stabilizer, check local data (source half, activity,
  near). Use short lists to move token sets. If active, also check a
  residual transform identifies the return indices — by the local
  lemma this will identify the destination halves too.
* Similarly, going to a return pipe requires consistency for near and
  a residual transform for the twice-returned index.
* For index injectivity, an auxiliary table gives an ordering by full
  decoded data.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.SoundProof
open AtlasProof

/-- Letter and heat on one side of a turned half. -/
def face (g : GI) (p : Q) (b : Bool) : BitVec 7 :=
  let side := b ^^ g.rev
  g.color (p.letter side) ++ BitVec.ofBool (p.heat side)

def halfKey (p : Q) (g : GI) (tokens : BitVec 64) : BitVec 126 :=
  sigKey g p.ty ++ face g p false ++ face g p true ++ tokens

def pipeKey (p : Q) : BitVec 259 :=
  halfKey p 0 p.recv ++ p.near ++ BitVec.ofBool p.on ++
    (if p.on then halfKey p.back p.g p.spent else 0)

/-- Three slots, with zero for absent. -/
def tokens (p : Q) : Mask × Mask × Mask := tokenTable.row p.toNat

def Has (p : Q) (m : Mask) : Prop :=
  let t := tokens p
  m ≠ 0 ∧ (m = t.1 ∨ m = t.2.1 ∨ m = t.2.2)

def Push (g : GI) (p q : Q) : Prop :=
  let t := tokens p
  let ok := fun m => m ≠ 0 → Has q (g.color m)
  ok t.1 ∧ ok t.2.1 ∧ ok t.2.2

def Via (p : Q) (g : GI) (q : Q) : Prop :=
  g.stab p.ty ∧ g.q p = q

/-- Action check on one pipe and stabilizer index. -/
def Action (p : Q) (g : GI) : Prop :=
  let q := g.q p
  p.valid → g.stab p.ty →
    q.valid ∧
    face g p false = face 0 q false ∧ face g p true = face 0 q true ∧
    Push g p q ∧ Push g.inv q p ∧
    q.on = p.on ∧ q.near = g.color p.near ∧
    (p.on →
      Via p.back (q.g.inv.comp (g.comp p.g)) q.back ∧ q.sp = p.sp)

/-- Stock local assertions. -/
def Local (p : Q) : Prop :=
  let w := orient.row p.toNat
  p.g.valid ∧ p.g.rev = false ∧ p.sp.valid ∧
  (p.on →
    p.valid ∧ p.back.on ∧
    p.pal = p.g.color p.back.ty.pal ∧
    p.back.near = p.g.inv.color p.near ∧
    p.back.sp = p.sp ∧
    Via p (p.back.g.inv.comp p.g.inv) p.back.back ∧
    Via p w.2 (p.sp.pivot w.1))

def rank (p : Q) : Nat := (ordinal.row p.toNat).toNat

structure PipeChecks : Prop where
  stock : ∀ p : Q,
    Local p ∧
    (p.valid → rank p < listed.size ∧ listed.row (rank p) = p)
  spines : ∀ (s : Spine) (b : Bool), s.valid →
    (s.pivot b).on ∧ (s.pivot b).sp = s ∧
    s.pivot true = (s.pivot false).back ∧ s.g true = (s.pivot false).g
  masks : ∀ (p : Q) (m : Mask),
    (p.recv.getLsbD m.toNat ↔ Has p m) ∧
    (p.spent.getLsbD m.toNat ↔ p.on ∧ Has p.back (p.g.inv.color m))
  short : ∀ (t : Ty) (k : BitVec 4) (i : BitVec 10),
    Action (t ++ i) (sym t (k.setWidth 7))
  long : ∀ (k : SymId) (i : BitVec 10),
    Action ((2 : Ty) ++ i) (sym 2 k)
  strict : ∀ i : Nat, i < listed.size - 1 →
    pipeKey (listed.row i) < pipeKey (listed.row (i+1))

end OAI.Geometry.PlaneColoring.Book.SoundProof
