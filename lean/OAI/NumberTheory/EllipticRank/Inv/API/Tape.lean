module

public import OAI.NumberTheory.EllipticRank.Inv.API.Functor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

/-- Block on a fixed context. -/
structure Tape (c : Ctx α) (P : Ports) where
  s : c.I → ℝ
  t : Test P c.Ω

variable {c d : Ctx α}

namespace Tape

def block (x : Tape c P) : Block α P := ⟨c,x.s,x.t⟩

/-- Total reads requested (includes starts). -/
def scene (x : Tape c P) : Test P c.Ω := c.reveals x.s + x.t

@[slot_simp] theorem slots_block (x : Tape c P) :
    x.block.slots = c.toSlotList := rfl

def prod (x : Tape c P) (y : Tape d P) : Tape (c.prod d) P :=
  ⟨Sum.elim x.s y.s,x.t.pull Prod.fst + y.t.pull Prod.snd⟩

theorem prod_block (x : Tape c P) (y : Tape d P) :
    (x.prod y).block = x.block.prod y.block := rfl

variable (c)

/-- Only starts. -/
def blank (s : c.I → ℝ) : Tape c P := ⟨s,0⟩

/-- Constant starts. Depth zero gives the zero tape. -/
def step (a : ℝ) : Tape c P := blank c fun _ => a

instance : Zero (Tape c P) := ⟨step c 0⟩

theorem zero_block : (0 : Tape c P).block = .noop c := rfl

/-- Zero starts. -/
def play (t : Test P c.Ω) : Tape c P := ⟨0,t⟩

/-- One exact read, with zero starts. -/
def tap (a : ℝ) {X : Type} (f : c.Ω → X) : Tape c P := play c (Test.exact a f)

end Tape

def Block.tape (A : Block α P) : Tape A.c P := ⟨A.s,A.t⟩

variable {K : Clock}

namespace Db

/-- Tape price. -/
def fare (p : Db α K) (v) (x : Tape c (K.ports v)) : ℝ := p.cost v x.block

variable {p : Db α K}

theorem Invariant.fare_mono (h : p.Invariant) {v} {x y : Tape c (K.ports v)}
    (l : x.scene ≤ y.scene) : p.fare v x ≤ p.fare v y :=
  h.mono _ _ l

/-- Stitching bound. Add depths for matched reads (second side exact; tape cold). -/
theorem LocalCore.merge (h : p.LocalCore c) {v} {x z : Tape c (K.ports v)}
    {y : Tape c Clock.dry} (l : x.scene.Stitch y.scene z.scene) :
    p.fare v z ≤ p.fare v x + p.fare none y :=
  h.stitch l

theorem LocalCore.fare_zero (h : p.LocalCore c) (v) :
    p.fare v (0 : Tape c _) = 0 :=
  h.zero v

theorem LocalCore.fare_step (h : p.LocalCore c) (a b : ℝ) (ha : 0 ≤ a) :
    p.fare none (.step c (a*b)) = a * p.fare none (.step c b) :=
  h.scale a ha (fun _ => b) 0

theorem LocalCore.fare_tap (h : p.LocalCore c) (a : ℝ) (ha : 0 ≤ a)
    {X : Type} (f : c.Ω → X) :
    p.fare none (.tap c a f) = a * p.ent c f := by
  have h := h.scale a ha 0 (.exact 1 f)
  rw [smul_zero, Test.exact_retime, mul_one] at h
  exact h

end Db

end OAI.NumberTheory.EllipticRank.Gems
