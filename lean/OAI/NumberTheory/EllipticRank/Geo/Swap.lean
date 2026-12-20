module

public import OAI.NumberTheory.EllipticRank.Geo.Lanes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW

variable {p : Stage}

namespace Step

variable {f g : Step p}

theorem same_a (e : f.id = g.id) : f.a = g.a := congrArg PortID.block e

theorem same_bit (e : f.id = g.id) : f.r.bit = g.r.bit := congrArg PortID.bit e

theorem same_I (e : f.id = g.id) : f.r.I = g.r.I := congrArg p.width (same_bit e)

end Step

namespace Block
variable {a b : Block} {x y z : Celluloid p}

/-- Change this block to target's code. -/
def mix (a : Block) (x z : Celluloid p) := a.put (a.read z) x

@[simp] theorem read_mix (a : Block) (x z : Celluloid p) :
    a.read (a.mix x z) = a.read z := a.read_put (a.bound z) x

@[simp] theorem wipe_mix (a : Block) (x z : Celluloid p) :
    a.wipe (a.mix x z) = a.wipe x := a.wipe_put ..

def Link (a b : Block) (x z : Celluloid p) := b.mix (a.mix x z) z = z

theorem Compat.link (h : a.Compat b) : a.Link b x z ↔ b.Link a x z := by
  unfold Link mix
  rw [h.swap]

/-- Can make two changes to reach the target, via y, iff
making each change from target codes succeeds and y is the resulting intermediate. -/
theorem Compat.bridge (h : a.Compat b) :
    a.wipe x = a.wipe y ∧ b.wipe y = b.wipe z ↔ a.Link b x z ∧ y = a.mix x z := by
  constructor
  · rintro ⟨g,e⟩
    have m : y = a.mix x z := by
      rw [mix,←h.read e]
      exact (wipe_eq_iff.mp g).symm
    subst y
    exact ⟨wipe_eq_iff.mp e,rfl⟩
  · rintro ⟨l,rfl⟩
    exact ⟨(wipe_mix ..).symm,wipe_eq_iff.mpr l⟩

end Block

/-- Compatible square of steps. -/
structure Diamond (f g f' g' : Step p) : Prop where
  src : f.s = g.s
  dst : g'.t = f'.t
  west : f.t = g'.s
  east : g.t = f'.s
  fid : f'.id = f.id
  gid : g'.id = g.id
  compat : f.a.Compat g.a

namespace Diamond
variable {f g f' g' : Step p}

theorem make (e : f.s = g.s) (ne : f.i ≠ g.i) :
    Diamond f g (f.slide g.i ne) (g.slide f.i ne.symm) :=
  ⟨e, by
    rw [Step.slide_t,Step.slide_t]
    unfold Step.t
    rw [e, Board.push_comm],
   congrArg (fun s => Board.push s f.i 1) e,
   congrArg (fun s => Board.push s g.i 1) e.symm,
   f.slide_id .., g.slide_id .., by
     unfold Step.a
     rw [←e]
     exact Geo.compat f.active (by rw [e]; exact g.active) ne⟩

theorem flip (d : Diamond f g f' g') : Diamond g f g' f' :=
  ⟨d.src.symm,d.dst.symm,d.east,d.west,d.gid,d.fid,d.compat.symm⟩

theorem on_mix (d : Diamond f g f' g') {x z} (hx : On f.s x) (hz : On g'.t z) :
    On f.t (f.a.mix x z) := by
  refine f.source.put f.target hx ?_
  rw [d.dst] at hz
  rw [← Step.same_a d.fid, ← Step.same_I d.fid]
  exact f'.target.lt hz

end Diamond

end OAI.NumberTheory.EllipticRank.Geo
