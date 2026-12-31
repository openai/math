module

public import OAI.Geometry.PlaneColoring.Band.ContextTree
public import OAI.Geometry.PlaneColoring.Angular.Tune

/-! Reading at a single node in context. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular
variable {H : Cover} {s : Score H} {d : Tree}

namespace PreferredFrames

structure Config (p : PreferredFrames d s) where
  i : Ctx
  v : View s
  fits : p.fits v i

def nodeParams (d : Tree) : Params Ctx Q Mark where
  used _ j := j == 0
  ty i _ := d.ty i
  rev _ _ := false
  pipe _ _ x := x
  useA _ := false
  zone _ _ := ⟨0, 0⟩
  mark := d.mark
  hit _ := d.hit
  twice _ := d.twice

variable [d.Good]

def node (p : PreferredFrames d s) : Setup s Ctx Q Mark where
  toParams := nodeParams d
  Config := p.Config
  key c := c.i
  view c _ := c.v
  ambient c := c.v.f
  read c := c.v.pipe
  ty_ok c _ _ := c.fits.ty
  rev_ok c _ _ := by cases c.v.f.rev <;> rfl
  pipe_ok _ _ _ _ := rfl
  pins_ok _ h := by cases h
  zone_ok _ _ := rfl
  mark_ok c _ h := by
    obtain ⟨a, b, ha, hb, hn⟩ := c.fits.mark h
    exact ⟨a, ha, fun ht => ⟨b, (hn ht).symm, hb⟩⟩

variable {p : PreferredFrames d s} {i : Ctx}

theorem node_has : p.node.Has i ↔ ∃ v, p.fits v i := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_, c.fits⟩
  · rintro ⟨_,h⟩
    exact ⟨⟨_,_,h⟩, rfl⟩

theorem node_sym {x} :
    p.node.Sym i x ↔ ∃ v a, p.fits v i ∧ v.pipe a = x := by
  constructor
  · rintro ⟨c,a,rfl,rfl⟩
    exact ⟨_, a, c.fits, rfl⟩
  · rintro ⟨_,a,h,rfl⟩
    exact ⟨⟨_,_,h⟩, a, rfl, rfl⟩

theorem node_pair {x k y} :
    p.node.Pair i x k y ↔
      ∃ v a b, p.fits v i ∧ v.pipe a = x ∧ v.gap a b = k ∧ v.pipe b = y := by
  constructor
  · rintro ⟨c,a,b,rfl,rfl,rfl,rfl⟩
    exact ⟨_, a, b, c.fits, rfl, rfl, rfl⟩
  · rintro ⟨_,a,b,h,rfl,rfl,rfl⟩
    exact ⟨⟨_,_,h⟩, a, b, rfl, rfl, rfl, rfl⟩

theorem node_beat {j t z} :
    p.node.Beat i j t z ↔
      j = 0 ∧ z = ⟨0, 0⟩ ∧ ∃ v a, p.fits v i ∧ tune v a = t := by
  constructor
  · rintro ⟨hj,c,a,rfl,rfl,rfl⟩
    exact ⟨beq_iff_eq.mp hj, rfl, _, a, c.fits, rfl⟩
  · rintro ⟨rfl,rfl,_,a,h,rfl⟩
    exact ⟨rfl, ⟨_,_,h⟩, a, rfl, rfl, rfl⟩

end PreferredFrames
end OAI.Geometry.PlaneColoring.Band
