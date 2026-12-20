module

public import OAI.NumberTheory.EllipticRank.Geo.Beam
public import OAI.NumberTheory.EllipticRank.Housing.Pin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open scoped Step

abbrev Batch.j (b : Batch p) : Layer p := b.1.1
abbrev Flash.step (y : Flash p) : Step p := y.2.1
abbrev Flash.pitch (y : Flash p) : Pitch y.step := y.2.2
abbrev Flash.tile (y : Flash p) := y.pitch.2.1
abbrev Flash.grit (y : Flash p) := y.pitch.2.2

theorem Step.same_i {f g : Step p} (e : f.id = g.id) : f.i = g.i :=
  congrArg Block.hue (Step.same_a e)

/-- Stage slot in the given batch and state. -/
def Resident (b : Batch p) (s : Board p) (x : Slot p) :=
  b.Owns x ∧ x.node.s = s

namespace Flash

/-- Label has matching step ID; may have been designed at another context. -/
def Valid (y : Flash p) (f : Step p) := y.step.id = f.id

variable {f : Step p} {y : Flash p}

theorem good (y : Flash p) : GoodBrick p.e (flashBrick y) := p.fits.bricks (.inr y)

theorem Valid.active (h : y.Valid f) : (flashBrick y).active = f.i.tag :=
  congrArg Hue.tag (Step.same_i h)

theorem Valid.shift (h : y.Valid f) : (flashBrick y).shift = f.i.stripe :=
  congrArg Hue.stripe (Step.same_i h)

/-- Brick ballast box within displacement box with margin,
even across contexts. -/
theorem Valid.box (h : y.Valid f) (i) :
    |(flashBrick y).box.c i - f.hop y.1.j| + (flashBrick y).box.w i/2 ≤
      (1-p.cut) * f.bite y.1.j/2 := by
  have hop : y.step.hop y.1.j = f.hop y.1.j := by
    rw [Step.hop_bit,Step.hop_bit,show y.step.id = _ from h]
  have bite : y.step.bite y.1.j = f.bite y.1.j := by
    rw [Step.bite_bit,Step.bite_bit,show y.step.id = _ from h]
  rw [←hop, ←bite]
  exact y.step.aim_bound _ y.tile y.grit i

theorem Valid.tags (h : y.Valid f) {x z : Slot p} (hx : Resident y.1 f.s x) (hz : Resident y.1 f.t z)
    (i) : (p.stock.place z).tag i - (p.stock.place x).tag i = (flashBrick y).shift i := by
  rw [h.shift,hz.1.tag,hx.1.tag,hz.2,hx.2,f.paint,Pi.add_apply,add_sub_cancel_left]

theorem Valid.htags (h : y.Valid f) {x z : Slot p} (hx : Resident y.1 f.s x)
    (hz : Resident y.1 f.t z) (a : ℝ) (i) :
    ((p.stock.place z).withH a).tag i - ((p.stock.place x).withH a).tag i =
      (flashBrick y).shift i := by
  simp only [Cell.withH_tag]
  split
  · subst i; simp [h.shift]
  exact h.tags hx hz i

end Flash

abbrev ball (p : Stage) (i : Fin p.e.d) : Option (Axis p.e.d) := some (.inl i)

variable {q r : Momentum p.e.d} {t : ℝ}

private theorem strip {c w a x : ℝ} (hc : |c| ≤ p.e.M^2)
    (hw : 1/p.e.M ≤ w) (hw' : w ≤ p.e.dust)
    (hx : |x-a*c| ≤ a*(w/2)) (ha : |a-1| ≤ p.e.eps/p.e.s) :
    |x-c| ≤ w/2 + 1/p.e.M^2 := by
  have h₁ : |(a-1)*c| ≤ 1/p.e.M^3 := by rises [hc,ha]
  have h₂ : |(a-1)*w| ≤ 1/p.e.M^3 := by rises [hw,hw',ha]
  have h₃ : 2*(1/p.e.M^3) ≤ 1/p.e.M^2 := by rises
  rw [abs_le] at h₁ h₂ hx ⊢
  constructor <;> linarith only [h₁,h₂,h₃,hx]

theorem strip_brick {B : Brick p.e.d} (hb : GoodBrick p.e B) (hq : BrickCone p.e B q)
    (ha : Pinned p.e B q) (i) :
    |q (ball p i) - B.box.c i| ≤ B.box.w i/2 + 1/p.e.M^2 :=
  strip ((hb.far i).trans (by grows)) (hb.lo i) (hb.hi i) (hq.ball i) (ha.tight hb)

theorem strip_cell {x : Cell p.e.d} (hx : GoodCell p.e x)
    (hq : CellCone p.e x q t) (ha : |q none - 1| ≤ p.e.eps) (i) :
    |q (ball p i) - x.box.c i| ≤ x.box.w i/2 + 1/p.e.M^2 :=
  strip (by rises [hx.z_lo,hx.z_hi,hx.near i]) (hx.lo i) (hx.hi i) (hq.ball i)
    (ha.trans (by grows))

variable {f : Step p} {y : Flash p} {a : ℝ} {z : Slot p}

/-- Momentum can propagate backwards, into the wider zone. -/
theorem Flash.Valid.back (h : y.Valid f) (hz : Resident y.1 f.t z)
    (hr : BrickCone p.e (flashBrick y) r) (hp : Pinned p.e (flashBrick y) r)
    (hq : CellCone p.e ((p.stock.place z).withH a) (q+r) t)
    (one : (q+r) none = 1) :
    0 < q none ∧ ∃ g : Grid f.s, ∀ i, let b := (f.s.booth y.1.j g).box
      |q (ball p i) - q none * b.c i| ≤ q none * (b.w i/2) := by
  have height := (hr.ride p.valid y.good).end_height p.valid hp.1 one
  have qpos : 0 < q none := by
    cash only [height,show p.e.eps < 1 by grows]
  refine ⟨qpos, ?_⟩
  let j := y.1.j
  suffices zone : ∀ i, |q (ball p i) / q none - f.s.level j| ≤ f.s.total j / 2 by
    obtain ⟨g,hg⟩ := f.s.booth_cover j zone
    refine ⟨g,fun i => ?_⟩
    have law (x : ℝ) : q none * |x| = |q none * x| := by rw [abs_mul,abs_of_pos qpos]
    simpa only [law,mul_sub,
      mul_div_cancel₀ _ qpos.ne'] using mul_le_mul_of_nonneg_left (hg i) qpos.le
  intro i
  have endp : |q (ball p i) + r (ball p i) - f.t.level j| ≤ f.t.total j/2 := by
    rw [←hz.2]
    rw [hz.1.booth] at hq
    have term := hq.ball i
    rw [one,one_mul,one_mul] at term
    change |q (ball p i) + _ - z.node.s.center j z.node.grid i| ≤ z.node.s.width j/2 at term
    cash only [term,z.node.s.center_bound j z.node.grid i]
  have fuel : |r (ball p i) - f.hop j| ≤ (1-p.cut) * f.bite j/2 + 1/p.e.M^2 := by
    cash only [strip_brick y.good hr hp i,h.box i]
  have ht : |(q none - 1)*f.s.level j| ≤ 1/p.e.M^2 := by rises [height]
  have wt : |(q none - 1)*f.s.total j| ≤ 1/p.e.M^2 := by rises [height]
  have margin : 10*(1/p.e.M^2) ≤ p.cut*f.bite j := by rises
  rw [abs_le] at endp fuel ht wt ⊢
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ qpos]
    linarith only [endp, fuel, ht, wt, margin, f.total_bite j, f.level_hop j]
  · rw [sub_le_iff_le_add,div_le_iff₀ qpos]
    linarith only [endp, fuel, ht, wt, margin, f.total_bite j, f.level_hop j]

end OAI.NumberTheory.EllipticRank.Geo
