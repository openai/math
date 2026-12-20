module

public import OAI.NumberTheory.EllipticRank.Geo.Recipe
public import OAI.NumberTheory.EllipticRank.Geo.Decoder

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open scoped Step

def Step.posX (f : Step p) (x : Node p) := f.r.boosted (f.pass x.tape) (x.loc 1)
def Step.posZ (f : Step p) (x : Node p) := f.r.boosted (f.pass x.tape) (x.loc f.r.h)
def posY (y : Flash p) := y.step.ysignal y.tile y.grit

theorem Step.posX_bound (f : Step p) (x i) : |f.posX x i| ≤ 5 :=
  f.r.boosted_bound _ i ((x.loc_bound _ (by grows)).trans (by norm_num))

theorem Step.posZ_bound (f : Step p) (x i) : |f.posZ x i| ≤ 5 :=
  f.r.boosted_bound _ i ((x.loc_bound _ (by grows)).trans (by linarith [f.r.h_rule.2]))

theorem posY_bound (y : Flash p) (i) : |posY y i| ≤ 1 := y.step.ysignal_bound ..

variable {q r : Momentum p.e.d} {a : ℝ}

theorem Resident.strip {b : Batch p} {s : Board p} {x : Slot p}
    (hx : Resident b s x) (ha : |a| ≤ 1)
    (hq : CellCone p.e ((p.stock.place x).withH a) q)
    (ht : |q none - 1| ≤ p.e.eps) (i) {u w} (hw : s.total b.j = u*w) :
    |q (ball p i) - (s.level b.j + u*x.node.loc w i)| ≤ s.width b.j/2 + 1/p.e.M^2 := by
  obtain ⟨own,rfl⟩ := hx
  have g := strip_cell (p.fits.good p.valid ha x) hq ht i
  rw [own.booth] at g
  change |q (ball p i) - (x.node.s.level b.j + u*Apex.knot w (x.node.grid i))| ≤ _
  rw [←knot_mul,←hw]; exact g

/-- Approximate momentum relation on boosted center coordinates for
an admissible path with a flash designed for this very step. -/
theorem Recipe.Path.speed {f : Step p} {x z : Slot p} {y : Flash p} (h : Path f x y z)
    (e : y.step = f) (ha : |a| ≤ 1)
    (hx : CellCone p.e ((p.stock.place x).withH a) q)
    (hy : BrickCone p.e (flashBrick y) r)
    (hz : CellCone p.e ((p.stock.place z).withH a) (q+r))
    (one : (q+r) none = 1) (i) :
    |f.posX x.node i - (f.posZ z.node i + posY y i)| ≤ p.e.s^2 := by
  let j := y.1.j
  have pin := pin_step p.valid (p.fits.good p.valid ha x) y.good hx hy hz one
    (h.valid.htags h.src h.dst a _)
  have ex := h.src.strip ha hx ((hy.ride p.valid y.good).end_height p.valid pin.1 one)
    i (mul_one _).symm
  have ez := h.dst.strip ha hz (by rw [one,sub_self,abs_zero]; exact p.valid.eps_pos.le)
    i ((f.total_h _).trans (mul_comm ..))
  rw [Pi.add_apply,f.level_hop] at ez
  have ey : |r (ball p i) - (f.hop j - f.s.total j * posY y i)| ≤ f.grain j/2 + 1/p.e.M^2 := by
    rw [←e]
    exact strip_brick y.good hy pin i
  have gap : f.s.width j/2 + f.t.width j/2 + f.grain j/2 + 3*(1/p.e.M^2) ≤
      f.s.total j * p.e.s^2 := by rises
  unfold Step.posX Step.posZ Rise.boosted
  rw [show f.pass x.node.tape = f.pass z.node.tape from h.pass]
  rw [abs_le] at ex ey ez ⊢
  have pos : 0 < f.s.total j := by rises
  constructor <;> apply (mul_le_mul_iff_right₀ pos).mp <;> linarith only [ex,ey,ez,gap]

end OAI.NumberTheory.EllipticRank.Geo
