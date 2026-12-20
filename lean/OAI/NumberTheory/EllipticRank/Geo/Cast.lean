module

public import OAI.NumberTheory.EllipticRank.Geo.Farm
public import OAI.NumberTheory.EllipticRank.Geo.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

abbrev Columns := Fin f.r.C
abbrev Rows := Fin f.r.R

/-- Panel copy index within batch: strand (bypass, phase) and z tile. -/
abbrev Patch := f.Strand × RID p

def tile (j : f.Patch) := f.r.assign j.1.1 j.2

variable (σ : Design p) (l : Layer p)

def sw := f.s.total l * f.r.side

def baseX (j : f.Patch) (i) :=
  f.s.level l + f.s.total l * f.r.cx σ j.1.1 j.2 i

def baseZ (j : f.Patch) (i) :=
  f.t.level l + f.s.total l * f.r.cz σ j.2 i

def normX (x : Point p.e.d) (i) := (x i - f.s.level l) / f.s.total l
def normY (y : Point p.e.d) (i) := (f.hop l - y i) / f.s.total l
def normZ (z : Point p.e.d) (i) := (z i - f.t.level l) / f.s.total l

/-- Relation in normalized coordinates for exact ballast sum. -/
theorem norm_sum (x y) : f.normX l x = f.normY l y + f.normZ l (x+y) := by
  funext i
  simp only [normX,normY,normZ,Pi.add_apply,f.level_hop]
  ring

theorem span_eq : f.spark l = f.r.t * f.sw l := by rw [spark,sw,Rise.span]; ring

theorem row_eq : (1+f.r.t)*f.sw l = f.s.total l * f.r.row := by
  rw [f.r.row_split,sw,Rise.span]
  ring

theorem base_eq (j) : f.baseZ σ l j = f.baseX σ l j + f.sparkCenter l (f.tile j) := by
  funext i
  simp only [baseZ,baseX,f.level_hop,Pi.add_apply,sparkCenter,tile,f.r.cx_eq]
  ring

variable (b : Batch p)

def tilesX (i : f.Columns) (j : f.Patch) :=
  f.farm b f.s i.val j.1 1 (Inside f.r.side (f.r.cx σ j.1.1 j.2))

def tilesY (r : f.Rows) (i : f.Columns) (u : f.r.YID) :=
  Set.range (fun d => f.fuel b ((r,i),u,d))

def tilesZ (r : f.Rows) (j : f.Patch) :=
  f.farm b f.t r.val j.1 f.r.h (Inside f.r.row (f.r.cz σ j.2))

/-- Activation panel; compare `beam` (`valid` in Geo/Parade). -/
abbrev lamp : Panel p.e p.stock where
  I := f.Columns
  R := f.Rows
  J := f.Patch
  T := f.r.YID
  tile := f.tile
  X := f.tilesX σ b
  Y := f.tilesY b
  Z := f.tilesZ σ b
  z := f.s.level b.1.1
  t := f.r.t
  tag := f.s.paint
  shift := f.i.stripe
  active := f.i.tag
  w := fun _ => f.sw b.1.1
  c := f.baseX σ b.1.1
  b := f.sparkCenter b.1.1
  fx := fun j x => - f.r.xScore σ j.1.1 j.2 (f.normX b.1.1 x)
  fy := fun u y => f.r.yScore u (f.normY b.1.1 y)
  fz := fun j z => - f.r.zScore σ j.1.1 j.2 (f.normZ b.1.1 z)

/- normalized cores -/
private theorem div_center {q c w a t : ℝ} (p : 0 < w)
    (h : |q - (c+w*a)| ≤ w*t/2) : |(q-c)/w-a| ≤ t/2 := by
  apply le_of_mul_le_mul_left _ p
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p,mul_sub,mul_div_cancel₀ _ p.ne',sub_sub,
    ←mul_div_assoc]
  exact h

theorem core_x {j : f.Patch} {x}
    (h : (((f.lamp σ b).rx j).core p.e.margin).Mem x) :
    Inside ((1-p.e.margin)*f.r.side) (f.r.cx σ j.1.1 j.2) (f.normX b.1.1 x) := by
  intro i
  apply div_center (by rises)
  rw [mul_left_comm _ (1-p.e.margin)]
  exact h i

theorem core_z {j : f.Patch} {z}
    (h : (((f.lamp σ b).rz j).core p.e.margin).Mem z) :
    Inside ((1-p.e.margin)*f.r.row) (f.r.cz σ j.2) (f.normZ b.1.1 z) := by
  intro i
  apply div_center (by rises)
  change |z i - f.baseZ σ b.1.1 j i| ≤ _
  rw [base_eq,mul_left_comm _ (1-p.e.margin),← f.row_eq]
  exact h i

theorem core_y_shift {u : f.r.YID} {y}
    (h : (((f.lamp σ b).ry u).core p.e.margin).Mem y) (i) :
    |y i - f.sparkCenter b.1.1 u i| ≤ (1-p.e.margin)*f.spark b.1.1/2 := by
  rw [f.span_eq]
  exact h i

theorem core_y {u : f.r.YID} {y}
    (h : (((f.lamp σ b).ry u).core p.e.margin).Mem y) :
    Inside ((1-p.e.margin)*f.r.span) (f.r.cy u) (f.normY b.1.1 y) := by
  intro i
  apply div_center (by rises)
  rw [←sub_sub,sub_right_comm,abs_sub_comm,mul_left_comm _ (1-p.e.margin)]
  exact f.core_y_shift σ b h i

end Step
end OAI.NumberTheory.EllipticRank.Geo
