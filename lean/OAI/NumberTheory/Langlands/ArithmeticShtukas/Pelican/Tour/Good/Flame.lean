module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Harness
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Unfold

/-!
# Horizontal signals to the crease
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


open Hall

namespace Tour.Good

variable (h : t.Good δ) {v w} (k : t.Harness v w)
    {i j} (b : PairCell t.wx.low i j) (m : c.X)

abbrev point := corner (x.deg s d) m.1

abbrev torchTick := (g.inlet.viewAt (point m)).comp (h.torch k)

abbrev tinyTick :=
  ((h.mark k).inlet t.ax.antenna t.wx).view t.wx.low (squeeze r) (c.xline m)

abbrev wick :=
  tip (h.torchTick k m) (largeVert i) b.puff.signal

abbrev sparkTop :=
  tip (t.ax.antenna.view t.wx.top (squeeze r) (c.xline m)) (largeVert i) b.puff.signal

/-- The relevant signal at tick, after folding. -/
@[instance_reducible]
def spark := match v.1.left with
  | none => sparkTop b m
  | some _ => tip (h.tinyTick k m) (smallVert i) b.signal

lemma zip_margin :
    Zip g.inlet (h.wick k b m) (h.spark k b m)
      (h.left.margin v.1 i m) (h.right.margin w.1 j m) := by
  have z := h.zip_fold b
  have f := h.left.fold_ok i
  have ft : (h.tinyTick k m).Fits := (h.sx.inlet (h.mark k)).view_fits _
  cases k with
  | base =>
    simp only [Camp.Good.margin, Camp.Good.crease, map_one]
    exact Zip.refl
  | extra y x k hp =>
    have p := z.leg ft f
    simp only [Camp.Good.margin,Camp.Good.crease]
    let l := Harness.extra (t := t) y x k hp
    have tEq : h.torchTick l m = (h.tinyTick l m).comp t.k.k :=
      (Leg.comp_assoc (g.inlet.viewAt (point m))
        ((h.mark l).tiny t.ax.antenna t.wx) t.k.k).symm
    rw [←push_vert,←push_vert,←push_comp,←push_comp,wick,tEq,tip_comp]
    exact p


abbrev flame := tip (h.tow k) (t.left.lineItem v.1 i m) (h.spark k b m)

abbrev snoop := (pairPier e y.F).viewAt (point m)

abbrev light :=
  tip ((snoop m).comp (h.legS k)) (largeVert i) b.puff.signal

lemma zip_flame :
    Zip t.wy.top.pier (h.light k b m) (h.flame k b m)
      (push v.1.carry (h.left.margin v.1 i m))
      (push w.1.carry (h.right.margin w.1 j m)) := by
  have e : (snoop m).comp (h.legS k) = (h.tow k).comp (h.torchTick k m) := by
    unfold torchTick
    rw [← Leg.comp_assoc,Leg.viewAt_raise,Leg.comp_assoc]
  have f : (h.tow k).Fits := h.sy.L_fits _
  have u := (h.zip_margin k b m).leg f (h.left.margin_ok _ _ _)
  rw [h.tow_left,h.tow_right] at u
  have a : (h.torchTick k m).a.ob (largeVert i) = t.left.focal v.1 m (largeVert i) := by
    rw [torchTick,Leg.comp,h.torch_left]; rfl
  rw [light,e,tip_comp,a]
  exact u

end Tour.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
