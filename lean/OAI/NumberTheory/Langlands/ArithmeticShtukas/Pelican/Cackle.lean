module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Belt.AltoS
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour.Good.Bells

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail

/-! Radio across harnesses -/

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


@[instance_reducible]
def PairCell.bird {W : u.Awake F (small r)} :
    ∀ {i j}, PairCell W i j → Tusk.Bird u.flight i j
  | _,_,.pair _ k => ⟨k.palm,rfl⟩

namespace Tour

abbrev mate (t : Tour c u) :
    Tusk.Mate u.flight t.left.tusk t.right.tusk :=
  ⟨t.ax.antenna,t.ay.antenna⟩

namespace Harness

@[instance_reducible]
def twin :
    ∀ {v w} (_ : t.Harness v w), Tusk.Twin u.flight v.1 w.1
  | _,_,.base .. => .plain rfl
  | _,_,.extra _ _ k _ => .pair rfl rfl rfl k.palm

variable {v w} (k : t.Harness v w)
    (W : u.Awake (x.F ∪ y.F) (joint r))
    {i j} (b : PairCell t.wx.low i j) (m : c.X) (n : c.Y)

omit [GeneralizedBooleanAlgebra M] [Db.Law] [S.Pulls] [a.U.CI] [o.U.CI]
lemma bud_eq :
    (k.pair W).bud = k.twin.bud c.D.d := by cases k <;> rfl

abbrev radio :=
  (t.mate.film k.twin b.bird (c.xline m) (c.yline n)).wire

lemma transmits {v' w'} (k' : t.Harness v' w')
    (f : c.D.Send v.tag v'.tag) (g : c.D.Send w.tag w'.tag)
    (tr : (k.pair W).bud.Trades (k'.pair W).bud f.shoot g.shoot) :
    (k.radio b m n).Rel (k'.radio b m n)
      (t.left.tusk.curlTape i (c.xline m) (c.yline n) f).fire
      (t.right.tusk.curlTape j (c.xline m) (c.yline n) g).fire := by
  rw [bud_eq,bud_eq] at tr
  exact ((tr.tape.wl (t.ax.antenna.stamp.mul t.ay.antenna.stamp)).wr
    (t.mate.test b.bird (c.xline m) (c.yline n))).fire

end Harness
end Tour

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
