module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Bandolier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Income

/-! Coffer — matching receipts at the header -/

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

variable {δ : ℝ} {t : Tour c u}


open Dace Cache Brine

namespace Camp.Belt

variable (b : p.Belt) (i : c.D.Input a) (m : c.X) (n : c.Y)

abbrev bigCell := larger (decode i)
abbrev seedCell := Bill.seed y.F (bigCell i)

abbrev pocket : LotBatch a :=
  p.trolley.joint (seedCell i) (b.good.payX m) (b.good.payY n)

abbrev cost : Qty :=
  p.trolley.label (seedCell i) (b.good.payX m) (b.good.payY n)

lemma cost_eq :
    Dace.price (b.test i m n) (header p.candle) = b.cost i m n := by
  rw [show header p.candle = p.key.cell from rfl,b.price]
  have a : ((b.good.payX m).val.tag.width) = Booking.rate x s d m.1 :=
    (b.good.dx.good .cache).width (c.xline m)
  have j : ((b.good.payY n).val.tag.width) = Booking.rate y s d n.1 :=
    (b.good.dy.good .big).width (c.yline n)
  erw [cost, Trolley.label,a,j]
  dsimp only [Course.costX]
  rw [show p.key.1.xword.width = 0 from rfl,add_zero]
  rfl


local infixl:70 " ☆ " => Batch.mul

abbrev xstamp (p : Camp c a) := p.ax.stamp
abbrev ystamp (p : Camp c a) := p.ay.stamp
abbrev bean := (Bow.inside (decode i)).box
abbrev leaf (p : Camp c a) := p.trolley.sat.box
abbrev headBox := Dace.box (b.test i m n) (header p.candle)

omit [GeneralizedBooleanAlgebra M] [Db.Law] in
lemma leaf_eq : (Bow.inside (header p.candle)).box = leaf p := by
  have e : p.candle.w = p.moon.w := by
    funext j; exact Finset.empty_union _
  exact congrArg (fun t => Batch.word t _) e

lemma box_eq :
    b.headBox i m n = xstamp p ☆ ystamp p ☆ leaf p ☆ (bean i ☆
      p.ax.reel.packet (c.xline m) ☆ p.ay.reel.packet (c.yline n)) := by
  rw [← leaf_eq]
  rfl

lemma grade_eq : grades (b.pocket i m n) = grades (b.headBox i m n) := by
  rw [box_eq]
  exact grades_root ..

lemma weight_eq :
    weight a.bow.M (b.pocket i m n) = weight a.bow.M (b.headBox i m n) := by
  rw [box_eq]
  exact weight_root ..

abbrev collect := b.row.map (b.lens i m n).h
abbrev cash := b.tab.2.pays (b.test i m n) (b.wide i m n p.key)

lemma rich : Cache.Rich c.Ω a.br.metal (b.collect i m n) :=
  (b.cash i m n).rich

lemma voucher {R : Row M a.br.C.Obj} {A B} {s : Spot (value (a := a) B) A}
    (u : R.src ≅ A)
    (f : Tape a.bow.M B (b.pocket i m n))
    (h : Latch a.bow.M (b.pocket i m n) (b.headBox i m n)) (v : h.Inverts a.U)
    (rose : Rose p.terms.recipe c.Ω (b.cost i m n) R s u.hom f)
    {word} (w : Written s (b.hit i m n p.key) (f.seq h.hom).fire word) :
    PaySrc R (b.collect i m n) (sig u * word) := by
  obtain ⟨g,rfl,se⟩ := w
  rw [← b.cost_eq] at rose
  rw [← sig_trans]
  apply paySrc_of_visa
  exact (b.cash i m n).pays h _ rose (b.grade_eq i m n) (b.weight_eq i m n) v se

end Camp.Belt

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
