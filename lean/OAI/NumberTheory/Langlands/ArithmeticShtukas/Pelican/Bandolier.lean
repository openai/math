module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tab
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tusk.PrawnLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Anvil

/-! Bandolier: tab, slot kit and sensors -/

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


open Dace

namespace Camp

abbrev tusk (p : Camp c a) : Tusk a.bow r x.F y.F (x.deg s d) (y.deg s d) :=
  ⟨c.D.d,p.ax,p.ay⟩

structure Belt (p : Camp c a) where
  good : p.Good
  tab : p.Tab
  tusk : p.tusk.Ready


open Cuisine Tide

omit [Db.Law] [Fuel] [S.Pulls] [a.U.CI] in
lemma Good.tusk_ready (h : p.Good)
    (yes : ∃ s, Tide.Ready (x := a.raw) a.U a.btn s (x.twin y) a.recd) :
    p.tusk.Ready := by
  obtain ⟨_,k⟩ := yes
  exact ⟨(h.dx.good .big).sleek,(h.dy.good .big).sleek,
    (k.onTokens.and k.split).mono fun _ w => Graded.soloSlot w.1 w.2⟩

namespace Belt

variable (b : p.Belt)

abbrev row := b.tab.row

variable (i : c.D.Input a) (m : c.X) (n : c.Y)

abbrev test : JointTest a (x.twin y) :=
  b.tusk.packet (decode i) (c.xline m) (c.yline n)

abbrev sensor := b.tab.1.sensor (b.test i m n)

omit [Fuel] [S.Pulls] [a.U.CI] in
lemma ok : (b.sensor i m n).Good := b.tab.2.good _

end Belt
end Camp

theorem Tour.Good.belt [KeeperLaw] [ArchLaw] (h : t.Good δ)
    (f : t.booking.Funds c.σ) :
    ∃ W, ∃ (b : t.left.Belt) (b' : t.right.Belt), Receipts W t b.row b'.row := by
  obtain ⟨W,x,y,r⟩ := h.tabs f
  exact ⟨W,⟨h.left,x,h.left.tusk_ready f.readyLeft⟩,
    ⟨h.right,y,h.right.tusk_ready f.readyRight⟩,r⟩


namespace Camp.Belt

variable (b : p.Belt) (i : c.D.Input a) (m : c.X) (n : c.Y)
  (v : c.D.Addressing a)

omit [Fuel] [S.Pulls] [a.U.CI]

lemma price :
    Dace.price (b.test i m n) v.cell =
      c.costX (decode i).y.width v m + c.costY v n := by
  change (v.1.xword.width + v.1.right.width) + ((decode i).y.width + Booking.rate x s d m.1 +
    Booking.rate y s d n.1) = _
  dsimp only [Course.costX, Course.costY]
  abel

open Cuisine Tide Stereo

omit [Serre.Available] [Db.Law] in
private lemma wide_add {t : Twin} {σ : Strait t} (h : σ.Sound)
    {u v} (hu : σ.left.Wide u) (hv : σ.right.Wide v) :
    σ.Wide (u+v) := by
  refine h.wide (fun i hi => ?_) (add_nonneg hu.1.nonneg hv.1.nonneg)
    (lt_of_lt_of_le hu.2 (Rat.cast_le.mpr (le_add_of_nonneg_right (hv.1.nonneg _))))
    (lt_of_lt_of_le hv.2 (Rat.cast_le.mpr (le_add_of_nonneg_left (hu.1.nonneg _))))
  rw [Pi.add_apply,hu.1.supports i (fun k => hi (Finset.mem_union_left _ k)),
    hv.1.supports i (fun k => hi (Finset.mem_union_right _ k)),add_zero]

lemma wide : c.σ.Wide (Dace.price (b.test i m n) v.cell) := by
  rw [price]
  exact wide_add b.good.sound (b.good.xtoll _ (core i) v m).1 (b.good.ytoll v n).1


lemma clear : ((b.sensor i m n).spot v.cell).Clear :=
  (b.ok i m n).clear v.cell (b.wide i m n v).1

abbrev lens := (b.sensor i m n).lens

abbrev target (p : Camp c a) := Dace.value (p.tusk.film v.1 (decode i) (c.xline m) (c.yline n))

abbrev hit : Brine.Spot (target i m n v p)
    ((b.lens i m n).ob (c.D.part v.tag)) :=
  (b.sensor i m n).spot v.cell

lemma hears {w : c.D.Addressing a} (f : c.D.Send v.tag w.tag) :
    (b.hit i m n v).Seen (b.hit i m n w) ((b.lens i m n).h.map (c.D.ship f))
      (p.tusk.curlTape (decode i) (c.xline m) (c.yline n) f).fire :=
  (b.ok i m n).arrow f (b.wide i m n v).1 (b.wide i m n w).1

end Camp.Belt

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
