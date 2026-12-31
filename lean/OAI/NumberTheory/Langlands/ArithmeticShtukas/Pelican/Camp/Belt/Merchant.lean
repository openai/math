module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Belt.Coffer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Belt.AltoT

/-! Collect income on both badges -/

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


open Dace Cache Brine

namespace Camp.Belt

variable (b : p.Belt) (z : Bill.Seat p.trolley)
    (i : c.D.Input a) (m : c.X) (n : c.Y)

abbrev lootS : Row M (arena a y.F).D.Obj := (b.good.feeS m).eval (c.D.actor i)
abbrev prizeS := b.good.fed m (Good.invite i)
abbrev noteS : (b.lootS i m).src ≅ spot (b.prizeS i m) := Bill.badgeS (b.good.lodgerS z m (Good.invite i))
abbrev routeS := p.tusk.cubeS p.key.1 (decode i) (c.xline m) (c.yline n)

variable [IncomeLaw]

omit [Fuel] in
lemma roseS :
    let k := p.buoyY.cash n
    Rose p.terms.recipe c.Ω (b.cost i m n) ((b.lootS i m).map k)
      (p.ay.pupil (arena a y.F) 1 (b.prizeS i m) (c.yline n))
      (k.map (b.noteS z i m).hom) (routeS (p := p) i m n) :=
  (IncomeLaw.income p.cupY (b.good.dy.good .big)
    (q := b.lootS i m)
    (b.prizeS i m) (b.noteS z i m).hom (c.yline n) (routeS (p := p) i m n)
    b.good.officeY (b.good.dy.opened .big) (b.good.dy.opens .big)
    ((b.good.lodgerS z m (Good.invite i)).earns _ (b.good.hotY n))).here


abbrev prizeT := b.good.dynT p.key (decode i)
abbrev routeT := p.tusk.cubeT p.key.1 (decode i) (c.xline m) (c.yline c.y₀)
abbrev inFee := (p.trolley.rack.T (b.good.payY c.y₀)).pre (Bill.shrink a x.F)
abbrev dueT := b.inFee.eval (c.D.actor i)
abbrev lootT := (b.dueT i).map (Bill.grow a x.F).h

abbrev noteT :
    (b.lootT i).src ≅ spot (b.prizeT i) :=
  Bill.badgeT (b.good.lodgerT z i) b.good.takes

abbrev GrownX (a : Room K r) (x : Panel) (s : ℕ → ℕ) :=
  (a.years (cache r)).Grown a.U a.btn s x.F a.recd

lemma roseT (g : GrownX a x s) :
    let k := p.buoyX.cash m
    Rose p.terms.recipe c.Ω (b.cost i m c.y₀) ((b.lootT i).map k)
      (p.ax.pupil (arena a x.F) 1 (b.prizeT i) (c.xline m))
      (k.map (b.noteT z i).hom) (routeT (p := p) i m) :=
  (IncomeLaw.income p.cupX (b.good.dx.good .cache)
    (q := b.dueT i)
    (Bill.outT (b.good.lodgerT z i)) (b.good.lodgerT z i).iso.hom (c.xline m)
    (routeT (p := p) i m)
    g (b.good.dx.opened .cache) (b.good.dx.opens .cache)
    ((b.good.lodgerT z i).earns _ (b.good.hotX (bigCell i) (core i) m))).there
      (Bill.up r) rfl (b.good.dx.opened .big) (b.good.dx.opens .big)


variable [Tusk.Law]

omit [Fuel] in
lemma sellsS {w} (h : Written
      (p.ay.pupil (arena a y.F) 1 (b.prizeS i m) (c.yline n))
      (b.hit i m n p.key)
      (p.tusk.viaS p.key.1 (decode i) (c.xline m) (c.yline n)).fire w) :
    PaySrc ((b.lootS i m).map (p.buoyY.cash n)) (b.collect i m n)
      (Brand.map (p.buoyY.cash n) (b.good.badgeS z m (Good.invite i)) * w) := by
  rw [show b.good.badgeS z m (Good.invite i) = sig (b.noteS z i m) from rfl, ← sig_map]
  exact b.voucher i m n _
    (routeS (p := p) i m n) _
    (b.tusk.sound.bendS p.key.1 (decode i) (c.xline m) (c.yline n))
    (b.roseS z i m n) h

lemma sellsT (g : GrownX a x s) {w} (h : Written
      (p.ax.pupil (arena a x.F) 1 (b.prizeT i) (c.xline m))
      (b.hit i m c.y₀ p.key)
      (p.tusk.viaT p.key.1 (decode i) (c.xline m) (c.yline c.y₀)).fire w) :
    PaySrc ((b.good.feeT.eval (c.D.actor i)).map (p.buoyX.cash m)) (b.collect i m c.y₀)
      (Brand.map (p.buoyX.cash m) (b.good.badgeT z i) * w) := by
  have e : b.good.feeT.eval (c.D.actor i) = b.lootT i :=
    b.inFee.eval_post _ _
  rw [e,show b.good.badgeT z i = sig (b.noteT z i) from rfl, ← sig_map]
  exact b.voucher i m c.y₀ _
    (routeT (p := p) i m) _
    (b.tusk.sound.bendT p.key.1 (decode i) (c.xline m) (c.yline c.y₀))
    (b.roseT z i m g) h


include z in
lemma tradedT (g : GrownX a x s) : b.good.TradedT b.row b.harpT := by
  refine b.good.tradedT z b.soundT (fun i => rfl) ?_
  intro i m
  have w := Reservoir.written b.good.inkX (b.validT p.key i) m
  have s := b.sellsT z i m g w
  exact ⟨b.rich i m c.y₀,s⟩

end Camp.Belt
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
