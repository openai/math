module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Slip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Booking.License
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Marker.Lantern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Link.Derby

/-!
# Two-slot kernel offer

User interface for pin transport. After the buyer
sets up widths, panels and evaluators,
one receives raw and realized wings over a common script.
The realized wings, charged against one and the same row,
recover the separate booster claims.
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

open Probe Hall Cache

abbrev pairPier (e : Link a o) (F : Face) := (e.derby F (big r)).pier

local instance pairStableA : Stable (pairPier e F).A := inferInstanceAs (Stable (a.dock F (big r)).D)
local instance pairStableO : Stable (pairPier e F).O := inferInstanceAs (Stable (o.dock F (big r)).D)

structure Offer (M : Type) (e : Link a o) (g : SSP.Gate a.br.W o.br.W)
    (s : ℕ → ℕ) (d : ℕ) (x y : Panel) where
  slip : Slip M (Marker a o g x.F y.F)
  wingS : Wing slip.r slip.K (pairPier e x.F)
    ((pairPier e y.F).raise (shape ℚ (x.deg s d))) (pairPier e y.F)
  wingT : Wing slip.r slip.K (pairPier e x.F) (pairPier e x.F) (pairPier e x.F)

abbrev Booking.eval (b : Booking M e x y) (s : ℕ → ℕ) (d : ℕ) :=
  (pairPier e y.F).viewAt (corner (x.deg s d) b.xstop)

namespace Offer

abbrev price (a : Room K r) {F} (z : Laureate.Zone F) :=
  (a.dock F (big r)).price z.1

variable [Db.Law]
    (h : Offer M e g s d x y)
    (b : Booking M e x y)
    (ax : u.Arch s d x) (ay : u.Arch s d y)
    (wx : u.Crew x.F) (k : wx.Key) (wy : u.Crew y.F)

structure Stamped (δ : ℝ) : Prop where
  valid : h.slip.Valid b.Ω
  narrow (q) : ‖(h.slip.mark q).displacement‖ < δ
  rent : ∃ w, h.slip.mark h.slip.q₀ = .rent b.main w
  fliesS (z : Laureate.Zone y.F) :
    h.wingS.Flies (fun q => (h.slip.mark q).S ax.antenna wx k wy) (b.eval s d)
      h.slip.S h.slip.j (price a z) (price o z)
  fliesT (z : Laureate.Zone x.F) :
    h.wingT.Flies (fun q => (h.slip.mark q).T wx k) (.refl _)
      h.slip.S h.slip.j (price a z) (price o z)

abbrev cashSA : Nick M (pairPier e x.F).A (pairPier e y.F).A :=
  h.slip.κ.map h.wingS.bodyA.h
abbrev cashTA : Nick M (pairPier e x.F).A (pairPier e x.F).A :=
  h.slip.κ.map h.wingT.bodyA.h
abbrev cashSO : Nick M (pairPier e x.F).O (pairPier e y.F).O :=
  h.slip.κ.map h.wingS.bodyO.h
abbrev cashTO : Nick M (pairPier e x.F).O (pairPier e x.F).O :=
  h.slip.κ.map h.wingT.bodyO.h

structure Pays {C : Type} [SmallCategory C] (cash fee : Row M C) : Prop where
  iso : Nonempty (cash ≅ fee)
  thorough : Thorough fee

structure Billed : Prop where
  sa (g : ax.leftCup.Good (cache r)) :
    Pays h.cashSA (Bill.skuS b.one (g.tick (bundle _ b.xstop)))
  so (g : ax.rightCup.Good (cache r)) :
    Pays h.cashSO (Bill.skuS b.two (g.tick (bundle _ b.xstop)))
  ta (g : ay.leftCup.Good (big r)) :
    Pays h.cashTA (Bill.skuT b.one (g.tick (bundle _ b.ystop)))
  to_pin (g : ay.rightCup.Good (big r)) :
    Pays h.cashTO (Bill.skuT b.two (g.tick (bundle _ b.ystop)))

abbrev view (t : Unit ⊕ x.F → ℚ) :=
  ax.antenna.view wx.top (squeeze r) (bundle _ t)

abbrev header (t : Unit ⊕ x.F → ℚ) :=
  (wy.lead b.main).comp (view ax wx t)

structure Source : Prop where
  left (g : ax.leftCup.Good (cache r)) (t) : b.xstop ≤ t →
    Nonempty ((header b ax wx wy t).a ≅ (Bill.skuS b.one (g.tick (bundle _ t))).src)
  right (g : ax.rightCup.Good (cache r)) (t) : b.xstop ≤ t →
    Nonempty ((header b ax wx wy t).o ≅ (Bill.skuS b.two (g.tick (bundle _ t))).src)

open DG.Brand

abbrev payload (v : Bill.Cell a x.F) :=
  a.bow.M.value (ax.leftA.box v.y v.X (bundle _ b.xstop))

abbrev priceTag :=
  h.wingS.paysA (b.eval s d) h.slip.q₀

structure Reports : Prop where
  left (g : ay.leftCup.Good (big r)) (t) : b.ystop ≤ t →
    ay.leftA.Sees b.main (bundle _ t) ∧ b.one.HotY (g.tick (bundle _ t))
  right (good : ay.rightCup.Good (big r)) (t) : b.ystop ≤ t →
    ay.rightA.Sees (wy.top.echo b.main) (bundle _ t) ∧ b.two.HotY (good.tick (bundle _ t))
  hot (g : ax.leftCup.Good (cache r)) (v) : b.crate.Core v.y.width →
    b.one.HotX (Bill.seed y.F v) (g.tick (bundle _ b.xstop))
  earns (g : ax.leftCup.Good (cache r)) (v) : b.crate.Core v.y.width →
    ∃ (short : a.br.Short (payload b ax v))
      (l : b.one.LeaseY (Bill.seed y.F v) (g.tick (bundle _ b.xstop))
        (h.cashSA.eval (Bill.carrier v)))
      (word : Brand a.br.C.Obj),
      let x : a.br.Spool := ⟨_, short⟩
      word.Fits ((view ax wx b.xstop).a.ob (Bill.carrier v)) (Brine.wearing x) ∧
      ∀ t : (a.hand b.main).Tight (a.dock y.F (big r)),
        sig l.iso = vertex (Bill.carrier v) (priceTag h b) *
          push (wy.lead b.main).a word * sig (t.grip x)


structure Supplied (δ : ℝ) : Prop where
  stamped : h.Stamped b ax wx k wy δ
  billed : h.Billed b ax ay
  source : Source b ax wx wy
  reports : h.Reports b ax ay wx wy

end Offer

def Booking.Agreed [Db.Law] (b : Booking M e x y) (s : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ {g} {u : Arc e g}
    (ax : u.Arch s d x) (ay : u.Arch s d y)
    (wx : u.Crew x.F) (k : wx.Key) (wy : u.Crew y.F),
  ax.Paso → ay.Paso → k.Good →
  ∀ δ > 0, ∃ h, Offer.Supplied h b ax ay wx k wy δ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
