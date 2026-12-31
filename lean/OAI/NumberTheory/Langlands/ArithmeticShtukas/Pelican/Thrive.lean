module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour.Good.PulseS
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour.Good.PulseT
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Feast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.OfferLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.BoardTour

/-! Winning the booking -/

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


open Cache Dace

class SeatLaw : Prop where
  billed {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a : Room K r} {F G : Face} {M : Type} [GeneralizedBooleanAlgebra M]
    (t : Trolley (a.perch F G) M) {s} :
    (a.years (cache r)).Gift a.U F a.recd s →
    (Winch.boost (Bill.down r)).Tight (a.dock F (big r)) (a.dock F (cache r)) →
    Bill.Issued t → Nonempty (Bill.Seat t)
  cache {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a : Room K r} {s F} :
    a.Good s F → (a.years (cache r)).Grown a.U a.btn s F a.recd


variable [SeatLaw]

omit [Db.Law] in
lemma Camp.Good.billed (h : p.Good) : Nonempty (Bill.Seat p.trolley) := by
  obtain ⟨_,g⟩ := (h.dx.titled .cache).gift
  exact SeatLaw.billed _ g h.gives h.issued

variable [KeeperLaw] [IncomeLaw] [ArchLaw] [Tusk.Law]

lemma Tour.Good.thrive (h : t.Good δ) (f : t.booking.Funds c.σ) :
    t.Goal δ := by
  obtain ⟨W,b,b',r⟩ := h.belt f
  obtain ⟨z⟩ := h.left.billed
  obtain ⟨z'⟩ := h.right.billed
  exact h.win W r (b.tradedS z) (b'.tradedS z')
    (b.tradedT z (SeatLaw.cache h.left.officeX))
    (b'.tradedT z' (SeatLaw.cache h.right.officeX))
    (h.pulseS W b b') (h.pulseT W b b')


omit [Db.Law] [Serre.Available] in
theorem OfferLaw.thrive [StrapLaw] [ComparisonAPI] [InflationLaw] : OfferLaw where
  agreed lic f :=
    Booking.agree _ lic f.sound Booking.Funds f (fun _ {_} _ _ _ h => h.thrive)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
