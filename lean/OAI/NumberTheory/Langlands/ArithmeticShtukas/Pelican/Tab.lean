module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour.Bridle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Keeper

/-! Tabs at the distinguished header -/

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

omit [GeneralizedBooleanAlgebra M] [Fuel] [Db.Law] [Serre.Available] in
lemma paySrc_of_visa {C : Type} [SmallCategory C] {l k : Row M C} (e : l.src ≅ k.src)
    (p : l.Visa k e.hom) : PaySrc l k (sig e) := by
  obtain ⟨d,h⟩ := p
  exact ⟨d,congrArg _ (Iso.ext h)⟩


namespace Camp

abbrev candle (p : Camp c a) : JointWord a (x.twin y) := p.key.cell.y

abbrev Tab (p : Camp c a) :=
  {k : Keeper M p.candle // k.Valid c.σ p.terms.recipe c.Ω}

abbrev Tab.row (τ : p.Tab) : p.Log := τ.1.row

omit [Fuel] [S.Pulls] [a.U.CI] in
lemma Tab.posted (τ : p.Tab) : p.Posted τ.row :=
  ⟨rfl,_,τ.2.taps⟩

end Camp


abbrev Booking.Funds (σ : Cuisine.Tide.Strait (x.twin y)) (b : Booking M e x y) :=
  Ticket e σ b.left.recipe b.right.recipe

theorem Tour.Good.tabs [KeeperLaw] [ArchLaw] (h : t.Good δ) (f : t.booking.Funds c.σ) :
    ∃ W, ∃ (τ : t.left.Tab) (τ' : t.right.Tab), Receipts W t τ.row τ'.row := by
  let W := (h.beside.joint.awake u .joint).some
  obtain ⟨k,l,r,s,p⟩ := KeeperLaw.issue W t.left.candle c.Ω h.beside f
  let τ : t.left.Tab := ⟨k,r⟩
  let τ' : t.right.Tab := ⟨l,s⟩
  refine ⟨W,τ,τ',τ.posted,τ'.posted, ?_⟩
  refine paySrc_of_visa (l := τ.row.map (journey e x.F y.F).h) (k := τ'.row)
    (PairCell.startIso W t.left.candle (.unit u)) ?_
  exact p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
