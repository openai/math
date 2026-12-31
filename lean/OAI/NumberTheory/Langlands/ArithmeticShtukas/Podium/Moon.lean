module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room.Good.Refill
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Link.Seat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Awake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room.Perch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights

/-!
# A satellite and its echo

Exact yearly width along both stations, at the requested task moon
width. An important point for the joint kernel: the satellite words
can be chosen within the second allocation of roles, while earning
authority for the full-layout trolleys.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open Mountain Clearance
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
variable {M : Type}

open Cuisine

structure Moon (e : Link a o) (x y : Panel) (d : ℕ) (c : TariffCard)
    (τ : Mountain.Task M) (v : a.bow.Y y.F (joint r)) : Prop where
  left : (x.thermo y d c).Satellite (a.perch x.F y.F) τ ⟨v.w,v.width⟩
  right : (x.thermo y d c).Satellite (o.perch x.F y.F) τ ⟨v.w ∘ e.b.base,v.width⟩
  actual : ∀ᶠ i in a.U.f, (v.w i).width = v.width

namespace Moon

variable {x y : Panel} {d : ℕ} {c : TariffCard} {τ : Mountain.Task M}
    {v : a.bow.Y y.F (joint r)} (h : Moon e x y d c τ v)

include h

theorem width : v.width = (x.thermo y d c).moon τ := h.left.2

theorem echo : ∀ᶠ j in o.U.f, (v.w (e.b.base j)).width = v.width :=
  e.b.tendsto.eventually h.actual

end Moon

theorem Link.Beside.moon {x y : Panel} {s : ℕ → ℕ} {d : ℕ}
    (h : e.Beside s d x y) (wy : u.Crew y.F) (c : TariffCard) (τ : Mountain.Task M) :
    ∃ v, Moon e x y d c τ v := by
  have p : y.F.supports ((x.thermo y d c).moon τ) := y.beam.supports _
  obtain ⟨v,w,e⟩ := Room.Good.refill₂ (Link.Air.left h.yseat.air) p
  let l : a.bow.Y y.F (big r) := v.enlarge Layout.sub₂
  let r := wy.top.echo l
  exact ⟨v, ⟨⟨l.usage,l.has⟩,w⟩, ⟨⟨r.usage,r.has⟩,w⟩, e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
