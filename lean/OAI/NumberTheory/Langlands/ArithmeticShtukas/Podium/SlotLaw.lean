module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Arch.Prize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Vault
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Convertible
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Radar

/-!
# The slot package

Pencil-ready arches supply apertures, salary, equivalent boosts,
and winners. For issuance of the arches and crews themselves,
see ArchLaw.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
variable [Db.Law] [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x : Panel}

structure Arc.Arch.Furnished (ax : u.Arch s d x) (wx : u.Crew x.F) : Prop where
  salary : Salary ax.antenna wx
  radar : Nonempty (Radar wx.low wx.top (inflator r) ax.antenna (squeeze r))
  convertible : wx.Convertible
  prize {Λ : Type} (p : SSP.Prize Λ g e.b.base (core r)) :
    ∃ c : Win e p s d x, ax.Prize wx c

class SlotLaw : Prop where
  furnished {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    [Db.Law] [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x : Panel}
    [S.Pulls] [a.U.CI] [o.U.CI]
    {ax : u.Arch s d x} :
    ax.Paso → ∀ wx, ax.Furnished wx

namespace Arc.Arch.Paso

variable [SlotLaw] [S.Pulls] [a.U.CI] [o.U.CI]
variable {ax : u.Arch s d x} (h : ax.Paso) (wx : u.Crew x.F)

include h

theorem furnished : ax.Furnished wx :=
  SlotLaw.furnished h wx

theorem salary : Salary ax.antenna wx := (h.furnished wx).salary

theorem radar : Nonempty (Radar wx.low wx.top (inflator r) ax.antenna (squeeze r)) :=
  (h.furnished wx).radar

theorem convertible : wx.Convertible := (h.furnished wx).convertible

theorem prize {Λ : Type} (p : SSP.Prize Λ g e.b.base (core r)) :
    ∃ c : Win e p s d x, ax.Prize wx c :=
  (h.furnished wx).prize p

end Arc.Arch.Paso

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
