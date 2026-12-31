module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.SlotLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Pay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.LaureateLaw.Laureate

/-!
# Earning the slot claims

The same antenna serves for both root sizes, so the inflation
boost fits both the palette regalia and the leg comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
variable [Db.Law] {s : ℕ → ℕ} {d : ℕ} {x : Panel}

open Probe Laureate

variable [ArchLaw]
variable {ax : u.Arch s d x} (wx : u.Crew x.F)

theorem regalia (h : ax.Paso) (q : Salary ax.antenna wx) (p : wx.Convertible) :
    Regalia (e.derby x.F (small r)) (e.derby x.F (big r)) wx.low wx.top
      wx.inflate ax.antenna (squeeze r) where
  small := ⟨snug_small r, h.left_ready.titled .small, h.right_ready.titled .small,
    h.left_vault.low, h.right_vault.low⟩
  big := ⟨snug_big r, h.left_ready.titled .big, h.right_ready.titled .big,
    h.left_vault.top, h.right_vault.top⟩
  boost := ⟨⟨_,rfl,q.inflate,rfl⟩, p.left.equivalence, p.right.equivalence⟩

theorem furnish [PricingAPI] [S.Pulls] [a.U.CI] [o.U.CI]
    [InkLaw] [SealLaw] [PrismLaw] [AntennaLaw] [StrapLaw]
    [ComparisonAPI] [WakeLaw] [CertLaw] [Rollout.Tools]
    [InflationLaw] [LaureateLaw]
    (h : ax.Paso) :
    ax.Furnished wx :=
  have q := salary ax.antenna wx h.left_vault h.right_vault
  have p := h.seat.air.convertible wx q.inflate
  { salary := q
    radar := salary_radar _ _ h.left_vault h.right_vault
    convertible := p
    prize p' := LaureateLaw.holds p' (regalia wx h q p) }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
