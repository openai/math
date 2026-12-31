module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Salary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Radar

/-!
# Paying the operational claims

Inflation comparison by two-sided radar; all other readiness claims
by antenna or strap activation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

open Probe

variable [Db.Law]
variable {F V : Face} {σ : Type} [Fintype σ] {d : σ → ℕ}
    {A : Aperture a.bow F d} {O : Aperture o.bow F d}

variable [S.Pulls] [a.U.CI] [o.U.CI]
variable [InkLaw] [PricingAPI] [SealLaw] [PrismLaw] [AntennaLaw] [StrapLaw]

theorem salary_radar (t : Antenna u.flight A O) (wx : u.Crew F)
    (ha : a.Vault A) (ho : o.Vault O) :
    Nonempty (Radar wx.low wx.top (inflator r) t (squeeze r)) :=
  t.zoom _ _ rfl le_rfl le_rfl ha.low ho.low ha.top ho.top (bay_small r) (bay_big r)

variable [ComparisonAPI] [WakeLaw] [CertLaw] [Rollout.Tools]

theorem salary (t : Antenna u.flight A O) (wx : u.Crew F)
    (ha : a.Vault A) (ho : o.Vault O) : Salary t wx := by
  obtain ⟨p⟩ := salary_radar t wx ha ho
  exact {
    top := p.large
    low := p.small
    inflate := p.up
    adjust := ⟨_,_,p.compares.symm⟩
    shrink := Strap.ready _ _ _ le_rfl le_rfl t ha.back ho.back ha.top ho.top
    grow := Strap.ready _ _ _ le_rfl le_rfl t ha.top ho.top ha.back ho.back
    bunk _ := Strap.ready _ _ _ le_rfl le_rfl t ha.top ho.top ha.top ho.top
    graft m := Strap.ready _ _ _ le_rfl le_rfl t ha.top ho.top
      (ha.inlet_left m) (ho.inlet_right m wx)
    inlet m := Antenna.tune _ _ (ha.inlet_left m) (ho.inlet_right m wx) (bay_small r)
    guide y w := (a.small_guide y w.src).ready _ _
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
