module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Salary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Ops

/-!
# The operational input at a slot

Availability of all aperture openings for the ladder,
and geometry of the squeeze.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
variable {s : ℕ → ℕ} {d : ℕ} {x : Panel}

theorem Room.PencilReady.vault {t : Looper a.port a.recd (x.day s d)}
    (h : a.PencilReady s d x t) : a.Vault (t.cup x.F).aperture :=
  ⟨h.opens .big, h.opens .small, h.opens .cache, h.shift_opens⟩

namespace Arc.Arch.Paso

variable [ArchLaw] {ax : u.Arch s d x} (h : ax.Paso)

include h

theorem left_vault : a.Vault ax.leftA :=
  h.left_ready.vault

theorem right_vault : o.Vault ax.rightA :=
  h.right_ready.vault

end Arc.Arch.Paso

omit [Serre.Available]

theorem snug_big (r : S.Routes) : Snug (big r) (squeeze r) := (squeeze_top r).symm
theorem snug_small (r : S.Routes) : Snug (small r) (squeeze r) := (squeeze_top r).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
