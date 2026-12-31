module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Hours
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Reach
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Primed.Sweep

/-!
# Absolute reach and turn
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade
open AbsPlan _root_.CategoryTheory

variable [Serre.Available.{0}] {D : Depot L} {r : Q.RHitch R} {q : Fuel}

variable {p p' : AbsPlan g K} {x y : Palette g.clock mainU}
    {n : ℕ} {i j : R.Pad mainU} {t t' : Ray g d}
    {l f : Fold g.d.Leg} {X : Col → g.clock.Color}

namespace Primed

variable [Theme.GrowLaw]

theorem reach (h : Primed r q)
    {o} (days : Hours (bareDepot L o) R q)
    (a : Aim d l f X p R n x i) (b : Aim d l f X p R n y j) (le : x ≤ y)
    (m : Multiplier) :
    Q.film.Reach o ⊤ Q.dials g.dimensions x.shape y.shape (fun _ => (ray d l f X).terrain Q)
      (width m) (arrow r mainU m) i j (R.absInc (bareDepot L o) p x y i j) := by
  have pace := (a.tempo.trans b.tempo.symm).le
  have gt := ((days.day a.ok).pair a.pal b.pal le).gate_fits b.apt
  refine ⟨_,_,_,_,_,_,h.finale a.look.legal mainU m,h.finale b.look.legal mainU m,
    a.look.fits h.up,a.look.via h.up b.look le,b.look.fits h.up,pace,
    ⟨gt.le,gt.slots⟩,a.look.ne,?_,gt.admits,?_⟩
  · rw [slotScale_single _ a.look.slots,slotScale_single _ b.look.slots]
  · rw [← a.look.walk h.up b.look le pace days.law.toBasicLaw]

open Lab
variable [CableKit] [Price.InitialAPI] [BookLaw]

theorem gybe (h : Primed r q) (days : Hours D R q)
    {x : Ramp g.clock _} (a : Look t p R n x i) (b : Look t' p' R n x i)
    (tip : p' = p ∨ p'.Tip p)
    (v : Vista g K) (m : Multiplier) :
    Q.film.Gybe D ⊤ Q.dials g.dimensions x.shape (fun _ => t.terrain Q) (fun _ => t'.terrain Q)
      (width m) (arrow r mainU m) i (t'.cost v / t.cost v) where
  left := (h.finale a.legal mainU m).active
  right := (h.finale b.legal mainU m).active
  ne := a.ne
  nz := (div_pos (t'.cost_pos v) (t.cost_pos v)).ne'
  mirrors := h.sweep a b tip days.law v m

end Primed
end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
