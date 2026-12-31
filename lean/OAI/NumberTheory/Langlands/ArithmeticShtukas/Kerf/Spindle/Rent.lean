module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Clutch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Trail
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Toll

/-!
## Rent on the spindle

Applying a period on X on the selected sheet acts on the source
lease by the annual toll charged at Y. This is itself a period.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

variable {w : Win} (l : d.Reel w)

def Charged (δ : ℝ) (m : d.seedX w ⟶ d.seedX w) : Prop :=
  ∃ p : Arr d.box d.box, ∃ hp : Supported d.r p, Stamp d.R d.U p δ ∧
    l.s.src.h.map m ≫ l.rent.hom = l.rent.hom ≫ d.skim w _ _ p hp

abbrev Turn (w : Win) := (d.perch w).Edge (d.seed w) (d.seed w)
abbrev turnMap (e : d.Turn w) := (d.perch w).Xmove e

def debit (e : d.Turn w) : Arr d.box d.box :=
  ((d.perch w).drive e l.px l.px (MX.id _ _)).fire

private lemma toll_debit {e : d.Turn w} :
    ∃ hp : Supported d.r (d.debit l e),
    l.s.src.h.map (d.turnMap e) ≫ l.rent.hom =
      l.rent.hom ≫ d.skim w _ _ _ hp := by
  obtain ⟨⟨s,h⟩,hs,m⟩ := l.glad.move l.hot l.hot e
  change s = _ at hs
  subst s
  exact ⟨h.supports.mono (fun i a =>
      toll_support _ d.moon a), m⟩

lemma charged {δ : ℝ} (e : d.Turn w) {f}
    (s : e.shoot = Shoot.fromWire _ _ _ rfl f)
    (p : ∀ᶠ i in d.U.f, period (d.R.A i) (f i) δ) :
    d.Charged l δ (d.turnMap e) := by
  obtain ⟨hp,m⟩ := d.toll_debit l (e := e)
  refine ⟨_,hp,stamp_iff_period.mpr ?_,m⟩
  refine p.mono fun i a => duty (d := drum (d.R.A i) δ)
    _ s a (d.sceneryX.stamp d.m d.F).batch d.p.box
    (((d.perch w).ex.viewer d.m).mask)

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
