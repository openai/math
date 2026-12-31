module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Aspect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Rim.Widths
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Clear

/-!
# Lengths and pullback of seam slots in a triple
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal
open Pad Slot Fusion

variable {V P D L : Type} [AddCommGroup P] [Module ℝ P]

namespace Slot.Turn

/-- Separating a seating into active pair + passive. -/
theorem seat_placed (g : Turn V) (p : Fin 3 → P) :
    seat g.placed p =
      seat g.activePair (fun b => cond b (p 1) (p 0)) + poi g.z (p 2) := by
  have hp :
      p = Pi.single 0 (p 0) + Pi.single 1 (p 1) + Pi.single 2 (p 2) := by
    funext j
    fin_cases j <;> simp
  have hq : (fun b => cond b (p 1) (p 0)) =
      Pi.single false (p 0) + Pi.single true (p 1) := by
    funext b
    cases b <;> simp
  rw [hq]
  conv => lhs; rw [hp]
  rw [map_add,map_add,map_add,
    seat_single,seat_single,seat_single,seat_single,seat_single]
  rfl

end Slot.Turn

variable [Lattice P] {A : Chart P} {v : Aspect A} {g : Turn V}
variable [CompleteLattice L] {l : Length L} {W : Cost P → L}
variable {c : Catalog D P} {d : D}

namespace Catalog.Clear

theorem full (hc : c.Clear W l.d v) (k : v.Solid l W) (hw : c.width = A.width)
    (hg : v.Has g.axes) {h : V → ℝ}
    [SMul ℝ≥0 D] {m : Mix D V} {ρ : Slot.Rate} (hr : Ready c m h d g.u g.v ρ)
    {p : Cost P} (hp : (v.rim g h p).Wide ρ.τ) :
    l.d (W p) - l.d (c.seam W g.x g.y d p) = ρ.full (v.rim g h p) := by
  have ke := k.toValid
  have e := hc.high ke hw hg.pair hr.good hr.rate hp.1 hp.2.1
  change l.d (c.seam W g.x g.y d p) =
    ((v.side g.x p - _) * (v.side g.y p - _) - _) * _ at e
  have hz : 0 < v.side g.z p := hp.2.2
  rw [k.length, ke.vol_rim h hg, (hp.mono hr.threshold).vol_eq, e,
      ke.rest_pair hg, max_eq_left hz.le]
  simp only [Slot.Rate.full,Rim.full,Slot.Rate.area,Aspect.rim]
  ring

variable [IsOrderedAddMonoid P]

theorem pull_x (hc : c.Clear W l.d v) (k : v.Valid)
    (hg : v.Has g.axes) (hd : c.Good d)
    (p : Cost P) {a : P} (ha : 0 ≤ a) :
    W p ⊓ c.seam W g.x g.y d (p + poi g.x a) = c.seam W g.x g.y d p := by
  have h : (0 : Bool → P) ≤ Pi.single false a := by rintro (_|_) <;> simp [ha]
  have e := hc.pull k hg.pair hd p h
  rw [seat_single] at e
  exact e


variable [PosSMulMono ℝ P] [AddCommMonoid D] [SMul ℝ≥0 D]
variable [IsModularLattice L]

theorem pull_placed (hc : c.Clear W l.d v) (k : v.Solid l W)
    (ct : c.Triangular) (twin : A.Twins)
    (hg : v.Has g.axes) (hd : c.Good d)
    (p : Cost P) {a : Fin 3 → P} (ha : 0 ≤ a) :
    W p ⊓ c.seam W g.x g.y d (p + seat g.placed a) = c.seam W g.x g.y d p := by
  have h : (0 : Bool → P) ≤ fun b => cond b (a 1) (a 0)
    | false => ha 0
    | true => ha 1
  have hh := k.mono (le_add_of_nonneg_right (a := p) ((seat_nonneg g.activePair).mpr h))
  rw [g.seat_placed, ← add_assoc, ← inf_eq_left.mpr hh, inf_assoc,
      ct.spectator_pull k twin hd hg.z g.xz.symm g.yz.symm _ (ha 2)]
  exact hc.pull k.toValid hg.pair hd p h

end Catalog.Clear

end OAI.NumberTheory.Langlands.BlochKato.TP
