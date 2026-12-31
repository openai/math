module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch
public import OAI.NumberTheory.Langlands.Load
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Winch prices

Includes zero-weight case. Consequences for cells and luffs.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable {N : Layout S} {D : Dock z F N}

namespace Winch.Tight

variable {w : Winch z F L N} (h : w.Tight A D) {p} (hp : p ∈ (Lab.orthant F).tube)
include h hp

theorem mass (X) :
    (D.price (w.forward p)).mass ((w.send A D).ob X) =
      w.weight * (A.price p).mass X := by
  rcases w.weight_nonneg.eq_or_lt with e|e
  · rw [Price.mass_of_isZero _ (h.zero e.symm X), ← e, zero_mul]
  · rw [← Price.mass_iso _ (DMap.objMk ..), (h.shows e hp).mass X]

theorem high {X t} (s : (A.price p).High t X) :
    (D.price (w.forward p)).High t ((w.send A D).ob X) := by
  rcases w.weight_nonneg.eq_or_lt with e|e
  · exact Cuts.high_zero _ _ (h.zero e.symm X)
  · exact Cuts.high_iso _ ((h.shows e hp).high s) (DMap.objMk ..)

theorem low {X t} (s : (A.price p).Low t X) :
    (D.price (w.forward p)).Low t ((w.send A D).ob X) := by
  rcases w.weight_nonneg.eq_or_lt with e|e
  · exact Cuts.low_zero _ _ (h.zero e.symm X)
  · exact Cuts.low_iso _ ((h.shows e hp).low s) (DMap.objMk ..)

theorem strict :
    (A.price p).Strict (D.price (w.forward p)) (w.send A D).h 0 where
  high _ _ s := by rw [sub_zero]; exact h.high hp s
  low _ _ s := by rw [add_zero]; exact h.low hp s

theorem strict_mk :
    (A.price p).Strict (D.price (w.forward p)) (DMap.mk (w.send A D)).h 0 :=
  (h.strict hp).of_iso (DMap.hMk _).symm

theorem bounded :
    (A.price p).MapBounded (D.price (w.forward p)) (w.send A D).h :=
  ⟨⟨_, (h.strict hp).sends⟩, _, fun X => (h.mass hp X).le⟩

theorem bounded_mk :
    (A.price p).MapBounded (D.price (w.forward p)) (DMap.mk (w.send A D)).h :=
  (h.bounded hp).of_iso (DMap.hMk _).symm

theorem mass_load (v X) :
    (D.price (w.forward p)).mass (w.load D v X) =
      w.weight * (A.price p).mass (A.cell v X) := by
  rw [← Price.mass_iso _ (h.grip v X), h.mass hp]

theorem inc {v X a b} (s : (A.price p).Ioc a b (A.cell v X)) :
    (D.price (w.forward p)).Ioc a b (w.load D v X) :=
  ⟨Cuts.high_iso _ (h.high hp s.1) (h.grip v X),
    Cuts.low_iso _ (h.low hp s.2) (h.grip v X)⟩

end Winch.Tight

variable [WinchLaw] [S.Pulls] [U.CI]

namespace Dock.Open

omit [WinchLaw] [S.Pulls] [U.CI] in
private theorem rate (A : Dock z F L) (p) :
    ∃ q ∈ (Lab.orthant F).tube, A.price p = A.price q := by
  by_cases hp : p ∈ (Lab.orthant F).tube
  · exact ⟨p, hp, rfl⟩
  have e := Scene.tube_nonempty (Lab.orthant F)
  refine ⟨_, e.choose_spec, ?_⟩
  change (A.scene.sec A.mode).P.price p = (A.scene.sec A.mode).P.price _
  simp [Scene.sec, hp, e.choose_spec]

variable (o : A.Open)
include o

theorem mass_cell (p) (v) (X Y : x.Spool) :
    (A.price p).mass (A.cell v (X ⊗ₒ Y)) =
      x.Ws.rank Y * (A.price p).mass (A.cell v X) := by
  obtain ⟨_, hq, e⟩ := rate A p
  rw [e]
  exact (Winch.clear_lay o Y).tight.mass_load hq v X

theorem keeps_cell {p v X a b} (s : (A.price p).Ioc a b (A.cell v X)) (Y : x.Spool) :
    (A.price p).Ioc a b (A.cell v (X ⊗ₒ Y)) := by
  obtain ⟨_, hq, e⟩ := rate A p
  rw [e] at s ⊢
  exact (Winch.clear_lay o Y).tight.inc hq s

end Dock.Open

namespace Luff.Tight

variable [Db.Law] {l : Luff z F L} (h : l.Tight A)
include h

theorem bounded (p) :
    (Db.price x.E).MapBounded (A.price p) (l.send A).h :=
  h.bounded_of_cells (fun X _ _ s => h.port.keeps_cell s X)
    (h.port.mass_cell p l.v l.V)

theorem bounded_mk (p) :
    (Db.price x.E).MapBounded (A.price p) (DMap.mk (l.send A)).h :=
  (h.bounded p).of_iso (DMap.hMk _).symm

theorem strict_of_cell {p d} (s : (A.price p).Ioc (-d) d (A.cell l.v l.V)) :
    (Db.price x.E).Strict (A.price p) (l.send A).h d :=
  h.strict_of_cells (h.port.keeps_cell s)

theorem mass (p X) :
    (A.price p).mass ((l.send A).ob X) ≤
      (A.price p).mass (A.cell l.v l.V) * (Db.price x.E).mass X :=
  h.mass_of_cells ((A.price p).mass_nonneg _)
    (fun Y => ((h.port.mass_cell p l.v l.V Y).trans (mul_comm ..)).le) X

end Luff.Tight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
