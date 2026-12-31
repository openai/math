module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Ranks
public import OAI.NumberTheory.Langlands.LatticeModifications.Ridge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify

/-!
# Shipping through the ridge

Rank coverage of every paid layer on the ridge validates its reader.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

variable [Serre.Available.{0}]
variable {o : Office M D} {p : Coat.Paper M.R}
variable {H : I → Heart}

section
variable {s : Station I} {m : Coat.Air s.U H}

theorem kiosk_length (b : p.Storage)
    (v : Coat.Reel (fun i => (o.lamp i).eye) (ridge s.U o.ink) p m)
    (x : Sheet M.N D) (h : o.Tight s x) :
    len _ (((o.kiosk s b).turns v).obj x) = len _ ((o.reader s.U).obj x) := by
  change (elen _ (v.read ((o.kiosk s b).strip x))).toReal = _
  rw [Coat.Reel.elen_read]
  change (elen _ ((ridge s.U o.ink).obj fun i => (o.pin s x i).ball)).toReal = _
  rw [pin_price]
  change ((haze s.U o.ink).ν ((ridge.cut s.U o.ink fun i => (o.pin s x i).cut false).defect
    (ridge.cut s.U o.ink fun i => (o.pin s x i).cut true))).toReal = _
  rw [h.cut, h.cut]
  refine (congrArg ENNReal.toReal h.toRules.good.len_pixel.symm).trans ?_
  exact ENNReal.toReal_ofReal ((len _).nonneg _)

end

variable [AddCommGroup D]

def Port (e : Edict M D ι) (o : Office M D) (a : Dose M D)
    (b : p.Storage)
    {m : Coat.Air e.st.U H}
    (v : Coat.Reel (fun i => (o.lamp i).eye) (ridge e.st.U o.ink) p m) :=
  ∀ n (t : Train M D n) k,
    Called e (o.lease e.st) t.board k → Paid a e.st.U t k →
      fullRank ((o.kiosk e.st b).turns v) t.board k

variable {e : Edict M D ι} {a : Dose M D} {m : Coat.Air e.st.U H}
  {v : Coat.Reel (fun i => (o.lamp i).eye) (ridge e.st.U o.ink) p m}


theorem Called.heard {X : Board M D n} {k} (h : Called e (o.lease e.st) X k)
    (roof : o.Roof e p) (b : p.Storage) :
    (o.kiosk e.st b).Heard X k := by
  intro i j g near
  have := g.level
  obtain ⟨pass,guard⟩ := h.pass g near.symm
  exact ((roof.tight (h.live i (by omega) (by omega))).pass
    (roof.tight (h.live j (by omega) (by omega))) b _ _ pass (roof.guard _ guard)).1

variable {b : p.Storage}

theorem Port.dock (h : Port e o a b v) (roof : o.Roof e p) :
    Dock e (o.lease e.st) a ((o.kiosk e.st b).turns v) := by
  intro n t k called paid
  refine (clear_iff _ _ _ ?_).mpr (h n t k called paid)
  have z := (o.kiosk e.st b).main
  rw [← z.reader_reel]
  exact (z.pair _ _ (called.heard roof b) called.comm).map (Coat.Salon.realize _ v)

theorem Port.checks (h : Port e o a b v) (roof : o.Roof e p)
    (laws : o.Laws e) (adj : e.st.Adjusted)
    (pad : 0 ≤ e.st.pad) (valid : e.head.Valid e.st.F)
    (ok : a.Orders e) :
    ((o.kiosk e.st b).turns v).Checks e :=
  Dock.checks (h.dock roof) adj ok roof.good roof.valid (laws.verified pad valid).toChecks
    (fun x hx => kiosk_length b v x (roof.tight hx))

theorem Port.late (h : Port e o a b v) (roof : o.Roof e p) (adj : e.st.Adjusted)
    {d : D} {z} {l : Launch M D}
    (ok : ∃ a b, l.OK e a b) (cure : a.Cures e d z l)
    (late : o.Late e d z l) :
    ((o.kiosk e.st b).turns v).Late e d z l :=
  Dock.late (h.dock roof) adj roof.good ok cure
    (fun x hx u lab live => (late x hx u lab live).1)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
