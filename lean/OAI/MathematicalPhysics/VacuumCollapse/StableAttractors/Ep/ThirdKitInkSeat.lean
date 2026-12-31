module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneShort
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendOrder
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Jig -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneFrontLimit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Jacobi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto

-- internal

/-!
# Printing calibration of nominal seats

The print Jacobian is the Eulerian spacetime to transverse
coordinates derivative at the print vertex for the front emitted
at the gate. Here we work only with the nominal matrices, using
the definition via front linearization (`printJac`). We prove exact carrier covector as last row,
the address condition and uniform bounds.

For bounds we follow the factors to the limit. In particular the
limiting frontD determinant still doesn't vanish (short flight).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open Filter Topology

-- begin internal

section
namespace Jig
open StableAttractors.Extensions
open scoped Entries
open Set Kit Kit.Mount Kit.Buffers Tune
open scoped Accelerate

def kick (g : X 4 → Mat 4) (t : ℝ) (z : Ray.Phase 3) (T : ℝ) :=
  (Ray.rhs g 0 T (Ray.flow g 0 t T z)).1

def sweep (v : X 3) : Mat 3 4 :=
  fun i => X.cons (-v i) (Mat.one 3 i)

lemma sweep_cont : Continuous sweep := by
  apply continuous_pi
  intro i
  have h : Continuous (fun v : X 3 => (-v i, Mat.one 3 i)) := by fun_prop
  exact X.continuous_cons.comp h

def cutback : Mat 4 3 := fun i j => X.cons 0 (Mat.one 3 j) i

lemma sweep_cutback (v) : (sweep v).mm cutback = Mat.one 3 := by
  unfold sweep cutback
  entries

lemma factor {g : Mat 4} {c : Seat} {L} (h : Coframe g c.A) (hl : L.Ok)
    (G : X 4 → Mat 4) (t T : ℝ) :
    let z := c.center L
    printJac G t z T (c.proj L) =
      (Ray.jbase (c.frame L)).mm ((jacD G t z T).inv.mm (sweep (kick G t z T))) := by
  intro z
  have e : (fun i => X.tail (c.proj L i)) = Ray.jbase (c.frame L) := by
    funext i; rw [c.proj_eq h hl]; rfl
  rw [printJac, e]; rfl

open Mat

lemma right_inverse (v) {M D : Mat 3} (hm : M.det ≠ 0) (hd : D.det ≠ 0) :
    (M.mm (D.inv.mm (sweep v))).mm (cutback.mm (D.mm M.inv)) = Mat.one 3 := by
  rw [mm_assoc, mm_assoc, ← mm_assoc (sweep v), sweep_cutback, one_mm,
    ← mm_assoc D.inv, inv_mm_self hd, one_mm, mm_inv hm]

def BoundedJac (C : ℝ) (J : Mat 3 4) : Prop :=
  ‖J‖ ≤ C ∧ ∃ W : Mat 4 3, ‖W‖ ≤ C ∧ J.mm W = Mat.one 3

lemma bounded {M D : ℋ (Mat 3)} {v : ℋ (X 3)} {m d w} {C : ℋ ℝ}
    (hm : Cv M m) (hd : Cv D d) (hv : Cv v w)
    (nm : m.det ≠ 0) (nd : d.det ≠ 0) (hc : Large C) :
    Ev (BoundedJac C (M.mm (D.inv.mm (sweep v)))) := by
  have g := hm.mm ((hd.mat_inv nd).mm (hv.post sweep_cont.continuousAt))
  have r := (cv_const (a := cutback)).mm (hd.mm (hm.mat_inv nm))
  evt [hc.above g.norm, hc.above r.norm,
    (hm.post continuous_det.continuousAt).ev (eventually_ne_nhds nm),
    (hd.post continuous_det.continuousAt).ev (eventually_ne_nhds nd)] with g r nm nd
  exact ⟨g, _, r, right_inverse _ nm nd⟩

variable [Epoch] [Supply]

lemma kick_limit {z : ℋ (Ray.Phase 3)} (t T : ℋ ℝ) (hn : Ev (z.2 ≠ 0)) :
    ∃ v, Cv (kick stationI t z T) v := by
  obtain ⟨C, reg⟩ := regular
  obtain ⟨B, _, b⟩ := Ray.rate_bounds 3 C
  apply cv_bdd (C := B)
  evt [hn, reg]
  exact (b _ _ _ (reg.flows t T hn).good (reg _).2).1

lemma ink_norm :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ p i, board.Prints p i → BoundedJac C (seatJac p i)) := by
  apply buffer (P := fun C => ∀ p i, board.Prints p i → BoundedJac C (seatJac p i))
  intro C large
  refine Ev.forall_iff.mpr fun p => Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hp => ?_
  have port : Ported p := hp.mono fun h => .inr h.1
  obtain ⟨T, time, cv⟩ := exists_cv_mem (isCompact_closedBall gateTime design.τ)
    (within_time.mono fun h => h i)
  obtain ⟨c, hc, h⟩ := port.gate.coframe
  obtain ⟨L, hL, hl⟩ := port.label
  have det := c.frame_det h hl
  let z' : Ray.Phase 3 := (X.tail site, (c.center L).2)
  have hz : Cv ((seat p.gate).center (optic.label p)) z' :=
    (port.gate.center.post X.continuous_tail.continuousAt).prodMk_nhds (center_limit hc hL)
  have ne : z'.2 ≠ 0 := Ray.freq_pos.mp (c.freq_pos h hl)
  have hd := Backdrop.metric.front (cv_const (a := gateTime)) cv hz ne
  obtain ⟨_, hv⟩ := kick_limit gateTime (printTime i)
    (hz.snd_nhds.eventually (eventually_ne_nhds ne))
  have hm := Cv.post (frame_limit h hl hc hL) (Ray.jbase_reg det.ne').continuousAt
  obtain ⟨_, reg⟩ := Backdrop.metric.limit
  have nd := det_short (reg.flows gateTime T ne) ne Supply.room.wide.short time site_rad.le
  have nm : (Ray.jbase (c.frame L)).det ≠ 0 := by
    rw [Ray.jbase_det det.ne']
    exact (div_pos (c.frame_time h hl) det).ne'
  obtain ⟨_, _, hs⟩ := port.gate.setup
  evt [port, hs, labels_ok, bounded hm hd hv nm nd large] with hp hs ok g
  have f := factor (c := seat p.gate) hs.coframe (ok p hp) stationI gateTime (printTime i)
  dsimp only [seatJac]
  rw [f]; exact g

end Jig
end

-- end internal

/-- Exact print request, including address alignment with ordinary margin. -/
public theorem ink_seated : Usually (
    ∃ c : ℝ, 0 < c ∧ Ev (∀ p late, board.Prints p late →
      (seat p.gate).center (optic.label p) = inkLaunch late (inkOrder p) ∧
      seatJac p late 2 = Ray.cov (stationI (printAxis late)) 0 (inkOrder p) ∧
      c ≤ |((seatJac p late).mm (jac station.orbit.phi
          (X.cons (printTime late) Cyl.focus))) 0 0|)) := /-impl-/ by
  refine Jig.supply.mono fun _ => ?_
  obtain ⟨C, hc, h⟩ := Jig.stable
  obtain ⟨_, _, g⟩ := Jig.formats
  refine ⟨C⁻¹, by positivity, ?_⟩
  evt [h, g]
  intro p i hp
  obtain ⟨e, l⟩ := (h _ hp.1.1).printShot hp rfl
  exact ⟨e, (g p i hp).row (seat p.gate) e, l⟩

/-- Uniform Jacobian bounds (including right inverse). -/
public theorem ink_norm : Usually (∃ C : ℝ, Ev (∀ p late, board.Prints p late →
    ‖seatJac p late‖ ≤ C ∧ ∃ A : Mat 4 3, ‖A‖ ≤ C ∧ (seatJac p late).mm A = Mat.one 3)) := /-impl-/
  Jig.supply.mono fun _ =>
    let ⟨C, _, h⟩ := Jig.ink_norm
    ⟨C, h⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
