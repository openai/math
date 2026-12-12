module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.Depth
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClass
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
Antidiagonal costs and favorable edge costs.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

open Vec
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Aura.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Diamonds.holds
open scoped SweepEstimates.Aura SweepEstimates.Compass SweepEstimates.Kinetic

private lemma arc_nonneg {e : Engine} {t : Therm} {a b : ComplexState e.arena t Unit}
    (h : Arc a b) : 0 ≤ gauge.H a b :=
  (Meter.atA Meter.canonical).nonneg h

lemma clip_cost {e : Engine} {x y} (hx : Ready e x) (hy : Ready e y) :
    gauge.H (Rig.clip x) (Rig.clip y) ≤ gauge.H x y := by
  have h := Meter.formulas.arc_of (ready_edge hx hy)
  have s := Laws.domains.arc.slice h Rig.lower
  have f := Laws.domains.arc.slice s.2 Rig.higher
  refine le_trans ?_ ((Laws.atA Meter.canonical).slice h Rig.lower)
  refine (le_add_of_nonneg_right (arc_nonneg f.2)).trans
    (((Laws.atA Meter.canonical).slice s.2 Rig.higher).trans
      (le_add_of_nonneg_left (arc_nonneg s.1)))

private lemma costs {e : Engine} {a b c d : Tile e}
    (h : Edge a b) (k : Edge c d) :
    gauge.H (a.normalizedLow c) (b.normalizedLow d) ≤ gauge.H a b + gauge.H c d ∧
    gauge.H (a.normalizedHigh c) (b.normalizedHigh d) ≤ gauge.H a b + gauge.H c d :=
  let A := Meter.formulas.arc_of h
  let C := Meter.formulas.arc_of k
  let s := Laws.domains.arc.compare A C true
  let f := (Laws.atA Meter.canonical).compare A C true
  ⟨(le_add_of_nonneg_right (arc_nonneg s.2)).trans f,
    (le_add_of_nonneg_left (arc_nonneg s.1)).trans f⟩

def edgeCost {e : Engine} (x : Path e) (p q : ℤ) :=
  gauge.H (tile x p q) (tile x (p+1) (q-1))

namespace Ellipse

variable {e : Engine} {n : ℕ} {x : Path e} (h : Ellipse e n x)
include h

lemma edgeCost_nonneg (p q) : 0 ≤ edgeCost x p q :=
  arc_nonneg (Meter.formulas.arc_of (h.edge ..))

private lemma cost_low {p q : ℤ} (a : p+q < 1) :
    edgeCost x p q ≤ edgeCost x p (q+1) + edgeCost x (p+1) q := by
  unfold edgeCost
  rw [tile_low x a, tile_low x (by omega : p+1+(q-1)<1),
    sub_add_cancel, add_sub_cancel_right]
  exact (costs (h.edge ..) (h.edge ..)).1

private lemma cost_high {p q : ℤ} (a : p+q > 1) :
    edgeCost x p q ≤ edgeCost x (p-1) q + edgeCost x p (q-1) := by
  unfold edgeCost
  rw [tile_high x a, tile_high x (by omega : p+1+(q-1)>1),
    add_sub_cancel_right, sub_add_cancel]
  exact (costs (h.edge ..) (h.edge ..)).2

lemma diagonal (p q : ℤ) (hp : p.natAbs + depth p q ≤ n) :
    e.k * edgeCost x p q ≤ 2 ^ depth p q * (rho e / (n+1)) := by
  have hk := zero_le_one.trans e.fuel.k_one
  induction p, q using tile.induct with
  | case1 p q a f g =>
    refine (mul_le_mul_of_nonneg_left (h.cost_low a) hk).trans ?_
    rw [mul_add]
    refine (add_le_add (f (by unfold depth at *; omega)) (g (by unfold depth at *; omega))).trans ?_
    rw [show depth p q = depth p (q+1)+1 by unfold depth; omega,
        show depth (p+1) q = depth p (q+1) by unfold depth; omega, pow_succ', mul_assoc, _root_.two_mul]
  | case2 p q _ a f g =>
    refine (mul_le_mul_of_nonneg_left (h.cost_high a) hk).trans ?_
    rw [mul_add]
    refine (add_le_add (f (by unfold depth at *; omega)) (g (by unfold depth at *; omega))).trans ?_
    rw [show depth p q = depth (p-1) q+1 by unfold depth; omega,
        show depth p (q-1) = depth (p-1) q by unfold depth; omega, pow_succ', mul_assoc, _root_.two_mul]
  | case3 p q _ _ =>
    rw [edgeCost, tile_mid x (by omega : p+q=1), tile_mid x (by omega : p+1+(q-1)=1),
      show depth p q = 0 by unfold depth; omega, pow_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left (clip_cost (h.ready _) (h.ready _)) hk).trans
      (h.cheap _ (by omega) (by omega))

lemma X0 (p q u v) : 0 ≤ gauge.X (tile x p q) (tile x u v) :=
  (Meter.atA Meter.canonical).psd (h.edge ..) _ _

lemma Y0 (p q u v) : 0 ≤ gauge.Y (tile x p q) (tile x u v) :=
  (Meter.atA Meter.canonical).psd (h.edge ..) _ _

lemma signs (p q : ℤ)
    (a : edgeCost x p (q+1) ≤ 1) (b : edgeCost x p q ≤ 1)
    (c : edgeCost x (p-1) (q+1) ≤ 1) :
    gauge.X (tile x p q) (tile x (p+1) q) ≤ 1000 * (1 + 50^2) ∧
    gauge.Y (tile x p (q+1)) (tile x p q) ≤ 1000 * (1 + 50^2) := by
  have D := Diamonds.atA (A := e.arena) (t := ScaleCap) Meter.canonical
  have mono {v : ℝ} (h : v ≤ 1) : 1000*(v+50^2) ≤ 1000*(1+50^2) := by gcongr
  refine And.imp
    (fun hxy => (le_add_of_nonneg_right (h.Y0 p q (p+1) q)).trans hxy)
    (fun hxy => (le_add_of_nonneg_left (h.X0 p (q+1) p q)).trans hxy) ?_
  by_cases d : p+q<1
  · rw [tile_low x d]
    rw [edgeCost, add_sub_cancel_right] at a
    exact ⟨(D.other (h.edge ..) (h.dial ..)).lo_XY.trans (mono a),
      (D.diamond' (h.edge ..) (h.dial ..)).lo_XY.trans (mono a)⟩
  · constructor
    · rw [tile_high x (by omega : p+1+q>1), add_sub_cancel_right]
      exact (D.diamond' (h.edge ..) (h.dial ..)).hi_XY.trans (mono b)
    · rw [tile_high x (by omega : p+(q+1)>1), add_sub_cancel_right]
      rw [edgeCost, add_sub_cancel_right,sub_add_cancel] at c
      exact (D.other (h.edge ..) (h.dial ..)).hi_XY.trans (mono c)

private lemma down {u v : ℤ} (uv : u+v ≤ 1) (p q : ℤ) (hp : p ≤ u) (hq : q ≤ v) :
    ShearBound (tile x u v) (tile x p q) (2^((u+v)-(p+q)).toNat * 100) := by
  induction p, q using tile.induct with
  | case1 p q lt f g =>
    by_cases eq : p+q = u+v
    · obtain ⟨rfl,rfl⟩ : p=u ∧ q=v := by omega
      rw [sub_self,Int.toNat_zero,pow_zero,one_mul]
      have s := MoreSpeed.atA.shear_self (h.good p q).2 (h.dial ..)
      rwa [show (100:ℝ)=2*50 by norm_num]
    rw [tile_low x lt]
    have s := Speed.atA.shear_in
      (h.good p (q+1)).2 (h.good (p+1) q).2 (h.good u v).2 true
    by_cases a : q+1 ≤ v
    · rw [show ((u+v)-(p+q)).toNat = ((u+v)-(p+(q+1))).toNat+1 by omega, pow_succ',mul_assoc]
      exact s.left (f hp a)
    · rw [show ((u+v)-(p+q)).toNat = ((u+v)-((p+1)+q)).toNat+1 by omega, pow_succ',mul_assoc]
      exact s.right (g (by omega) hq)
  | case2 => omega
  | case3 p q _ _ =>
    obtain ⟨rfl,rfl⟩ : p=u ∧ q=v := by omega
    rw [sub_self,Int.toNat_zero,pow_zero,one_mul]
    have s := MoreSpeed.atA.shear_self (h.good p q).2 (h.dial ..)
    rwa [show (100:ℝ)=2*50 by norm_num]

lemma Xlow {p q u v : ℤ} (uv : u+v ≤ 1) (hp : p ≤ u) (hq : q ≤ v) :
    gauge.X (tile x u v) (tile x p q) ≤ 2 * (2^((u+v)-(p+q)).toNat * 100)^2 :=
  ((Diamonds.atA Meter.canonical).shear (h.edge ..) (h.down uv _ _ hp hq)).1

end Ellipse

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
