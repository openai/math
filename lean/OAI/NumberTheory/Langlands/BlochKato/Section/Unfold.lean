module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Ordinary sector interaction inequalities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Langlands

open Langlands.ArithmeticIntersections.Packet

variable {D : DivSys} {F : Fam D} [Scene F]

structure Scope.Unfolds {W : Type} (R : Scope F.Generic W) [Lattice W] : Prop where
  sector {x y z : Score2 F.Generic} (a : Apart x y) (b : Apart x z) (c : Apart y z) (p) :
    R.J (x+z) p + R.J (y+z) p ≤ R.J (x+y + dilate 2 z) p

namespace Fam

class UnfoldAPI : Prop where
  axis {D : DivSys} {F : Fam D} [Scene F] [F.Sound] (s : F.SweepFacts)
    {d i} (hd : 0 ≤ d) (hm : 0 < D.deg d i) :
    (F.axisScope d F.free i).Unfolds

end Fam

namespace Scope.Unfolds

variable {W : Type} [Lattice W] {R : Scope F.Generic W}
  {x y : Score2 F.Generic}

theorem add (s : R.Unfolds) (a : Apart x y) (p) :
    R.J x p + R.J y p ≤ R.J (x+y) p := by
  have z : Supports ∅ (0 : Score2 F.Generic) := fun g _ => Score2.smul_zero g
  simpa using s.sector a (a.supported_left.apart z) (a.supported_right.apart z) p

end Scope.Unfolds

theorem Fam.apart_scale {x y : Score2 F.Generic} (h : Apart x y) (t : ℝ) :
    Apart x (dilate t y) :=
  h.map _ (fun g => ((Score2.isometry_smul g).dilate (Score2.smul_zero _) _ _).symm)

namespace Scope.Unfolds

variable {W : Type} [Lattice W] {R : Scope F.Generic W}
  [SunAPI] {x y : Score2 F.Generic}

open _root_.Filter _root_.Topology in
theorem pair (s : R.Unfolds) (h : R.Valid) (a : Apart x y) :
    R.J x (R.sun y) = pairing x y := by
  refine le_antisymm ?_ (h.sf.J_sun ..)
  have e (t : ℝ) (ht : 0 < t) : R.J x (R.sun y) ≤ pairing x y + t * (dist x 0 ^ 2 / 2) := by
    have u := (s.add (Fam.apart_scale a.symm t) (R.sun y)).trans (h.sf.J_pairing ..)
    have v := h.sf.J_sun y y
    rw [pairing_self] at v
    rw [h.sf.J_dilate _ _ ht.le, ← Score2.coneAdd_eq, pairing,
      h.sf.sun_norm, h.sf.sun_norm, ← pairing_self (coneAdd _ _), pairing_coneAdd_self,
      pairing_dilate_right y _ ht.le, pairing_comm y x, pairing_self y,
      pairing_self, dist_dilate_zero _ ht.le] at u
    apply le_of_mul_le_mul_left _ ht
    linarith [sq_nonneg (dist (R.sun (coneAdd y (dilate t x))) (R.sun y))]
  have t : Tendsto (fun t => pairing x y + t * (dist x 0 ^ 2 / 2)) (𝓝[>] 0) (𝓝 (pairing x y)) := by
    have t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (t.mul_const (dist x 0 ^ 2 / 2)).const_add (pairing x y)
  exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono e)

theorem dist_eq (s : R.Unfolds) (h : R.Valid) (a : Apart x y) :
    dist (R.sun x) (R.sun y) = dist x y := by
  by_cases e : x = y
  · simp [e]
  refine le_antisymm (h.sf.sun_dist ..) ?_
  apply le_of_mul_le_mul_left _ (dist_pos.mpr e)
  refine le_trans ?_ (h.sf.J_lip x y _ _)
  rw [s.pair h a, s.pair h a.symm, pairing_comm y x, ← sq, dist_sq_eq]
  have xx := h.sf.J_sun x x
  have yy := h.sf.J_sun y y
  rw [pairing_self] at xx yy
  linarith

end Scope.Unfolds

end OAI.NumberTheory.Langlands.BlochKato.Section
