module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Axis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

/-!
# Stagewise action of rays in stabilized spaces

For restoring a cold register while at bottom limit.
-/

namespace Layout

variable (w v : S.Layout)

def extendDir (n : ℕ) (d : Direction (Core S.e A)) :
    Direction (Core S.e (A*w.slot n)) :=
  d.push (Isometry.of_dist_eq (f:=fun x => x ⊗ₛ w.seat n)
    (fun _ _ => Core.dist_ten_right ..))

theorem extendDir_flow (n : ℕ) (d : Direction (Core S.e A)) (x) (t) :
    (w.extendDir n d).flow (x ⊗ₛ w.seat n) t = d.flow x t ⊗ₛ w.seat n :=
  d.push_flow _ x t

private theorem extendDir_intertwine {n : ℕ}
    (f : Core S.e (A*w.slot n) → Core S.e (A*v.slot n))
    (hf : Isometry f) (k : ∀ x : Core S.e A, f (x ⊗ₛ w.seat n) = x ⊗ₛ v.seat n)
    (d : Direction (Core S.e A)) (a) (t) :
    f ((w.extendDir n d).flow a t) = (v.extendDir n d).flow (f a) t := by
  apply Direction.map_flow _ _ _ hf.continuous hf.catMix ((0 : Core S.e A) ⊗ₛ w.seat n)
  intro s hs
  simp [extendDir_flow, k]

def drift (d : ℕ → Direction (Core S.e A)) (t : ℕ → ℝ) (a : w.Shot A) : w.Shot A :=
  fun n => (w.extendDir n (d n)).flow (a n) (t n)

variable (d : ℕ → Direction (Core S.e A)) (t : ℕ → ℝ)

theorem pad_drift (a : w.Shot A) :
    w.pad v (w.drift d t a) = (w.pair v).drift d t (w.pad v a) := by
  funext n
  refine w.extendDir_intertwine (w.pair v)
    (fun z => (.assoc A _ _) ◂ₛ (z ⊗ₛ v.seat n)) ?_ ?_ _ _ _
  · exact Isometry.of_dist_eq (by intro x y; simp)
  · exact fun _ => Core.ten_assoc ..

theorem pad'_drift (b : v.Shot A) :
    w.pad' v (v.drift d t b) = (w.pair v).drift d t (w.pad' v b) := by
  funext n
  rw [pad', pad_drift]
  refine (v.pair w).extendDir_intertwine (w.pair v) _
    (Core.isometry_perm _) ?_ _ _ _
  intro x
  rw [Core.perm_mul, Core.perm_refl]
  simp [pair, Core.ten_swap]

theorem cross_drift_le (a : w.Shot A) (b : v.Shot A) (n) :
    w.cross v (w.drift d t a) (v.drift d t b) n ≤ w.cross v a b n := by
  rw [cross, pad_drift, pad'_drift]
  exact Direction.short ..

theorem cross_drift_zero (a : w.Shot A) (b : v.Shot A)
    (h : Tendsto (w.cross v a b) deep (𝓝 0)) :
    Tendsto (w.cross v (w.drift d t a) (v.drift d t b)) deep (𝓝 0) :=
  squeeze_zero (fun _ => dist_nonneg) (w.cross_drift_le v d t a b) h

end Layout

variable (d : ℕ → Direction (Core S.e A)) (t : ℕ → ℝ)

namespace Space

theorem drift_exists (x : S.Space A) :
    ∃ y : S.Space A, ∀ w a, x.Rep w a → y.Rep w (w.drift d t a) := by
  obtain ⟨w,a,ha⟩ := x.represented
  obtain ⟨y,hy⟩ := exists_rep_iff.mpr (w.cross_drift_zero w d t a a ha.calm)
  refine ⟨y, fun v b hb => (hy.cross_iff _ _).mp ?_⟩
  exact w.cross_drift_zero v d t a b ((ha.cross_iff _ _).mpr hb)

def drift (x : S.Space A) : S.Space A := (drift_exists d t x).choose

theorem Rep.drift {x : S.Space A} {w a} (ha : x.Rep w a) :
    (x.drift d t).Rep w (w.drift d t a) :=
  (drift_exists d t x).choose_spec w a ha

theorem drift_bare (f) :
    (S.bare f).drift d t = S.bare (fun n => (d n).flow (f n) (t n)) := by
  apply ((S.bare_rep f default).drift d t).uniq
  refine (S.bare_rep _ _).congr (Eventually.of_forall fun n => ?_)
  exact (Layout.extendDir_flow ..).symm

theorem edist_drift_le (x y : S.Space A) :
    edist (x.drift d t) (y.drift d t) ≤ edist x y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.common₂ y
  apply le_of_tendsto_of_tendsto' ((ha.drift d t).edist_lim (hb.drift d t)) (ha.edist_lim hb)
  exact fun _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Direction.short ..) S.μ_pos.le)

theorem Same.drift {x y : S.Space A} (h : x.Same y) :
    (x.drift d t).Same (y.drift d t) :=
  ((edist_drift_le d t x y).trans_lt (lt_top_iff_ne_top.mpr h)).ne

end Space

namespace Neb

variable {p : S.Space A}

def drift (x : S.Neb p) : S.Neb (p.drift d t) :=
  ⟨x.val.drift d t, x.same.drift d t⟩

@[simp] theorem val_drift (x : S.Neb p) :
    (x.drift d t).val = x.val.drift d t := rfl

theorem dist_drift_le (x y : S.Neb p) :
    dist (x.drift d t) (y.drift d t) ≤ dist x y :=
  ENNReal.toReal_mono (x.same.trans y.same.symm) (Space.edist_drift_le d t x.val y.val)

theorem lipschitz_drift : LipschitzWith 1 (drift (p:=p) d t) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_drift_le d t x y

end Neb

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
