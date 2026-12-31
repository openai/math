module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.HyperSpec
public import OAI.MathematicalPhysics.NewtonianGravity.PackingNC
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Action
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

/-!
# Orbital labels and wave ports

Conversion formulas (triple units).
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Triple Final NC
open scoped FastNormed

variable {d : ℕ} (s : Split) {m : M} (hm : m.Pos) {w L : ℝ}

lemma endAction_eq (m w) :
    endAction s m w = binaryAction s m (-1 / 2) w := by
  rw [endAction, binaryAction, show (2 : ℝ) * (-1 / 2) = -1 by norm_num,
    sub_neg_eq_add, add_comm]

include hm

lemma endAction_pos (w) : 0 < endAction s m w :=
  div_pos (s.k_pos hm) (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)))

lemma escapeSpeed_endAction (hw : 0 ≤ w) :
    escapeSpeed s m (-1 / 2) (endAction s m w) = w := by
  rw [endAction_eq]
  exact escapeSpeed_binaryAction _ hm hw
    (sub_pos.mpr ((show (2 : ℝ) * (-1 / 2) < 0 by norm_num).trans_le (sq_nonneg _)))

lemma endAction_escapeSpeed (hp : 0 < L) (hw : 0 < escapeSpeed s m (-1 / 2) L) :
    endAction s m (escapeSpeed s m (-1 / 2) L) = L := by
  rw [endAction_eq]
  exact binaryAction_escapeSpeed _ hm hp ((escapeSpeed_pos_iff _).mp hw).le

lemma orbitOfPort_toPort {o : OrbitLabel d} (ho : 0 ≤ o.1) (β : ℝ) :
    orbitOfPort s m (o.toPort s m β) = o := by
  refine Prod.ext (escapeSpeed_endAction _ hm ho) ?_
  change (Center.scaleP d (endAction s m o.1)⁻¹ * Center.scaleP d (endAction s m o.1)) o.2 = _
  rw [← Center.scaleP_mul, inv_mul_cancel₀ (endAction_pos _ hm _).ne', Center.scaleP_one]
  rfl

lemma unscale_orbitOfPort {z : Port d} (hp : 0 < z.2.1)
    (hw : 0 < escapeSpeed s m (-1 / 2) z.2.1) :
    (orbitOfPort s m z).unscale s m = z.1 := by
  change (Center.scaleP d (endAction s m (escapeSpeed s m (-1 / 2) z.2.1)) *
    Center.scaleP d z.2.1⁻¹) z.1 = z.1
  rw [endAction_escapeSpeed _ hm hp hw, ← Center.scaleP_mul,
    mul_inv_cancel₀ hp.ne', Center.scaleP_one]
  rfl

lemma toPort_orbitOfPort {z : Port d} (hp : 0 < z.2.1)
    (hw : 0 < escapeSpeed s m (-1 / 2) z.2.1) :
    (orbitOfPort s m z).toPort s m z.2.2 = z :=
  Prod.ext (unscale_orbitOfPort s hm hp hw)
    (Prod.ext (endAction_escapeSpeed s hm hp hw) rfl)

lemma ncAt_endAction (w : ℝ) :
    NCAt (fun x : M × ℝ => endAction s x.1 x.2) (m, w) := by
  have hk : NCAt (fun x : M × ℝ => s.k x.1) (m, w) := (s.ncAt_k hm).fun_comp NCAt.id.fst
  unfold endAction
  nc <;> positivity

-- Local version to avoid importing the whole geographical calculus.
omit hm in
private lemma ncAt_scale (hd : d = 2 ∨ d = 3) (a : ℝ) (x : Center d) :
    NCAt (fun z : ℝ × Center d => Center.scaleP d z.1 z.2) (a, x) := by
  rcases hd with rfl | rfl
  · simp only [Center.scaleP_two]; nc
  · simp only [Center.scaleP_three]; nc

lemma ncAt_orbitOfPort (hd : d = 2 ∨ d = 3) {z : Port d}
    (hp : 0 < z.2.1) (hw : 0 < escapeSpeed s m (-1 / 2) z.2.1) :
    NCAt (fun x => orbitOfPort s x.1 x.2) (m, z) := by
  have h := NCAt.id (x := (m, z))
  have hL := h.snd.snd.fst
  have he : NCAt (fun _ => (-1 / 2 : ℝ)) (m, z) := by nc
  have hv := (h.fst.pair (he.pair hL)).andThen (ncAt_escapeSpeed s hm hp hw)
  have ha := ((hL.inv hp.ne').pair h.snd.fst).andThen (ncAt_scale hd _ _)
  exact hv.pair ha

lemma OrbitLabel.ncAt_unscale (hd : d = 2 ∨ d = 3) (o : OrbitLabel d) :
    NCAt (fun x => unscale s x.1 x.2) (m, o) := by
  have h := NCAt.id (x := (m, o))
  have hL := (h.fst.pair h.snd.fst).andThen (ncAt_endAction s hm _)
  exact ((hL.pair h.snd.snd).andThen (ncAt_scale hd _ _) :)

lemma OrbitLabel.ncAt_toPort (hd : d = 2 ∨ d = 3) (o : OrbitLabel d) (β : ℝ) :
    NCAt (fun x => toPort s x.1 x.2.1 x.2.2) (m, o, β) := by
  have h := NCAt.id (x := (m, o, β))
  have hL := (h.fst.pair h.snd.fst.fst).andThen (ncAt_endAction s hm _)
  have ha := (h.fst.pair h.snd.fst).andThen (ncAt_unscale s hm hd _)
  exact ha.pair (hL.pair h.snd.snd)

omit hm

lemma OrbitLabel.ncAt_ratio {p : Param} (hm : p.mass.Pos) (o : OrbitLabel d) :
    NCAt (fun x => ratio s x.1 x.2) (p, o) := by
  have h := NCAt.id (x := (p, o))
  have m := h.fst.andThen p.ncAt_mass
  have hL := (m.pair h.snd.fst).andThen (ncAt_endAction s hm _)
  exact h.fst.fst.div hL (endAction_pos s hm _).ne'

lemma OrbitLabel.ratio_pos {p : Param} (hp : p.Valid) (o : OrbitLabel d) :
    0 < o.ratio s p :=
  div_pos hp.1 (endAction_pos s hp.2 _)

end OAI.MathematicalPhysics.NewtonianGravity.Two
