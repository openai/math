module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Chime
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tools

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Eul
open QMat (unitRow)

variable {s : Finset ℕ} {W : HMat ℕ} {P : PSys} {t u : Draw}

open scoped Quaternion RealInnerProductSpace

namespace Score

variable [GramTheory]
variable (h : Score s W P) (g : Tuned t s)
include h g

theorem mixed :
    ∑ i, t.w.signal (t.tone P W i) • axis i = gram s P W t.y t.z := by
  obtain ⟨J,j,x⟩ := h.system
  let q := gram s P W t.y t.z
  change _ = q
  have c (i) : t.w.signal (t.tone P W i) = -⟪qb i, star q⟫ := by
    rw [h.signal g, Draw.chord, x.gram_entry j h.supported g.y g.z (g.edge i)
      (by rw [t.ey, t.ea]) (by rw [t.ez, t.eb]), t.q, Quaternion.inner_def]
    simp only [star_star]
    dsimp [q]
    ring
  simp_rw [c, axis, neg_smul, smul_neg, neg_neg]
  simpa using congrArg star (qb.sum_repr' (star q))

theorem casimir (f : Tuned u s) (a : Harmony t u) :
    (∑ i, t.w.signal (fun b => u.w.signal (t.duet u P W i b))) =
      - ((br t.y u.y * br t.z u.z) • P ∅) W / 2 := by
  obtain ⟨J,j,x⟩ := h.system
  simp_rw [h.duet_signal g f a, Draw.chord]
  have r := x.casimir j h.supported (.unit' g.y t.ey) (.unit' f.y u.ey)
    (.unit' g.z t.ez) (.unit' f.z u.ez) g.edge f.edge (fun i => a i i)
    t.ea t.eb u.ea u.eb (by simp_rw [t.q]; exact qb.orthonormal)
    (fun i => by rw [t.q, u.q])
  unfold br
  rw [← Finset.sum_div, ← r]
  ring

end Score

def twistRow (i j : ℕ) (a : ℤ) : QRow ℕ :=
  unitRow i + a • unitRow j

def twist (i j : ℕ) (a : ℤ) : HMat ℕ := (twistRow i j a).sq

/-- Two-pair vanishing at base and both signs. -/
def Diamond (t u : Draw) (p : HMat ℕ → ℝ) (W : HMat ℕ) : Prop :=
  ∀ a, a = 1 ∨ a = -1 →
    let dy := twist t.y u.y a
    let dz := twist t.z u.z a
    p (W+dy+dz) - p (W+dy) - p (W+dz) + p W = 0

namespace Diamond

theorem scale {p : HMat ℕ → ℝ} (h : Diamond t u p W) (r : ℝ) :
    Diamond t u (fun X => r * p X) W := by
  intro a ha
  dsimp only
  rw [← mul_sub, ← mul_sub, ← mul_add, h a ha, mul_zero]

open Chime

theorem ray_twistRow {i j} (hi : color i = .E) (hj : color j = .E) (a) :
    (twistRow i j a).Ray .E := by
  have x : (unitRow i).Ray .E := hi ▸ QMat.Graded.unitRow _
  have y : (unitRow j).Ray .E := hj ▸ QMat.Graded.unitRow _
  apply x.add
  simpa only [Int.cast_smul_eq_zsmul] using y.rat_smul (a : ℚ)

variable {p : Poly (HMat ℕ)}

theorem xy (h : Diamond t u p W) (hp : p.Shell s) {a} (ha : a = 1 ∨ a = -1) :
    ((ux (twistRow t.y u.y a) * ux (twistRow t.z u.z a)) • p) W = 0 := by
  have y := (ray_twistRow t.ey u.ey a).tint
  have z := (ray_twistRow t.ez u.ez a).tint
  have x := h a ha
  dsimp only [twist] at x
  rw [hp.eval_add_sq z, hp.eval_add_sq z, (hp.op _).eval_add_sq y] at x
  rw [mul_smul]
  linarith

theorem pair (h : Diamond t u p W) (hp : p.Shell s) :
    - ((br t.y u.y * br t.z u.z) • p) W =
      (((axisU t.y + axisU u.y) * (axisU t.z + axisU u.z)) • p) W := by
  have x := h.xy hp (.inl rfl)
  have y := h.xy hp (.inr rfl)
  simp only [twistRow, neg_smul, one_smul, ← sub_eq_add_neg, ux_sub] at y
  simp only [twistRow, one_smul, ux_add] at x
  unfold axisU br
  generalize ux (unitRow t.y) + ux (unitRow u.y) = Y at x y ⊢

  generalize ux (unitRow t.z) + ux (unitRow u.z) = Z at x y ⊢
  simp only [add_mul, mul_add, sub_mul, mul_sub, add_smul, sub_smul,
    Poly.add_apply, Poly.sub_apply] at x y
  linear_combination -x/2 - y/2

end Diamond

open Chime

theorem Score.paired [GramTheory] (h : Score s W P) (g : Tuned t s) (f : Tuned u s)
    (a : Harmony t u) (v : Diamond t u (P ∅) W) :
    (∑ i, t.w.signal (fun b => u.w.signal (t.duet u P W i b))) =
      (((axisU t.y + axisU u.y) * (axisU t.z + axisU u.z)) • P ∅) W / 2 := by
  rw [h.casimir g f a, v.pair h.shell]

end OAI.NumberTheory.BSD.RADCOM.Trials
