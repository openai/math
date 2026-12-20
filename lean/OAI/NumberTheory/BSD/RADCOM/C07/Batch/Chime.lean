module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tone

/-!
# One-edge expansions

An old-supported operator applied to one reading. Unit test
base; mixed-width increments are square steps. Expand in the
differential operator algebra; an edge-weight count leaves
exactly the `glow` term (even part) and a chord evaluation (odd).

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Eul
open QMat (unitRow)

variable {s : Finset ℕ} {W : HMat ℕ} {P : PSys} {t u : Draw}

namespace Chime
local notation "Op" => DiffOp (HMat ℕ)
local notation "MatPoly" => Poly (HMat ℕ)

def axisU (i : ℕ) : Op := ux (unitRow i)

/-- The unit-width translation operator 1 + r·u. -/
def inc (i : ℕ) (r : ℚ) : Op := 1 + (r : ℝ) • axisU i

theorem axis_on {i} (hi : i ∈ s) : (axisU i).On s :=
  ux_on (QMat.cols_unitRow hi)

theorem inc_on {i} (hi : i ∈ s) (r) : (inc i r).On s :=
  .add .one ((axis_on hi).smul _)

variable {p q : MatPoly}

theorem add_axis (hp : p.Shell s) (W i r) :
    p (W + toneAxis i r) = (inc i r • p) W := by
  rw [toneAxis, ← QMat.sq_unitRow, ← Rat.cast_smul_eq_qsmul ℝ,
    hp.eval_add_smul_sq (.unitRow i), inc, add_smul, one_smul, smul_assoc]
  simp [axisU]

theorem add_bump (hp : p.Shell s) (t : Draw) (W i j) :
    p (W + t.bump i j) = ((inc t.y i * inc t.z j) • p) W := by
  rw [Draw.bump, ← add_assoc, add_axis hp, add_axis (hp.op _), mul_smul]

/-- Probe translation operator. -/
def step (x : Probe) : Op := 1 + δ • ux x.row

theorem add_step (hp : p.Shell s) (W) (x : Probe) :
    p (W + x.d) = (step x • p) W := by
  rw [Probe.d, ← Rat.cast_smul_eq_qsmul ℝ, hp.eval_add_smul_sq x.ray.tint,
    step, add_smul, one_smul, smul_assoc]
  push_cast
  simp [δ]

/-- Mixed coefficient, sign convention (br incorporates a minus). -/
def sgn : Bool → ℝ
| true => -1
| false => 1

theorem step_eq (x : Probe) :
    step x = inc x.f (1/100*x.r^2) +
      (sgn x.sign * δ * x.r) • br x.f x.g + δ • axisU x.g := by
  rw [step, Probe.row, inc, axisU, axisU, δ]
  cases x.sign <;> simp [sgn, ux_add, ux_sub, ux_rat_smul, bra_rat_smul_left, br] <;> module

/-- Data on an old and one-test polynomial. -/
structure Pair (s : Finset ℕ) (W : HMat ℕ) (e : Edge) (p q : MatPoly) : Prop where
  onW : W.On s
  disjoint : Disjoint s e.supp
  old : p.Shell s
  new : q.Shell (s ∪ e.supp)
  weight : q.Weight e.supp 2
  split {A : Op} : A.On s →
    (A • q) (W + HMat.diagId e.supp) = 2 * (A • p) W
  a : axisU e.a • q = p
  b : axisU e.b • q = p

variable {e : Edge}

theorem pair (h : Score s W P) (he : Disjoint s e.supp) :
    Pair s W e (P ∅) (P {e}) := by
  obtain ⟨J,j,x⟩ := h.system
  obtain ⟨_,hp⟩ := h.positive
  refine ⟨h.supported, he, x.shell_base, x.shell_single he, x.weight_single j hp he,
    ?_, x.u_a j hp he, x.u_b j hp he⟩
  intro A ha
  simpa [mul_comm, show J {e} (HMat.diagId e.supp) = 2 by simpa using j.diagId e 1] using
    x.split_single_op he ha .one h.supported (HMat.on_diagId e.supp)

namespace Pair

variable (k : Pair s W e p q)
include k

variable {A : Op}

theorem op (ha : A.On s) : Pair s W e (A • p) (A • q) := by
  refine ⟨k.onW, k.disjoint, k.old.op _, k.new.op _, k.weight.op_of_disjoint ha k.disjoint,
    ?_, ?_, ?_⟩
  · intro B hb
    rw [← mul_smul, ← mul_smul, k.split (hb.mul ha)]
  · rw [smul_comm, k.a]
  · rw [smul_comm, k.b]

theorem low (ha : A.Weight e.supp 1) : (A • q) (W + HMat.diagId e.supp) = 0 := by
  have h := k.weight.op ha (-1) (W + HMat.diagId e.supp)
  rw [HMat.scale_add, k.onW.scale_disjoint k.disjoint, (HMat.on_diagId _).scale_self] at h
  norm_num at h
  linarith

theorem mid (ha : A.Weight e.supp 2) :
    (A • q) (W + HMat.diagId e.supp) = (A • q) W := by
  have h := k.weight.op ha 0 (W + HMat.diagId e.supp)
  rw [HMat.scale_add, k.onW.scale_disjoint k.disjoint, (HMat.on_diagId _).scale_self] at h
  simpa using h.symm

theorem high {n} (ha : A.Weight e.supp n) (hn : 2 < n) :
    (A • q) (W + HMat.diagId e.supp) = 0 := by
  rw [k.weight.op_zero ha hn, Poly.zero_apply]

theorem combine {X Y R S : Op} (hx : X.On s) (hy : Y.On s)
    (hr : R.Weight e.supp 1) (hs : S.Weight e.supp 1) :
    (((X + R + δ • axisU e.a) * (Y + S + δ • axisU e.b)) • q)
        (W + HMat.diagId e.supp) =
      2 * ((X * Y) • p) W + δ * ((X • p) W + (Y • p) W) + ((R * S) • q) W := by
  have x := hx.weight k.disjoint
  have y := hy.weight k.disjoint
  have a : (δ • axisU e.a).Weight e.supp 2 :=
    .smul (.ux_in (QMat.cols_unitRow e.a_mem)) _
  have b : (δ • axisU e.b).Weight e.supp 2 :=
    .smul (.ux_in (QMat.cols_unitRow e.b_mem)) _
  simp only [add_mul, mul_add, add_smul, Poly.add_apply]
  rw [k.low (x.mul hs), k.low (hr.mul y), k.high (hr.mul b) (by decide),
    k.high (a.mul hs) (by decide), k.high (a.mul b) (by decide),
    k.mid (hr.mul hs), k.mid (a.mul y), k.mid (x.mul b), k.split (hx.mul hy)]
  rw [mul_comm (δ • axisU _) Y, mul_smul_comm δ X, mul_smul_comm δ Y]
  simp only [smul_assoc, mul_smul, k.a, k.b, Poly.smul_apply]
  ring

end Pair

private theorem magnetic (w : Width) (b) :
    (sgn b * δ * w.y) * (sgn true * δ * w.z) / w.den =
      -sgn b * w.b := by
  have hy : (w.y : ℝ) ≠ 0 := by exact_mod_cast w.y_pos.ne'
  have hz : (w.z : ℝ) ≠ 0 := by exact_mod_cast w.z_pos.ne'
  rw [Width.den, Width.a, Width.c, Width.b, show sgn true = -1 from rfl]
  push_cast
  field_simp

variable {i : Fin 4}

theorem Pair.expand (k : Pair s W (t.edge i) p q) (h : Tuned t s) (b) :
    q (W + t.note i b) / t.w.den =
      t.w.glow (fun x y => p (W + t.bump x y)) +
        (-sgn b * t.w.b) * (t.chord i • q) W := by
  rw [Draw.note, ← add_assoc, ← add_assoc, add_step k.new, add_step (k.new.op _),
    ← mul_smul, step_eq, step_eq]
  let cy := sgn b * δ * t.w.y
  let cz := sgn true * δ * t.w.z
  have y : (cy • br t.y (t.edge i).a).Weight (t.edge i).supp 1 :=
    .smul (.bra_right (QMat.cols_unitRow h.y) (QMat.cols_unitRow (t.edge i).a_mem) k.disjoint) _
  have z : (cz • br t.z (t.edge i).b).Weight (t.edge i).supp 1 :=
    .smul (.bra_right (QMat.cols_unitRow h.z) (QMat.cols_unitRow (t.edge i).b_mem) k.disjoint) _

  have c := k.combine (inc_on h.y t.w.dy) (inc_on h.z t.w.dz) y z
  refine (congrArg (· / t.w.den) c).trans ?_
  rw [← add_bump k.old t, ← add_axis k.old, ← add_axis k.old,
    smul_mul_assoc, mul_smul_comm, ← mul_smul, smul_assoc, Poly.smul_apply,
    add_div, mul_div_right_comm (cy * cz), show (cy * cz) / t.w.den = -sgn b * t.w.b from magnetic t.w b]
  simp [Draw.chord, Width.glow, Draw.bump]

theorem Pair.signal (k : Pair s W (t.edge i) p q) (h : Tuned t s) :
    t.w.signal (fun b => q (W + t.note i b) / t.w.den) = (t.chord i • q) W / 2 := by
  rw [Width.signal, k.expand h, k.expand h, div_eq_iff, sgn, sgn]
  · ring
  · have hy : (t.w.y : ℝ) ≠ 0 := by exact_mod_cast t.w.y_pos.ne'
    have hz : (t.w.z : ℝ) ≠ 0 := by exact_mod_cast t.w.z_pos.ne'
    rw [Width.b, δ]
    positivity

end Chime

namespace Score

variable (h : Score s W P) (g : Tuned t s)
include h g

theorem average (i) :
    bipolar (t.tone P W i) = t.w.glow (fun x y => P ∅ (W + t.bump x y)) := by
  rw [bipolar, Draw.tone, Draw.tone]
  have k := Chime.pair h (g.edge i)
  rw [k.expand g, k.expand g, Chime.sgn, Chime.sgn]
  ring

theorem signal (i) :
    t.w.signal (t.tone P W i) = (t.chord i • P {t.edge i}) W / 2 :=
  (Chime.pair h (g.edge i)).signal g

variable (f : Tuned u s) (a : Harmony t u)
include f a

private theorem first_average (i b) :
    bipolar (t.duet u P W i b) =
      u.w.glow (fun x y => t.tone P (W + u.bump x y) i b) := by
  have k := h.bind (g.edge i)
  have j := (k.move (k.supported.add (g.note i b))).average (f.after a i) i
  simp only [PSys.bind_apply, Finset.union_empty] at j
  unfold Draw.duet Draw.tone
  rw [bipolar_div _ t.w.den, u.w.glow_div]
  unfold Draw.tone at j
  simpa only [PSys.bind_apply, Finset.singleton_union,
    add_right_comm W (t.note i b)] using congrArg (· / t.w.den) j

theorem duet_average (i) :
    bipolar (fun b => bipolar (t.duet u P W i b)) =
      u.w.glow (fun x' y' => t.w.glow (fun x y => P ∅ (W + t.bump x y + u.bump x' y'))) := by
  simp_rw [h.first_average g f a]
  rw [u.w.bipolar_glow]
  congr 1
  funext x y
  rw [(h.move (h.supported.add (f.bump x y))).average g i]
  simp_rw [add_right_comm W (u.bump x y)]

private theorem first_signal (i b) :
    u.w.signal (t.duet u P W i b) =
      ((u.chord i • P {t.edge i, u.edge i}) (W + t.note i b) / t.w.den) / 2 := by
  have k := h.bind (g.edge i)
  have j := (k.move (k.supported.add (g.note i b))).signal (f.after a i) i
  unfold Draw.tone at j
  simp only [PSys.bind_apply, Finset.singleton_union] at j
  unfold Draw.duet
  rw [u.w.signal_div _ t.w.den, j, div_right_comm]

theorem duet_signal (i) :
    t.w.signal (fun b => u.w.signal (t.duet u P W i b)) =
      ((t.chord i * u.chord i) • P {t.edge i, u.edge i}) W / 4 := by
  have g' := g.after a.symm i
  have k := Chime.pair (h.bind (f.edge i)) (g'.edge i)
  have j := (k.op (f.chord i)).signal g'
  rw [PSys.bind_apply, Finset.union_comm, Finset.singleton_union, ← mul_smul] at j
  simp_rw [h.first_signal g f a]
  rw [t.w.signal_div, j, div_div]
  norm_num

end Score
end OAI.NumberTheory.BSD.RADCOM.Trials
