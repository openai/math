module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Chord
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rounds

/-!
# Moment computation from diagonal values

The diagonal-shift values of the base-width polynomial are integrals
of the affine factors (`wave` below). Substitution yields the required
moment statements, for the polynomial model of the readings.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Eul
open QMat (unitRow)

variable {s : Finset ℕ} {W : HMat ℕ} {P : PSys} {t u : Draw}
open Chime MeasureTheory

def Ask.wave (a : Ask) (y z : ℚ) (x : ℝ × ℝ) : ℝ :=
  (((a.t.w.c : ℝ) + z) + Real.exp x.1 * ((a.t.w.a : ℝ) + y)) * D a.e a.l x

abbrev Ask.amp (a : Ask) := a.t.w.A a.e a.l
abbrev Ask.env (a : Ask) := D a.e a.l
abbrev Ask.env' (a : Ask) := d a.e a.l

/-- Integrable expression for a value. -/
structure Shadow (A : Box) (m : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (rect A)
  value : m = ∫ x in rect A, f x

/-- Diagonal-shift hypothesis for one moment ask. -/
def MonoWave (A : Box) (W : HMat ℕ) (p : HMat ℕ → ℝ) (a : Ask) : Prop :=
  ∀ y z, 0 ≤ y → 0 ≤ z →
    Shadow A (p (W + a.t.bump y z)) (a.wave y z)

/-- Diagonal-shift hypothesis for two asks. -/
def Stereo (A : Box) (W : HMat ℕ) (p : HMat ℕ → ℝ) (a b : Ask) : Prop :=
  ∀ y z u v, 0 ≤ y → 0 ≤ z → 0 ≤ u → 0 ≤ v →
    Shadow A (p (W + a.t.bump y z + b.t.bump u v))
      (fun x => a.wave y z x * b.wave u v x)

variable {A : Box} {a b : Ask}

namespace Shadow

variable {f g : ℝ × ℝ → ℝ} {m n : ℝ}

theorem add (h : Shadow A m f) (k : Shadow A n g) :
    Shadow A (m+n) (fun x => f x + g x) :=
  ⟨h.integrable.add k.integrable, by rw [integral_add h.integrable k.integrable, ← h.value, ← k.value]⟩

theorem sub (h : Shadow A m f) (k : Shadow A n g) :
    Shadow A (m-n) (fun x => f x - g x) :=
  ⟨h.integrable.sub k.integrable, by rw [integral_sub h.integrable k.integrable, ← h.value, ← k.value]⟩

theorem scale (h : Shadow A m f) (r : ℝ) :
    Shadow A (r*m) (fun x => r * f x) :=
  ⟨h.integrable.const_mul r, by rw [integral_const_mul, ← h.value]⟩

theorem div (h : Shadow A m f) (r : ℝ) :
    Shadow A (m/r) (fun x => f x / r) :=
  ⟨h.integrable.div_const r, by rw [integral_div, ← h.value]⟩

theorem congr (h : Shadow A m f) (e : ∀ x, f x = g x) : Shadow A m g :=
  funext e ▸ h

theorem glow {p : ℚ → ℚ → ℝ}
    (h : ∀ y z, 0 ≤ y → 0 ≤ z → Shadow A (p y z) (fun x => a.wave y z x * f x)) :
    Shadow A (a.t.w.glow p) (fun x => a.amp x * f x) := by
  have y := a.t.w.dy_pos.le
  have z := a.t.w.dz_pos.le
  refine ((((h _ _ y z).scale 2).add
    (((h _ _ y le_rfl).add (h _ _ le_rfl z)).scale δ)).div _).congr ?_
  intro x
  unfold Ask.wave Width.den Width.dy Width.dz Ask.amp Width.A δ
  push_cast
  ring

end Shadow

namespace Score

variable (h : Score s W P) (g : Tuned a.t s)
include h g

theorem mono (k : MonoWave A W (P ∅) a) (i) :
    bipolar (a.t.tone P W i) = ∫ x in rect A, a.amp x := by
  rw [h.average g]
  have r := Shadow.glow (a := a) (f := fun _ => 1)
    (fun y z hy hz => (k y z hy hz).congr (fun _ => (mul_one _).symm))
  simpa using r.value

theorem stereo (f : Tuned b.t s) (e : Harmony a.t b.t)
    (k : Stereo A W (P ∅) a b) (i) :
    bipolar (fun c => bipolar (a.t.duet b.t P W i c)) =
      ∫ x in rect A, a.amp x * b.amp x := by
  rw [h.duet_average g f e]
  refine Shadow.value ?_
  refine (Shadow.glow (a := b) (f := a.amp) ?_).congr (fun x => mul_comm _ _)
  intro u v hu hv
  exact (Shadow.glow (a := a) (f := b.wave u v)
    (fun y z hy hz => k y z u v hy hz hu hv)).congr (fun _ => mul_comm _ _)

end Score

namespace Stereo

variable {p : Poly (HMat ℕ)}

theorem shadow_axis (hp : p.Shell s) (U : HMat ℕ) (i)
    {f g : ℝ × ℝ → ℝ} (x : Shadow A (p U) f) (y : Shadow A (p (U + toneAxis i 1)) g) :
    Shadow A ((axisU i • p) U) (fun a => g a - f a) := by
  simpa [add_axis hp, inc, add_smul] using y.sub x

/- Compute z-op first at possible y bumps. -/

theorem z (k : Stereo A W p a b) (hp : p.Shell s) {y u} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    Shadow A (((axisU a.t.z + axisU b.t.z) • p) (W + a.t.bump y 0 + b.t.bump u 0))
      (fun x => a.env x * b.wave u 0 x + a.wave y 0 x * b.env x) := by
  rw [add_smul, Poly.add_apply]
  have f := k y 0 u 0 hy le_rfl hu le_rfl
  have l := k y 1 u 0 hy zero_le_one hu le_rfl

  have r := k y 0 u 1 hy le_rfl hu zero_le_one
  have bump (t : Draw) (x) : t.bump x 1 = t.bump x 0 + toneAxis t.z 1 := by
    simp [Draw.bump]
  rw [bump, ← add_assoc, add_right_comm _ (toneAxis _ _)] at l
  rw [bump, ← add_assoc] at r
  refine ((shadow_axis hp _ _ f l).add (shadow_axis hp _ _ f r)).congr ?_
  intro x; simp only [Ask.wave, Ask.env]; push_cast; ring

theorem yz (k : Stereo A W p a b) (hp : p.Shell s) :
    Shadow A
      ((((axisU a.t.y + axisU b.t.y) * (axisU a.t.z + axisU b.t.z)) • p) W / 2)
      (fun x => a.env' x * b.env' x) := by
  rw [mul_smul, add_smul, Poly.add_apply]
  have f := k.z hp le_rfl le_rfl
  have l := k.z hp zero_le_one le_rfl
  have r := k.z hp le_rfl zero_le_one
  simp only [Draw.bump, toneAxis_zero, add_zero] at f l r
  refine (((shadow_axis (hp.op _) _ _ f l).add
    (shadow_axis (hp.op _) _ _ f r)).div 2).congr ?_
  intro x
  rw [Ask.env', Ask.env', Trials.d, Trials.d, mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),
    Real.mul_self_sqrt (Real.exp_pos _).le]
  simp only [Ask.wave, Ask.env]
  push_cast
  ring

end Stereo

theorem Score.dot [GramTheory] (h : Score s W P) (g : Tuned a.t s) (f : Tuned b.t s)
    (e : Harmony a.t b.t) (k : Stereo A W (P ∅) a b)
    (v : Diamond a.t b.t (P ∅) W) :
    (∑ i, a.t.w.signal (fun c => b.t.w.signal (a.t.duet b.t P W i c))) =
      ∫ x in rect A, a.env' x * b.env' x := by
  rw [h.paired g f e v]
  exact (k.yz h.shell).value

end OAI.NumberTheory.BSD.RADCOM.Trials
