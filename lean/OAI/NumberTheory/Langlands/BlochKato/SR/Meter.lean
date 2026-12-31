module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination

/-!
# Reading a meter

Elementary toolkit for paying bills and localizing.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {X Y : α → ℝ} {x y : ℝ}

/-- Bounded along a filter. -/
def Guarded (l : Filter α) (X : α → ℝ) : Prop :=
  ∃ C, ∀ᶠ i in l, |X i| ≤ C

namespace Guarded

theorem mono (h : Guarded l Y) (le : ∀ᶠ i in l, |X i| ≤ |Y i|) : Guarded l X := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, (le.and h).mono fun _ p => p.1.trans p.2⟩

theorem mono' (h : Guarded l Y) (le : ∀ᶠ i in l, |X i| ≤ Y i) : Guarded l X :=
  h.mono (le.mono fun _ p => p.trans (le_abs_self _))

theorem congr (h : Guarded l X) (eq : X =ᶠ[l] Y) : Guarded l Y :=
  h.mono (eq.mono fun _ p => by rw [p])

theorem const (x : ℝ) : Guarded l (fun _ => x) :=
  ⟨_, .of_forall fun _ => le_refl _⟩

theorem of_tendsto (h : Tendsto X l (𝓝 x)) : Guarded l X :=
  ⟨|x| + 1, h.abs.eventually (ge_mem_nhds (by linarith))⟩

theorem add (h : Guarded l X) (k : Guarded l Y) : Guarded l (fun i => X i + Y i) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, k⟩ := k
  exact ⟨C+D, (h.and k).mono fun _ p => (abs_add_le ..).trans (add_le_add p.1 p.2)⟩

theorem neg (h : Guarded l X) : Guarded l (fun i => -X i) :=
  h.mono (.of_forall fun _ => (abs_neg _).le)

theorem sub (h : Guarded l X) (k : Guarded l Y) : Guarded l (fun i => X i - Y i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Guarded l X) (k : Guarded l Y) : Guarded l (fun i => X i * Y i) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, k⟩ := k
  exact ⟨C*D, (h.and k).mono fun _ p => (abs_mul ..).trans_le
    (mul_le_mul p.1 p.2 (abs_nonneg _) ((abs_nonneg _).trans p.1))⟩

theorem const_mul (h : Guarded l X) (c : ℝ) : Guarded l (fun i => c * X i) :=
  (const c).mul h

theorem div_const (h : Guarded l X) (c : ℝ) : Guarded l (fun i => X i / c) := by
  simpa only [div_eq_mul_inv] using h.mul (const c⁻¹)

theorem sq (h : Guarded l X) : Guarded l (fun i => X i ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem of_sq (h : Guarded l fun i => X i ^ 2) : Guarded l X := by
  obtain ⟨C, h⟩ := h
  exact ⟨Real.sqrt C, h.mono fun _ p => Real.le_sqrt_of_sq_le (by
    rw [sq_abs]; exact (le_abs_self _).trans p)⟩

end Guarded

/-- Linear total on readings at this meter. Monotone on bounded variables. -/
structure BillMeter (l : Filter α) where
  e : (α → ℝ) →ₗ[ℝ] ℝ
  nonneg {X : α → ℝ} : Guarded l X → (∀ᶠ i in l, 0 ≤ X i) → 0 ≤ e X

namespace BillMeter

variable (m : BillMeter l)

/-- Reports reading x of a bounded variable. -/
structure Read (X : α → ℝ) (x : ℝ) : Prop where
  guard : Guarded l X
  eq : m.e X = x

theorem read (g : Guarded l X) : m.Read X (m.e X) := ⟨g, rfl⟩

theorem zero : m.Read (fun _ => 0) 0 := ⟨.const _, map_zero _⟩

theorem mono_diff (g : Guarded l (fun i => Y i - X i)) (h : X ≤ᶠ[l] Y) :
    m.e X ≤ m.e Y := by
  rw [← sub_nonneg, ← map_sub]
  exact m.nonneg g (h.mono fun _ => sub_nonneg.mpr)

theorem congr (h : X =ᶠ[l] Y) : m.e X = m.e Y :=
  le_antisymm (m.mono_diff ((Guarded.const 0).congr
    (h.mono fun _ p => (sub_eq_zero.mpr p.symm).symm)) h.le)
    (m.mono_diff ((Guarded.const 0).congr
      (h.mono fun _ p => (sub_eq_zero.mpr p).symm)) h.ge)

variable {m}

namespace Read

theorem congr (p : m.Read X x) (h : X =ᶠ[l] Y) : m.Read Y x :=
  ⟨p.guard.congr h, (m.congr h.symm).trans p.eq⟩

theorem unique (p : m.Read X x) (q : m.Read X y) : x = y := p.eq.symm.trans q.eq

theorem le (p : m.Read X x) (q : m.Read Y y) (h : X ≤ᶠ[l] Y) : x ≤ y := by
  rw [← p.eq, ← q.eq]
  exact m.mono_diff (q.guard.sub p.guard) h

theorem nonneg (p : m.Read X x) (h : ∀ᶠ i in l, 0 ≤ X i) : 0 ≤ x := m.zero.le p h

theorem add (p : m.Read X x) (q : m.Read Y y) : m.Read (fun i => X i + Y i) (x+y) :=
  ⟨p.guard.add q.guard, by rw [← p.eq, ← q.eq, ← map_add]; rfl⟩

theorem neg (p : m.Read X x) : m.Read (fun i => -X i) (-x) :=
  ⟨p.guard.neg, by rw [← p.eq, ← map_neg]; rfl⟩

theorem sub (p : m.Read X x) (q : m.Read Y y) : m.Read (fun i => X i - Y i) (x-y) :=
  ⟨p.guard.sub q.guard, by rw [← p.eq, ← q.eq, ← map_sub]; rfl⟩

theorem const_mul (p : m.Read X x) (c : ℝ) : m.Read (fun i => c * X i) (c*x) :=
  ⟨p.guard.const_mul _, by rw [← p.eq]; exact map_smul m.e c X⟩

theorem mul_const (p : m.Read X x) (c : ℝ) : m.Read (fun i => X i * c) (x*c) := by
  simpa only [mul_comm c] using p.const_mul c

theorem div_const (p : m.Read X x) (c : ℝ) : m.Read (fun i => X i / c) (x/c) := by
  simpa only [div_eq_mul_inv] using p.mul_const c⁻¹

/-- Cauchy–Schwarz; use also for weighted versions via a pointwise
quadratic comparison hypothesis. -/
theorem cauchy_of_nonneg {Z : α → ℝ} {z} (p : m.Read X x) (q : m.Read Y y) (r : m.Read Z z)
    (h : ∀ t, ∀ᶠ i in l, 0 ≤ X i * (t*t) + 2 * Z i * t + Y i) :
    z ^ 2 ≤ x * y := by
  have hd : discrim x (2*z) y ≤ 0 := discrim_le_zero fun t =>
    (((p.mul_const (t*t)).add ((r.const_mul 2).mul_const t)).add q).nonneg (h t)
  unfold discrim at hd
  linear_combination hd / 4

theorem cauchy {z} (p : m.Read (fun i => X i ^ 2) x) (q : m.Read (fun i => Y i ^ 2) y)
    (r : m.Read (fun i => X i * Y i) z) : z ^ 2 ≤ x * y :=
  p.cauchy_of_nonneg q r fun t => .of_forall fun i => by
    linear_combination sq_nonneg (X i * t + Y i)

end Read

variable (m)

/-- Constant through the meter (for use in products). -/
structure Pin (X : α → ℝ) (x : ℝ) : Prop where
  read : m.Read X x
  scale {Z z} : m.Read Z z → m.Read (fun i => X i * Z i) (x*z)

/-- Unit total reading. -/
def Normal : Prop := m.e 1 = 1

variable {m}

theorem Normal.read (n : m.Normal) (x : ℝ) : m.Read (fun _ => x) x := by
  have p : m.Read (fun _ => 1) 1 := ⟨.const _, n⟩
  simpa using p.const_mul x

theorem Normal.pin (n : m.Normal) (x : ℝ) : m.Pin (fun _ => x) x :=
  ⟨n.read x, fun q => q.const_mul x⟩

theorem Read.mul (q : m.Read Y y) (p : m.Pin X x) : m.Read (fun i => Y i * X i) (y*x) := by
  rw [mul_comm]
  exact (p.scale q).congr (.of_forall fun _ => mul_comm ..)

namespace Pin

theorem add (p : m.Pin X x) (q : m.Pin Y y) : m.Pin (fun i => X i + Y i) (x+y) :=
  ⟨p.read.add q.read, fun r => by simpa only [add_mul] using (p.scale r).add (q.scale r)⟩

theorem sub (p : m.Pin X x) (q : m.Pin Y y) : m.Pin (fun i => X i - Y i) (x-y) :=
  ⟨p.read.sub q.read, fun r => by simpa only [sub_mul] using (p.scale r).sub (q.scale r)⟩

theorem mul (p : m.Pin X x) (q : m.Pin Y y) : m.Pin (fun i => X i * Y i) (x*y) :=
  ⟨p.scale q.read, fun r => by simpa only [mul_assoc] using p.scale (q.scale r)⟩

theorem const_mul (p : m.Pin X x) (c : ℝ) : m.Pin (fun i => c * X i) (c*x) :=
  ⟨p.read.const_mul c, fun r => by simpa only [mul_assoc] using (p.scale r).const_mul c⟩

theorem sq (p : m.Pin X x) : m.Pin (fun i => X i ^ 2) (x ^ 2) := by
  simpa only [pow_two] using p.mul p

theorem congr (p : m.Pin X x) (h : X =ᶠ[l] Y) : m.Pin Y x :=
  ⟨p.read.congr h, fun q => (p.scale q).congr (h.mono fun _ he => by simp only [he])⟩

end Pin

theorem Normal.pin_of_sq (n : m.Normal) (p : m.Read X x)
    (q : m.Read (fun i => X i ^ 2) (x^2)) : m.Pin X x := by
  have t : m.Read (fun i => (X i - x)^2) 0 := by
    have h := (q.sub (p.const_mul (2*x))).add (n.read (x^2))
    rw [show x^2 - 2*x*x + x^2 = 0 by ring] at h
    exact h.congr (.of_forall fun _ => by ring)
  refine ⟨p, ?_⟩
  intro Z z r
  have s := m.read (p.guard.mul r.guard)
  have h := t.cauchy (m.read r.guard.sq)
    ((s.sub (r.const_mul x)).congr (.of_forall fun _ => (sub_mul ..).symm))
  rw [zero_mul, sq_nonpos_iff, sub_eq_zero] at h
  exact h ▸ s

theorem Normal.read_of_tendsto (n : m.Normal) (h : Tendsto X l (𝓝 x)) : m.Read X x := by
  have p := m.read (.of_tendsto h)
  refine ⟨p.guard, le_antisymm ?_ ?_⟩
  · exact le_of_forall_gt_imp_ge_of_dense fun a ha => p.le (n.read a)
      (h.eventually (ge_mem_nhds ha))
  · exact le_of_forall_lt_imp_le_of_dense fun a ha => (n.read a).le p
      (h.eventually (le_mem_nhds ha))

theorem Normal.tendsto (n : m.Normal) (h : Tendsto X l (𝓝 x)) : m.Pin X x :=
  n.pin_of_sq (n.read_of_tendsto h) (n.read_of_tendsto (h.pow 2))

variable (m)

/-- Root mean square even if `m` is not normalized. -/
def rms (X : α → ℝ) : ℝ := √(m.e fun i => X i ^ 2)

theorem rms_nonneg (X) : 0 ≤ m.rms X := Real.sqrt_nonneg _

theorem read_sq (g : Guarded l X) : m.Read (fun i => X i ^ 2) (m.rms X ^ 2) := by
  have r := m.read g.sq
  rwa [rms, Real.sq_sqrt (r.nonneg (.of_forall fun _ => sq_nonneg _))]

theorem rms_mono (g : Guarded l Y) (h : ∀ᶠ i in l, |X i| ≤ Y i) : m.rms X ≤ m.rms Y :=
  le_of_sq_le_sq ((m.read_sq (g.mono' h)).le (m.read_sq g)
    (h.mono fun _ hi => sq_le_sq.mpr (hi.trans (le_abs_self _)))) (m.rms_nonneg _)

theorem rms_add (g : Guarded l X) (h : Guarded l Y) :
    m.rms (fun i => X i + Y i) ≤ m.rms X + m.rms Y := by
  have p := m.read_sq g
  have q := m.read_sq h
  have r := m.read (g.mul h)
  have s := p.cauchy q r
  rw [← mul_pow] at s
  have k := le_of_sq_le_sq s (mul_nonneg (m.rms_nonneg X) (m.rms_nonneg Y))
  refine le_of_sq_le_sq ?_ (add_nonneg (m.rms_nonneg _) (m.rms_nonneg _))
  have h₁ := (m.read_sq (g.add h)).le ((p.add (r.const_mul 2)).add q)
    (.of_forall fun _ => by dsimp only; exact le_of_eq (by ring))
  linear_combination h₁ + 2 * k

theorem rms_le_add (g : Guarded l X) (h : Guarded l Y) {Z : α → ℝ}
    (hle : ∀ᶠ i in l, |Z i| ≤ X i + Y i) :
    m.rms Z ≤ m.rms X + m.rms Y :=
  (m.rms_mono (g.add h) hle).trans (m.rms_add g h)

variable {m}

theorem rms_eq (h : m.Read (fun i => X i ^ 2) (x ^ 2)) (hx : 0 ≤ x) :
    m.rms X = x := by rw [rms, h.eq, Real.sqrt_sq hx]

theorem Pin.rms (p : m.Pin X x) (hx : 0 ≤ x) : m.rms X = x :=
  rms_eq p.sq.read hx

theorem rms_div (m : BillMeter l) (g : Guarded l X) {d : ℝ} (hd : 0 ≤ d) :
    m.rms (fun i => X i / d) = m.rms X / d := by
  apply rms_eq _ (div_nonneg (m.rms_nonneg X) hd)
  simpa only [div_pow] using (m.read_sq g).div_const (d ^ 2)

theorem Normal.le_rms (n : m.Normal) (g : Guarded l X) : m.e X ≤ m.rms X := by
  have s : m.Read (fun i => X i * 1) (m.e X) := by simpa using m.read g
  have h : m.e X ^ 2 ≤ m.rms X ^ 2 * (1:ℝ) ^ 2 :=
    (m.read_sq g).cauchy (n.read _) s
  exact le_of_sq_le_sq (by simpa using h) (m.rms_nonneg X)

end BillMeter
end OAI.NumberTheory.Langlands.BlochKato.SR
