module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Atom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Mask.Flow

/-!
The tapered spectral matrix. Shared by conductor/trace recovery and discrepancy.
The estimate of the trace-norm perturbation is in dual form: control after
every mask. We keep separate
* the double exponential tail/Poisson-density estimate (`taper`),
* the absolute cutoff error on the arithmetic side (`untapered`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Complex
open scoped Real Topology

namespace BSDSpec.Recovery.Ell
open Kernel

open Fan Contour

structure Sweep (ι : Type) where
  B : ℝ
  Y : ℝ
  J : ℝ → ℂ
  H : FilterOp
  t : ℝ
  u : ι → ℝ

namespace Sweep

variable {ι : Type} (s : Sweep ι)

def Good : Prop := 100 ≤ s.B ∧ Enhance (s.B/8) 2 s.J s.H

def d (i j : ι) := s.t + s.u i - s.u j
def gain := exp (I * s.Y * s.t)
def arch : Mat ι := Matrix.of fun i j =>
  s.gain * archTerm (row s.B s.H (s.d i j)) s.Y

def edge (v : ℝ) := max 0 (min 1 (radius s.Y s.B - |v|))

def raw (v : ℝ) :=
  atom s.u (I * v) (s.gain * row s.B s.H s.t v)

def sample (τ : ℝ) : Mat ι :=
  (s.edge (τ - s.Y) : ℂ) • s.raw (τ - s.Y)

theorem norm_gain : ‖s.gain‖ = 1 := by simp [gain, norm_exp]

theorem norm_row (v t : ℝ) : ‖row s.B s.H t v‖ = ‖kernel s.B s.H v‖ := by
  rw [row, norm_mul, norm_exp]
  simp

theorem raw_apply (v : ℝ) (i j) :
    s.raw v i j = s.gain * row s.B s.H (s.d i j) v := by
  rw [raw, atom, Matrix.of_apply, mul_left_comm, row, row, ← mul_assoc (exp _), ← exp_add, d]
  push_cast
  ring_nf

theorem sample_apply (τ : ℝ) (i j) :
    s.sample τ i j = s.edge (τ - s.Y) *
      (s.gain * row s.B s.H (s.d i j) (τ - s.Y)) := by
  rw [sample, Matrix.smul_apply, raw_apply, smul_eq_mul]

theorem edge_nonneg (v) : 0 ≤ s.edge v := le_max_left ..

theorem edge_le (v) : s.edge v ≤ 1 := max_le zero_le_one (min_le_left ..)

theorem edge_norm (v) : ‖(s.edge v : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_of_nonneg (edge_nonneg ..)]
  exact s.edge_le v

theorem tail_factor (v : ℝ) : ‖(s.edge v : ℂ) - 1‖ ≤ 1 := by
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [s.edge_nonneg v, s.edge_le v]

theorem edge_one {v} (h : |v| < radius s.Y s.B - 1) : s.edge v = 1 := by
  rw [edge, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem sample_zero (τ : ℝ) (h : τ ∉ window s.Y (radius s.Y s.B)) : s.sample τ = 0 := by
  have h' : radius s.Y s.B < |τ - s.Y| := not_le.mp h
  rw [sample, edge, max_eq_left (le_trans (min_le_right ..) (sub_nonpos_of_le h'.le))]
  simp

theorem edge_lip (v w : ℝ) : ‖(s.edge v : ℂ) - s.edge w‖ ≤ |v-w| := by
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub ..

variable {s} {L : ℝ}

theorem Good.pos (h : s.Good) : 0 < s.B := by linarith [h.1]

theorem Good.facts (h : s.Good) : KernelFacts s.B s.J s.H := Contour.facts h.1 h.2

private theorem step {a b c d : ℂ} {C D A : ℝ} (ha : ‖a‖ ≤ 1) (h : ‖c-d‖ ≤ C)
    (hd : ‖d‖ ≤ D) (hab : ‖a-b‖ ≤ A) : ‖a*c - b*d‖ ≤ C + A*D := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a*d) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans h)
    (mul_le_mul hab hd (norm_nonneg _) ((norm_nonneg _).trans hab))

private theorem row_lip (h : s.Good) (ht : |s.t| ≤ L) (v w : ℝ) :
    ‖row s.B s.H s.t v - row s.B s.H s.t w‖ ≤ (1+L)*(10^9/s.B)*|v-w| := by
  have eq (x : ℝ) : I * s.t * x = (s.t : ℂ) * (I * x) := by ring
  rw [row, row, eq, eq]
  exact (step (column_norm (fun _ => s.t) v ()).le (h.facts.lip v w)
    (h.facts.norm w) ((column_sub (fun _ => s.t) v w ()).trans
      (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))).trans (le_of_eq (by ring))

variable [Fintype ι] [DecidableEq ι]
local notation "d₀" => (Fintype.card ι : ℝ)

theorem raw_bound (s : Sweep ι) (P : Mask ι) (v) :
    ‖P.peek (s.raw v)‖ ≤ d₀ * ‖kernel s.B s.H v‖ := by
  refine (P.atom_bound ..).trans ?_
  rw [norm_mul, s.norm_gain, one_mul, s.norm_row]

private theorem raw_small (h : s.Good) (P : Mask ι) (v) :
    ‖P.peek (s.raw v)‖ ≤ d₀ * (10^9/s.B) :=
  (raw_bound ..).trans (mul_le_mul_of_nonneg_left (h.facts.norm v) (by positivity))

private theorem raw_lip (h : s.Good) (ht : |s.t| ≤ L) (hu : ∀ i, |s.u i| ≤ L)
    (P : Mask ι) (v w) :
    ‖P.peek (s.raw v) - P.peek (s.raw w)‖ ≤ d₀ * ((1+3*L)*(10^9/s.B)*|v-w|) := by
  have hL := (abs_nonneg _).trans ht
  refine (P.atom_lip s.u hu ..).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← mul_sub, norm_mul, norm_gain, one_mul, norm_mul, norm_gain, one_mul, s.norm_row]
  exact (add_le_add (row_lip h ht ..)
    (mul_le_mul_of_nonneg_left (h.facts.norm w) (by positivity))).trans (le_of_eq (by ring))

theorem Good.test (h : s.Good) (ht : |s.t| ≤ L) (hu : ∀ i, |s.u i| ≤ L)
    (hl : 1 ≤ L) (P : Mask ι) :
    Test (window s.Y (radius s.Y s.B)) (d₀ * (10^11*L/s.B))
      (fun τ => (P.peek (s.sample τ)).re) where
  zero τ hv := by rw [sample_zero _ _ hv, map_zero]; rfl
  bound τ := by
    rw [sample, map_smul, smul_eq_mul]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (edge_norm ..)).trans
      ((raw_small h ..).trans ?_)
    have := h.pos
    gcongr
    linarith
  lip τ σ := by
    simp only [← sub_re, sample, map_smul, smul_eq_mul, Real.dist_eq]
    refine (abs_re_le_norm _).trans ((step (edge_norm ..)
      (raw_lip h ht hu ..) (raw_small h ..) (edge_lip ..)).trans ?_)
    rw [sub_sub_sub_cancel_right]
    have := h.pos
    calc
      _ = d₀ * ((2+3*L)*10^9/s.B) * |τ-σ| := by ring
      _ ≤ _ := by gcongr 3; linarith

theorem kill (s : Sweep ι) (P : Mask ι) (τ : ℝ)
    (h : P.kills (column s.u (I * ↑(τ-s.Y)))) :
    P.peek (s.sample τ) = 0 := by
  rw [sample, raw, map_smul, P.atom_kill _ _ _ h, smul_zero]

/-! ## Tail after taper -/

theorem logNat_nonneg (N : ℕ) : 0 ≤ Real.log N := by
  by_cases h : N = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem log_ge (Y : ℝ) : 1 ≤ Real.log (20 + |Y|) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_three, abs_nonneg Y])

private theorem taper_bound (h : s.Good) (P : Mask ι) (τ : ℝ) :
    ‖P.peek (s.sample τ) - P.peek (s.raw (τ - s.Y))‖ ≤
      d₀ * (Real.exp (-s.B) / (Real.log (20+|s.Y|) * (1+(τ-s.Y)^2))) := by
  have hY : 0 ≤ Real.log (20+|s.Y|) := zero_le_one.trans (log_ge _)
  rw [sample, map_smul, smul_eq_mul, ← sub_one_mul, norm_mul]
  rcases lt_or_ge |τ-s.Y| (radius s.Y s.B - 1) with small|large
  · rw [edge_one _ small, ofReal_one, sub_self, norm_zero, zero_mul]
    positivity
  exact (mul_le_of_le_one_left (norm_nonneg _) (tail_factor ..)).trans
    ((raw_bound ..).trans (mul_le_mul_of_nonneg_left (h.facts.tail _ _ large) (by positivity)))

variable {N : ℕ} {m : ℝ → ℝ} {a : ℕ → ℝ}

private theorem taper (h : s.Good) (r : Report N m a) (P : Mask ι) :
    let f := fun τ => m τ * P.peek (s.sample τ) - m τ * P.peek (s.raw (τ - s.Y))
    Summable f ∧ ‖∑' τ, f τ‖ ≤ d₀ * (40 * Real.exp (-s.B) * (1 + Real.log N)) := by
  intro f
  let g := fun τ => m τ / (1+(τ-s.Y)^2)
  let X := Real.log (20+|s.Y|)
  have hX : 1 ≤ X := log_ge _
  let C := d₀ * Real.exp (-s.B) / X
  have hg := r.poisson_one s.Y
  change Summable g ∧ |(∑' τ, g τ) - (Real.log N / 2 + X)| ≤ 32 at hg
  have bnd (τ : ℝ) : ‖f τ‖ ≤ C * g τ := by
    dsimp only [f]
    rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (r.nonneg _)]
    refine (mul_le_mul_of_nonneg_left (taper_bound h P τ) (r.nonneg _)).trans ?_
    apply le_of_eq
    dsimp [C, g, X]
    rw [← div_div]
    ring
  have hs := hg.1.hasSum.mul_left C
  refine ⟨hs.summable.of_norm_bounded bnd, (tsum_of_norm_bounded hs bnd).trans ?_⟩
  have hx : 0 < X := zero_lt_one.trans_le hX
  calc
    _ ≤ C * (X * (40 * (1 + Real.log N))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by unfold C; positivity)
      nlinarith [(abs_le.mp hg.2).2, logNat_nonneg N]
    _ = _ := by
      unfold C
      rw [← mul_assoc, div_mul_cancel₀ _ hx.ne']
      ring

/-! ## Arithmetic cutoff -/

/-- A candidate for the non-archimedean matrix (including log conductor) at a cutoff. -/
structure Predicts (s : Sweep ι) (N : ℕ) (a : ℕ → ℝ) (S : Finset ℕ) (A : Mat ι) : Prop where
  dim : d₀ ≤ 2 * s.B ^ 2
  exp (i j) : Real.exp |s.d i j| ≤ s.B
  tail (i j) : ∀ n : ℕ, 2 ≤ n → n ∉ S → |s.d i j| + 1/10 ≤ Real.log n
  entry (i j) : A i j = s.gain * (
    Real.log N * wave s.B s.J (-s.d i j) +
    ∑ n ∈ S, tone a (wave s.B s.J) (s.d i j) s.Y n)

private def complete (s : Sweep ι) (m : ℝ → ℝ) : Mat ι := Matrix.of fun i j =>
  s.gain * ∑' τ, m τ * row s.B s.H (s.d i j) (τ - s.Y)

private theorem full_sum (h : s.Good) (r : Report N m a) (P : Mask ι) :
    HasSum (fun τ => m τ * P.peek (s.raw (τ - s.Y))) (P.peek (s.complete m)) := by
  refine P.peek_hasSum_mul fun i j => ?_
  simp_rw [raw_apply]
  conv => arg 1; ext; rw [mul_left_comm]
  exact (r.full h.1 h.2 (s.d i j) s.Y).2.summable.hasSum.mul_left _

private theorem untapered (h : s.Good) (r : Report N m a)
    {S A} (p : s.Predicts N a S A) (P : Mask ι) :
    ‖P.peek (s.complete m) - P.peek (s.arch + A)‖ ≤ d₀ * (2 * 10^40 / s.B) := by
  have hb := h.pos
  rw [← map_sub]
  refine (P.peek_bound (e := 10^40 * s.B / s.B ^ 4) ?_).trans ?_
  · intro i j
    rw [Matrix.sub_apply, Matrix.add_apply, p.entry, complete, arch, Matrix.of_apply,
      Matrix.of_apply, ← mul_add, ← mul_sub, norm_mul, norm_gain, one_mul, ← add_assoc]
    refine (r.cutoff h.1 h.2 _ _ S (p.tail i j)).trans ?_
    gcongr
    exact p.exp i j
  · calc
      _ ≤ (d₀ * (2*s.B^2)) * _ := by rw [sq]; gcongr; exact p.dim
      _ = _ := by field_simp

def loss (B : ℝ) (N : ℕ) :=
  40 * Real.exp (-B) * (1 + Real.log N) + 2 * 10^40 / B

/-- Spectral/arithmetic test estimate, with the archimedean matrix retained exactly. -/
theorem Good.read (h : s.Good) (r : Report N m a)
    {S A} (p : s.Predicts N a S A) (P : Mask ι) :
    Summable (fun τ => m τ * P.peek (s.sample τ)) ∧
      ‖(∑' τ, m τ * P.peek (s.sample τ)) - P.peek (s.arch + A)‖ ≤ d₀ * loss s.B N := by
  obtain ⟨ht,ht'⟩ := taper h r P
  have hw := full_sum h r P
  have hs : Summable (fun τ => m τ * P.peek (s.sample τ)) :=
    (ht.add hw.summable).congr (fun τ => sub_add_cancel ..)
  refine ⟨hs, (norm_sub_le_norm_sub_add_norm_sub _ (P.peek (s.complete m)) _).trans ?_⟩
  rw [hs.tsum_sub hw.summable, hw.tsum_eq] at ht'
  rw [loss, mul_add]
  exact add_le_add ht' (untapered h r p P)

end Sweep
end BSDSpec.Recovery.Ell

end OAI.NumberTheory.BirchSwinnertonDyer
