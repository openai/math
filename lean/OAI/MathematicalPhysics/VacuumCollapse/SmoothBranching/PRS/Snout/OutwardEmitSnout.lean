module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2API

/-!
# The linear problem for emissions with prescribed decay

This file gives the contract for the linear inversion on the actual half-line
in (the variant here of) PRS VI.D.1, and a rank persistence consequence.

Recall the chamber (“shop”) framework from the main proof, particularly:

* `Ha.Shop`, `Ha.Machine`: the linear wave machine and the
  shop (support restrictions for waves);
* `Ground.Phase`, `Ha.Shop.state`: the state and its Sobolev gauge at level s;
* `Ground.Wave`: wave gauge;
* `Ha.Machine.Post`, `Ha.Machine.Upper`: frozen periodic regular machine
  and conditions for infinitesimally small perturbations;
* `Ha.Machine.Cold`: transport hypothesis;
* `Green.Gap`, `Green.Past`: the gap (no full homogeneous orbit bounded
  with exponent) and the subspace of endpoints of bounded-with-exponent
  ancient homogeneous orbits.

We use weighted gauges on the half-line. The weights are per-slab as in PRS;
the period here is fixed. The contract is `Snout.API`. The snout
(the terminal seam) is at 0. We keep the shop fixed.
We only solve the homogeneous linear problem here: thanks to the secant
identity this suffices even for the nonlinear problems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ha Ground Ultra Set Topology

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- For convenience we solve a bit beyond the terminal reading,
always up to time 2 (open). -/
abbrev arena : Set ℝ := Iio 2

def slab (P : ℝ) (k : ℤ) : Set ℝ :=
  Icc (k * P) ((k + 1 : ℤ) * P)

def Deep (i : Hy ℤ) : Prop := ∀ j : ℤ, Ev (i ≤ j)

def Rate (P : ℝ) (w : Hy (ℤ → ℝ)) (i : Hy ℤ) (β : ℝ) : Prop :=
  ∀ j : ℤ, Ev (i + j < 0) →
    Near (𝓝 (Real.exp (β * P))) (w (i + j + 1) / w (i + j))

structure Weight (w : ℤ → ℝ) : Prop where
  zero : w 0 = 1
  pos : ∀ k ≤ 0, 0 < w k
  mono : MonotoneOn w (Iic 0)

/-- Weighted version of a slab gauge, on the ancient half-line. -/
def weighted {E : Type} (P : ℝ) (w : ℤ → ℝ) (q : Set ℝ → Gauge E) : Gauge E :=
  (q arena).both ⟨fun u A => ∀ k < 0, q (slab P k) u (A * w k)⟩

abbrev Reading (I : Type) (n : ℕ) := Phase (I → ℝ) →ₗ[ℝ] V n

variable {I : Type} [Fintype I] {n : ℕ}

/-- Solvability and estimates, with the terminal condition on the reading. -/
structure Ancient (l : Machine I) (c : Shop) (P s : ℝ) (w : ℤ → ℝ)
    (L : Reading I n) (C : ℝ) : Prop where
  pos : 0 < C
  solve (y : V n) :
    ∃ u, l.Sol c s arena 0 u ∧ L (u.pair 0) = y ∧ (weighted P w (Wave s)).mem u
  estimate {u} : l.Sol c s arena 0 u → (weighted P w (Wave s)).mem u →
    weighted P w (Wave s) u (C * ‖L (u.pair 0)‖)

abbrev past (l : Machine I) (c : Shop) (P s β : ℝ) :=
  Green.Past (c.state s 0) (l.monoMap c P) (β * P)

def Bounded (L : Reading I n) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {v A}, Phase.gauge 20 v A → ‖L v‖ ≤ C * A

variable [DecidableEq I]

/-- A frozen model at some center. -/
structure Frozen (l : Machine I) (c : Shop) (P r s β : ℝ) : Prop where
  post : l.Post c P r
  cold : l.Cold c P s β
  gap : Green.Gap (c.state s 0) (l.monoMap c P) (β * P)

/-- The machine around slab i is close, slab-by-slab on an oversized
window, to the frozen model, and the weight ratios approximate
the corresponding exponent. -/
structure Center (c : Shop) (P r s : ℝ) (m : Hy (Machine I)) (w : Hy (ℤ → ℝ))
    (i : Hy ℤ) (l : Machine I) (β : ℝ) : Prop where
  frozen : Frozen l c P r s β
  near : ∃ R : Hy ℤ, (∀ j : ℤ, Ev (j ≤ R)) ∧
    ∀ k : Hy ℤ, Ev (|k - i| ≤ R ∧ k < 0) →
      l.Upper c P r s (m.advance (k * P)) (Icc 0 P)
  rate : Rate P w i β

/-- Hypotheses on the half-line machine, weights and reading.

At zero the reading detects the past space. At infinitely negative
centers the rank is at least n (expressed as the existence of auxiliary
readings). These are conditions on the frozen models there. -/
structure Walk (c : Shop) (P r s : ℝ) (m : Hy (Machine I)) (w : Hy (ℤ → ℝ))
    (L : Reading I n) : Prop where
  level : 22 ≤ s
  high : s ≤ r + 1
  bound : Bounded L
  ready : Ev (m.Ready c r (Iic 0))
  aligned : Ev (m.Aligned P)
  weight : Ev (Weight w)
  head : ∃ l β, Center c P r s m w 0 l β ∧ InjOn L (past l c P s β)
  tail : ∀ i : Hy ℤ, Deep i →
    ∃ l β, Center c P r s m w i l β ∧
      ∃ K : Reading I n, Bounded K ∧ SurjOn K (past l c P s β) univ

class API : Prop where
  solve {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {c : Shop} {P r s : ℝ}
      {m : Hy (Machine I)} {w : Hy (ℤ → ℝ)} {L : Reading I n}
      (h : Walk c P r s m w L)
      (hm : Ev (m.NoDelay ∧ m.damp = 0))
      (hr : ∃ C : ℝ, Ev (m.Regular c r arena C)) :
    ∃ C : ℝ, 0 < C ∧ Ev (Ancient m c P s w L C)
  /-- Rank persistence near a frozen machine. -/
  persist {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {c : Shop} {P r s β : ℝ}
      {l : Machine I} {L : Reading I n} {m : Hy (Machine I)} {b : Hy ℝ}
      (hs : 22 ≤ s) (hr : s ≤ r + 1) (h : Frozen l c P r s β)
      (hL : Bounded L) (hbij : BijOn L (past l c P s β) univ)
      (hm : ∀ [UIdx], m.Post c P r) (hu : l.Upper c P r s m (Icc 0 P))
      (hb : Near (𝓝 β) b) (hb' : Ev (0 ≤ b)) :
    Ev (BijOn L (past m c P s b) univ)

/-! ## Elementary operations -/

variable {P : ℝ} {w : ℤ → ℝ} {k : ℤ}

theorem Weight.le_one (h : Weight w) (hk : k ≤ 0) : w k ≤ 1 :=
  (h.mono hk (le_rfl : (0 : ℤ) ≤ 0) hk).trans h.zero.le

theorem edge_lt (hp : 0 < P) {i j : ℤ} (h : i < j) :
    (i : ℝ) * P < j * P :=
  mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) hp

theorem slab_lt (hp : 0 < P) (k : ℤ) : (k : ℝ) * P < (k + 1 : ℤ) * P :=
  edge_lt hp (lt_add_one _)

theorem slab_past (hp : 0 < P) (hk : k < 0) : slab P k ⊆ Iic 0 :=
  fun _ h => h.2.trans <| mul_nonpos_of_nonpos_of_nonneg
    (Int.cast_nonpos.mpr hk) hp.le

theorem exists_slab (hp : 0 < P) {t : ℝ} (ht : t ≤ 0) :
    ∃ k < 0, t ∈ slab P k := by
  have h0 : ⌈t / P⌉ ≤ 0 :=
    Int.ceil_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg ht hp.le)
  refine ⟨⌈t / P⌉ - 1, by omega, ?_, ?_⟩
  · rw [Int.cast_sub, Int.cast_one]
    exact (le_div_iff₀ hp).mp (Int.ceil_lt_add_one _ |>.le |> sub_le_iff_le_add.mpr)
  · rw [sub_add_cancel]
    exact (div_le_iff₀ hp).mp (Int.le_ceil _)

theorem Weight.valid (hw : Weight w) {E : Type} [AddCommGroup E] [Module ℝ E]
    {q : Set ℝ → Gauge E} (hq : ∀ T, (q T).Valid) :
    (weighted P w q).Valid :=
  (hq _).both {
    nonneg _ _ h := nonneg_of_mul_nonneg_left ((hq _).nonneg (h (-1) (by decide)))
      (hw.pos _ (by decide))
    zero k _ := by simpa only [zero_mul] using (hq (slab P k)).zero
    mono _ _ _ h hab k hk := (hq _).mono (h k hk)
      (mul_le_mul_of_nonneg_right hab (hw.pos k hk.le).le)
    add _ _ _ _ hx hy k hk := by rw [add_mul]; exact (hq _).add (hx k hk) (hy k hk)
    smul c _ _ hx k hk := by rw [mul_assoc]; exact (hq _).smul c (hx k hk)
    closed _ _ h k hk := (hq _).closed fun t ht => by
      have hwk := hw.pos k hk.le
      simpa only [div_mul_cancel₀ _ hwk.ne'] using h _ ((lt_div_iff₀ hwk).mpr ht) k hk
  }

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Shop} {s A : ℝ}

theorem Weight.wave_valid (hw : Weight w) : (weighted P w (Wave (E := E) s)).Valid :=
  hw.valid (fun _ => Wave_valid)

theorem deep_or {i : Hy ℤ} (hi : Ev (i ≤ 0)) : Deep i ∨ ∃ j : ℤ, j ≤ 0 ∧ Ev (i = j) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨k, hk⟩ := not_forall.mp h
  have hm : Icc k 0 ∈ ultra.map @i := by
    change Ev (i ∈ Icc k 0)
    filter_upwards [ev_not.mpr hk, hi] with _ hk hi using ⟨lt_of_not_ge hk |>.le, hi⟩
  obtain ⟨j, hj, e⟩ := Ultrafilter.eq_pure_of_finite_mem (finite_Icc ..) hm
  refine ⟨j, hj.2, show {j} ∈ ultra.map @i from ?_⟩
  rw [e]
  exact rfl

theorem past_arena : Iic 0 ⊆ arena := Iic_subset_Iio.mpr (by norm_num)

theorem slab_arena (hp : 0 < P) {i : ℤ} (hi : i < 0) : slab P i ⊆ arena :=
  (slab_past hp hi).trans past_arena

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout
