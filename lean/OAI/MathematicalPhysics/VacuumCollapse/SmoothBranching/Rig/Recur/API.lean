module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Chart

/-!
# Solving sequence-space recurrences (Nf)

For a longitudinal + transverse array of points, the equations are

* step longitudinally by adding `F` (depends on the edge),
* solve for transverse position at a node by setting equal to `G` (depends on the two
  adjoining edges).

Package `Ops.Core` among other things solves the full-line problem with longitudinal anchor
and half-line with Dirichlet endpoint, and exponentially shadows half-line by full-line
solutions.

The strong regime (for strong lenses) has a small transverse coupling rather than just
a coercivity hypothesis. We give the API in this regime, including bounds through three
derivatives. Proofs (and other regimes) separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Set Topology
open Hb (End)

abbrev Q := ℝ × V 2
abbrev Edge := Q × V 2
abbrev Track := ℤ → Q

def tail (s : End) (k : ℤ) : Set ℤ := match s with
  | .stable => Ici k
  | .unstable => Iic k

def nth (s : End) (k : ℤ) (n : ℕ) : ℤ := match s with
  | .stable => k + n
  | .unstable => k - n

lemma mem_tail (s : End) (k : ℤ) : k ∈ tail s k := by cases s <;> simp [tail]

lemma tail_mono {s : End} {k i : ℤ} (h : i ∈ tail s k) : tail s i ⊆ tail s k := by
  cases s
  · exact Ici_subset_Ici.mpr h
  · exact Iic_subset_Iic.mpr h

lemma nth_mem_tail (s : End) (k : ℤ) (n : ℕ) : nth s k n ∈ tail s k := by
  cases s <;> simp [nth, tail]

lemma exists_nth {s : End} {k i : ℤ} (hi : i ∈ tail s k) : ∃ n : ℕ, i = nth s k n := by
  refine ⟨(i-k).natAbs, ?_⟩
  cases s <;> simp only [tail, mem_Ici, mem_Iic, nth] at * <;> omega

/-- The recurrence data. -/
structure Ops where
  F : ℤ → Edge → ℝ
  G : ℤ → Q × Edge → V 2

namespace Ops

variable (o : Ops)

/-- Recurrence on an interval `I`. -/
structure Sol (I : Set ℤ) (q : Track) : Prop where
  step {i} : i ∈ I → i+1 ∈ I → (q (i+1)).1 = (q i).1 + o.F i (q i, (q (i+1)).2)
  side {i} : i ∈ I → i-1 ∈ I → i+1 ∈ I →
    (q i).2 = o.G i (q (i-1), q i, (q (i+1)).2)

/-- Center (bi-infinite) solution with longitude `t` at `k`, evaluated at `i`. -/
def center (k i : ℤ) (t : ℝ) : Q :=
  (Classical.epsilon fun q => o.Sol univ q ∧ (q k).1 = t) i

/-- Half-line solution at `p`, evaluated at `i` along the tail. -/
def half (s : End) (k i : ℤ) (p : Q) : Q :=
  (Classical.epsilon fun q => o.Sol (tail s k) q ∧ q k = p) i

def labelAt (s : End) (k i : ℤ) (p : Q) : ℝ :=
  (o.center i k (o.half s k i p).1).1

/-- Center solution shadowing the half-line from `p`, specified by longitude at `k`. -/
def label (s : End) (k : ℤ) (p : Q) : ℝ :=
  limUnder atTop fun n => o.labelAt s k (nth s k n) p

structure Core (K C σ γ : ℝ) : Prop where
  center_sol (k t) : o.Sol univ (o.center k · t)
  center_self (k t) : (o.center k k t).1 = t
  center_eq {q} : o.Sol univ q → ∀ k i, o.center k i (q k).1 = q i
  increasing (k i) : StrictMono fun t => (o.center k i t).1
  center_bd (k i t) : ‖(o.center k i t).2‖ ≤ K
  center_lip {k i} (hi : |i-k| ≤ 2) (t t') : ‖o.center k i t - o.center k i t'‖ ≤ C * |t-t'|
  center_cont (k i) : Continuous (o.center k i)

  half_sol (s k p) : o.Sol (tail s k) (o.half s k · p)
  half_self (s k p) : o.half s k k p = p
  half_eq {q s k} : o.Sol (tail s k) q → ∀ {i}, i ∈ tail s k → o.half s k i (q k) = q i
  half_lip {s k i} (h : i ∈ tail s k) (hi : |i-k| ≤ 2) (p p') :
    ‖o.half s k i p - o.half s k i p'‖ ≤ C * ‖p-p'‖

  shadow {s k i} (hi : i ∈ tail s k) (p) :
    let c := (o.center k · (o.label s k p))
    let b := C * ‖p.2 - (c k).2‖ * Real.exp (-σ * |((i-k : ℤ) : ℝ)|)
    ‖o.half s k i p - c i‖ ≤ b ∧ |(o.half s k i p).1 - (c i).1| ≤ γ * b
  labelAt_tendsto (s k p) :
    Tendsto (fun n => o.labelAt s k (nth s k n) p) atTop (𝓝 (o.label s k p))
  shadow_fin {a b q} (hab : a ≤ b) (h : o.Sol (Icc a b) q) :
    ∃ t, ∀ i ∈ Icc a b,
      |(q i).1 - (o.center a i t).1| ≤ γ * C * (max ‖(q a).2‖ ‖(q b).2‖ + K)

/-- High regularity. -/
structure Reg (D : ℝ) : Prop where
  center_cd (k i) : ContDiff ℝ 3 (o.center k i)
  half_cd {s k i} (hi : i ∈ tail s k) : ContDiff ℝ 3 (o.half s k i)
  label_cd (s k) : ContDiff ℝ 1 (o.label s k)
  center_jet {k i} (hi : |i-k| ≤ 2) (t) : ∀ j ∈ Icc 1 3,
    ‖iteratedFDeriv ℝ j (o.center k i) t‖ ≤ D
  half_jet {s k i} (h : i ∈ tail s k) (hi : |i-k| ≤ 2) (p) : ∀ j ∈ Icc 1 3,
    ‖iteratedFDeriv ℝ j (o.half s k i) p‖ ≤ D

/-- Strong recurrence hypotheses, first-order. -/
structure Strong (K δ γ : ℝ) : Prop where
  nonneg : 0 ≤ γ
  small : γ ≤ δ
  F_bd (i p) : |o.F i p| ≤ K
  G_bd (i p) : ‖o.G i p‖ ≤ K
  F_lip (i p q) : |o.F i p - o.F i q| ≤ δ * |p.1.1 - q.1.1| + γ * ‖p-q‖
  G_lip (i p q) : ‖o.G i p - o.G i q‖ ≤
    K * max |p.1.1 - q.1.1| |p.2.1.1 - q.2.1.1| + (1/8) * ‖p-q‖

/-- Higher regularity hypotheses. -/
structure High (M : ℝ) : Prop where
  F_cd (i) : ContDiff ℝ 4 (o.F i)
  G_cd (i) : ContDiff ℝ 4 (o.G i)
  F_bd (i p) : ∀ j ∈ Icc 1 4, ‖iteratedFDeriv ℝ j (o.F i) p‖ ≤ M
  G_bd (i p) : ∀ j ∈ Icc 1 4, ‖iteratedFDeriv ℝ j (o.G i) p‖ ≤ M

structure Converges {ι : Type} (l : Filter ι) (O : ι → Ops) (o : Ops) : Prop where
  center (k i t) : TendsCAt 2 l (fun a => (O a).center k i) (o.center k i) t
  half {s k i} (hi : i ∈ tail s k) (p) : TendsCAt 2 l (fun a => (O a).half s k i) (o.half s k i) p
  label (s k p) : TendsCAt 1 l (fun a => (O a).label s k) (o.label s k) p

end Ops

/-- Estimates in the strong regime. The admissible smallness `δ`, constant `C` and rate
`σ` only depend on `K`. The jet bound and derivative convergence of the label involve the
higher regularity bound `M` as well. -/
structure Law (K δ C σ : ℝ) : Prop where
  core {o : Ops} {γ} (h : o.Strong K δ γ) : o.Core K C σ γ
  reg (M) : ∃ D, ∀ {o : Ops} {γ}, o.Strong K δ γ → o.High M → o.Reg D
  label (M R) {η} (hη : 0 < η) :
    ∃ γ₀ > 0, ∀ {o : Ops} {γ}, o.Strong K δ γ → o.High M → γ ≤ γ₀ →
      ∀ s k (p : Q), ‖p.2‖ ≤ R →
      ‖fderiv ℝ (o.label s k) p - ContinuousLinearMap.fst ℝ ℝ (V 2)‖ ≤ η
  converges {ι : Type} {l : Filter ι} {O : ι → Ops} {o : Ops} {γ M} :
    o.Strong K δ γ → o.High M →
    (∀ᶠ a in l, (O a).Strong K δ γ ∧ (O a).High M) →
    (∀ i p, Tendsto (fun a => (O a).F i p) l (𝓝 (o.F i p))) →
    (∀ i p, Tendsto (fun a => (O a).G i p) l (𝓝 (o.G i p))) →
    Ops.Converges l O o

class API : Prop where
  law {K : ℝ} (hK : 1 ≤ K) : ∃ δ > 0, ∃ C ≥ 1, ∃ σ > 0, Law K δ C σ

/-! ## Consequences -/

namespace Ops

/-- A shift of the recurrence data (e.g., by a period). -/
structure Shift (o o' : Ops) (d : ℤ) : Prop where
  F (i) : o'.F (i+d) = o.F i
  G (i) : o'.G (i+d) = o.G i

variable {o o' : Ops} {I I' : Set ℤ} {q : Track} {d : ℤ}

theorem Sol.mono (h : o.Sol I q) (hI : I' ⊆ I) : o.Sol I' q where
  step h₀ h₁ := h.step (hI h₀) (hI h₁)
  side h₀ h₁ h₂ := h.side (hI h₀) (hI h₁) (hI h₂)

theorem Sol.shift (h : o'.Sol I' q) (hs : o.Shift o' d) (hI : ∀ {i}, i ∈ I → i + d ∈ I') :
    o.Sol I (fun i => q (i+d)) where
  step {i} h₀ h₁ := by
    have h₁' := hI h₁
    rw [add_right_comm i 1 d] at h₁' ⊢
    rw [h.step (hI h₀) h₁', hs.F]
  side {i} h₀ h₁ h₂ := by
    have h₁' := hI h₁
    have h₂' := hI h₂
    rw [add_right_comm i 1 d] at h₂' ⊢
    rw [show i-1+d = i+d-1 by omega] at h₁' ⊢
    exact (h.side (hI h₀) h₁' h₂').trans (congrFun (hs.G i) _)

namespace Core

variable {K C σ γ : ℝ} (h : o.Core K C σ γ)
include h

theorem center_comp (k i j t) : o.center i j (o.center k i t).1 = o.center k j t :=
  h.center_eq (h.center_sol k t) i j

theorem half_comp {s k i j} (hi : i ∈ tail s k) (hj : j ∈ tail s i) (p) :
    o.half s i j (o.half s k i p) = o.half s k j p :=
  h.half_eq ((h.half_sol s k p).mono (tail_mono hi)) hj

theorem half_center {s k i} (hi : i ∈ tail s k) (j t) :
    o.half s k i (o.center j k t) = o.center j i t :=
  h.half_eq ((h.center_sol j t).mono (subset_univ _)) hi

theorem label_comp {s k i} (hi : i ∈ tail s k) (p) :
    o.label s i (o.half s k i p) = (o.center k i (o.label s k p)).1 := by
  refine tendsto_nhds_unique (h.labelAt_tendsto ..) ?_
  obtain ⟨m,hm⟩ := exists_nth hi
  have hn (n : ℕ) : nth s k (n+m) = nth s i n := by
    rw [hm]; cases s <;> simp only [nth] <;> omega
  have ht := ((h.center_cont k i).fst.tendsto _).comp (h.labelAt_tendsto s k p)
  refine (ht.comp (tendsto_add_atTop_nat m)).congr (fun n => ?_)
  simp only [Function.comp_apply, hn, labelAt]
  rw [h.half_comp hi (nth_mem_tail ..), h.center_comp]

theorem label_center (s k t) : o.label s k (o.center k k t) = t := by
  have ha n : o.labelAt s k (nth s k n) (o.center k k t) = t := by
    rw [labelAt, h.half_center (nth_mem_tail ..), h.center_comp, h.center_self]
  rw [label, funext ha]
  exact tendsto_const_nhds.limUnder_eq

/-- The error in the label is especially small for weak longitudinal coupling. -/
theorem label_bound (hγ : 0 ≤ γ) (hC : 0 ≤ C) (s k) (p : Q) :
    |o.label s k p - p.1| ≤ γ * C * (‖p.2‖ + K) := by
  have b := (h.shadow (mem_tail s k) p).2
  rw [h.half_self, h.center_self, sub_self, Int.cast_zero, abs_zero, mul_zero, Real.exp_zero,
    mul_one, ← mul_assoc] at b
  rw [abs_sub_comm]
  refine b.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hγ hC))
  exact (norm_sub_le ..).trans (by gcongr; apply h.center_bd)

section

variable (h' : o'.Core K C σ γ) (hs : o.Shift o' d)
include h' hs

theorem center_shift (k i) : o'.center (k+d) (i+d) = o.center k i := by
  funext t
  have a := (h'.center_sol (k+d) t).shift (I := univ) hs (fun _ => mem_univ _)
  have b := (h.center_eq a k i).symm
  rwa [h'.center_self] at b

theorem half_shift {s k i} (hi : i ∈ tail s k) : o'.half s (k+d) (i+d) = o.half s k i := by
  funext p
  have a := (h'.half_sol s (k+d) p).shift (I := tail s k) hs (by
    intro j hj
    cases s <;> simp only [tail, mem_Ici, mem_Iic] at hj ⊢ <;> omega)
  have b := (h.half_eq a hi).symm
  rwa [h'.half_self] at b

theorem label_shift (s k) : o'.label s (k+d) = o.label s k := by
  funext p
  refine congrArg (limUnder atTop) (funext fun n => ?_)
  have hn : nth s (k+d) n = nth s k n + d := by cases s <;> simp only [nth] <;> omega
  simp only [labelAt, hn, h.center_shift h' hs, h.half_shift h' hs (nth_mem_tail ..)]

end
end Core
end Ops

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur
