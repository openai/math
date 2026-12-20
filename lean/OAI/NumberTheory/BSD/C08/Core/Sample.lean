module

public import OAI.NumberTheory.BSD.C04.PlaceEnv
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.LogPrime
public import OAI.NumberTheory.BSD.C08.Core.Cheap
public import OAI.NumberTheory.BSD.C09.Wave.Phase

@[expose] public section
noncomputable section

open Filter MeasureTheory

namespace OAI.NumberTheory.BSD.PlaceEnv

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (V : PlaceEnv A pr)

@[ext] structure Sample where
  n : ℝ
  p : pr
  e : (V.place p).Eval

namespace Sample

variable {V} (s : V.Sample)

def delta : ℝ := primeMass s.p

theorem delta_pos : 0 < s.delta := primeMass_pos _

variable (B : A.Bundle)

abbrev Cut (b : ℝ) := ((V.place s.p).R (b * s.delta) B).Cut

def len (b : ℝ) (x : s.Cut B b) := s.e.slice.len x / s.delta
def gap (b : ℝ) (x y : s.Cut B b) := s.e.slice.gap x y / s.delta
def d1 (b : ℝ) (x y : s.Cut B b) := s.e.slice.d1 x y / s.delta

def red (b : ℝ) (X : B.Cut) : s.Cut B b :=
  (V.place s.p).spec (b * s.delta) B X

/-- Projection to a shorter duration. -/
def proj {b c : ℝ} (h : c ≤ b) : s.Cut B b → s.Cut B c :=
  ((V.place s.p).shorter (mul_le_mul_of_nonneg_right h s.delta_pos.le) B.obj).map

theorem red_mono (b : ℝ) : Monotone (s.red B b) :=
  (V.place s.p).spec_mono ..

theorem proj_red {b c : ℝ} (h : c ≤ b) (X : B.Cut) :
    s.proj B h (s.red B b X) = s.red B c X :=
  (V.place s.p).shorter_spec ..

end Sample

/-- Contribution of one prime. -/
def share (F : V.Sample → ℝ) (n : ℝ) (p : pr) :=
  primeMass p * ∫ e, F ⟨n, p, e⟩ ∂(V.place p).prob

/-- Weighted integral at log position `n`. -/
def total (F : V.Sample → ℝ) (n : ℝ) := ∑' p, V.share F n p

/-- Integrability needed on one slice. -/
structure Tame (F : V.Sample → ℝ) (n : ℝ) : Prop where
  int (p : pr) : Integrable (fun e => F ⟨n, p, e⟩) (V.place p).prob
  summable : Summable (V.share F n)

theorem tame_zero (n) : V.Tame 0 n :=
  ⟨fun _ => integrable_zero _ _ _, by unfold share; simp⟩

theorem total_zero (n) : V.total 0 n = 0 := by
  simp [total, share]

variable {V} {F H : V.Sample → ℝ} {n : ℝ}

namespace Tame

theorem share_add (hf : V.Tame F n) (hh : V.Tame H n) (p) :
    V.share (F + H) n p = V.share F n p + V.share H n p := by
  simp only [share, Pi.add_apply, integral_add (hf.int p) (hh.int p), mul_add]

theorem add (hf : V.Tame F n) (hh : V.Tame H n) : V.Tame (F + H) n :=
  ⟨fun p => (hf.int p).add (hh.int p),
    (hf.summable.add hh.summable).congr fun p => (hf.share_add hh p).symm⟩

theorem total_add (hf : V.Tame F n) (hh : V.Tame H n) :
    V.total (F + H) n = V.total F n + V.total H n := by
  simp_rw [total, hf.share_add hh]
  exact hf.summable.tsum_add hh.summable

end Tame

theorem share_smul (F : V.Sample → ℝ) (c : ℝ) (n p) :
    V.share (c • F) n p = c * V.share F n p := by
  simp only [share, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  exact mul_left_comm ..

theorem total_smul (F : V.Sample → ℝ) (c : ℝ) (n) : V.total (c • F) n = c * V.total F n := by
  simp only [total, share_smul, tsum_mul_left]

theorem Tame.smul (hf : V.Tame F n) (c : ℝ) : V.Tame (c • F) n :=
  ⟨fun p => (hf.int p).const_mul _,
    (hf.summable.mul_left c).congr fun p => (share_smul F c n p).symm⟩

theorem Tame.total_mono (hf : V.Tame F n) (hh : V.Tame H n)
    (h : ∀ s, s.n = n → F s ≤ H s) : V.total F n ≤ V.total H n :=
  hf.summable.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left
    (integral_mono (hf.int p) (hh.int p) fun _ => h _ rfl) (primeMass_pos _).le) hh.summable

theorem tame_total_sum {ι : Type*} (a : Finset ι) (f : ι → V.Sample → ℝ)
    (h : ∀ i ∈ a, V.Tame (f i) n) :
    V.Tame (∑ i ∈ a, f i) n ∧ V.total (∑ i ∈ a, f i) n = ∑ i ∈ a, V.total (f i) n := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [tame_zero, total_zero]
  | @insert i a hi ih =>
    obtain ⟨ih, ihe⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h' := h i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h'.total_add ih, ihe]
    exact ⟨h'.add ih, rfl⟩

end OAI.NumberTheory.BSD.PlaceEnv

namespace OAI.NumberTheory.BSD.Rot

variable {G : PhaseGroup}

/-- Low-frequency translation at log position `n`. -/
def τ (n : ℝ) : Z G := Z.e (-n)

@[simp] theorem t_τ (n : ℝ) : (τ n : Z G).t = -n := rfl
@[simp] theorem g_τ (n : ℝ) : (τ n : Z G).g = 1 := rfl
@[simp] theorem freq_τ (n : ℝ) : (τ n : Z G).freq = Real.exp (-n) := rfl

theorem τ_comm (n : ℝ) (z : Z G) : τ n * z = z * τ n := Z.e_comm ..

open scoped Topology in
theorem tendsto_freq_τ :
    Tendsto (fun n => (τ n : Z G).freq) Rot.up (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mono_left Rot.up_le

end OAI.NumberTheory.BSD.Rot
