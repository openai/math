module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Count

/-!
# Spectral splittings

Interface to Paper V, Lemma 7.3. We cut off either the nondecaying
spectrum or just the expanding spectrum. `Split` gives a commuting
finite-rank projection `P` and an inverse `B` on its range (extended
by zero), characterized dynamically via power bounds in operator norm.
-/

open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
open Filter Topology

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
open scoped Analysis.NormEstimates.FastNormed

def Cut.flip : Cut → Cut
  | .all => .plus
  | .plus => .all

variable {X Y : Type*}

/-- Norm grows at most as `O(r ^ n)`. -/
def Rate [Norm X] (f : ℕ → X) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C * r ^ n

/-- Exponential decay for `.all`, subexponential growth for `.plus`. -/
def Slow [Norm X] (k : Cut) (f : ℕ → X) : Prop :=
  match k with
  | .all => ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Rate f r
  | .plus => ∀ r : ℝ, 1 < r → Rate f r

def PolynomialBound [Norm X] (f : ℕ → X) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C * ((n : ℝ) + 1) ^ d

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup X] [NormedAddCommGroup Y]
variable {k : Cut}

/-- Dichotomy for one linear step `M`. -/
structure Split [NormedSpace 𝕜 X] (M : X →L[𝕜] X) (k : Cut) where
  P : X →L[𝕜] X
  B : X →L[𝕜] X
  PP : P * P = P
  finite : FiniteDimensional 𝕜 P.range
  BP : B * P = B
  MB : M * B = P
  BM : B * M = P
  forth : Slow k fun n => M ^ n * (1 - P)
  back : Slow k.flip fun n => B ^ n * P
  poly : k = .all → PolynomialBound fun n => B ^ n * P

section rate
variable {f : ℕ → X} {g : ℕ → Y} {r s C : ℝ}

@[simp] theorem Cut.flip_flip (k : Cut) : k.flip.flip = k := by cases k <;> rfl

theorem Cut.one_le (h : k.high r) : 1 ≤ r := by
  cases k
  · exact h
  · exact le_of_lt h

theorem Rate.mono (h : Rate f r) (hr : 0 ≤ r) (hrs : r ≤ s) : Rate f s := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun n => (h n).trans (by gcongr)⟩

theorem Rate.bound (h : Rate f r) (hc : 0 ≤ C) (h' : ∀ n, ‖g n‖ ≤ C * ‖f n‖) :
    Rate g r := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨C * d, mul_nonneg hc hd, fun n => (h' n).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n) hc

theorem Slow.bound (h : Slow k f) (hc : 0 ≤ C) (h' : ∀ n, ‖g n‖ ≤ C * ‖f n‖) :
    Slow k g := by
  cases k
  · obtain ⟨r, h₀, h₁, hr⟩ := h
    exact ⟨r, h₀, h₁, hr.bound hc h'⟩
  · exact fun r hr => (h r hr).bound hc h'

theorem Slow.plus (h : Slow .all f) : Slow .plus f := by
  obtain ⟨r, h₀, h₁, hr⟩ := h
  exact fun s hs => hr.mono h₀.le (h₁.trans hs).le

theorem Slow.of_bounded (h : ∀ n, ‖f n‖ ≤ C) : Slow .plus f := by
  have h₀ := (norm_nonneg _).trans (h 0)
  have h1 : Rate f 1 := ⟨C, h₀, by simpa⟩
  exact fun r hr => h1.mono zero_le_one hr.le

private theorem rates (hf : Slow .all f) (hg : Slow .plus g) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r * s < 1 ∧ Rate f r ∧ Rate g s := by
  obtain ⟨r, h₀, h₁, hf⟩ := hf
  obtain ⟨s, hs, hs'⟩ := exists_between ((one_lt_inv₀ h₀).mpr h₁)
  exact ⟨r, s, h₀, zero_lt_one.trans hs, (lt_inv_mul_iff₀ h₀).mp (by simpa), hf, hg s hs⟩

theorem Slow.summable_mul (hf : Slow k f) (hg : Slow k.flip g) :
    Summable fun n => ‖f n‖ * ‖g n‖ := by
  obtain ⟨r, s, h₀, h₁, hrs, ⟨a, ha, hf⟩, b, hb, hg⟩ :
      ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r * s < 1 ∧ Rate f r ∧ Rate g s := by
    cases k
    · exact rates hf hg
    · obtain ⟨s, r, hs, hr, hsr, hg, hf⟩ := rates hg hf
      exact ⟨r, s, hr, hs, mul_comm s r ▸ hsr, hf, hg⟩
  refine ((summable_geometric_of_lt_one (by positivity) hrs).mul_left (a * b)).of_nonneg_of_le
    (fun _ => by positivity) ?_
  intro n
  rw [mul_pow, mul_mul_mul_comm]
  exact mul_le_mul (hf n) (hg n) (norm_nonneg _) (by positivity)
end rate

variable [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] {M : X →L[𝕜] X} {N : Y →L[𝕜] Y}

theorem Slow.eq_zero {f : ℕ → (X →L[𝕜] Y)} {g : ℕ → X} (hf : Slow k f)
    (hg : Slow k.flip g) {y : Y} (h : ∀ n, f n (g n) = y) : y = 0 := by
  have ht := (hf.summable_mul hg).tendsto_atTop_zero
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto' ht
  intro n
  rw [← h n]
  exact (f n).le_opNorm _

theorem Slow.at_point {f : ℕ → (X →L[𝕜] Y)} (hf : Slow k f) (x : X) :
    Slow k (fun n => f n x) := by
  refine hf.bound (norm_nonneg x) (fun n => ?_)
  rw [mul_comm]
  exact (f n).le_opNorm _

namespace Split
variable (d : Split M k)

/-- Finite-dimensional high spectral space. -/
def Z : Submodule 𝕜 X := d.P.range

instance : FiniteDimensional 𝕜 d.Z := d.finite

/-- Low spectral space. -/
def S : Submodule 𝕜 X := d.P.ker

def rank : ℕ := Module.finrank 𝕜 d.Z

/-- Complementary projection. -/
def Q : X →L[𝕜] X := 1 - d.P

/-- Corestriction of `P`. -/
def proj : X →L[𝕜] d.Z := d.P.rangeRestrict

theorem PB : d.P * d.B = d.B := by rw [← d.BM, mul_assoc, d.MB, d.BP]

theorem MP : Commute M d.P := by
  show M * d.P = d.P * M
  rw [← d.BM, ← mul_assoc, d.MB, d.BM]

theorem MQ : Commute M d.Q := (Commute.one_right _).sub_right d.MP

theorem PQ : d.P * d.Q = 0 := by simp [Q, mul_sub, d.PP]
theorem QP : d.Q * d.P = 0 := by simp [Q, sub_mul, d.PP]
theorem QQ : d.Q * d.Q = d.Q := by
  simp [Q, mul_sub, sub_mul, d.PP]

variable {x : X}

theorem mem_Z : x ∈ d.Z ↔ d.P x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change (d.P * d.P) y = d.P y
    rw [d.PP]
  · exact fun h => ⟨x, h⟩

theorem mem_S : x ∈ d.S ↔ d.P x = 0 := Iff.rfl

theorem Q_apply (x : X) : d.Q x = x - d.P x := rfl

theorem Q_add_P (x : X) : d.Q x + d.P x = x := sub_add_cancel _ _

theorem P_mem (x : X) : d.P x ∈ d.Z := ⟨x, rfl⟩

theorem Q_mem (x : X) : d.Q x ∈ d.S := by
  change (d.P * d.Q) x = 0
  rw [d.PQ]
  rfl

@[simp] theorem coe_proj (x : X) : (d.proj x : X) = d.P x := rfl

@[simp] theorem proj_coe (x : d.Z) : d.proj x = x := Subtype.ext (d.mem_Z.mp x.property)

theorem closed_S : IsClosed (d.S : Set X) := d.P.isClosed_ker

theorem closed_Z : IsClosed (d.Z : Set X) := by
  have : (d.Z : Set X) = {x | d.P x = x} := Set.ext fun _ => d.mem_Z
  rw [this]
  exact isClosed_eq d.P.continuous continuous_id

instance [CompleteSpace X] : CompleteSpace d.Z := d.closed_Z.completeSpace_coe
instance [CompleteSpace X] : CompleteSpace d.S := d.closed_S.completeSpace_coe

theorem complementary : IsCompl d.S d.Z := by
  constructor
  · exact Submodule.disjoint_def.mpr fun x hx hz => (d.mem_Z.mp hz).symm.trans hx
  · rw [codisjoint_iff_le_sup]
    exact fun x _ => Submodule.mem_sup.mpr ⟨_, d.Q_mem x, _, d.P_mem x, d.Q_add_P x⟩

theorem preserves_S (hx : x ∈ d.S) : M x ∈ d.S := by
  change (d.P * M) x = 0
  rw [← d.MP.eq, mul_apply_eq_comp, d.mem_S.mp hx, map_zero]

theorem preserves_Z (hx : x ∈ d.Z) : M x ∈ d.Z := by
  rw [d.mem_Z, ← mul_apply_eq_comp, ← d.MP.eq,
    mul_apply_eq_comp, d.mem_Z.mp hx]


theorem comm : Commute M d.B := d.MB.trans d.BM.symm

theorem powers (n : ℕ) : M ^ n * (d.B ^ n * d.P) = d.P := by
  rw [← mul_assoc, ← d.comm.mul_pow, d.MB]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, d.PP]

theorem powers' (n : ℕ) : d.B ^ n * d.P * M ^ n = d.P := by
  rw [mul_assoc, ← (d.MP.pow_left n).eq, ← mul_assoc, (d.comm.symm.pow_pow n n).eq,
    mul_assoc, d.powers]

/-- Low vectors are exactly those with slow forward orbit. -/
theorem mem_S_iff : x ∈ d.S ↔ Slow k (fun n => (M ^ n) x) := by
  refine ⟨fun hx => ?_, fun h => ?_⟩
  · simpa only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, d.mem_S.mp hx, sub_zero] using d.forth.at_point x
  · rw [d.mem_S]
    refine d.back.eq_zero (by rwa [Cut.flip_flip] : Slow k.flip.flip (fun n => (M ^ n) x)) ?_
    intro n
    change (d.B ^ n * d.P * M ^ n) x = _
    rw [d.powers']

/-- High vectors are exactly those admitting slow pullbacks to arbitrary depth. -/
theorem mem_Z_iff :
    x ∈ d.Z ↔ ∃ y : ℕ → X, Slow k.flip y ∧ ∀ n, (M ^ n) (y n) = x := by
  constructor
  · intro hx
    refine ⟨_, d.back.at_point x, fun n => ?_⟩
    change (M ^ n * (d.B ^ n * d.P)) x = x
    rw [d.powers, d.mem_Z.mp hx]
  · rintro ⟨y, hy, h⟩
    have hq : d.Q x = 0 := d.forth.eq_zero hy fun n => by
      change (M ^ n * d.Q) (y n) = _
      rw [(d.MQ.pow_left n).eq, mul_apply_eq_comp, h]
    exact d.mem_Z.mpr (by rw [← zero_add (d.P x), ← hq, d.Q_add_P])

theorem nested (a : Split M .all) (p : Split M .plus) : p.Z ≤ a.Z := by
  intro x hx
  obtain ⟨y, hy, h⟩ := p.mem_Z_iff.mp hx
  exact a.mem_Z_iff.mpr ⟨y, hy.plus, h⟩

section
variable (e : Split N k)
variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' X] [NormedSpace 𝕜' Y]
  {A : X →L[𝕜'] Y} (h : ∀ x, A (M x) = N (A x))
include h

private theorem iter (n : ℕ) (x : X) : (N ^ n) (A x) = A ((M ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp, h]

theorem map_S (hx : x ∈ d.S) : A x ∈ e.S :=
  e.mem_S_iff.mpr ((d.mem_S_iff.mp hx).bound (norm_nonneg A) fun n => by
    rw [iter h]
    exact A.le_opNorm _)

theorem map_Z (hx : x ∈ d.Z) : A x ∈ e.Z := by
  obtain ⟨y, hy, h'⟩ := d.mem_Z_iff.mp hx
  exact e.mem_Z_iff.mpr ⟨fun n => A (y n), hy.bound (norm_nonneg A) (fun _ => A.le_opNorm _),
    fun n => by rw [iter h, h']⟩

theorem map_P (x : X) : A (d.P x) = e.P (A x) := by
  conv_rhs => rw [← d.Q_add_P x]
  rw [map_add, map_add, e.mem_S.mp (d.map_S e h (d.Q_mem x)),
    e.mem_Z.mp (d.map_Z e h (d.P_mem x)), zero_add]

theorem map_B (x : X) : A (d.B x) = e.B (A x) :=
  calc A (d.B x) = A (d.P (d.B x)) := by rw [← mul_apply_eq_comp, d.PB]
    _ = e.B (A (M (d.B x))) := by rw [d.map_P e h, h, ← mul_apply_eq_comp, e.BM]
    _ = e.B (A x) := by
      rw [← mul_apply_eq_comp, d.MB, d.map_P e h, ← mul_apply_eq_comp, e.BP]
end

theorem bijOn_Z (e : Split N k) {A : X →L[𝕜] Y} (h : ∀ x, A (M x) = N (A x))
    (n : ℕ) (C : Y →L[𝕜] X) (ha : ∀ x, C (A x) = (M ^ n) x)
    (hb : ∀ y, A (C y) = (N ^ n) y) : Set.BijOn A d.Z e.Z := by
  refine ⟨fun _ hx => d.map_Z e h hx, ?_, ?_⟩
  · intro x hx y hy hxy
    have t := congrArg (fun z => (d.B ^ n * d.P) (C z)) hxy
    simp only [ha] at t
    change (d.B ^ n * d.P * M ^ n) x = (d.B ^ n * d.P * M ^ n) y at t
    rwa [d.powers', d.mem_Z.mp hx, d.mem_Z.mp hy] at t
  · intro y hy
    obtain ⟨z, _, he⟩ := e.mem_Z_iff.mp hy
    exact ⟨d.P (C (z n)), d.P_mem _, by rw [d.map_P e h, hb, he, e.mem_Z.mp hy]⟩

theorem rank_eq_codim : d.rank = Module.finrank 𝕜 (X ⧸ d.S) :=
  d.P.toLinearMap.quotKerEquivRange.finrank_eq.symm

theorem rank_eq_of_bijOn (e : Split N k) {A : X →L[𝕜] Y} (h : Set.BijOn A d.Z e.Z) :
    d.rank = e.rank :=
  let f : d.Z →ₗ[𝕜] e.Z := A.toLinearMap.restrict fun _ hx => h.mapsTo hx
  (LinearEquiv.ofBijective f h.bijective).finrank_eq

end Split
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
