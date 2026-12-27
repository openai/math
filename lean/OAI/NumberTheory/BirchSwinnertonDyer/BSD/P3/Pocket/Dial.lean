module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Yard.Zone

/-!
Approximation parameters and charge budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

section

namespace Yard

variable (Y : Yard)

/-- Upper bound on total charge and total binary detection height. -/
def size : ℝ := Y.n * Y.toll

def chip (f : ℝ) : ℝ := ⌈Y.size * f⌉₊

/-- Cushion covers all charges. -/
def pad (f : ℝ) := Y.size * Y.chip f

/-- Starting Z. -/
def start (f : ℝ) := 100 * Y.pad f / Y.δ

end Yard

/-- Parameters at a single state. Horizon reduced at a mark is
modeled by a vertex-wise horizon. Z = ⊤ for full-depth. -/
@[ext]
structure Knob where
  l : ℝ
  h : ℝ
  B : ℝ
  T : ℝ → ℝ
  Z : WithTop ℝ

namespace Knob

structure Wider (u v : Knob) : Prop where
  l : u.l ≤ v.l
  h : v.h ≤ u.h
  B : u.B ≤ v.B
  T : ∀ i, u.T i ≤ v.T i
  Z : u.Z ≤ v.Z

instance : Preorder Knob where
  le := Wider
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, fun _ => le_rfl, le_rfl⟩
  le_trans _ _ _ uv vw := ⟨uv.l.trans vw.l, vw.h.trans uv.h, uv.B.trans vw.B,
    fun i => (uv.T i).trans (vw.T i), uv.Z.trans vw.Z⟩

/-- Geometry of cell unchanged (not necessarily overlap). -/
structure Same (u v : Knob) : Prop where
  l : u.l = v.l
  B : u.B = v.B
  T : u.T = v.T

def Tight (u : Knob) (Y : Yard) : Prop :=
  u.B = 10 * Y.n ∧ ∀ i ∈ Y.V, u.T i ≤ Y.T + 1

/-- Base depth D for finite Z, before charge deduction. -/
def base {Y : Yard} (A : Pack Y) (z : ℝ) : ℝ :=
  z * Real.exp (-A.d)

/-- Reading depth as a function of charge. -/
def pay (u : Knob) {Y : Yard} (f : ℝ) (A : Pack Y) (c : ℕ) : WithTop ℝ :=
  u.Z.map (fun z => base A z - Y.chip f * c)

end Knob

abbrev Dial (Y : Yard) := Pack Y → Knob

namespace Dial

variable {Y : Yard}

def Full (k : Dial Y) : Prop := ∀ A, (k A).Z = ⊤

structure Measured (k : Dial Y) (f : ℝ) (z : Pack Y → ℝ) : Prop where
  finite : ∀ A, (k A).Z = z A
  large : ∀ A, Y.start f ≤ z A
  close : ∀ A C, z A ≤ z C + 1
  tight : ∀ A, (k A).Tight Y

structure Good (k : Dial Y) (f : ℝ) : Prop where
  fee : 1 ≤ f
  l : ∀ A, 0 ≤ (k A).l ∧ (k A).l ≤ Y.ρ / 2
  h : ∀ A, (k A).h ≤ Y.ρ / 4
  clears : ∀ A C, -(k C).l + 10 * Y.η < (k A).h
  stagger : ∀ A C, C.q < A.q → (k C).h + 10 * Y.η < (k A).h
  B : ∀ A, 10 * Y.n ≤ (k A).B
  Bclose : ∀ A C, (k A).B ≤ (k C).B + Y.η
  Tclose : ∀ A C, ∀ i ∈ Y.V, (k A).T i ≤ (k C).T i + Y.η
  mode : k.Full ∨ ∃ z, k.Measured f z

/-- A vertex set carrying all marks: all other horizons unshortened. -/
def Carries (k : Dial Y) (s : Finset ℝ) : Prop :=
  ∀ A, ∀ i ∈ Y.V, i ∉ s → Y.T + 1 ≤ (k A).T i

/-- An eligible face to use at this stage. -/
structure Show (k : Dial Y) (s : Finset ℝ) : Prop where
  sub : s ⊆ Y.V
  ne : s.Nonempty
  carries : k.Carries s

structure OK (k : Dial Y) (f : ℝ) (m : Finset ℝ) : Prop extends Good k f where
  sub : m ⊆ Y.V
  carries : k.Carries m

/-- Step enlarging cell geometry and/or depth. -/
structure Easy (k k' : Dial Y) (A : Pack Y) : Prop where
  fixed : ∀ C, C ≠ A → k C = k' C
  h : (k A).h = (k' A).h

/-- Step enlarging overlap. -/
structure Hard (k k' : Dial Y) (A : Pack Y) : Prop where
  fixed : ∀ C, C ≠ A → k C = k' C
  same : (k A).Same (k' A)
  Z : (k A).Z = (k' A).Z

variable {k k' : Dial Y} {m s s' : Finset ℝ} {f : ℝ}

theorem wider (le : k ≤ k') (A : Pack Y) : (k A).Wider (k' A) := le A

theorem Carries.mono (h : k.Carries s) (sub : s ⊆ s') : k.Carries s' :=
  fun A i hi ho => h A i hi (fun hs => ho (sub hs))

theorem Carries.up (h : k.Carries s) (le : k ≤ k') : k'.Carries s :=
  fun A i hi ho => (h A i hi ho).trans ((wider le A).T i)

theorem Show.mono (h : k.Show s) (sub : s ⊆ s') (ss : s' ⊆ Y.V) : k.Show s' :=
  ⟨ss, h.ne.mono sub, h.carries.mono sub⟩

theorem Show.up (h : k.Show s) (le : k ≤ k') : k'.Show s :=
  ⟨h.sub, h.ne, h.carries.up le⟩

theorem OK.onFace (h : k.OK f m) (marks : m ⊆ s) (sub : s ⊆ Y.V)
    (ne : s.Nonempty) : k.Show s := ⟨sub, ne, h.carries.mono marks⟩

end Dial

namespace Knob

variable {Y : Yard}

theorem pay_top {u : Knob} (top : u.Z = ⊤) (f : ℝ) (A : Pack Y) (c : ℕ) :
    u.pay f A c = ⊤ := by
  rw [pay, top, WithTop.map_top]

theorem pay_coe {u : Knob} {z : ℝ} (hz : u.Z = z) (f : ℝ) (A : Pack Y) (c : ℕ) :
    u.pay f A c = ↑(base A z - Y.chip f * c) := by
  rw [pay, hz, WithTop.map_coe]

theorem pay_mono {u v : Knob} {c c' : ℕ} (f : ℝ) (A : Pack Y)
    (le : u.Z ≤ v.Z) (hc : c' ≤ c) :
    u.pay f A c ≤ v.pay f A c' := by
  induction hv : v.Z with
  | top => rw [pay_top hv]; exact le_top
  | coe z' =>
    have lt := le.trans_lt (hv ▸ WithTop.coe_lt_top z')
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp lt.ne
    rw [← hz, hv, WithTop.coe_le_coe] at le
    rw [pay_coe hz.symm, pay_coe hv, WithTop.coe_le_coe]
    unfold base Yard.chip
    gcongr

end Knob

end

section

namespace Yard

variable (Y : Yard)

theorem toll_one : 1 ≤ Y.toll := Y.n_one.trans Y.toll_n

theorem toll_le_size : Y.toll ≤ Y.size :=
  le_mul_of_one_le_left (by linarith only [Y.toll_one]) Y.n_one

theorem chip_cost (f : ℝ) : Y.size * f ≤ Y.chip f := Nat.le_ceil _

theorem cushion {f : ℝ} (fee : 1 ≤ f) :
    f ≤ Y.chip f ∧ Y.chip f ≤ Y.pad f ∧ 100 * Y.pad f ≤ Y.start f := by
  have one := Y.toll_one.trans Y.toll_le_size
  have ff : 0 ≤ f := by linarith only [fee]
  have hc := (le_mul_of_one_le_left ff one).trans (Y.chip_cost f)
  have cp : Y.chip f ≤ Y.pad f := le_mul_of_one_le_left (ff.trans hc) one
  exact ⟨hc, cp, le_div_self (by linarith only [fee, hc, cp])
    Y.δ_pos (by linarith only [Y.gaps])⟩

theorem start_one {f : ℝ} (fee : 1 ≤ f) : 1 ≤ Y.start f := by
  linarith only [fee, Y.cushion fee]

end Yard

namespace Knob

open Real

variable {Y : Yard} {f : ℝ}

theorem exp_bounds (A : Pack Y) :
    1 / 2 ≤ exp (-A.d) ∧ exp (-A.d) ≤ 1 :=
  ⟨by linarith only [Real.add_one_le_exp (-A.d), A.spans, Y.gaps],
   Real.exp_le_one_iff.mpr (by linarith only [A.spans, Y.gaps])⟩

theorem base_bounds (A : Pack Y) {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ base A z ∧ base A z ≤ z := by
  unfold base
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left (exp_bounds A).1 hz],
    mul_le_of_le_one_right hz (exp_bounds A).2⟩

/-- Measured donor corners may all be read at this common depth. -/
theorem base_pad (fee : 1 ≤ f) (A : Pack Y) {z : ℝ}
    (hz : Y.start f ≤ z) :
    f ≤ base A z - Y.pad f := by
  have zn : 0 ≤ z := by linarith only [Y.start_one fee, hz]
  linarith only [(base_bounds A zn).1, hz, fee, Y.cushion fee]

theorem pay_bounds (fee : 1 ≤ f) (A : Pack Y) (z : ℝ) {c : ℕ}
    (hc : (c : ℝ) ≤ Y.size) :
    base A z - Y.pad f ≤ base A z - Y.chip f * c ∧
    base A z - Y.chip f * c ≤ base A z := by
  have p : 0 ≤ Y.chip f := by linarith only [fee, Y.cushion fee]
  constructor
  · unfold Yard.pad
    linarith only [mul_le_mul_of_nonneg_left hc p]
  · exact sub_le_self _ (by positivity)

/-- Multiplier estimate `(z+1)e^{−Δ} ≤ z(1−δ/4)`. -/
private theorem saved (Y : Yard) {Δ z : ℝ} (drop : Y.δ / 2 < Δ)
    (hz : 8 ≤ Y.δ * z) :
    (z + 1) * exp (-Δ) ≤ z * (1 - Y.δ / 4) := by
  have zp : 0 ≤ z := nonneg_of_mul_nonneg_right (by linarith only [hz]) Y.δ_pos
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show Y.δ / 2 + 1 ≤ exp Δ by linarith only [drop, Real.add_one_le_exp Δ])
    (mul_nonneg zp (by linarith only [Y.gaps] : 0 ≤ 1 - Y.δ / 4)))
  have h : (Y.δ * z) * Y.δ ≤ Y.δ * z :=
    mul_le_of_le_one_right (by linarith only [hz]) (by linarith only [Y.gaps])
  linarith only [hz, h]

/-- Pointwise depth guard including receiver subdivision cost. -/
theorem guard_depth (fee : 1 ≤ f) {A C : Pack Y} {a z : ℝ}
    (close : a ≤ z + 1) (large : Y.start f ≤ z)
    {t : ℝ → ℝ} (drop : Y.δ / 2 < C.p t - A.p t) :
    exp (t A.r - t C.r) * (base A a + Y.chip f) + f ≤ base C z - Y.pad f := by
  have zp : 0 ≤ z := by linarith only [Y.start_one fee, large]
  have slack := (div_le_iff₀ Y.δ_pos).mp large
  have key : exp (t A.r - t C.r) * base A a ≤ base C z * (1 - Y.δ / 4) := by
    have h : 8 ≤ Y.δ * z := by linarith only [slack, Y.cushion fee, fee]
    calc
      _ = (a * exp (-(C.p t - A.p t))) * exp (-C.d) := by
        rw [base, mul_left_comm, ← exp_add, mul_assoc, ← exp_add]
        unfold Pack.p; ring_nf
      _ ≤ z * (1 - Y.δ / 4) * exp (-C.d) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right close (exp_pos _).le).trans (saved Y drop h))
          (exp_pos _).le
      _ = _ := by unfold base; ring
  have et : exp (t A.r - t C.r) ≤ 3 := by
    unfold Pack.p at drop
    have ehalf := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    exact (exp_le_exp.mpr (by linarith only [drop, Y.gaps, A.spans, C.spans])).trans
      (ehalf.trans (by norm_num))
  have e : exp (t A.r - t C.r) * Y.chip f ≤ 3 * Y.chip f :=
    mul_le_mul_of_nonneg_right et (by linarith only [Y.cushion fee, fee])
  have room := mul_le_mul_of_nonneg_right (base_bounds C zp).1 Y.δ_pos.le
  linarith only [key, slack, Y.cushion fee, fee, room, e]

end Knob

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
