module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Compact legs of a trajectory (bounds in Paper I)

An ultrapower trajectory on a closed interval. Used to study expansions in suitable
units (Newton similarities).

`A : UArc m d` is parameterized by a *standard* mass function and asserts positivity.
It has domain `A.I`, state `A.z t`, configuration `A.q t`, velocity `A.v t`, radius `A.R t`.
It packages the energy constant. As a structure it's external; data projections are
internal objects. Thus e.g. `transfer` can treat `A.z` as a parameter.

We give basic calculus, transformations of trajectories, and construction from flow.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity
open Set Ul

variable [World]

/-! ### Definitions -/

section
variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Evaluation at a standard input (usually a particle label). -/
@[ultra] def Ul.at {α β : Type*} (f : Ul (α → β)) (x : α) : Ul β := f (std x)

namespace Mass
variable (m : Mass ι)

/-- Center of mass of a cluster (also acts on velocities). -/
@[ultra] def uc (s : Finset ι) : Ul (Config ι d) → Ul (V d) := std (fun q => m.center s q)

/-- Square root of inertia about the origin. -/
@[ultra] def uR : Ul (Config ι d) → Ul ℝ := std m.radius

/-- Acceleration. -/
@[ultra] def ua : Ul (Config ι d) → Ul (Config ι d) := std m.accel

/-- Kinetic energy. -/
@[ultra] def uK : Ul (Config ι d) → Ul ℝ := std m.K

/-- Force potential. -/
@[ultra] def uU : Ul (Config ι d) → Ul ℝ := std m.U

/-- Total energy. -/
@[ultra] def uH : Ul (Phase ι d) → Ul ℝ := std m.H

/-- Angular momentum. -/
@[ultra] def uJ : Ul (Phase ι d) → Ul (Biv d) := std m.J

end Mass

namespace One

/-- Compact leg, with two-sided equations at endpoints. -/
structure UArc (m : Mass ι) (d : ℕ) where
  lo : Ul ℝ
  hi : Ul ℝ
  le : lo ≤ hi
  z : Ul (ℝ → Phase ι d)
  pos : m.Pos
  ordinary ⦃t⦄ : t ∈ Set.Icc lo hi → z t ∈ std OAI.MathematicalPhysics.NewtonianGravity.ordinary
  derivAt ⦃t⦄ : t ∈ Set.Icc lo hi → std HasDerivAt z (std (m.vf d).vec (z t)) t
  energy : Ul ℝ
  H_eq ⦃t⦄ : t ∈ Set.Icc lo hi → m.uH (z t) = energy

namespace UArc
variable {m : Mass ι} (A : UArc m d)

/-- Domain. -/
@[ultra] abbrev I : Set (Ul ℝ) := Set.Icc A.lo A.hi

theorem lo_mem : A.lo ∈ A.I := Set.left_mem_Icc.mpr A.le

theorem hi_mem : A.hi ∈ A.I := Set.right_mem_Icc.mpr A.le

/-- Positions. -/
@[ultra] abbrev q (t : Ul ℝ) : Ul (Config ι d) := (A.z t).fst

/-- Velocities. -/
@[ultra] abbrev v (t : Ul ℝ) : Ul (Config ι d) := (A.z t).snd

/-- Radius. -/
@[ultra] abbrev R (t : Ul ℝ) : Ul ℝ := m.uR (A.q t)

/-- Restrict to a smaller interval. -/
abbrev subarc {a b : Ul ℝ} (hab : a ≤ b) (ha : A.lo ≤ a) (hb : b ≤ A.hi) : UArc m d where
  lo := a
  hi := b
  le := hab
  z := A.z
  pos := A.pos
  ordinary _ ht := A.ordinary (Set.Icc_subset_Icc ha hb ht)
  derivAt _ ht := A.derivAt (Set.Icc_subset_Icc ha hb ht)
  energy := A.energy
  H_eq _ ht := A.H_eq (Set.Icc_subset_Icc ha hb ht)

end UArc
end One
end

variable {ι : Type} {d : ℕ}

theorem UDeriv.at [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ul ℝ → Ul (ι → E)} {v : Ul (ι → E)} {t}
    (h : UDeriv f v t) (i : ι) : UDeriv (fun s => (f s).at i) (v.at i) t := by
  obtain ⟨_, rfl⟩ := h.1
  transfer [h.2]
  let L : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj i
  exact fun h => ⟨trivial, L.hasFDerivAt.comp_hasDerivAt _ h⟩

theorem UDeriv.uc [Fintype ι] {f : Ul ℝ → Ul (Config ι d)} {v : Ul (Config ι d)} {t}
    (h : UDeriv f v t) (m : Mass ι) (s : Finset ι) :
    UDeriv (fun t => m.uc s (f t)) (m.uc s v) t :=
  h.clm (m.center s)

namespace One

/-- Newton similarity. -/
@[ultra]
def usim (W : Ul ℝ) (z : Ul (Phase ι d)) : Ul (Phase ι d) :=
  std (fun W (z : Phase ι d) => similarity W z) W z

/-- Time reversal. -/
@[ultra]
def urev (z : Ul (Phase ι d)) : Ul (Phase ι d) :=
  std (fun z => reversePhase z) z

section
variable (W : Ul ℝ) (z : Ul (Phase ι d))

@[simp] theorem usim_fst : (usim W z).fst = W ^ 2 • z.fst := by transfer; rfl

@[simp] theorem usim_snd : (usim W z).snd = W⁻¹ • z.snd := by transfer; rfl

theorem usim_one : usim 1 z = z := by transfer; exact similarity_one _

@[simp] theorem urev_fst : (urev z).fst = z.fst := by transfer; rfl

@[simp] theorem urev_snd : (urev z).snd = -z.snd := by transfer; rfl

@[simp] theorem urev_urev : urev (urev z) = z := by
  transfer
  exact reversePhase_reversePhase _

end

namespace UArc

variable [Fintype ι] {m : Mass ι} (A : UArc m d)

/-! ### Differential equations -/

variable {t : Ul ℝ}

theorem deriv (ht : t ∈ A.I) :
    UDeriv A.z (std (m.vf d).vec (A.z t)) t := by
  refine ⟨internal_app _, ?_⟩
  rw [pack_app]
  exact A.derivAt ht

theorem deriv_q (ht : t ∈ A.I) : UDeriv A.q (A.v t) t := by
  transfer [A.derivAt ht]
  exact fun h => ⟨trivial, h.fst⟩

theorem deriv_v (ht : t ∈ A.I) : UDeriv A.v (m.ua (A.q t)) t := by
  transfer [A.derivAt ht]
  exact fun h => ⟨trivial, h.snd⟩

theorem sep (ht : t ∈ A.I) {i j : ι} (ne : i ≠ j) :
    (A.q t).at i ≠ (A.q t).at j := by
  transfer [A.ordinary ht]
  exact fun h => mem_regularConfig.mp h ne

/-! ### Time translation -/

private theorem shift_mem {a b s : Ul ℝ} :
    t ∈ Icc (a - s) (b - s) ↔ s + t ∈ Icc a b := by
  simp only [mem_Icc, sub_le_iff_le_add', le_sub_iff_add_le']

/-- Put new time 0 at time `s` of `A`. -/
def shift (s : Ul ℝ) : UArc m d where
  lo := A.lo - s
  hi := A.hi - s
  le := sub_le_sub_right A.le s
  pos := A.pos
  z := pack (fun t => A.z (s + t))
  ordinary _ ht := by transfer [A.ordinary (shift_mem.mp ht)]; exact id
  derivAt _ ht := by
    transfer [A.derivAt (shift_mem.mp ht)]
    exact fun h => h.comp_const_add _ _
  energy := A.energy
  H_eq _ ht := by transfer [A.H_eq (shift_mem.mp ht)]; exact id

section
variable (s : Ul ℝ)

@[simp] theorem shift_lo : (A.shift s).lo = A.lo - s := rfl
@[simp] theorem shift_hi : (A.shift s).hi = A.hi - s := rfl
@[simp] theorem shift_energy : (A.shift s).energy = A.energy := rfl

@[simp] theorem mem_shift : t ∈ (A.shift s).I ↔ s + t ∈ A.I := shift_mem

@[simp] theorem shift_z (t : Ul ℝ) : (A.shift s).z t = A.z (s + t) := by
  change pack (fun t => A.z (s + t)) t = _
  transfer
  rfl

@[simp] theorem shift_q (t : Ul ℝ) : (A.shift s).q t = A.q (s + t) :=
  congrArg Ul.fst (A.shift_z s t)

@[simp] theorem shift_v (t : Ul ℝ) : (A.shift s).v t = A.v (s + t) :=
  congrArg Ul.snd (A.shift_z s t)

@[simp] theorem shift_R (t : Ul ℝ) : (A.shift s).R t = A.R (s + t) :=
  congrArg m.uR (A.shift_q s t)

end

/-! ### Time reversal -/

private theorem reverse_mem {a b : Ul ℝ} :
    t ∈ Icc (-b) (-a) ↔ -t ∈ Icc a b :=
  (and_congr neg_le le_neg).trans and_comm

/-- Time reversal. -/
def reverse : UArc m d where
  lo := -A.hi
  hi := -A.lo
  le := neg_le_neg A.le
  pos := A.pos
  z := pack (fun t => urev (A.z (-t)))
  ordinary _ ht := by transfer [A.ordinary (reverse_mem.mp ht)]; exact reversePhase_mem.mpr
  derivAt t ht := by
    transfer [A.derivAt (reverse_mem.mp ht)]
    rename_i i
    intro h
    rw [m.vec_reversePhase]
    have hd := reversePhase.hasFDerivAt.comp_hasDerivAt _ h
    simpa only [neg_smul, one_smul] using! hd.scomp (t.rep i) (hasDerivAt_id' (t.rep i)).neg
  energy := A.energy
  H_eq _ ht := by
    transfer [A.H_eq (reverse_mem.mp ht)]
    exact fun h => (m.H_reversePhase _).trans h

@[simp] theorem reverse_lo : A.reverse.lo = -A.hi := rfl
@[simp] theorem reverse_hi : A.reverse.hi = -A.lo := rfl
@[simp] theorem reverse_energy : A.reverse.energy = A.energy := rfl

@[simp] theorem mem_reverse : t ∈ A.reverse.I ↔ -t ∈ A.I := reverse_mem

@[simp] theorem reverse_z (t : Ul ℝ) : A.reverse.z t = urev (A.z (-t)) := by
  change pack (fun t => urev (A.z (-t))) t = _
  transfer
  rfl

@[simp] theorem reverse_q (t : Ul ℝ) : A.reverse.q t = A.q (-t) := by
  simp only [q, reverse_z, urev_fst]

@[simp] theorem reverse_v (t : Ul ℝ) : A.reverse.v t = -A.v (-t) := by
  simp only [v, reverse_z, urev_snd]

@[simp] theorem reverse_R (t : Ul ℝ) : A.reverse.R t = A.R (-t) :=
  congrArg m.uR (A.reverse_q t)

/-! ### Scaling -/

variable {W : Ul ℝ}

private theorem scale_mem (h : 0 < W) {a b : Ul ℝ} :
    t ∈ Icc (W ^ 3 * a) (W ^ 3 * b) ↔ t / W ^ 3 ∈ Icc a b :=
  (and_congr (le_div_iff₀' (pow_pos h 3)) (div_le_iff₀' (pow_pos h 3))).symm

/-- Newton similarity, into units of speed `W`. -/
def scale (h : 0 < W) : UArc m d where
  lo := W ^ 3 * A.lo
  hi := W ^ 3 * A.hi
  le := mul_le_mul_of_nonneg_left A.le (pow_pos h 3).le
  pos := A.pos
  z := pack (fun t => usim W (A.z (t / W ^ 3)))
  ordinary _ ht := by
    transfer [h, A.ordinary ((scale_mem h).mp ht)]
    exact fun h => (similarity_mem h).mpr
  derivAt t ht := by
    transfer [A.derivAt ((scale_mem h).mp ht)]
    rename_i i
    intro h
    rw [m.vec_similarity, ← one_div]
    exact ((similarity (W.rep i)).hasFDerivAt.comp_hasDerivAt _ h).scomp
      (h := fun s => s / W.rep i ^ 3) (t.rep i)
      ((hasDerivAt_id' (t.rep i)).div_const _)
  energy := (W ^ 2)⁻¹ * A.energy
  H_eq _ ht := by
    transfer [A.H_eq ((scale_mem h).mp ht)]
    intro h
    rw [m.H_similarity, h]

variable (h : 0 < W)

@[simp] theorem scale_lo : (A.scale h).lo = W ^ 3 * A.lo := rfl
@[simp] theorem scale_hi : (A.scale h).hi = W ^ 3 * A.hi := rfl
@[simp] theorem scale_energy : (A.scale h).energy = (W ^ 2)⁻¹ * A.energy := rfl

@[simp] theorem mem_scale : t ∈ (A.scale h).I ↔ t / W ^ 3 ∈ A.I := scale_mem h

@[simp] theorem scale_z (t : Ul ℝ) :
    (A.scale h).z t = usim W (A.z (t / W ^ 3)) := by
  change pack (fun t => usim W (A.z (t / W ^ 3))) t = _
  transfer
  rfl

@[simp] theorem scale_q (t : Ul ℝ) :
    (A.scale h).q t = W ^ 2 • A.q (t / W ^ 3) := by
  simp only [q, scale_z, usim_fst]

@[simp] theorem scale_v (t : Ul ℝ) :
    (A.scale h).v t = W⁻¹ • A.v (t / W ^ 3) := by
  simp only [v, scale_z, usim_snd]

@[simp] theorem scale_R (t : Ul ℝ) :
    (A.scale h).R t = W ^ 2 * A.R (t / W ^ 3) := by
  rw [R, scale_q]
  transfer
  rw [Mass.radius_smul, abs_of_nonneg (sq_nonneg _)]

end UArc
end One

/-! ### Center algebra -/

namespace Ul

variable {E : Type*} [AddGroup E] (x y : Ul (ι → E)) (i : ι)

theorem add_at : (x + y).at i = x.at i + y.at i := by transfer; rfl

theorem sub_at : (x - y).at i = x.at i - y.at i := by transfer; rfl

theorem neg_at : (-x).at i = -x.at i := by transfer; rfl

omit [AddGroup E] in
theorem smul_at [SMul ℝ E] (c : Ul ℝ) : (c • x).at i = c • x.at i := by transfer; rfl

end Ul

namespace Mass

variable (m : Mass ι) (s : Finset ι) (q v : Ul (Config ι d))

theorem uc_add : m.uc s (q + v) = m.uc s q + m.uc s v := by
  transfer; exact map_add ..

theorem uc_sub : m.uc s (q - v) = m.uc s q - m.uc s v := by
  transfer; exact map_sub ..

theorem uc_neg : m.uc s (-q) = -m.uc s q := by
  transfer; exact map_neg ..

theorem uc_smul (c : Ul ℝ) : m.uc s (c • q) = c • m.uc s q := by
  transfer; exact map_smul ..

theorem Pos.uc_singleton {m : Mass ι} (h : m.Pos) (i : ι) (q : Ul (Config ι d)) :
    m.uc {i} q = q.at i := by
  transfer; exact h.center_singleton ..

end Mass

variable [Fintype ι] {m : Mass ι}

namespace One.UArc

variable (A : UArc m d)

/-- Center coordinates vanish. -/
def Centered : Prop :=
  ∀ t ∈ A.I, m.uc Finset.univ (A.q t) = 0 ∧ m.uc Finset.univ (A.v t) = 0

variable {A}

theorem Centered.subarc (h : A.Centered) {a b} (hab : a ≤ b) (ha hb) :
    (A.subarc hab ha hb).Centered :=
  fun t ht => h t (Icc_subset_Icc ha hb ht)

theorem Centered.shift (h : A.Centered) (s) : (A.shift s).Centered := by
  intro t ht
  rw [shift_q, shift_v]
  exact h _ ((A.mem_shift s).mp ht)

theorem Centered.reverse (h : A.Centered) : A.reverse.Centered := by
  intro t ht
  obtain ⟨hq, hv⟩ := h _ (A.mem_reverse.mp ht)
  rw [reverse_q, reverse_v, m.uc_neg, hv, neg_zero]
  exact ⟨hq, rfl⟩

theorem Centered.scale (h : A.Centered) {W} (hW : 0 < W) : (A.scale hW).Centered := by
  intro t ht
  obtain ⟨hq, hv⟩ := h _ ((A.mem_scale hW).mp ht)
  rw [scale_q, scale_v, m.uc_smul, m.uc_smul, hq, hv, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

end One.UArc

/-! ### Radial speed -/

namespace Mass

/-- Radial speed. -/
@[ultra] def uRS (m : Mass ι) : Ul (Phase ι d) → Ul ℝ := std m.radSpeed

@[simp] theorem uRS_urev (z : Ul (Phase ι d)) :
    m.uRS (One.urev z) = -m.uRS z := by
  transfer
  simp only [radSpeed, reversePhase_fst, reversePhase_snd, map_neg, neg_div]

omit [World] in
private theorem radSpeed_scale {a : ℝ} (ha : 0 < a) (z : Phase ι d) :
    m.radSpeed (similarity a z) = a⁻¹ * m.radSpeed z := by
  rw [radSpeed, radSpeed, similarity_fst, similarity_snd,
    map_smul m.pairing, smul_apply, map_smul,
    m.radius_smul, abs_of_nonneg (sq_nonneg _), smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne'), mul_div_assoc]

theorem uRS_usim {W : Ul ℝ} (h : 0 < W) (z : Ul (Phase ι d)) :
    m.uRS (One.usim W z) = W⁻¹ * m.uRS z := by
  transfer [h]
  exact fun h => radSpeed_scale h _

end Mass

namespace One.UArc

variable (A : UArc m d) {t : Ul ℝ}

theorem deriv_R [Nontrivial ι] (ht : t ∈ A.I) :
    UDeriv A.R (m.uRS (A.z t)) t := by
  transfer [(A.deriv_q ht).2, A.ordinary ht]
  intro h hz
  have hc := (A.pos.contDiffAt_radius (n := 1) hz).differentiableAt one_ne_zero
  refine ⟨trivial, ?_⟩
  rw [Mass.radSpeed, ← m.fderiv_radius_apply
    (A.pos.inertia_pos (regularConfig_ne_zero hz))]
  exact hc.hasFDerivAt.comp_hasDerivAt _ h

theorem monotoneOn_R [Nontrivial ι] (h : ∀ t ∈ A.I, 0 ≤ m.uRS (A.z t)) :
    MonotoneOn A.R A.I :=
  fun _ hx _ hy hxy => ule_of_deriv hxy fun t ht =>
    have hmem := Icc_subset_Icc hx.1 hy.2 ht
    ⟨_, A.deriv_R hmem, h t hmem⟩

end One.UArc

namespace Mass
variable (m)

theorem uH_usim (W : Ul ℝ) (z : Ul (Phase ι d)) :
    m.uH (One.usim W z) = (W ^ 2)⁻¹ * m.uH z := by
  transfer; exact m.H_similarity ..

theorem uJ_usim (W : Ul ℝ) (z : Ul (Phase ι d)) :
    m.uJ (One.usim W z) = W • m.uJ z := by
  transfer; exact m.J_similarity ..

theorem uR_smul (c : Ul ℝ) (q : Ul (Config ι d)) :
    m.uR (c • q) = |c| * m.uR q := by
  transfer; exact m.radius_smul ..

/-! ### Flow legs -/

/-- Ultrapower flow. -/
@[ultra] def uflow : Ul ℝ → Ul (Phase ι d) → Ul (Phase ι d) :=
  fun t z => std (m.vf d).flow t z

/-- Times of existence. -/
@[ultra] def utimes (z : Ul (Phase ι d)) : Set (Ul ℝ) :=
  {t | t ∈ std (m.vf d).times z}

end Mass

variable {z : Ul (Phase ι d)} {a b t : Ul ℝ}

namespace Mass

theorem Icc_utimes (ha : a ∈ m.utimes z) (hb : b ∈ m.utimes z) (ht : t ∈ Icc a b) :
    t ∈ m.utimes z := by
  transfer [ha, hb, ht]
  exact fun ha hb ht => ((m.vf d).ordConnected_times _).out ha hb ht

theorem zero_mem_utimes : 0 ∈ m.utimes z ↔ z ∈ std ordinary := by
  transfer
  exact (m.vf d).zero_mem_times

@[simp] theorem uflow_zero (m : Mass ι) (z : Ul (Phase ι d)) : m.uflow 0 z = z := by
  transfer
  exact (m.vf d).flow_zero _

end Mass

namespace One.UArc

/-- The arc of flow times from `a` to `b`. -/
def ofFlow (hm : m.Pos) (z : Ul (Phase ι d)) (hab : a ≤ b)
    (ha : a ∈ m.utimes z) (hb : b ∈ m.utimes z) : UArc m d where
  lo := a
  hi := b
  le := hab
  z := pack (fun t => m.uflow t z)
  pos := hm
  ordinary _ ht := by
    transfer [Mass.Icc_utimes ha hb ht]
    exact m.flow_ordinary
  derivAt _ ht := by
    transfer [Mass.Icc_utimes ha hb ht]
    exact (m.vf d).hasDerivAt_flow
  energy := m.uH z
  H_eq _ _ := by
    transfer
    exact m.H_flow ..

variable (hm : m.Pos) (hab : a ≤ b) (ha : a ∈ m.utimes z) (hb : b ∈ m.utimes z)

@[simp] theorem ofFlow_lo : (ofFlow hm z hab ha hb).lo = a := rfl
@[simp] theorem ofFlow_hi : (ofFlow hm z hab ha hb).hi = b := rfl
@[simp] theorem ofFlow_I : (ofFlow hm z hab ha hb).I = Icc a b := rfl

@[simp] theorem ofFlow_energy : (ofFlow hm z hab ha hb).energy = m.uH z := rfl

@[simp] theorem ofFlow_z (t) : (ofFlow hm z hab ha hb).z t = m.uflow t z := by
  change pack (fun t => m.uflow t z) t = _
  transfer
  rfl

theorem ofFlow_centered [Nonempty ι] (hz : std (fun z => m.com z) z = 0) :
    (ofFlow hm z hab ha hb).Centered := by
  intro t _
  rw [q, v, ofFlow_z]
  transfer [hz]
  exact fun h => hm.com_eq_zero.mp (m.com_flow_zero h _)

end One.UArc
end OAI.MathematicalPhysics.NewtonianGravity

/-! ### Starting at elapsed times on tails -/

namespace OAI.MathematicalPhysics.NewtonianGravity.VF
open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (X : VF E) {x : E} {s : Side}

theorem eventually_endFilter_gt {t : ℝ} (ht : s.time t ∈ X.times x) :
    ∀ᶠ u in X.endFilter s x, t < u := by
  rcases le_total t 0 with ht0 | ht0
  · exact (X.eventually_time_mem_times s (X.mem_dom ht)).mono fun _ hu =>
      ht0.trans_lt hu.1
  have h := (X.time_mem_times s ht0).mp ht
  exact ((tendsto_ofReal_endFilter _).eventually (lt_mem_nhds h)).mono fun _ hu =>
    lt_of_not_ge fun e => hu.not_ge (ENNReal.ofReal_le_ofReal e)

/-- Characterization by a genuine tail in the valid elapsed times. -/
theorem eventually_endFilter_iff (hx : x ∈ X.dom) {P : ℝ → Prop} :
    (∀ᶠ t in X.endFilter s x, P t) ↔
      ∃ t, s.time t ∈ X.times x ∧ 0 < t ∧ ∀ u, s.time u ∈ X.times x → t ≤ u → P u := by
  refine ⟨fun h => ?_, ?_⟩
  · suffices h' : ∀ᶠ t in X.endFilter s x, ∀ u, s.time u ∈ X.times x → t ≤ u → P u by
      obtain ⟨t, ⟨hp, ht⟩, hh⟩ := ((X.eventually_time_mem_times s hx).and h').exists
      exact ⟨t, ht, hp, hh⟩
    unfold endFilter OAI.MathematicalPhysics.NewtonianGravity.endFilter at h ⊢
    by_cases he : X.life s x = ⊤
    · rw [ite_eq_left he] at h ⊢
      obtain ⟨a, ha⟩ := eventually_atTop.mp h
      exact (eventually_ge_atTop a).mono fun _ ht u _ le => ha _ (ht.trans le)
    rw [ite_eq_right he] at h ⊢
    obtain ⟨a, ha, hP⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
    have pos := ENNReal.toReal_pos (X.life_pos s hx).ne' he
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pos)] with t ht hp u hu le
    refine hP ⟨ht.trans_le le, ?_⟩
    exact (ENNReal.ofReal_lt_iff_lt_toReal (hp.le.trans le) he).mp
      ((X.time_mem_times s (hp.le.trans le)).mp hu)
  · rintro ⟨t, ht, _, h⟩
    filter_upwards [X.eventually_endFilter_gt ht, X.eventually_time_mem_times s hx]
      with u gt hu using h u hu.2 gt.le

end OAI.MathematicalPhysics.NewtonianGravity.VF
