module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastSeq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness.RandomAPI

/-!
# Script choices for prescribed and random exponents

Numerical prescription to apply with the observables theorem, including its
reflecting version. See “Prescribing the limiting readings” and “Joint randomness
and the rate of approach”.

* `Prescription.prescribe`: choice given three targets, J and cluster endpoints.
* `Prescription.random`: random J and lower endpoint, with the Turing degree
  conclusions and the precise slow-tail equivalents (offsets). This allows
  arbitrary optimal prefix machines and arbitrary monotone approximations, as
  in `ΩSetting`. See `RandomTheory` for their existence.
* `Prescription.affine`: as in `random`, with arbitrary coefficients landing
  in the target intervals, and choice of upper endpoint.

The script works with just the fixed valid firmware; the output readings
and rate laws are then supplied by the theorem with that script.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

def LimitComputable (x : ℝ) : Prop :=
  ∃ p : ℕ → ℚ, Computable p ∧ Tendsto (fun n => (p n : ℝ)) atTop (𝓝 x)

def IJ (f : Firmware) : Set ℝ := Ioo (f.j f.lo) (f.j f.hi)

def IV (f : Firmware) : Set ℝ := Ioo f.C (3 * f.C)

lemma j_strictMono {f : Firmware} (h : f.Valid) : StrictMono f.j := by
  intro a b hab
  exact div_lt_div_of_pos_right (sub_lt_sub_left
    (mul_lt_mul_of_pos_right (sub_lt_sub_left hab _) (by exact_mod_cast h.κ_pos)) _)
    h.d_pos

lemma IJ_width {f : Firmware} (h : f.Valid) : f.j f.lo < f.j f.hi :=
  j_strictMono h (by exact_mod_cast h.width)

lemma IV_width {f : Firmware} (h : f.Valid) : f.C < 3 * f.C := by
  linarith only [h.C_pos]

structure Targets (f : Firmware) (J u v : ℝ) : Prop where
  J_mem : J ∈ IJ f
  u_mem : u ∈ IV f
  v_mem : v ∈ IV f
  order : u ≤ v
  lim : LimitComputable J
  left : LeftCE (jump 0) u
  right : RightCE (jump 0) v

structure AffineScript (f : Firmware) (c₁ C₁ c₂ C₂ : ℝ)
    (X : ΩSetting 0) (Y : ΩSetting (jump 0)) (s : Script) : Prop where
  J_eq : f.J s = c₁ + C₁ * X.omega
  vLo_eq : f.vLo s = c₂ + C₂ * Y.omega
  two : TwoRandom (f.J s) (f.vLo s)
  targets : Targets f (f.J s) (f.vLo s) (f.vHi s)
  -- Same script regardless of choice of approximation.
  J_offsets' {X' : ΩSetting 0} :
    X'.omega = X.omega → f.JOffsets s (fun n => C₁ * X'.err n)
  v_offsets' {Y' : ΩSetting (jump 0)} :
    Y'.omega = Y.omega → f.VOffsets s (fun n => C₂ * Y'.err n)

structure RandomScript (f : Firmware) (c₁ C₁ c₂ C₂ : ℚ)
    (X : ΩSetting 0) (Y : ΩSetting (jump 0)) (s : Script) : Prop
    extends AffineScript f c₁ C₁ c₂ C₂ X Y s where
  inner : 1.5 * f.C < f.vLo s ∧ f.vHi s < 1.75 * f.C

class Prescription : Prop where
  computable_C (f : Firmware) (h : f.Valid) : RealComp 0 (fun _ : Unit => f.C)
  endpoints {f : Firmware} {s : Script} (h : f.Valid) (hs : f.Allows s)
      (cb : Computable s.b) :
    LeftCE (jump 0) (f.vLo s) ∧ RightCE (jump 0) (f.vHi s)
  prescribe {f : Firmware} (h : f.Valid) {J u v : ℝ} (t : Targets f J u v) :
    ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b ∧
      f.J s = J ∧ f.vLo s = u ∧ f.vHi s = v
  affine {f : Firmware} (h : f.Valid)
      {c₁ C₁ c₂ C₂ v : ℝ} (X : ΩSetting 0) (Y : ΩSetting (jump 0))
      (ha : Rescale 0 c₁ C₁) (hb : Rescale (jump 0) c₂ C₂)
      (hj : c₁ + C₁ * X.omega ∈ IJ f) (hu : c₂ + C₂ * Y.omega ∈ IV f)
      (hv : v ∈ IV f) (hle : c₂ + C₂ * Y.omega ≤ v) (right : RightCE (jump 0) v) :
    ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b ∧ f.vHi s = v ∧
      AffineScript f c₁ C₁ c₂ C₂ X Y s
  random {f : Firmware} (h : f.Valid) :
    ∃ c₁ C₁ c₂ C₂ : ℚ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (X : ΩSetting 0) (Y : ΩSetting (jump 0)),
        ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b ∧
          RandomScript f c₁ C₁ c₂ C₂ X Y s

namespace AffineScript
variable {f : Firmware} {c₁ C₁ c₂ C₂ : ℝ} {X Y s} (h : AffineScript f c₁ C₁ c₂ C₂ X Y s)
include h

lemma J_offsets : f.JOffsets s (fun n => C₁ * X.err n) :=
  h.J_offsets' rfl

lemma v_offsets : f.VOffsets s (fun n => C₂ * Y.err n) :=
  h.v_offsets' rfl

end AffineScript

lemma RightCE.rational (o : Oracle) (q : ℚ) : RightCE o (q : ℝ) := by
  refine ⟨fun _ => q, ⟨fun x => q = x.1.2, ?_, by simp⟩, fun _ _ _ => le_rfl, tendsto_const_nhds⟩
  exact Primrec.eq.comp (.const q) (Primrec.snd.comp .fst)

/-- To prescribe only the lower endpoint. -/
lemma Prescription.target_left {f : Firmware} {J u : ℝ} (hj : J ∈ IJ f) (hu : u ∈ IV f)
    (lim : LimitComputable J) (left : LeftCE (jump 0) u) :
    ∃ v, Targets f J u v := by
  obtain ⟨q, a, b⟩ := exists_rat_btwn hu.2
  exact ⟨q, hj, hu, ⟨hu.1.trans a, b⟩, a.le, lim, left, .rational _ _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness
