module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Equipped.Boost
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Lip.Tame

/-! # Lip budget for arch splitting -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K}

namespace Octave

variable {u : Cadre.Chords} (A : Octave D u)

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma loud_c : A.c ≤ A.loudness := by
  refine (Nat.le_ceil A.c).trans (Nat.cast_le.mpr ?_)
  unfold loudness
  omega

lemma loud_small (d v) :
    ((A.lattice d).C:ℝ)^2 * 1 * ((A.lattice v).C:ℝ)^4 ≤ A.loudness := by
  rw [A.C_eq,A.C_eq,mul_one, ← pow_add]
  norm_cast
  unfold loudness
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

lemma loud_large (d v) {H : ℝ} (hH : 2 ≤ H) :
    ((A.lattice d).C:ℝ)^2 * H^A.c * ((A.lattice v).C:ℝ)^4 ≤ H^A.loudness := by
  rw [A.C_eq,A.C_eq,mul_right_comm, ← pow_add]
  have p : (A.C:ℝ)^(2+4:ℕ) ≤ H^(A.C^6) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hH _)
    exact_mod_cast (Nat.lt_two_pow_self (n := A.C^6)).le
  have q : H^A.c ≤ H^⌈A.c⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  unfold loudness
  refine le_trans (mul_le_mul p q (by positivity) (by positivity)) ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (Nat.le_add_right ..)

include A in
lemma vol_nn (d : ℕ →₀ Pole K) : 0 ≤ boxVol D.b d := by
  have p := (A.lattice d).v_nn
  have q := (A.lattice d).C_one
  rw [A.v_eq, ← A.C_eq d] at p
  exact nonneg_of_mul_nonneg_right p (by positivity)

lemma loud_cost (d : ℕ →₀ Pole K) {H : ℝ} (hH : 2 ≤ H) :
    A.c * boxVol D.b d / H ≤ A.loudness * boxVol D.b d / H := by
  have := A.loud_c
  have := A.vol_nn d
  gcongr

end

structure Rehearsal (R : Rates K) : Prop where
  eqp : D.Equipped R
  c : 1 ≤ A.c
  rise {d v} : BoxHigh D.b d → d ≤ v → ∀ (m : ℕ) [NeZero m] {r : ℝ}, 1 ≤ r →
    MapsTo (D.boxRise _ d v) (A.low d m r) (A.low v m r)
  cut {i a p v d w} : BoxSplit D.b i a p v d w →
    ∀ (m : ℕ) [NeZero m] {r H : ℝ}, 1 ≤ r → 2 ≤ H → ∀ {x}, x ∈ A.low v m r →
      D.E.Force (A.c * boxVol D.b d / H) (fun g =>
        g • D.boxCut _ v d w x ∈ A.low d m (H^A.c*r))

namespace Rehearsal

variable {A} (h : A.Rehearsal R)
variable {i : ℕ} {a p : Pole K} {v d w : ℕ →₀ Pole K}
include h

lemma boost_ball (hd : BoxHigh D.b d) (l : d ≤ v) {r : ℝ} (hr : 1 ≤ r) :
    MapsTo (D.boost u d v) ((A.lattice d).ball r) ((A.lattice v).ball r) := by
  rw [(A.ok d).ball hr,(A.ok v).ball hr]
  intro x hx m _
  rw [h.eqp.boost_proj u l]
  exact h.rise hd l _ hr (hx m)

lemma boost_bound (hd : BoxHigh D.b d) (l : d ≤ v) :
    (A.lattice d).Bound (A.lattice v) (D.boost u d v) 1 0 := by
  intro r hr
  rw [one_mul,ENNReal.ofReal_zero]
  exact (((A.lattice d).stable hr).h_subset (h.boost_ball hd l hr)).le

lemma boost_lip (hd : BoxHigh D.b d) (l : d ≤ v) :
    (A.lattice d).Lip (A.lattice v) (D.boost u d v) :=
  ProLattice.lip_of_bound_zero le_rfl (h.boost_bound hd l)

lemma rise_bound (T : TanShift D.E) (hd : BoxHigh D.b d) (l : d ≤ v) :
    (A.cloud T d).Bound (A.cloud T v) (A.rise T d v) A.loudness 0 :=
  (h.boost_bound hd l).cloud T one_pos (h.boost_lip hd l) (A.loud_small v d)

lemma scale {H : ℝ} (hH : 2 ≤ H) : 1 ≤ H^A.c :=
  Real.one_le_rpow (by linarith) (zero_le_one.trans h.c)

lemma shear_bound (s : BoxSplit D.b i a p v d w) {H : ℝ} (hH : 2 ≤ H) :
    (A.lattice v).Bound (A.lattice d) (D.shear u v d w) (H^A.c) (A.c * boxVol D.b d / H) :=
  (A.ok v).bound (A.ok d) (h.eqp.shear_compat u s) (h.scale hH)
    (fun m _ _ hr => h.cut s m hr hH)

lemma shear_lip (s : BoxSplit D.b i a p v d w) :
    (A.lattice v).Lip (A.lattice d) (D.shear u v d w) :=
  ProLattice.lip_of_modulus (fun _ hH => ⟨_,h.scale hH,h.shear_bound s hH⟩)

lemma cut_bound (T : TanShift D.E) (s : BoxSplit D.b i a p v d w)
    {H : ℝ} (hH : 2 ≤ H) :
    (A.cloud T v).Bound (A.cloud T d) (A.cut T v d w)
      (H^A.loudness) (A.loudness * boxVol D.b d / H) :=
  ACloud.Bound.cost ((h.shear_bound s hH).cloud T (by positivity) (h.shear_lip s)
    (A.loud_large d v hH)) (A.loud_cost d hH)

end Rehearsal
end Octave
end OAI.NumberTheory.Langlands.BlochKato.TP
