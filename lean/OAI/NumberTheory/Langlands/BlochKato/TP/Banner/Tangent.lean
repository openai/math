module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flies
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flutter
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud
import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Linear
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Bound

/-!
# Passing the amplitude estimates to Archimedean clouds

From `Flies` to `Flutter`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter
open scoped NNReal ENNReal

set_option autoImplicit false

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {A : ProLattice E X} (T : TanShift E)

section

variable {Y : Type} [AddCommGroup Y] [Module E.R Y] {B : ProLattice E Y}

private lemma map_discrepancy {f g : X →ₗ[E.R] Y} (u : A.Lip B f) (v : A.Lip B g)
    {l : ℕ} (w : A.Lip B (f - l • g)) (x : A.Fiber T) :
    A.map B T (f - l • g) x = A.map B T f x - l • A.map B T g x := by
  obtain ⟨x,rfl⟩ := A.proj_surjective T x
  rw [u.map_proj, v.map_proj, w.map_proj, ← map_nsmul, ← map_sub]
  congr 1
  rw [T.extend_eq_iff]
  filter_upwards [T.rep_sub (T.extend f x) (l • T.extend g x),
    ProLattice.rep_copy_nsmul T (T.extend g x) l, T.rep_extend f x, T.rep_extend g x]
    with ω a b c d
  rw [a,b,c,d, LinearMap.sub_apply, LinearMap.smul_apply]

private def Scaled (A : ProLattice E X) (B : ProLattice E Y) (f : X →ₗ[E.R] Y)
    (k C l : ℕ) : Prop :=
  ∀ (H : ℝ), 2 ≤ H → A.Bound B f (l * (2^k * H)^C) (1/H)

variable {k C l : ℕ} {f : X →ₗ[E.R] Y}

private lemma Scaled.lip (u : Scaled A B f k C l) (hl : 0 < l) : A.Lip B f := by
  refine ProLattice.lip_of_modulus (fun H hH => ⟨_, ?_, u H hH⟩)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hl) (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)))

private lemma Scaled.fee (u : Scaled A B f k C l) (hl : 0 < l) (eq : B.C = A.C)
    {H : ℝ} (hH : 2 ≤ H) (r : ℝ≥0) (x : A.Fiber T) :
    (B.cloud T).fee (A.map B T f x) (l * (((2^k * H)^(C+A.C*6)).toNNReal * r)) ≤
      (A.cloud T).fee x r + .ofReal (1/H) := by
  have hC : A.C ≤ (2^k * H)^A.C :=
    (show A.C ≤ (2:ℝ)^A.C by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀
      (by norm_num) (hH.trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num)))) _)
  have b : (A.cloud T).Bound (B.cloud T) (A.map B T f) (l * (2^k * H)^(C+A.C*6)) (1/H) := by
    refine (u H hH).cloud T (by positivity) (u.lip hl) ?_
    rw [eq, pow_add, pow_mul, ← mul_assoc (l:ℝ), mul_comm ((A.C:ℝ)^2), mul_assoc,
      ← pow_add]
    gcongr
  rw [ACloud.bound_iff] at b
  unfold ACloud.fee
  refine T.target.payBind le_rfl (fun m hm => ?_)
  specialize b ↑r r.coe_nonneg (m • x)
  rw [Real.toNNReal_coe, T.target.equivar_linearMap, mul_assoc, Real.toNNReal_mul (by positivity),
    Real.toNNReal_mul (by positivity), Real.toNNReal_coe, Real.toNNReal_natCast] at b
  simp only [mul_smul]
  exact b hm

end

variable {Y : ℕ → Type} [∀ k, AddCommGroup (Y k)] [∀ k, Module E.R (Y k)]
variable {B : ∀ k, ProLattice E (Y k)} {f : ∀ k : ℕ, ℕ → X →ₗ[E.R] Y k}

lemma Flies.lip (ok : Flies A B f) (k : ℕ) {a : ℕ} (ha : 0 < a) :
    A.Lip (B k) (f k a) := by
  obtain ⟨C,g⟩ := ok
  exact Scaled.lip (fun H hH => (g k H hH a ha).1) ha

lemma Flies.flutter (ok : Flies A B f) (eq : ∀ k, (B k).C = A.C) :
    Flutter (A.cloud T) (fun k => (B k).cloud T) (fun k a => A.map (B k) T (f k a)) := by
  have lip := ok.lip
  obtain ⟨C,g⟩ := ok
  refine ⟨C+A.C*6, fun k H hH r x a ha => ⟨?_, fun l hl => ?_⟩⟩
  · exact Scaled.fee T (fun H' v => (g k H' v a ha).1) ha (eq k) hH r x
  · have u : Scaled A (B k) (f k (l*a) - l • f k a) k C l :=
      fun H' v => (g k H' v a ha).2 l hl
    rw [← map_discrepancy T (lip k (mul_pos hl ha)) (lip k ha) (u.lip hl)]
    exact u.fee T hl (eq k) hH r x

variable (A B f)

/-- The real-side note at stage k. -/
def note (k : ℕ) : (A.cloud T).tame →ₗ[T.target.R] ((B k).cloud T).tame :=
  song (A.cloud T) (fun k => (B k).cloud T) (fun k a => A.map (B k) T (f k a)) k

variable {A B f}

lemma Flies.note_tame (ok : Flies A B f) (eq : ∀ k, (B k).C = A.C)
    {w : ℕ → ℝ≥0} (hw : Whirl w) (hpos : ∀ k, 0 < w k) (x : (A.cloud T).tame) :
    (fun k => (note A T B f k x).val) ∈
      (ACloud.pi fun k => ((B k).cloud T).reweight _ (hpos k)).tame :=
  (ok.flutter T eq).tame hw hpos x

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
