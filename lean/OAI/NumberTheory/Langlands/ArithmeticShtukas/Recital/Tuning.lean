module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Precision
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Slit

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Cable
import OAI.NumberTheory.Langlands.Ainf.Kernel
import OAI.NumberTheory.Langlands.Witt.Adic

/-! Tuned catalysts: their kernel depends on one coefficient in the untilt. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open ArithmeticGeometry.Langlands LatticeModifications
open Cyc Digit Fr Period

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R

local notation "θ" => Ainf.theta p (Cp p)

abbrev Notes (p l : ℕ) [Fact p.Prime] := Period.Rel 1 (mesh p l)

attribute [local instance] meshPPower

variable {l : ℕ} {t : ℝ}

def Tuned (d : Notes p l →+ DepthRing p t) (c : unitBall (Cp p)) : Prop :=
  ∀ x y : ℕ, d (digit _ _ (key p x y)) = depthMk p t (y - c*x)

theorem exists_tuned (c : unitBall (Cp p)) (h : t ≤ l*logP p) :
    ∃ d : Notes p l →+ DepthRing p t, Tuned d c := by
  let e := ZMod.castHom (ringChar.dvd (by
    rw [Nat.cast_pow]; exact depth_pow_zero _ l h)) (DepthRing p t)
  let f : Duo p l →+ DepthRing p t :=
    { toFun := fun x => e x.2 - depthMk p t c * e x.1
      map_zero' := by simp
      map_add' := by intro; intros; simp [mul_add]; ring }
  refine ⟨f.comp (rel p l), fun x y => ?_⟩
  simp [f, rel_key]

variable [ShapeAPI p] [CatalystAPI]

section
variable (d : Notes p l →+ DepthRing p t)

omit [ShapeAPI p] [CatalystAPI] in
lemma tuned_present {c : unitBall (Cp p)} (h : Tuned d c) (y : Ix → A) :
    DA.extend p d (present _ _ y) = depthMk p t (θ (y 1) - c * θ (y 0)) := by
  rw [present_expansion, map_add, map_smul, map_smul, DA.extend_ι, DA.extend_ι, h, h]
  simp [Algebra.smul_def, depthRing_algebraMap]
  ring

omit [ShapeAPI p] in
lemma frob_dp (p l : ℕ) [Fact p.Prime] (j : ℤ) (y : Ix → AinfC p) :
    locFrob j (dp 1 (mesh p l) y) = dp 1 (mesh p l) (boxPhi p j ∘ y) := by
  simp [dp, locFrob_inc, present_expansion, locFrob_smul, frob_ι]

omit [ShapeAPI p] in
lemma frob_read_dp {c : unitBall (Cp p)} (h : Tuned d c) (j : ℤ) {s : ℝ} (hs : s ≤ t)
    (y : Ix → A) :
    dp 1 (mesh p l) (boxPhi p j ∘ y) ∈ frobRaw j (readLat d s) ↔
      ‖θ (y 1) - c * θ (y 0)‖ ≤ Real.exp (-s) := by
  rw [← frob_dp, locFrob_mem]
  exact read_close (tuned_present d h y) hs

omit [ShapeAPI p] [CatalystAPI] in
lemma read_dp {c : unitBall (Cp p)} (h : Tuned d c) {s : ℝ} (hs : s ≤ t)
    (y : Ix → A) :
    dp 1 (mesh p l) y ∈ readLat d s ↔ ‖θ (y 1) - c * θ (y 0)‖ ≤ Real.exp (-s) :=
  read_close (tuned_present d h y) hs

omit [CatalystAPI] in
lemma read_ext {X Y : Raw p (DA p (Notes p l))}
    (hx : X ≤ std p _) (hy : Y ≤ std p _)
    (h : ∀ y, dp 1 (mesh p l) y ∈ X ↔ dp 1 (mesh p l) y ∈ Y) :
    X = Y := by
  ext x
  by_cases hv : x ∈ std p _
  · obtain ⟨w,rfl⟩ := hv
    obtain ⟨y,rfl⟩ := present_surj 1 (mesh p l) w
    exact h y
  · exact iff_of_false (fun a => hv (hx a)) (fun a => hv (hy a))

variable {d} {u : ℝ} {e : Notes p l →+ DepthRing p u} {c c' : unitBall (Cp p)}

omit [CatalystAPI] in
theorem Tuned.eq (hd : Tuned d c) (he : Tuned e c) {s : ℝ} (hs : s ≤ t) (hs' : s ≤ u) :
    readLat d s = readLat e s :=
  read_ext (readLat_le_std ..) (readLat_le_std ..)
    fun y => (read_dp d hd hs y).trans (read_dp e he hs' y).symm

omit [ShapeAPI p] [CatalystAPI] in
theorem Tuned.unit (h : Tuned d c) : ∃ x, IsUnit (d x) :=
  ⟨_, by rw [h 0 1]; simp⟩

omit [ShapeAPI p] [CatalystAPI] in
lemma phi_depth {s : ℝ} (hs : s ≤ logP p) (x : A) :
    depthMk p s (θ (boxPhi p 1 x)) = depthMk p s ((θ x)^p) := by
  have hd : (p:A) ∣ boxPhi p 1 x - x^p := by
    rw [Witt.p_dvd, boxPhi_eq, zpow_one, map_sub, map_pow]
    simp [Witt.frob]
    exact sub_self _
  obtain ⟨y,hy⟩ := hd
  rw [← map_pow, ← sub_eq_zero, ← map_sub, ← map_sub, hy]
  have h : (p : DepthRing p s) = 0 := by
    simpa using depth_pow_zero (t := s) p 1 (by simpa)
  simp [h]

theorem Tuned.frob (hd : Tuned d c) (he : Tuned e c')
    (hc : depthMk p (logP p) c' = depthMk p (logP p) (c^p))
    {s : ℝ} (hs : s ≤ t) (hs' : p*s ≤ u) (hb : p*s ≤ logP p) :
    readLat e (p*s) = frobRaw 1 (readLat d s) := by
  apply read_ext (readLat_le_std ..) _
  · intro y
    obtain ⟨x,rfl⟩ : ∃ x, boxPhi p 1 ∘ x = y :=
      ⟨(boxPhi p 1).symm ∘ y, by ext; simp⟩
    obtain ⟨a,rfl⟩ := Ainf.theta_surjective p (Cp p) c
    have hca : depthMk p (p*s) c' = depthMk p (p*s) (θ (boxPhi p 1 a)) := by
      rw [phi_depth hb]; exact congrArg (depthMap p hb) hc
    rw [frob_read_dp d hd _ hs, read_dp e he hs', Function.comp_apply,
      Function.comp_apply, ← depthMk_eq_zero, map_sub, map_mul, hca, ← map_mul, ← map_sub,
      ← map_mul, ← map_sub, ← map_mul, ← map_sub, phi_depth hb, depthMk_eq_zero, norm_pow_eq,
      ← mul_neg, Real.exp_nat_mul, pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
        (Nat.Prime.ne_zero Fact.out), map_sub, map_mul]
  · rw [← frobRaw_std (j := 1)]
    exact (frobRaw_le _).mpr (readLat_le_std ..)

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
