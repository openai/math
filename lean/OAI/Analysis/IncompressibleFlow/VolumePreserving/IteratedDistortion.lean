module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
public import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.NormEstimates.Triangle

/-! # Distortion along a chain of motions

Generic estimates used for the exterior bounds through windings.
`bridge` uses cumulative motions, always freezing the same time for each.

The main lemma for both directions of maps along a trajectory upgrades bounds
for step derivatives there to warp (all orders, on balls) for every segment.
Each step must also have a priori global bounds `Tame` with common constant
`P`; the corresponding cost in the conclusion is polynomial in `P` independent
of the length of the chain.

Proof idea: dilate the entire scene. On a ball of radius one in the dilated
coordinates each step has Jacobian approximately constant at unit jet scale,
and likewise at the other end when going backwards. Use that warp bounds
compose with no losses. We allow the step derivative bounds to be taken
in moving frames.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

namespace VolumePreserving.Motion

open Set
open scoped FastVector

section

variable {P : ℝ}

private theorem scaled_jetNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : R3 → E} (hp : 1 ≤ P) (hg : ∀ k z, JetBoundAt k 2 P⁻¹ g z P)
    {x : R3} {R r : ℝ} (hR : ‖g x‖ + 2 ≤ R) (hr : r ≤ 1) (k : ℕ) :
    JetBoundOn k 2 r (fun y => g ((P ^ 2)⁻¹ • y)) (Metric.closedBall (P ^ 2 • x) r) R := by
  intro y hy
  let z := (P ^ 2)⁻¹ • y
  have hpp := one_pos.trans_le hp
  have hinv := inv_pos.mpr hpp
  have hsq := pow_pos hpp 2
  have dz : dist z x ≤ (P ^ 2)⁻¹ := by
    rw [← inv_smul_smul₀ hsq.ne' x, dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hsq).le]
    exact mul_le_of_le_one_right (inv_pos.mpr hsq).le ((Metric.mem_closedBall.mp hy).trans hr)
  have hs : ‖g z - g x‖ ≤ P ^ 2 * dist z x := by
    simpa [sq, dist_eq_norm] using JetBoundOn.norm_sub_le (fun u _ => hg 1 u) hinv le_rfl
      convex_univ (mem_univ z) (mem_univ x)
  have : JetBoundAt k 2 (P ^ 2)⁻¹ g z R := by
    apply ((hg k z).tighten (inv_pos.mpr hsq)
      (inv_anti₀ hpp (le_self_pow₀ hp (by decide)))).weaken
    rw [show (P ^ 2)⁻¹ / P⁻¹ * P = 1 by field_simp]
    rw [← le_sub_iff_add_le]
    exact norm_chain (hs.trans (mul_le_mul_of_nonneg_left dz hsq.le)) le_rfl
      (by rw [mul_inv_cancel₀ hsq.ne']; linarith)
  exact this.precomp_smul (by positivity) (mul_le_of_le_one_right (by positivity) hr)

variable {F : Motion} {t l n : ℝ} {x : R3}

private theorem one_le_aux {v r : ℝ} (hv : 0 ≤ v) (h : v + 2 ≤ r) : 1 ≤ r :=
  ((by norm_num : (1 : ℝ) ≤ 2).trans (le_add_of_nonneg_left hv)).trans h

private theorem scaled_distortion (h : F.Tame t P)
    (hl : ‖F.D t x‖ + 2 ≤ l) (hn : ‖F.B t x‖ + 2 ≤ n) :
    (F.dilate (P ^ 2)).Distortion t (P ^ 2 • x) 1 l n := by
  have hc := (pow_pos h.pos 2).ne'
  have hl₁ := one_le_aux (norm_nonneg _) hl
  constructor
  · rw [show (F.dilate (P ^ 2)).D t = _ from funext (fun x => F.D_dilate t x hc), one_mul]
    exact scaled_jetNorm h.one_le h.jetNorm_D hl (inv_le_one_of_one_le₀ hl₁)
  · rw [show (F.dilate (P ^ 2)).B t = _ from funext (fun x => F.B_dilate t x hc), one_mul, one_mul]
    exact scaled_jetNorm h.one_le h.jetNorm_B hn (inv_le_one_of_one_le₀ hl₁)

theorem Tame.zoom (h : F.Tame t P)
    (hl : ‖F.D t x‖ + 2 ≤ l) (hn : ‖F.B t x‖ + 2 ≤ n) :
    (F.dilate (P ^ 2)).Warp t (P ^ 2 • x) 1 l n where
  one_le := le_rfl
  one_le_l := one_le_aux (norm_nonneg _) hl
  one_le_n := one_le_aux (norm_nonneg _) hn
  fwd := scaled_distortion h hl hn
  bwd := by
    have hc := (pow_pos h.pos 2).ne'
    rw [symm_dilate, dilate_apply _ hc, inv_smul_smul₀ hc]
    refine scaled_distortion h.symm hn ?_
    simpa [B]

end

namespace Frames

/-- Bounds for frames. -/
def Framed (A : Mat 3 3) (P : ℝ) : Prop := A.det = 1 ∧ ‖A‖ ≤ P ∧ ‖A.inverse‖ ≤ P

variable {A B : Mat 3 3} {P Q : ℝ}

namespace Framed

theorem mono (h : Framed A P) (hp : P ≤ Q) : Framed A Q :=
  ⟨h.1, h.2.1.trans hp, h.2.2.trans hp⟩

theorem ne (h : Framed A P) : A.det ≠ 0 := by simp [h.1]

theorem nonneg (h : Framed A P) : 0 ≤ P := (norm_nonneg _).trans h.2.1

theorem mul (h : Framed A P) (g : Framed B Q) : Framed (A * B) (P * Q) := by
  refine ⟨by rw [mat_det_mul, h.1, g.1, one_mul], comp_bound h.2.1 g.2.1, ?_⟩
  rw [mat_inverse_mul_rev, mul_comm P]
  exact comp_bound g.2.2 h.2.2

theorem self (h : Framed A P) : A.inverse.inverse = A :=
  (mat_isInvertible.mpr h.ne).inverse_inverse

theorem inv (h : Framed A P) : Framed A.inverse P :=
  ⟨by simp [h.1], h.2.2, (by rw [h.self]; exact h.2.1)⟩

theorem one (hp : 1 ≤ P) : Framed 1 P := by simp [Framed, hp]

end Framed

/-- The derivative `D` through frames `A` (source) and `B` (target). -/
def through (A B D : Mat 3 3) := B.inverse * D * A

theorem through_mul (A B D S : Mat 3 3) :
    through (A * S) (B * S) D = through S S (through A B D) := by
  simp [through, mat_inverse_mul_rev, mul_assoc]

theorem through_inv (A D) (hb : Framed B P) :
    (through A B D).inverse = through B A D.inverse := by
  simp [through, mat_inverse_mul_rev, hb.self, mul_assoc]

end Frames

open Frames

/-- Change of configuration between indices. -/
def bridge (F : ℕ → Motion) (i j : ℕ) : Motion :=
  (F i).symm.trans (F j)

theorem bridge_self (F : ℕ → Motion) (i : ℕ) : bridge F i i = refl :=
  ext fun _ _ => apply_symm_apply ..

theorem bridge_trans (F : ℕ → Motion) (i j k : ℕ) :
    (bridge F i j).trans (bridge F j k) = bridge F i k :=
  ext fun _ _ => by simp [bridge]

theorem bridge_apply (F : ℕ → Motion) (i j : ℕ) (t : ℝ) (x : R3) :
    bridge F i j t (F i t x) = F j t x := by simp [bridge]

variable {F : ℕ → Motion} {P t : ℝ} {x y : R3} {r s : ℕ → ℝ} {i j J : ℕ}

/-- Exterior estimate on all segments, with rates scored cumulatively. -/
theorem warp_bridge (hp : 1 ≤ P)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, (bridge F i (i + 1)).Tame t P)
    (hd : ∀ i, ‖(bridge F i (i + 1)).D t (F i t x)‖ + 2 ≤ r (i + 1) / r i)
    (hb : ∀ i, ‖(bridge F i (i + 1)).B t (F i t x)‖ + 2 ≤ s (i + 1) / s i)
    (hij : i ≤ j) :
    (bridge F i j).Warp t (F i t x) (P ^ 2) (r j / r i) (s j / s i) := by
  have hP : 1 ≤ P ^ 2 := one_le_pow₀ hp
  have hc := (one_pos.trans_le hP).ne'
  suffices h : ((bridge F i j).dilate (P ^ 2)).Warp t (P ^ 2 • F i t x)
      1 (r j / r i) (s j / s i) by
    have hi := inv_ne_zero hc
    have g := h.dilate hP hi (by rw [inv_inv, abs_of_nonneg (sq_nonneg _)])
    rwa [dilate_dilate _ hc hi, inv_mul_cancel₀ hc, dilate_one, one_mul,
      inv_smul_smul₀ hc] at g
  induction j, hij using Nat.le_induction with
  | base =>
    rw [bridge_self, refl_dilate, div_self (hr _).ne', div_self (hs _).ne']
    exact tame_refl ..
  | succ j _ ih =>
    have u := (ht j).zoom (hd j) (hb j)
    have e : P ^ 2 • F j t x = (bridge F i j).dilate (P ^ 2) t (P ^ 2 • F i t x) := by
      rw [dilate_apply _ hc, inv_smul_smul₀ hc, bridge_apply]
    rw [e] at u
    have g := ih.trans u
    rw [mul_comm (r j / _), mul_comm (s j / _)] at g
    rwa [← dilate_trans _ _ hc, bridge_trans, one_mul,
      div_mul_div_cancel₀ (hr _).ne', div_mul_div_cancel₀ (hs _).ne'] at g

private theorem frame_exists {A : Mat 3 3} (hp : 1 ≤ P) (h : Framed A P) (t : ℝ) :
    ∃ M : Motion, M.Tame t P ∧ (∀ x, M.D t x = A) ∧ (∀ x, M.symm.D t x = A.inverse) := by
  have h0 := h.ne
  obtain ⟨ha, hn, hb⟩ := h
  let M : Motion := {
    toFun := fun _ => A
    invFun := fun _ => A.inverse
    left_inv := fun _ x => show (A.inverse * A) x = x by rw [mat_inverse_mul h0]; rfl
    right_inv := fun _ x => show (A * A.inverse) x = x by rw [mat_mul_inverse h0]; rfl
    smooth := A.contDiff.comp contDiff_snd
    smooth_inv := A.inverse.contDiff.comp contDiff_snd
    det := fun _ _ => by rw [A.fderiv, ha]
  }
  have e : ∀ x, M.D t x = A := fun _ => A.fderiv
  have f : ∀ x, M.symm.D t x = A.inverse := fun _ => A.inverse.fderiv
  refine ⟨M, ?_, e, f⟩
  rw [← one_mul P]
  refine tame_of_D le_rfl hp ?_ ?_
  · rw [funext e]
    exact fun _ _ => (JetBoundAt.const _).weaken hn
  · rw [funext f]
    exact fun _ _ => (JetBoundAt.const _).weaken hb

def crossing (A : ℕ → Mat 3 3) (F : ℕ → Motion) (t : ℝ) (x : R3) (i : ℕ) :=
  through (A i) (A (i + 1)) ((bridge F i (i + 1)).D t (F i t x))

/-- Warp along a chain, using step derivative bounds in moving frames. -/
theorem warp_bridge_frame (A : ℕ → Mat 3 3) (hp : 1 ≤ P)
    (hA : ∀ i, Framed (A i) P)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, (bridge F i (i + 1)).Tame t P)
    (hd : ∀ i, ‖crossing A F t x i‖ + 2 ≤ r (i + 1) / r i ∧
      ‖(crossing A F t x i).inverse‖ + 2 ≤ s (i + 1) / s i)
    (hij : i ≤ j) :
    (bridge F i j).Warp t (F i t x) (P ^ 8) (r j / r i) (s j / s i) := by
  choose M htM hdM hbM using fun i => frame_exists hp (hA i) t
  let G i := (F i).trans (M i).symm
  have e (i j : ℕ) : bridge G i j = ((M i).trans (bridge F i j)).trans (M j).symm :=
    ext fun _ _ => rfl
  have z (i : ℕ) : M i t (G i t x) = F i t x := apply_symm_apply ..
  have bt i : (bridge G i (i + 1)).Tame t (P * P * P) := by
    rw [e]
    exact ((htM _).trans (ht _)).trans (htM _).symm
  have bp : 1 ≤ P * P * P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp hp) hp
  have d k : (bridge G k (k + 1)).D t (G k t x) = crossing A F t x k := by
    rw [e, D_trans, D_trans, z, hbM, hdM, ← mul_assoc]; rfl
  have bw := warp_bridge (x := x) bp hr hs bt
    (fun k => by rw [d]; exact (hd k).1)
    (fun k => by rw [← inverse_D, d]; exact (hd k).2) hij
  change (bridge G i j).Warp t ((M i).symm t (F i t x)) _ _ _ at bw
  have f : ((M i).symm.trans (bridge G i j)).trans (M j) = bridge F i j := by
    rw [e]
    exact ext fun _ _ => by simp
  have bw' := (((htM _).symm _).trans bw).trans (htM j _)
  rwa [f, one_mul, one_mul, mul_one, mul_one,
    show P * (P * P * P) ^ 2 * P = P ^ 8 by ring] at bw'

/-- Telescoping estimate. Prefix derivatives are bounded at the test point `x`.
Image displacement and the transported covector `v` (normalized at the endpoints)
are controlled going backwards along the trajectory from `y`. -/
theorem cone_chain (hp : 1 ≤ P) (h₀ : F 0 = refl)
    (hr : ∀ i ≤ J, 0 < r i)
    (ht : ∀ i < J, (bridge F i (i + 1)).Tame t P)
    (hD : ∀ i ≤ J, ‖(F i).D t x‖ ≤ P * r i)
    (hd : ∀ i < J, min (dist (F i t x) (F i t y)) 1 ≤
      (P * (r J / r i)) * dist (F J t x) (F J t y))
    (hv : ∀ i ≤ J, ∀ v : R3 →L[ℝ] ℝ,
      ‖v.comp ((bridge F i J).D t (F i t y))‖ ≤ P * max ‖v‖ ‖v.comp ((F J).D t y)‖) :
    (F J).Cone t x y (2 * P ^ 5 * J) (r J) := by
  intro v
  let w i := v.comp ((bridge F i J).D t (F i t y))
  let C := max ‖v‖ ‖v.comp ((F J).D t y)‖
  let d := dist (F J t x) (F J t y)
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left ..)
  have hp' := zero_le_one.trans hp
  have hJ := hr J le_rfl
  let Z := 2 * P ^ 5 * C * r J * d
  have step (i) (hi : i < J) :
      ‖(w (i + 1)).comp ((bridge F i (i + 1)).D t (F i t x) -
        (bridge F i (i + 1)).D t (F i t y))‖ * ‖(F i).D t x‖ ≤ Z := by
    have hi' := hr i hi.le
    calc
      _ ≤ P * C * (2 * P ^ 2 * (P * (r J / r i) * d)) * (P * r i) := by
        refine mul_le_mul (comp_bound (hv _ hi v)
          (((ht i hi).D_sub _ _).trans
            (mul_le_mul_of_nonneg_left (hd i hi) (by positivity)))) (hD _ hi.le)
          (norm_nonneg _) ?_
        exact mul_nonneg (mul_nonneg hp' hC) (by positivity)
      _ = Z := by
        unfold Z
        field_simp
  have aux (i) (hi : i ≤ J) :
      ‖(w i).comp ((F i).D t x - (F i).D t y)‖ ≤ i * Z := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      have e : F (i + 1) = (F i).trans (bridge F i (i + 1)) :=
        ext fun t z => (bridge_apply ..).symm
      rw [e, Nat.cast_succ, add_mul, one_mul, add_comm (_ * Z)]
      refine (cone_split ..).trans (add_le_add (step i hi) ?_)
      have wi : w i = (w (i + 1)).comp ((bridge F i (i + 1)).D t (F i t y)) := by
        unfold w
        rw [← bridge_trans F i (i + 1), D_trans, bridge_apply]
        rfl
      rw [← wi]
      exact ih (Nat.le_of_succ_le hi)
  have e : w J = v := by unfold w; rw [bridge_self, D_refl]; rfl
  have a := aux J le_rfl
  rw [e] at a
  refine a.trans_eq ?_
  change _ = C * _ * d
  unfold Z
  ring

/-! ## Strata

To find frames, sometimes it is useful to split the orbit into a few
strata and argue within each separately. Then allow expensive steps at
each stratum switch. The following lemma is specialized to three strata.
-/

variable {K : ℝ}

private def fee (P K : ℝ) (rank : ℕ → ℕ) (i : ℕ) :=
  (P ^ 4) ^ (rank i) * K ^ i

private theorem step_fee {rank : ℕ → ℕ}
    (hp : 2 ≤ P) (hk : 1 ≤ K)
    (hl : rank i ≤ rank (i + 1))
    (hr : 0 < r i) (hr' : r i ≤ r (i + 1))
    {v : ℝ} (hv : v ≤ P * P * P)
    (h : rank i = rank (i + 1) → v + 2 ≤ K * (r (i + 1) / r i)) :
    v + 2 ≤ fee P K rank (i + 1) * r (i + 1) / (fee P K rank i * r i) := by
  have hp' : 1 ≤ P := (by norm_num : (1 : ℝ) ≤ 2).trans hp
  have hp0 := one_pos.trans_le hp'
  have hk0 := one_pos.trans_le hk
  unfold fee
  rw [mul_div_mul_comm, mul_div_mul_comm, pow_succ' K,
    mul_div_cancel_right₀ _ (pow_pos hk0 i).ne']
  rcases hl.eq_or_lt with e|e
  · specialize h e
    rwa [e, div_self (by positivity), one_mul]
  have fee' : P ^ 4 ≤ (P ^ 4) ^ rank (i + 1) / (P ^ 4) ^ rank i := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_right₀ (one_le_pow₀ hp') e
  calc
    _ ≤ P ^ 3 + P ^ 3 := by
      apply add_le_add _ (hp.trans (le_self_pow₀ hp' (by decide)))
      rw [pow_succ _ 2, sq]
      exact hv
    _ ≤ P ^ 4 := by
      rw [← two_mul, pow_succ' P 3]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact fee'.trans (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hk ((one_le_div hr).mpr hr')))

theorem warp_strata (A : ℕ → Mat 3 3) (rank : ℕ → ℕ)
    (hp : 2 ≤ P) (hk : 1 ≤ K) (hpow : K ^ J ≤ P)
    (hA : ∀ i, Framed (A i) P)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (hm : Monotone r) (hn : Monotone s)
    (ht : ∀ i, (bridge F i (i + 1)).Tame t P)
    (hmrk : ∀ i, rank i ≤ rank (i + 1)) (hmax : ∀ i, rank i ≤ 2)
    (hle : ∀ i, rank i = rank (i + 1) →
      ‖crossing A F t x i‖ + 2 ≤ K * (r (i + 1) / r i) ∧
      ‖(crossing A F t x i).inverse‖ + 2 ≤ K * (s (i + 1) / s i))
    (hij : i ≤ j) (hj : j ≤ J) :
    (bridge F i j).Warp t (F i t x) (P ^ 17) (r j / r i) (s j / s i) := by
  have hp' : 1 ≤ P := (by norm_num : (1 : ℝ) ≤ 2).trans hp
  have f₁ (k : ℕ) : 1 ≤ fee P K rank k := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ hp')) (one_le_pow₀ hk)
  have f₀ k := one_pos.trans_le (f₁ k)
  have ff : fee P K rank j / fee P K rank i ≤ P ^ 9 := by
    have hh : (P ^ 4) ^ 2 = P ^ 8 := (pow_mul ..).symm
    refine (div_le_self (f₀ _).le (f₁ _)).trans ?_
    rw [pow_succ, ← hh]
    exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hp') (hmax _))
      ((pow_le_pow_right₀ hk hj).trans hpow) (by positivity) (by positivity)
  have bound (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) :
      P ^ 8 * (fee P K rank j * a j / (fee P K rank i * a i)) ≤ P ^ 17 * (a j / a i) := by
    rw [mul_div_mul_comm, ← mul_assoc, show P ^ 17 = P ^ 8 * P ^ 9 from pow_add P 8 9]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ff (by positivity))
      (div_nonneg (ha _).le (ha _).le)
  refine Warp.weaken ?_ (one_le_pow₀ hp') ((one_le_div (hr i)).mpr (hm hij))
    ((one_le_div (hs i)).mpr (hn hij)) (bound _ hr) (bound _ hs)
  refine warp_bridge_frame (r := fun k => fee P K rank k * r k)
    (s := fun k => fee P K rank k * s k) A hp' hA
    (fun k => mul_pos (f₀ _) (hr k)) (fun k => mul_pos (f₀ _) (hs k))
    ht ?_ hij
  intro k
  have hd : Framed (crossing A F t x k) (P * P * P) :=
    ((hA (k + 1)).inv.mul
      ⟨det_D .., (ht k).norm_D _, by rw [inverse_D]; exact (ht k).norm_B _⟩).mul (hA k)
  exact ⟨step_fee hp hk (hmrk k) (hr k) (hm (Nat.le_succ k)) hd.2.1 (fun e => (hle k e).1),
    step_fee hp hk (hmrk k) (hs k) (hn (Nat.le_succ k)) hd.2.2 (fun e => (hle k e).2)⟩

end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
