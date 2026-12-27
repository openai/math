module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Noon


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate

open Plate
open scoped Real

variable {X : Type} [TopologicalSpace X] {B : Scene X}
  {D t : ℕ} [NeZero D]
  {ι : Type*} [Fintype ι]
  {K : Label D → ℂ → ℂ} {Λ : ℂ → ℂ} {β : B.Form}

/-- High formula, including weight two. -/
theorem high {b : Book D t B} {Ad : Submodule ℚ B.Form}
    [Nonempty ι] {P : ι → Tile D} {Q : Tile D} {w : ι → ℚ} (hD : 4 ≤ D)
    (ht : Tracks (t+1) (fun i => dot (P i)) (fun _ => dot Q) (fun i _ => w i) K Λ)
    (hs : ∀ R, R ≠ 0 → ∃ α ∈ Ad, Fits b α (dot R))
    (hp : ∀ i, t = 0 → Apale (P i))
    (hq : t = 0 → Apale Q)
    (hm : Matches b K β) :
    ∃ (r : ι → Rime b Ad) (s : Rime b Ad),
      (∀ i, Fits b (r i).α (dot (P i))) ∧
      Fits b s.α (dot Q) ∧
      B.integral (pair (∑ i, w i • r i) s * β)
        = (-1 : ℂ)^(t*(t+1)/2+t) * (rear Λ t).re / (2*π) := by
  have vault (R : Tile D) (e : dot R 0 = 0) (a : t = 0 → Apale R) :
      ∃ r : Rime b Ad, Vault r (dot R) := by
    obtain ⟨α,ha,h⟩ := hs R (by rintro rfl; simp [dot] at e)
    exact h.vault ha a
  choose r hr using fun i => vault (P i) (ht.zero_left i) (hp i)
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨s,ks⟩ := vault Q (ht.zero_right i) hq
  refine ⟨r,s,fun i => (hr i).1,ks.1,?_⟩
  rw [pair_weighted,Finset.sum_mul,map_sum]
  simp_rw [smul_mul_assoc,map_rat_smul,(hr _).integral ks hD hm]
  rw [← Complex.ofReal_sum, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ht.ribbon_sum _ (by intro e; have := congrArg Complex.re e; simp at this; linarith),
    lull_rear, ← mul_div_assoc, ← mul_assoc, ← pow_add]
  rw [show (2*π : ℂ) = ((2*π : ℝ) : ℂ) by push_cast; rfl,
      show (-1 : ℂ)^(t*(t+1)/2+t) = (((-1)^(t*(t+1)/2+t) : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp

/-- Critical formula. -/
theorem critical {b : Book D 0 B} {P Q : ι → Tile D → ℚ}
    {w : ι → Label D → ℂ} {θ : ι → B.Form} (hD : 4 ≤ D)
    (ht : Tracks 0 P Q w (star K) Λ)
    (hc : ∀ i, Cold b (θ i) (P i) (Q i) (w i))
    (hm : Matches b K β) :
    ∑ i, B.integral (θ i * β) = -(2 * π * Λ 1) := by
  simp_rw [fun i => (hc i).integral hD (ht.zero_left i) (ht.zero_right i) hm]
  rw [← Finset.mul_sum, ht.ribbon_sum _ (by norm_num), lensP]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
