module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Sample
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tuning

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Cable

/-! Single turn at samples, as an unfolded catalyst lattice. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open ArithmeticGeometry.Langlands
open Cyc Digit Fr LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R

local notation "θ" => Ainf.theta p (Cp p)

attribute [local instance] meshPPower

variable {l : ℕ} {t : ℝ}

variable [ShapeAPI p] [CatalystAPI]

section
variable (d : Notes p l →+ DepthRing p t)

lemma sample_raw (a : ℤ_[p]ˣ) (k : ℤ) (n i : ℕ) {s : ℝ} (hs : s ≤ t)
    (h : Tuned d (θ (E (sample a (-((n+i:ℕ):ℤ)))))) :
    raw 1 (mesh p l) (tri (coeff n (sample a k)) 1 (modulus {i} (sample a k)))
      ((p:ℝ)^((i:ℤ)+k) * s) = frobRaw (i+k) (readLat d s) := by
  have iff (y : Ix → A) :
      y 1 - coeff n (sample a k) * y 0 ∈ J ((p:ℝ)^((i:ℤ)+k)*s)
        (modulus {i} (sample a k)) ↔
      dp 1 (mesh p l) y ∈ frobRaw (i+k) (readLat d s) := by
    obtain ⟨x,rfl⟩ : ∃ x, boxPhi p (i+k) ∘ x = y :=
      ⟨(boxPhi p (i+k)).symm ∘ y, by ext; simp⟩
    rw [frob_read_dp d h _ hs, sample_coeff _ _ _ i,
      Function.comp_apply, Function.comp_apply, ← map_mul, ← map_sub, sample_ideal, map_sub, map_mul]
  ext x
  rw [row_raw (ok_modulus _ (sample_good ..).disk)]
  simp_rw [iff]
  constructor
  · rintro ⟨_,hx,rfl⟩; exact hx
  · intro hx
    obtain ⟨y,rfl⟩ : x ∈ std p _ := by
      rw [← frobRaw_std (j := i+k)]
      exact (frobRaw_le _).mpr (readLat_le_std ..) hx
    obtain ⟨v,rfl⟩ := present_surj 1 (mesh p l) y
    exact ⟨v,hx,rfl⟩

end

theorem Band.sample_path (β : Band p) {r s : ℝ} (hs : 0 < s)
    (a : ℤ_[p]ˣ) (k : ℤ) (n i : ℕ) (ht : 0 ≤ t)
    (hlo : -Real.log s = β.a + ((i:ℤ)+k) • logP p)
    (hhi : -Real.log r = β.b + ((i:ℤ)+k) • logP p)
    (d : Notes p l →+ DepthRing p (s*t))
    (h : Tuned d (θ (E (sample a (-((n+i:ℕ):ℤ)))))) :
    Set.EqOn (path 1 (mesh p l) (β.packet n {i} (sample a k)) t) (catalyst r s t d)
      (slit p) := by
  intro u hu
  let j : ℤ := i+k
  let b := j • logP p
  let v := u+b
  have hp : FPeriodic (catalyst r s t d) := fPeriodic_periodize _ _
  have hv : v ∈ Set.Ioc (-logP p + b) (-logP p + b + logP p) :=
    ⟨by unfold v; gcongr; exact hu.1, by unfold v; linarith [hu.2]⟩
  have he : catalyst r s t d u = frobRaw j (catalystBand r s t d v) := by
    have e := hp j v
    rw [show v - j • logP p = u from add_sub_cancel_right ..,
      catalyst_pad d _ _ _ hv] at e
    · exact e
    · rw [hlo]; gcongr; exact β.left
    · rw [hhi]; change β.b + b ≤ _; linarith [β.right]
    · rw [hlo,hhi]; gcongr; exact β.lt.le
  have hi : v ∈ Set.Ioc (-Real.log s) (-Real.log r) ↔ u ∈ β.seg := by
    simp [hlo, hhi, v, b, j, seg]
  rw [he]
  unfold path packet paint catalystBand
  split
  · rename_i hui
    have hvi := hi.mpr hui
    have small : t * Real.exp (-v) ≤ s*t := by
      rw [mul_comm s]
      gcongr
      rw [← Real.le_log_iff_exp_le hs]
      linarith [hvi.1]
    have e : t * Real.exp (-u) = (p:ℝ)^j * (t * Real.exp (-v)) := by
      rw [show -u = (j • logP p) + -v by unfold v b; ring,
        Real.exp_add, exp_period]
      ring
    rw [Set.piecewise_eq_of_mem _ _ _ hvi, e]
    exact sample_raw d a k n i small h
  · rename_i hui
    rw [Set.piecewise_eq_of_notMem _ _ _ (hi.not.mpr hui), raw_one_recital, frobRaw_std]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
