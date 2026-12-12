module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Simultaneous

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}

open Matrix ComplexAPI

def key (k : ★ ℝ) (d : ℤ) := (k : ★ ℂ)^d

omit [BandRules M] in
theorem key_ne (hk : Huge k) (d : ℤ) : key k d ≠ 0 := by
  apply zpow_ne_zero
  rw [Ne,←cnorm_eq_zero,cnorm_of_nonneg hk.nonneg]
  exact hk.pos.ne'

omit [BandRules M] in
theorem stamp_key (hk : Huge k) (d : ℤ) : stamp k (cnorm (key k d)) = d := by
  unfold key
  obtain ⟨n,rfl⟩|⟨n,rfl⟩ : (∃ n : ℕ, d = (n : ℤ)) ∨ (∃ n : ℕ, d = -(n : ℤ)) :=
    if h : 0 ≤ d then Or.inl ⟨d.toNat,by omega⟩ else Or.inr ⟨(-d).toNat,by omega⟩
  all_goals simp [cnorm_pow,cnorm_of_nonneg hk.nonneg,stamp_pow hk.pos.ne',stamp_self hk]

section

variable {I : Type} [FrameIx I] [Finite I]

/-- Shift by d powers of k. -/
def tune (d : ℤ) (X : b.Orb I) : b.Orb I := scale (key k d) X

@[simp] theorem tune_zero (X : b.Orb I) : tune 0 X = X := by simp [tune,key]

theorem tune_add (d e : ℤ) (X : b.Orb I) : tune (d+e) X = tune d (tune e X) := by
  rw [tune,tune,tune,←scale_mul (key_ne b.huge_k _) (key_ne b.huge_k _)]
  congr 1
  apply zpow_add₀
  simpa [key] using (key_ne b.huge_k 1)

@[gcongr] theorem tune_mono {d e : ℤ} {X Y : b.Orb I} (de : d ≤ e) (h : X ≤ Y) :
    tune d X ≤ tune e Y :=
  (scale_mono (key_ne b.huge_k d) h).trans (scale_compare (key_ne b.huge_k d)
    (key_ne b.huge_k e) (by simpa [stamp_key b.huge_k]) Y)

theorem tune_tutti (d : ℤ) (X : b.Orb Unit) :
    tune d (padSections I X) = padSections I (tune d X) :=
  scale_tutti I (key_ne b.huge_k d) X

theorem Focused.tune {X : b.Orb I} {w v : ★ ℝ} (hx : Focused w X)
    {d : ℤ} (le : w + |(d : ★ ℝ)| ≤ v) : Focused v (tune d X) :=
  hx.scale (key_ne b.huge_k d) (by simpa [stamp_key b.huge_k])

end

theorem act_tutti_le {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {g : GL I (★ ℂ)} {d : ℤ} (hg : Limits k d g.val) (X : b.Orb Unit) :
    act g (padSections I X) ≤ padSections I (tune d X) := by
  rw [act_apply,padSections,padSections,play_stack_le g.det_ne_zero]
  intro j i n
  apply scale_compare n (key_ne b.huge_k d)
  rw [stamp_key b.huge_k]
  simpa using (stamp_cost b.huge_k (cnorm_pos n)).mpr (hg j i)

section
variable {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g : GL I (★ ℂ)}

theorem FitsFrame.padSections {d : ℕ} (hg : FitsFrame k d g) (X : b.Orb Unit) :
    act g (padSections I X) ∈ Set.Icc (padSections I (tune (-d) X)) (padSections I (tune d X)) := by
  refine ⟨?_, act_tutti_le (by simpa using hg.1) X⟩
  rw [← (act g).symm_apply_le, act_symm]
  simpa [← tune_add] using act_tutti_le (g:=g⁻¹) (d:=d) (by simpa using hg.2) (tune (-d) X)

theorem fixes_tutti (hg : FitsFrame k 0 g) (X : b.Orb Unit) :
    act g (padSections I X) = padSections I X := by
  simpa using FitsFrame.padSections (d:=0) (g:=g) (by simpa using hg) X

theorem FitsFrame.box {d : ℕ} (hg : FitsFrame k d g)
    {L H : b.Orb Unit} {X : b.Orb I}
    (hx : X ∈ Set.Icc (PadCalculus.padSections I L) (PadCalculus.padSections I H)) :
    act g X ∈ Set.Icc (PadCalculus.padSections I (tune (-d) L)) (PadCalculus.padSections I (tune d H)) :=
  ⟨(hg.padSections L).1.trans ((act g).monotone hx.1),
   ((act g).monotone hx.2).trans (hg.padSections H).2⟩

theorem FitsFrame.focused {d : ℕ} (hg : FitsFrame k d g) {w}
    {L H : b.Orb Unit} (l : Focused w L) (h : Focused w H) {X : b.Orb I}
    (hx : X ∈ Set.Icc (PadCalculus.padSections I L) (PadCalculus.padSections I H)) :
    Focused (w + d) (act g X) :=
  Focused.between ((l.tune (by simp)).padSections _) ((h.tune (by simp)).padSections _)
    (hg.box hx).1 (hg.box hx).2

end

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
