module

public import OAI.NumberTheory.Langlands.MovesBasic

/-! # Distance bounds under motion -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open Set BLine Real

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {h k : ℝ}

theorem Geometry.Window.dSq_mass_bound {X : Type} [Lattice X] {g : Geometry X} [g.Laws]
    {x y : X} (hx : g.Window h k x) (hy : g.Window h k y) (hh : h ≤ k) :
    g.dSq x y ≤ (2 * (k-h))^2 * g.mass := by
  have hh' := sub_nonneg.mpr hh
  refine (hx.dSq_upper hy hh).trans ?_
  calc
    _ ≤ 2 * (k-h) * (max (k-h) 0 * g.mass + max (k-h) 0 * g.mass) :=
      mul_le_mul_of_nonneg_left (add_le_add (hx.gap_le hy) (hy.gap_le hx)) (by positivity)
    _ = _ := by rw [max_eq_left hh']; ring

theorem Geometry.Window.dSq_std_bound {X : Type} [Lattice X] {g : Geometry X} [g.Laws]
    {x : X} (hx : g.Window h k x) :
    g.dSq x g.std ≤ (2 * (max k 0 - min h 0))^2 * g.mass :=
  (hx.mono (min_le_left ..) (le_max_left ..)).dSq_mass_bound
    (g.window_std.mono (min_le_right ..) (le_max_right ..))
    ((min_le_right ..).trans (le_max_right ..))

variable [ShellAPI] [Finite D] [PPower p D]

theorem physical_dSq_zero_of_eqOn {X Y : DShell p D}
    (hX : IsShell X) (he : EqOn X Y (slit p)) :
    (physical p D).dSq X Y = 0 := by
  refine ((physical p D).dSq_eq_zero_iff hX (hX.congr he)).mpr ?_
  have h : gapOn X X (-logP p) 0 = 0 := (physical p D).gap_self hX
  exact (congrArg₂ (·+·) ((gapOn_congr (eqOn_refl ..) he.symm).trans h)
    ((gapOn_congr he.symm (eqOn_refl ..)).trans h)).trans (zero_add _)

theorem PresentedOn.dSq_bounded {U : K → DShell p D} (hU : PresentedOn S V U) :
    ∃ M, ∀ z, pt z ∈ V → (physical p D).dSq (U z) (physical p D).std ≤ M := by
  obtain ⟨_,_,hb⟩ := hU.bounded
  exact ⟨_, fun _ hz => ((hb _ hz).window (hU.isShell hz)).dSq_std_bound⟩

end OAI.NumberTheory.Langlands.Digit
