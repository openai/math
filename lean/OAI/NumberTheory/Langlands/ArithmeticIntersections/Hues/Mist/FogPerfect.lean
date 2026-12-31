module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.Fog
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Perfection of the Gauss residue field
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist

open Filter Topology BLine Study

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable [IsAlgClosed (Tilt p (Cp p))]
variable (d : Disk (Tilt p (Cp p)))

instance : CharP (Fog d) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap K _) _ (Fact.out : p.Prime).ne_zero

lemma fog_root (x : Fog d) : ∃ y : Fog d, y ^ p = x := by
  obtain ⟨f,rfl⟩ := see_surj d x
  choose g hg using fun z =>
    IsAlgClosed.exists_pow_nat_eq (f.val z) (Fact.out : p.Prime).pos
  have e : g ^ p = f.val := funext hg
  have h : g ∈ clearing d :=
    clearing_root d (by rw [ringExpChar.eq K p, e]; exact f.property)
  refine ⟨see d ⟨g,h⟩, ?_⟩
  rw [← map_pow]
  exact congrArg _ (Subtype.ext e)

instance : PerfectRing (Fog d) p := ⟨frobenius_inj _ p, fog_root d⟩

instance : PerfectRing (unitBall (Fog d)) p := by
  refine ⟨frobenius_inj _ p, fun x => ?_⟩
  obtain ⟨y,e⟩ := fog_root d x
  have hy : ‖y‖ ≤ 1 := by
    by_contra! h
    have hh := one_lt_pow₀ h (Fact.out : p.Prime).ne_zero
    rw [← norm_pow, e] at hh
    exact hh.not_ge x.property
  exact ⟨⟨y,hy⟩,Subtype.ext e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist
