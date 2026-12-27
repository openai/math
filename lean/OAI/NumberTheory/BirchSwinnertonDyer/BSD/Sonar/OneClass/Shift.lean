module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalPoints

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-!
# Trace kernel of a quintic restriction: the shift

There is an endomorphism shifting the cyclic coordinates by 1.
It satisfies the fifth cyclotomic polynomial.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open CategoryTheory Common P8.Quintic Fiber

local notation "Ω'" => Ω ℚ

variable (E : EC ℚ) (i : H →ₐ[ℚ] Ω')

local notation "Y" => Fiber.A E
local notation "W" => Fiber.X E

lemma coords_label (x : (W).pts Ω') (j) :
    coords E i ((E.resLabel H (rot (-1))).onPts Ω' x) j =
      coords E i x (j - 1) := by
  have h := E.labelCoord_resLabel i (rot j) (rot (-1)) x
  rw [← rot_add, ← sub_eq_add_neg] at h
  exact h

lemma shift₀ :
    ∃ t : End (Y).toGS, ∀ (x : (Y).pts Ω') j,
      kcoords E i (t.onPts Ω' x) j = kcoords E i x (j - 1) := by
  let f := E.traceKernelι H ≫ E.resLabel H (rot (-1))
  have hf (x) (j) : coords E i (f.onPts Ω' x) j = kcoords E i x (j - 1) :=
    coords_label E i ((E.traceKernelι H).onPts Ω' x) j
  have h : f ≫ E.resTrace H = 0 := by
    refine GS.hom_ext_ac (a := algebraMap ℚ Ω') fun x => ?_
    change (E.resTrace H).onPts Ω' (f.onPts Ω' x) = 0
    rw [← sum_coords E i]
    simp_rw [hf]
    exact ((Equiv.subRight 1).sum_comp _).trans (sum_kcoords E i x)
  exact ⟨GS.kerLift f h, hf⟩

lemma shift :
    ∃ t : End (Y).toGS, ∑ n ∈ Finset.range 5, t ^ n = 0 ∧
      ∀ (n : ℕ) (x : (Y).pts Ω') j,
        kcoords E i ((t^n).onPts Ω' x) j = kcoords E i x (j - n) := by
  obtain ⟨t,ht⟩ := shift₀ E i
  have coord_pow (n : ℕ) (x) (j) :
      kcoords E i ((t^n).onPts Ω' x) j = kcoords E i x (j - n) := by
    induction n generalizing j with
    | zero => rw [pow_zero, Nat.cast_zero, sub_zero]; rfl
    | succ n ih =>
      rw [pow_succ']
      change kcoords E i (t.onPts Ω' ((t^n).onPts Ω' x)) j = _
      rw [ht, ih, ← sub_add_eq_sub_sub, Nat.cast_add_one, add_comm 1]
  refine ⟨t, ?_, coord_pow⟩
  refine GS.hom_ext_ac (a := algebraMap ℚ Ω') fun x => ?_
  refine (GS.sum_app _ (fun n : ℕ => t^n) (algebraMap ℚ Ω') x).trans ?_
  change ∑ n ∈ Finset.range 5, (t^n).onPts Ω' x = 0
  apply kcoords_injective E i
  funext j
  simp only [map_sum, Finset.sum_apply, coord_pow, map_zero, Pi.zero_apply]
  rw [Finset.sum_range]
  change ∑ k : Five, kcoords E i x (j - k.val) = 0
  simp_rw [ZMod.natCast_zmod_val]
  exact ((Equiv.subLeft j).sum_comp _).trans (sum_kcoords E i x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
