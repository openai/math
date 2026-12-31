module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Relative lengths of full-rank subobjects

Alternate torsion length arithmetic. A few elementary lemmas have counterparts
for the unbundled predicate in `SizeBasic`; keep no dependency.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac

variable {R : Arith} (ℓ : TorsionLength R) {X Y : R.C}

theorem monic_le [IsTorsion Y] {f : Mor X Y} (hf : f.Monic) : ℓ X ≤ ℓ Y := by
  rw [ℓ.add ⟨hf, f.exact_range, f.range.proj_epic⟩]
  exact le_add_of_nonneg_right (ℓ.nonneg _)

theorem epic_le [IsTorsion X] {f : Mor X Y} (hf : f.Epic) : ℓ Y ≤ ℓ X := by
  rw [ℓ.add ⟨f.ker.incl_monic, f.exact_ker, hf⟩]
  exact le_add_of_nonneg_left (ℓ.nonneg _)

theorem iso [IsTorsion X] (e : IsoA X Y) : ℓ X = ℓ Y := by
  have := IsTorsion.of_iso e.symm
  exact le_antisymm (ℓ.monic_le e.hom_monic) (ℓ.epic_le e.hom_epic)

theorem bip_eq (X Y : R.C) [IsTorsion X] [IsTorsion Y] :
    ℓ (bip X Y) = ℓ X + ℓ Y :=
  ℓ.add (bip.short_inl ..)

theorem zero (h : IsZeroA X) : ℓ X = 0 := by
  have hz := R.isZero_bundle_torsion (X := (0 : R.C) ⊗ₒ (0 : R.C))
  rw [← ℓ.iso (hz.iso h), ℓ.tensor, IsTorsion.rk_eq, zero_mul]

theorem tensor_right (T X : R.C) [IsTorsion T] [IsBundle X] :
    ℓ (T ⊗ₒ X) = R.rk X * ℓ T := by
  rw [ℓ.iso (tBraid ..), ℓ.tensor]

theorem quot_le {U V : Sb X} [IsTorsion U.quot] (h : U ≤ V) : ℓ V.quot ≤ ℓ U.quot :=
  ℓ.epic_le (Sb.quotOfLE_epic h)

theorem quot_top (X : R.C) : ℓ (⊤ : Sb X).quot = 0 := by
  let U : Sb X := ⊤
  apply ℓ.zero
  change aid U.quot = 0
  rw [← U.proj_epic.cancel, Mor.seq_aid, Mor.seq_zero]
  rw [← Mor.aid_seq U.proj, ← Mor.range_le_ker_iff, Sb.ker_proj]
  exact le_top

private theorem pull_exact (f : Mor X Y) (V : Sb Y) :
    ∃ i : Mor (f.pull V).quot V.quot, ShortExactA i
      (Sb.quotOfLE (le_sup_left (b := f.range))) := by
  let g := f ≫ₐ V.proj
  rw [show f.pull V = g.ker by simp [g, Mor.ker_seq]]
  let p := Sb.quotOfLE (le_sup_left (a := V) (b := f.range))
  refine ⟨_, (g.quotKerIsoRange.hom_monic.seq g.range.incl_monic), ?_, Sb.quotOfLE_epic _⟩
  rw [ExactA.iff_range, g.quotKerIsoRange.hom_epic.range_seq, Sb.range_incl]
  change g.range = p.ker
  have h : V.proj.pull g.range = V.proj.pull p.ker := by
    rw [← Mor.ker_seq, Sb.proj_quotOfLE, Sb.ker_proj, Mor.range_seq, Mor.pull_push, Sb.ker_proj]
    exact sup_comm ..
  simpa only [V.proj_epic.push_pull] using congrArg V.proj.push h

theorem isTorsion_pull_quot (f : Mor X Y) (V : Sb Y) [IsTorsion V.quot] :
    IsTorsion (f.pull V).quot :=
  IsTorsion.of_monic (pull_exact f V).choose_spec.monic

theorem quot_pull_add (f : Mor X Y) (V : Sb Y) [IsTorsion V.quot] :
    ℓ V.quot = ℓ (f.pull V).quot + ℓ (V ⊔ f.range).quot :=
  ℓ.add (pull_exact f V).choose_spec

theorem quot_pull_le (f : Mor X Y) (V : Sb Y) [IsTorsion V.quot] :
    ℓ (f.pull V).quot ≤ ℓ V.quot :=
  ℓ.monic_le (pull_exact f V).choose_spec.monic

theorem quot_pull_epic {f : Mor X Y} (hf : f.Epic) (V : Sb Y) [IsTorsion V.quot] :
    ℓ (f.pull V).quot = ℓ V.quot := by
  rw [ℓ.quot_pull_add f V, hf.range, sup_top_eq, ℓ.quot_top, add_zero]

theorem quot_le_add (U V W : Sb X)
    [IsTorsion U.quot] [IsTorsion V.quot] [IsTorsion W.quot] (h : U ⊓ V ≤ W) :
    ℓ W.quot ≤ ℓ U.quot + ℓ V.quot := by
  have hsub : U.incl.pull V ≤ U.incl.pull W := by
    rw [← Mor.push_le_iff, Mor.push_pull, Sb.range_incl, inf_comm]
    exact h
  have := isTorsion_pull_quot U.incl V
  rw [ℓ.quot_pull_add U.incl W, Sb.range_incl, add_comm]
  exact add_le_add (ℓ.quot_le le_sup_right) ((ℓ.quot_le hsub).trans (ℓ.quot_pull_le ..))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
