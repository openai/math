module

public import OAI.NumberTheory.BSD.Cat.DiagOps
public import OAI.NumberTheory.ShaFiniteness.Direct.Ortho
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C05.Flags.Basic
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Sub

/-!
# Block decompositions and signs from diagonal decompositions

A family of orthogonal idempotents determines blocks in the lattice of cuts.
We use the existing `OAI.NumberTheory.ShaFiniteness.Ortho` API to make this precise and prove some additional
properties, including functoriality of grading. For use in the separation and
matched pair recording arguments, we also construct the group of signs in
the rational case (essentially, the projections are recovered from signs via
division by two).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Diag

variable {C : Stage} {X Y : C.Obj} {ι : Type*} {p : ι → X.End} (hp : Diag p)

include hp in
lemma ortho : ShaFiniteness.Ortho p := by
  exact ⟨hp.idem, fun h => hp.orth h⟩

section Blocks
variable [C.Full] [Fintype ι]

/-- The blocks of an orthogonal idempotent decomposition. -/
def blocks : ShaFiniteness.Blocks X.Cut ι :=
  hp.ortho.blocks hp.sum_univ

lemma blocks_block (i : ι) :
    hp.blocks.block i = (p i).range := rfl

lemma blocks_mask (s : Set ι) :
    hp.blocks.mask s = (hp.mask s).range := by
  classical
  rw [← s.coe_toFinset, blocks, Ortho.blocks_mask, mask_coe]

lemma blocks_split (U) :
    hp.blocks.Split U ↔ ∀ i, (p i).Stable U :=
  hp.ortho.blocks_split hp.sum_univ _

lemma blocks_coarsen {κ : Type*} [Fintype κ] (f : ι → κ) :
    hp.blocks.coarsen f = (hp.coarsen f).blocks :=
  Blocks.ext (funext fun _ => hp.blocks_mask _)


lemma block_inf (i : ι) {U} (h : hp.blocks.Split U) :
    hp.blocks.block i ⊓ U = (p i).map U :=
  hp.ortho.blocks_inf hp.sum_univ ((hp.blocks_split U).mp h i)

lemma iSup_proj_map {U} (h : hp.blocks.Split U) :
    (⨆ i, (p i).map U) = U :=
  Ortho.iSup_map hp.sum_univ ((hp.blocks_split U).mp h)

lemma cut_blocks_flag (w : ι → ℝ) (t : ℝ) :
    cut (hp.blocks.flag w) t = (hp.mask {i | t ≤ w i}).range := by
  rw [Blocks.cut_flag, blocks_mask]

variable [LinearOrder ι]

lemma stable_grade (i : ι) (U) :
    (p i).Stable (hp.blocks.grade U) :=
  (hp.blocks_split _).mp (hp.blocks.split_grade _) i

lemma proj_map_grade (i : ι) (U) :
    (p i).map (hp.blocks.grade U) =
      (p i).map (U ⊓ hp.blocks.mask (Set.Iic i)) := by
  have hsup :
      hp.blocks.mask (Set.Iio i) ⊔ (hp.blocks.block i ⊓ hp.blocks.grade U) =
      hp.blocks.mask (Set.Iio i) ⊔ (U ⊓ hp.blocks.mask (Set.Iic i)) := by
    rw [Blocks.block_inf_grade, Blocks.mask_Iic,
      sup_comm (hp.blocks.block i),
      ← sup_inf_assoc_of_le (hp.blocks.block i) le_sup_left,
      ← sup_inf_assoc_of_le U le_sup_left, inf_comm]
  have hmask : (p i).map (hp.blocks.mask (Set.Iio i)) = ⊥ := by
    rw [← hp.block_inf _ (hp.blocks.split_mask _), Blocks.block_inf_mask]
    simp

  have h := congrArg (p i).map hsup
  rwa [hp.block_inf _ (hp.blocks.split_grade U),
    Hom.map_sup, Hom.map_sup, hmask, bot_sup_eq, bot_sup_eq,
    ← Hom.mul_map, hp.idem] at h

lemma grade_eq_iSup (U) :
    hp.blocks.grade U = ⨆ i, (p i).map (U ⊓ hp.blocks.mask (Set.Iic i)) := by
  simp_rw [← hp.proj_map_grade]
  exact (hp.iSup_proj_map (hp.blocks.split_grade U)).symm

lemma map_grade_le {q : ι → Y.End} (hq : Diag q) {f : X ⟶ₒ Y}
    (hf : ∀ i, (q i).comp f = f.comp (p i)) {U V} (hu : f.map U ≤ V) :
    f.map (hp.blocks.grade U) ≤ hq.blocks.grade V := by
  have hmask (s) : f.map (hp.blocks.mask s) ≤ hq.blocks.mask s := by
    simp only [Blocks.mask, Hom.map_iSup, blocks_block]
    refine iSup_mono fun i => iSup_mono fun _ => ?_
    rw [← Hom.map_top, ← Hom.comp_map, ← hf, Hom.comp_map]
    exact Hom.map_le_range ..
  rw [grade_eq_iSup, Hom.map_iSup, grade_eq_iSup]
  refine iSup_mono fun i => ?_
  rw [← Hom.comp_map, ← hf, Hom.comp_map]
  exact (q i).map_mono (le_inf ((f.map_mono inf_le_left).trans hu)
    ((f.map_mono inf_le_right).trans (hmask _)))

lemma stable_blocks_grade {f : X.End} (hf : ∀ i, Commute (p i) f)
    {U} (h : f.Stable U) :
    f.Stable (hp.blocks.grade U) :=
  hp.map_grade_le hp (fun i => hf i) h

end Blocks


section Signs
open scoped symmDiff

/-- Encode a set as ±1 (negative inside). -/
def tone (s : Set ι) (i : ι) : ℤˣ := by
  classical
  exact if i ∈ s then -1 else 1

lemma tone_of_mem {s : Set ι} {i} (h : i ∈ s) : tone s i = -1 :=
  ite_eq_left h

lemma tone_of_notMem {s : Set ι} {i} (h : i ∉ s) : tone s i = 1 :=
  ite_eq_right h

lemma tone_xor (s t : Set ι) : tone (s ∆ t) = tone s * tone t := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [tone, Set.mem_symmDiff, hs, ht]

lemma tone_minus (w : ι → ℤˣ) : tone {i | w i = -1} = w := by
  funext i
  rcases Int.units_eq_one_or (w i) with h | h
  · rw [tone_of_notMem, h]
    simp only [Set.mem_ofPred_eq, h]
    decide
  · rw [tone_of_mem, h]
    exact h

section
variable [Finite ι]

lemma sign_bijective (w : ι → ℤˣ) :
    Function.Bijective (hp.sign w) := by
  have h : Function.Involutive (hp.sign w) := DFunLike.congr_fun (hp.sign_invol w)
  exact h.bijective

lemma sign_tone (s : Set ι) :
    hp.sign (tone s) = hp.mask sᶜ - hp.mask s := by
  classical
  apply hp.ext_right
  intro i
  rw [sign_mul, sub_mul, mask_mul, mask_mul]
  by_cases h : i ∈ s <;> simp [tone, h]

end


variable [C.Rational]

private lemma of_add_self_mem {U : X.Cut} {x : X} (h : x + x ∈ U) : x ∈ U := by
  let y : U.sub := ⟨_, h⟩
  have he : U.incl (C.rat.map _ (1 / 2) y) = x := by
    rw [C.rat.comm_apply]
    change C.rat.map _ _ (x + x) = _
    rw [map_add, ← Hom.add_apply, ← map_add, add_halves, map_one]
    rfl
  rw [← he]
  exact U.incl_mem _

variable [C.Full] [Fintype ι]

lemma inf_sign_map (s : Set ι) (U) :
    U ⊓ (hp.sign (tone s)).map U =
      (hp.blocks.mask s ⊓ U) ⊔ (hp.blocks.mask sᶜ ⊓ U) := by
  rw [blocks_mask, blocks_mask]
  apply le_antisymm
  · intro x hx
    obtain ⟨hx, hx'⟩ := Cut.mem_inf.mp hx
    obtain ⟨y, hy, he⟩ := Hom.mem_map.mp hx'
    have hx' : hp.sign (tone s) x ∈ U := by
      rw [← he, ← Hom.mul_apply, sign_invol]
      exact hy
    have hu : hp.mask s x ∈ U := by
      apply of_add_self_mem
      rw [sign_tone, mask_compl, Hom.sub_apply, Hom.sub_apply, Hom.one_apply,
        sub_sub] at hx'
      simpa only [sub_sub_cancel] using U.sub_mem hx hx'
    refine Cut.mem_sup.mpr ⟨_, ⟨(hp.mask s).range_mem x, hu⟩,
      _, ⟨(hp.mask sᶜ).range_mem x, ?_⟩, ?_⟩
    · rw [mask_compl, Hom.sub_apply, Hom.one_apply]
      exact U.sub_mem hx hu
    · rw [mask_compl, Hom.sub_apply, Hom.one_apply]
      abel
  · refine sup_le (le_inf inf_le_right ?_) (le_inf inf_le_right ?_)
    · intro x hx
      refine Hom.mem_map.mpr ⟨-x, U.neg_mem hx.2, ?_⟩
      obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx.1
      rw [map_neg, ← Hom.mul_apply, sign_tone, sub_mul, mask_idem, ← mask_inter,
        Set.compl_inter_self, mask_empty, zero_sub, Hom.neg_apply, neg_neg]
    · intro x hx
      refine Hom.mem_map.mpr ⟨x, hx.2, ?_⟩
      obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx.1
      rw [← Hom.mul_apply, sign_tone, sub_mul, mask_idem, ← mask_inter,
        Set.inter_compl_self, mask_empty, sub_zero]

/-- Sector signs on a diagonal decomposition. The meet with a sign translate
splits over the positive and negative parts. -/
def signs : hp.blocks.Signs where
  act s := (hp.sign (tone s)).rIso (hp.sign_bijective _)
  act_xor s t := RIso.ext fun U => by
    rw [RIso.mul_apply, Hom.rIso_apply, Hom.rIso_apply, Hom.rIso_apply, tone_xor,
      ← sign_mul_sign, Hom.mul_map]
  meet_act := hp.inf_sign_map

lemma signs_act (s : Set ι) (U) :
    hp.signs.act s U = (hp.sign (tone s)).map U := rfl

lemma signs_act_minus (w : ι → ℤˣ) (U) :
    hp.signs.act {i | w i = -1} U = (hp.sign w).map U := by
  rw [signs_act, tone_minus]

end Signs
end OAI.NumberTheory.BSD.Diag
