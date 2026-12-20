module
public import OAI.NumberTheory.HeckeWeil.EN.AugGrading
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws

/-!
# Arithmetic geometry on emitters

Much automatic by restriction from states. For augmented
submodularity, grade in difference coordinates: get sorting, and
doubled emitter references are unchanged by the coordinate change,
so `aug_grade` suffices.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A : Reg s}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

variable [EmAPI]

lemma val_pair [ProjLaw G] (x y : Em G A) : pair x.val y.val = pair x y := by
  simp [pair]

lemma em_solar (v : ι) : AxialSolar (S.emR (A := A) v) where
  size := (S.solar v).size_em
  dist_le := (S.solar v).dist_em
  shift := (S.solar v).em_shift

lemma val_charge (v) (x : Em S.G A) (z : Em (S.L v) A) :
    charge (S.emR v) x z = charge (S.R v) x.val z.val := by
  refine tendsto_nhds_unique_of_eventuallyEq ((em_solar S v).tendsto_pair ..)
    (((good S A).solar v).tendsto_pair ..) ?_
  filter_upwards with t
  rw [← val_pair, ← Em.val_dil]
  rfl

lemma val_aug (V : Finset ι) (p : ∀ v, Em (S.L v) A) (f x : Em S.G A) :
    aug ν S.emR S.emH V p f x = aug ν S.R S.h V (fun v => (p v).val) f.val x.val := by
  simp only [aug, reward, val_charge, val_pair, Sys.emH]

omit [EmAPI] in
lemma fix_diff (x : Em G A) :
    (Gate.difference (Value.id A)).act (x.val ⊗ₑ x.val) = x.val ⊗ₑ x.val := by
  have e : Gate.difference (Value.id A) =
      (Gate.shear (-(Value.id A))).trans (Gate.swap _ _) := by
    apply Gate.ext; intros; simp
  rw [e, Gate.act_trans, (member_self x.mem).neg, Gate.act_swap]

lemma arithmetic (A : Reg s) : Arithmetic ν (S.emR (A := A)) S.emH where
  weights := (good S A).weights
  solar := em_solar S
  nonneg _ := (good S A).nonneg _
  anchor t := by rw [Sys.emH, Em.val_anchor, (good S A).anchor]
  homog _ ht x := by rw [Sys.emH, Em.val_dil, (good S A).homog ht]
  lsc := (good S A).lsc.comp Em.isometry_val.continuous
  aug_convex V p x y t := by
    simp only [val_aug, Em.isometry_val.map_chord, Em.val_zero]
    exact (good S A).aug_convex ..
  mono v := (S.solar v).em_mono
  aug_submod V p x y := by
    simp only [val_aug, Em.val_zero]
    let g := Gate.difference (Value.id A)
    have k := aug_grade S V (fun v => (p v).val) (fun v => (p v).val) 0 0
      (g.act (x.val ⊗ₑ y.val))
    rw [grade_sort] at k
    apply k.trans_eq
    rw [← S.aug_tensor, ← S.aug_act (A := A ×ₑ A) V g _ _ (x.val ⊗ₑ y.val)]
    simp [g, fix_diff]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
