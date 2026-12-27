module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.ActAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Uniform

/-!
# Depth loss of label actions

A finite loss for any label, as needed when passing to formal depth
limits. For the specific labels where we need estimates uniform over
combinatorics we already used the more quantitative budget.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw
open P2 Rx P4 Subobject

variable {C : Context} {v : Place ℚ} {a : Wheel C (.laur v)} {F : Glass}

lemma Zipper.guard (z : Zipper F a) :
    ∃ g, Guards (ofSeam (z.left.val.spoke z.i).profile)
      (ofSeam (z.right.val.spoke z.i).profile) (Pole.uniform g) := by
  obtain ⟨L,hl,hr⟩ := ((ofSeam (z.left.val.spoke z.i).profile).eventually_atLevel.and
    (ofSeam (z.right.val.spoke z.i).profile).eventually_atLevel).exists
  refine ⟨_,(finiteCosts_gap one_pos (Spoke.profile_nonneg _)
    (Spoke.profile_nonneg _) (Spoke.compact _) (Spoke.compact _) ?_).guards_uniform hl hr⟩
  intro x y hx hy e
  rw [(z.left.valid.spoke _).apply] at hx
  rw [(z.right.valid.spoke _).apply] at hy
  change 0 < z.left.val.wind z.i _ _ at hx
  change 0 < z.right.val.wind z.i _ _ at hy
  rw [z.piece_wind,wind,e] at hx
  rw [z.piece_wind,wind] at hy
  by_cases h : F.quotient y.g ∈ z.swatch
  · simp [h] at hy
  · simp [h] at hx

namespace Sheet

variable (D : Sheet C) {M N : FAb} {f : Paint → (M ⟶ N)}

lemma says_act {n : Node} (b : Wheel C n) (hf : n.Label b.val.face f) :
    Says D b f (D.act b f) := by
  rw [act_eq]
  exact D.says_words b hf

lemma depth_gaze (a : Wheel C (.laur v)) (M : FAb) (U : Zones v) (d) :
    MapsTo (D.gaze a M U) (D.depth a M d) (D.depth a M d) :=
  mapsTo_iff_le_pull.mpr (((D.eye a.val M v U).allows_iff_depth d d).mp
    ((D.eye_fits a.val M v U).refl d))

lemma depth_act_pure (ha : Pure F a.val)
    (hf : (Node.laur v).Label a.val.face f)
    (h : F.Seen (.laur v) a.val.face f) (d) :
    MapsTo (D.act a f) (D.depth a M d) (D.depth a N d) := by
  classical
  obtain ⟨r,hr⟩ := ha.exists_cells h (.laur v)
  rw [(D.says_act a hf).unique (Spells.of_laur_cells r hr).says]
  induction Finset.univ (α := F.Cell v) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _ _
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact ((mapsTo_iff_le_pull.mpr (D.depth_coeff a (r c) d)).comp
      (D.depth_gaze a _ _ d)).add ih

def Decays (a : Wheel C (.laur v)) (f : Paint → (M ⟶ N)) : Prop :=
  ∃ r : ℝ, ∀ d, MapsTo (D.act a f) (D.depth a M d) (D.depth a N (d-r))

private lemma decay_zip (z : Zipper F a) (hf : (Node.laur v).Label a.val.face f)
    (hl : D.Decays z.left f) (hr : D.Decays z.right f) :
    D.Decays a f := by
  obtain ⟨g,hg⟩ := z.guard
  obtain ⟨s,hs⟩ := hl
  obtain ⟨t,ht⟩ := hr
  refine ⟨max s t + g v,fun d => ?_⟩
  rw [← sub_sub]
  apply MapsTo.mono_right _ (z.burst.depth_move D N hg (d - max s t))
  rw [MapsTo.inf_right_iff,← MapsTo.comp_pull,← MapsTo.comp_pull,
    act_move _ _ _ hf,act_move _ _ _ hf]
  exact ⟨(mapsTo_iff_le_pull.mpr (depth_same _ z.le_left rfl _ le_rfl)).comp
    ((hs d).mono_right (D.depth_antitone _ _ (sub_le_sub_left (le_max_left ..) _))),
    (mapsTo_iff_le_pull.mpr (depth_same _ z.le_right rfl _ le_rfl)).comp
    ((ht d).mono_right (D.depth_antitone _ _ (sub_le_sub_left (le_max_right ..) _)))⟩

lemma decays (a : Wheel C (.laur v)) (hf : (Node.laur v).Label a.val.face f) :
    D.Decays a f := by
  obtain ⟨_,s,h⟩ := hf.seen
  revert a
  refine zip_induction s ?_ ?_
  · intro a hp hf h
    exact ⟨0,fun d => by rw [sub_zero]; exact D.depth_act_pure hp hf h d⟩
  · intro a z hl hr hf h
    exact D.decay_zip z hf (hl hf h) (hr hf h)

lemma depth_act (a : Wheel C (.laur v)) (hf : (Node.laur v).Label a.val.face f) :
    ∃ r : ℝ, ∀ d, D.depth a M d ≤ (D.depth a N (d-r)).pull (D.act a f) := by
  obtain ⟨r,h⟩ := D.decays a hf
  exact ⟨r,fun d => mapsTo_iff_le_pull.mp (h d)⟩

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
