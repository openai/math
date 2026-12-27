module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps

/-!
# Making a flat maximum; smooth overlaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real Filter
open scoped ContDiff Topology

/-- Unimodal with maxima separated by more than r. -/
def Crest (w : Window) (r : ℝ) : Prop :=
  Pitch w ∧ ∃ a b, r < b-a ∧ (∀ t, w t ≤ w a) ∧ (∀ t, w t ≤ w b)

namespace Crest

variable {w v : Window} {r : ℝ}

lemma mono (c : Crest w r) {r'} (le : r' ≤ r) : Crest w r' :=
  let ⟨h,a,b,l,p⟩ := c; ⟨h,a,b,le.trans_lt l,p⟩

lemma trim (c : Crest w r) {a d} (t : Trim w v a d) : Crest v r :=
  let ⟨h,x,y,l,hx,hy⟩ := c
  ⟨t.pitch h,x,y,l,fun z => t.mono (hx z),fun z => t.mono (hy z)⟩

lemma overlap (c : Crest w r) {s : ℝ} (pos : 0 ≤ s) (le : s ≤ r) :
    ∃ v : Window, ∀ t, v t = min (w t) (w (t-s)) := by
  obtain ⟨h,a,b,l,ha,hb⟩ := c
  refine ⟨{
    toFun t := min (w t) (w (t-s))
    nonneg' := fun _ => le_min (w.nonneg _) (w.nonneg _)
    smooth' := ?_
    compact' := ?_
  },fun _ => rfl⟩
  · refine contDiff_iff_contDiffAt.mpr fun t => ?_
    rcases lt_or_ge t b with lt|ge
    · refine (w.shift s).smooth.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [ge_mem_nhds lt] with x hx
      exact min_eq_right ((le_min le_rfl (hb _)).trans (h (sub_le_self x pos) hx))
    · refine w.smooth.contDiffAt.congr_of_eventuallyEq ?_
      have : a+s < t := by linarith
      filter_upwards [le_mem_nhds this] with x hx
      exact min_eq_left ((le_min (ha _) le_rfl).trans
        (h (le_sub_iff_add_le.mpr hx) (sub_le_self x pos)))
  · refine HasCompactSupport.of_support_subset_isCompact w.compact ?_
    intro t m
    refine subset_closure (show w t ≠ 0 from fun e => m ?_)
    simp only [e,min_eq_left (w.nonneg _)]

open Bevel

/-- Flatten by a smooth nondecreasing cap. -/
lemma cap (h : Pitch w) {d : ℝ} (p : 0 < d) :
    ∃ v r, 0 < r ∧ Crest v r ∧ v ≤ w ∧ ∀ t, w t - v t ≤ 3*d := by
  obtain ⟨a,top⟩ := w.continuous.exists_forall_ge_of_hasCompactSupport w.compact
  let M := w a
  let f (x : ℝ) := cut d (M - 2*d - cut d (M-d-x))
  have m : Monotone f :=
    fun _ _ le => Bevel.mono p (sub_le_sub le_rfl (Bevel.mono p (sub_le_sub le_rfl le)))
  have small {x} (pos : 0 ≤ x) : f x ≤ x := by
    rcases le_or_gt (f x) 0 with n|n
    · exact n.trans pos
    exact (Bevel.le p n).trans (by linarith only [lower p (M-d-x)])
  have z : f 0 = 0 := (small le_rfl).antisymm (Bevel.nonneg p _)
  let v : Window := {
    toFun := f ∘ w
    nonneg' := fun _ => Bevel.nonneg p _
    smooth' := (smooth d).comp (contDiff_const.sub ((smooth d).comp (contDiff_const.sub w.smooth)))
    compact' := w.compact.comp_left z
  }
  have flat (x) (hx : M-d ≤ w x) : v x = cut d (M - 2*d) := by
    change f (w x) = _
    rw [show f (w x) = cut d _ from rfl,Bevel.zero p (sub_nonpos.mpr hx),sub_zero]
  have q : M-d < w a := sub_lt_self _ p
  have : ∀ᶠ x in 𝓝[>] a, M-d ≤ w x :=
    (w.continuous.continuousWithinAt).eventually (le_mem_nhds q)
  obtain ⟨b,hb,ab⟩ := (this.and eventually_mem_nhdsWithin).exists
  have peak t : v t ≤ v a := m (top t)
  have l := sub_pos.mpr (show a < b from ab)
  refine ⟨v,(b-a)/2,half_pos l,⟨h.of_mono (fun _ _ l => m l),a,b,
    half_lt_self l, peak,fun t => (peak t).trans ((flat a q.le).trans (flat b hb).symm).le⟩,
    fun t => small (w.nonneg t),?_⟩
  intro t
  have : cut d (M-d-w t) ≤ M - w t := by
    rcases le_or_gt (cut d (M-d-w t)) 0 with h|h
    · exact h.trans (sub_nonneg.mpr (top t))
    exact (Bevel.le p h).trans (by linarith only [p])
  have lo : M - 2*d - cut d (M-d-w t) - d ≤ v t := lower p _
  linarith only [this,lo]

end Crest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
