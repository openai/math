module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Score

/-!
# Triangular targeting of optical measurements

At two mountings of the same marks, `Hb.TransitionAPI` identifies
bridge detunings (up to scaling at a repetition), red rates and,
on detuning-preserving variations, the remaining readings up to
knob adjustments.

This lets us pull target values back *before* invoking joint rank
of metric probes, by using a reference variation with given
detunings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {j : Job} {k k' : MarkKit} {g : Met} {z z' : Knob → ℝ}
    {p : Program} {U : Set (V 4)}

lemma diff_add (hl : k.Linear j U g z)
    {v w} (hv : Variation j U v) (hw : Variation j U w)
    (dz dw) :
    diff j k g z (v+w) (dz+dw) = diff j k g z v dz + diff j k g z w dw :=
  Prod.ext (funext fun i => hl.detune_add hv hw i.property)
    (Prod.ext (funext fun i => hl.eval_add hv hw dz dw i.property) (hl.red_add hv hw))

lemma diff_sub (hl : k.Linear j U g z)
    {v w} (hv : Variation j U v) (hw : Variation j U w)
    (dz dw) :
    diff j k g z (v-w) (dz-dw) = diff j k g z v dz - diff j k g z w dw := by
  rw [eq_sub_iff_add_eq, ← diff_add hl (hv.sub hw) hw, sub_add_cancel, sub_add_cancel]

variable [TransitionAPI]

lemma target_repeatP {n : ℕ} (hn : 0 < n)
    (hw : k.Works j 1) (hw' : k'.Works (j.repeatP n) 1)
    (hm : k.Mounted j U g z p) (hm' : k'.Mounted (j.repeatP n) U g z' p)
    (hg : MetricOn (1 + j.loss) (interior U) g)
    (hs : ∀ b, ∃ v dz, Variation j U v ∧ diff j k g z v dz = b)
    (b') :
    ∃ b, ∀ {v dz}, Variation j U v → Allowed j dz →
      diff j k g z v dz = b →
      ∃ dz', Allowed (j.repeatP n) dz' ∧ diff (j.repeatP n) k' g z' v dz' = b' := by
  have hu : k.Submersive j U g := by
    intro a
    obtain ⟨v,dz,hv,h⟩ := hs (fun i => a i, 0, 0)
    exact ⟨v, hv, fun i hi => congrFun (congrArg Prod.fst h) ⟨i,hi⟩⟩
  let d : j.c.nodes → ℝ := fun i => b'.1 i / n^2
  obtain ⟨w,dw,hwa,hwd⟩ := hs (d,0,0)
  let d₀ := diff j k g z w 0
  let d₀' := diff (j.repeatP n) k' g z' w 0
  have hwd' : d₀.1 = d := congrArg Prod.fst hwd
  let r : j.rows → ℝ := b'.2.1 - d₀'.2.1
  refine ⟨(d, d₀.2.1 + r, b'.2.2), ?_⟩
  intro v dz hv ha hy
  have hl := TransitionAPI.linear ⟨hw,hm.accepts,hg⟩
  have hs := diff_sub hl hv hwa dz 0
  rw [hy, sub_zero] at hs

  have hd : (diff j k g z (v-w) dz).1 = 0 := by
    rw [hs]
    exact sub_eq_zero.mpr hwd'.symm
  have he : (diff j k g z (v-w) dz).2.1 = b'.2.1 - d₀'.2.1 := by
    rw [hs]
    exact add_sub_cancel_left _ _
  have ht := TransitionAPI.repeatP hn hw hw' hm hm' hg
  obtain ⟨dz',ha',hr⟩ := ht.eval hu (hv.sub hwa) (fun i hi => congrFun hd ⟨i,hi⟩) dz
  refine ⟨dz', fun i hi => (ha' i (hi ∘ And.left)).symm.trans (ha i hi), ?_⟩
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
  · have hm : k.dDetune j g v i = b'.1 i / n^2 := congrFun (congrArg Prod.fst hy) i
    refine (ht.detune hv i.property).trans ?_
    rw [hm, mul_div_cancel₀ _ (by positivity)]
  · have hl' := TransitionAPI.linear ⟨hw',hm'.accepts,hg⟩
    have he' : (diff (j.repeatP n) k' g z' (v-w) dz').2.1 = b'.2.1 - d₀'.2.1 :=
      (funext (fun i => hr _ i.property)).trans he
    have hu := diff_sub hl' (hv.repeatP n) (hwa.repeatP n) dz' 0
    rw [sub_zero] at hu
    rw [hu] at he'
    exact sub_left_inj.mp he'
  · exact (ht.red hv).trans (congrArg (fun b => b.2.2) hy)

lemma target
    (hw : k.Works j 1) (hw' : k'.Works j 1)
    (hm : k.Mounted j U g z p) (hm' : k'.Mounted j U g z' p)
    (hg : MetricOn (1 + j.loss) (interior U) g)
    (hs : ∀ b, ∃ v dz, Variation j U v ∧ diff j k g z v dz = b)
    (b') :
    ∃ b, ∀ {v dz}, Variation j U v → Allowed j dz →
      diff j k g z v dz = b →
      ∃ dz', Allowed j dz' ∧ diff j k' g z' v dz' = b' := by
  have h := target_repeatP (k' := k') (z' := z') Nat.zero_lt_one hw (by
    rw [Job.repeatP_one]; exact hw') hm (by rw [Job.repeatP_one]; exact hm') hg hs
  rw [Job.repeatP_one] at h
  exact h b'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
