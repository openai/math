module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Flow

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {d : ℕˢ}

theorem Fork.drift (a : d ≤ full)
    (f : Fork d → topS.R) (lf : Legal f) {b s : topS.R} (hs : 0 ≤ s)
    (base : ∀ u, u.k = d → f u ≤ b)
    (step : ∀ u, u.k < d → f u ≤ max (f u.left) (f u.right) + s)
    (u : Fork d) : f u ≤ b + topS.res d * s := by
  let w (u : Fork d) := topS.res u.k
  have lw : Legal w :=
    Scale.legal_res_of_mod (by legal) (fun u => cube_mod ((Fork.le u).trans a))
  have low : 0 ≤ w u := by unfold w; rtrop [cube_mod (u.le.trans a)]
  apply le_trans (le_add_of_nonneg_right (mul_nonneg low hs))
  refine bound a (fun v => f v + w v * s) (by legal) ?_ ?_ u
  · intro v e; unfold w; rw [e]; gcongr; exact base v e
  · intro v e
    have next (t : Fork d) (h : t.k = v.k+1) : w t = w v + 1 := by
      unfold w
      rw [h, hnatCast_add, hnatCast_one, Scale.res_add (cube_mod (v.le.trans a)) topS.mod_one,
        Scale.res_one]
    rw [next v.left (v.coords e).1,next v.right (v.coords e).2.1]
    cash [step v e]

theorem Fork.drift_tiny (a : d ≤ full) (g : Scale)
    (m : g.Mod d)
    (f : Fork d → topS.R) (lf : Legal f)
    (base : ∀ u, u.k = d → (f u).val ≤ₐ[g.v] 0)
    (step : ∀ u, u.k < d → (f u).val ≤ₐ[g.v] (max (f u.left) (f u.right)).val)
    (u : Fork d) (_hg : g ≤ topS := by trop) :
    (f u).val ≤ₐ[g.v] 0 := by
  have := forks_test a
  let e (v : Fork d) := max 0 (if v.k = d then f v else f v - max (f v.left) (f v.right))
  have le : Legal e := by unfold e; legal
  obtain ⟨r,h⟩ := le.exists_max
  change Fork d at r
  have t : g.Tiny (e r).val := by
    unfold e; split
    · rtrop [base r ‹_›]
    · rtrop [step r (lt_of_le_of_ne r.le ‹_›)]
  have b : f u ≤ e r + topS.res d * e r := by
    refine Fork.drift a f lf (le_max_left ..) (fun v ev => le_trans (b:=e v) ?_ (h v))
      (fun v ev => ?_) u
    · simp [e,ev]
    · rw [← sub_le_iff_le_add']
      refine le_trans (b:=e v) ?_ (h v)
      rw [show e v = max 0 (f v - max (f v.left) (f v.right)) from by simp [e,ev.ne]]
      exact le_max_right ..
  rtrop
