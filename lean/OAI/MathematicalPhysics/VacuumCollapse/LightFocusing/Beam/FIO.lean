module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIODefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI

/-!
# Elementary operations on atlas operators

Parallels of the basic algebra for `StdOp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIO

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y] {r : Rad} {b : Budget} {m l : ℝ}
variable {I J : Type} [Fintype I] [Fintype J]
variable {T U : Hy (FOp 3 I J)}

theorem mono_order (h : FIO Y r b m (@T)) (hle : m ≤ l) : FIO Y r b l T := by
  induction h with
  | of_std h => exact .of_std (h.mono_order hle)
  | send i j h =>
    exact .send i j fun s => let ⟨_, ha, hs, e⟩ := h s; ⟨_, ha.mono_order hle, hs, e⟩
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

theorem cong_order (h : FIO Y r b m (@T)) (he : m = l) : FIO Y r b l T := he ▸ h

theorem mono_budget (h : FIO Y r b m (@T)) {b' : Budget} (hb : b ≤ b') :
    FIO Y r b' m T := by
  induction h with
  | of_std h => exact .of_std (h.mono_budget hb)
  | send i j h =>
    exact .send i j fun s =>
      let ⟨_, ha, hs, e⟩ := h s
      ⟨_, ha.mono_budget hb, hs, e.mono_budget hb⟩
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

theorem mono_rad (h : FIO Y r b m (@T)) {r' : Rad} (hr : r ≤ r') :
    FIO Y r' b m T := by
  induction h with
  | of_std h => exact .of_std h
  | send i j h =>
    have step (k : Disk Y) : orbit k r ⊆ orbit k r' := by
      rintro _ ⟨v, hv⟩
      exact ⟨v, Metric.ball_subset_ball
        (mul_le_mul_of_nonneg_right hr Pack.radius_pos.le) hv⟩
    exact .send i j fun s =>
      let ⟨_, ha, hs, e⟩ := h s
      ⟨_, ha, hs.mono (fun hs z hz => ⟨step _ (hs hz).1, step _ (hs hz).2⟩), e⟩
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

theorem of_smoothing (h : ∀ s, OrdOp b s T) : FIO Y r b m T :=
  .of_std (.of_smoothing h)

theorem zero : FIO Y r b m (0 : Hy (FOp 3 I J)) := .of_std .zero

theorem smul (h : FIO Y r b m (@T)) {z : Hy ℂ} (hz : ‖z‖ ≲[b] 1) :
    FIO Y r b m (z • T) := by
  induction h with
  | of_std h => exact .of_std (h.smul hz)
  | send i j h =>
    simp only [← LinearMap.comp_smul]
    exact .send i j fun s =>
      let ⟨a, ha, hs, e⟩ := h s
      ⟨_, ha.const_smul_of_bound hz,
        hs.mono (fun hs => (tsupport_smul_subset_right (fun _ => z) a).trans hs),
        by simpa only [map_smul, smul_sub] using e.smul hz⟩
  | add _ _ ih₁ ih₂ => simpa only [smul_add] using ih₁.add ih₂

theorem neg (h : FIO Y r b m T) : FIO Y r b m (-T) := by
  have e : (fun [UIdx] => (-1 : ℂ) • T) = fun [UIdx] => -T := by
    funext; exact neg_one_smul ℂ T
  rw [← e]; exact h.smul (.const _)

theorem sub (h : FIO Y r b m T) (g : FIO Y r b m U) : FIO Y r b m (T - U) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sub_trans {V : Hy (FOp 3 I J)} (h : FIO Y r b m (T - U)) (g : FIO Y r b m (U - V)) :
    FIO Y r b m (T - V) := by simpa using h.add g

theorem sub_symm (h : FIO Y r b m (T - U)) : FIO Y r b m (U - T) := by simpa using h.neg

theorem of_sub (h : FIO Y r b m U) (e : FIO Y r b m (T - U)) : FIO Y r b m T := by
  simpa using e.add h

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → FOp 3 I J)}
    (h : ∀ i ∈ s, FIO Y r b m (f i)) : FIO Y r b m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem congr_fits (h : FIO Y r b m T) (e : ∀ s, Ev (∀ x, Fits (vsob s) x → T x = U x)) :
    FIO Y r b m U :=
  h.of_sub (.sub_symm (.of_smoothing fun _ => .diff_fits e))

theorem congr (h : FIO Y r b m T) (e : Ev (T = U)) : FIO Y r b m U :=
  h.congr_fits fun _ => e.mono fun e x _ => by rw [e]

theorem id : FIO Y r b 0 (LinearMap.id : Hy (FOp 3 I I)) := .of_std .id

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIO
