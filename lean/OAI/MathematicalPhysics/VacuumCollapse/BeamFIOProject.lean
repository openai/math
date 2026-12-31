module

public import OAI.MathematicalPhysics.VacuumCollapse.BeamFIOAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferMask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra

/-!
# Packing projection and homogeneous symbols
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace LightFocusing.Beam
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Stat.Rf

variable {Y : Mfd 3} [Pack Y] {b : Budget}
variable {I J : Type} [Fintype I] [Fintype J]
variable {F : PBun Y I} {G : PBun Y J} {a : Hy (MSym 3 I J)}

section
variable {r s : ℝ}

theorem high_jumpP (hr : r ≤ 1) {i j : Disk Y} {z : Hy (PS 3)}
    (hz : 1 ≺[b] brk z.2) (ho : Ev (Overlap i j r z.1)) :
    1 ≺[b] brk (jumpP i j z).2 := by
  intro h
  apply hz
  refine Budget.Bound.trans (.of_le (.of_forall (brk_nonneg _)) ?_)
    ((Budget.Bound.const 1.01).mul_left h)
  exact ho.mono fun ho => by
    have h' : Overlap j i r (jumpP i j z).1 := ho.rev
    simpa only [jumpP_inv] using h'.jumpP_brk_le hr

theorem SyncedHigh.mono (h : SyncedHigh r b F G a) (le : s ≤ r) :
    SyncedHigh s b F G a :=
  fun i j z hz ho => h i j z hz (ho.mono fun ho => ho.mono le)

theorem SyncedHigh.of_homCut (h : Ev (Synced r F G a)) (hr : r ≤ 1) :
    SyncedHigh r b F G (homCut a) := by
  intro i j z hz ho
  filter_upwards [h, ho, ne_zero_of_high hz, homCut_high a hz,
    homCut_high a (high_jumpP hr hz ho)] with _ h ho hn e e'
  rw [e, e']
  exact h ho hn

end

lemma pmask_pcut_wide (Y : Mfd 3) [Pack Y] : PMask Rad.wide (pcut Y) :=
  (pmask_pcut Y).mono Rad.core_lt_wide.le

variable [FIO.API]

theorem FIO.proj (F : PBun Y I) :
    FIO Y .core b 0 F.proj :=
  .glue F (pmask_pcut Y) (pmask_pcut Y)

variable {r : Rad} {m : ℝ} {T : Hy (FOp 3 I J)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead.comm_proj_radius (h : FTop Y r b m T a) (hr : Rad.core ≤ r)
    (ha : SyncedHigh Rad.core b F G a) :
    FIO Y r b (m - 1) ((T ∘ₗ F.proj) - (G.proj ∘ₗ T)) :=
  h.comm_glue_radius hr ha (pmask_pcut Y) (pmask_pcut Y)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead.comm_proj (h : FTop Y .core b m T a)
    (ha : SyncedHigh Rad.core b F G a) :
    FIO Y .core b (m - 1) ((T ∘ₗ F.proj) - (G.proj ∘ₗ T)) :=
  h.comm_proj_radius le_rfl ha

/-! ## Composing estimates tested between packed states -/

namespace FIO

variable {K : Type} [Fintype K] {H : PBun Y K} {S : Hy (FOp 3 J K)} {l : ℝ}

/-- If the left factor commutes with projection to leading order,
a gain in the right factor between projections is inherited by the product.
This lemma and its right-handed variant allow comparisons of products to
*two* orders: use them on `S(T − T') + (S − S')T'` if the differences
are lower order, doubly so between projections. -/
theorem proj_gain_left
    (hS : FIO Y .core b l S) (hT : FIO Y .core b m T)
    (hc : FIO Y .core b (l - 1) ((S ∘ₗ G.proj) - (H.proj ∘ₗ S)))
    (hg : FIO Y .core b (m - 1) (G.proj ∘ₗ T ∘ₗ F.proj)) :
    FIO Y .core b (l + m - 1) (H.proj ∘ₗ S ∘ₗ T ∘ₗ F.proj) := by
  apply of_sub ((hS.comp hg).cong_order (by abel))
  have h := hc.sub_symm.comp (hT.comp (.proj F))
  simp only [LinearMap.sub_comp, LinearMap.comp_assoc] at h
  exact h.cong_order (by abel)

theorem proj_gain_right
    (hS : FIO Y .core b l S) (hT : FIO Y .core b m T)
    (hc : FIO Y .core b (m - 1) ((T ∘ₗ F.proj) - (G.proj ∘ₗ T)))
    (hg : FIO Y .core b (l - 1) (H.proj ∘ₗ S ∘ₗ G.proj)) :
    FIO Y .core b (l + m - 1) (H.proj ∘ₗ S ∘ₗ T ∘ₗ F.proj) := by
  have h₁ := hg.comp hT
  simp only [LinearMap.comp_assoc] at h₁
  apply of_sub (h₁.cong_order (by abel))
  have h₂ := (proj H).comp (hS.comp hc)
  simp only [LinearMap.comp_sub] at h₂
  exact h₂.cong_order (by abel)

end FIO
end LightFocusing.Beam

end
end

end OAI.MathematicalPhysics.VacuumCollapse
