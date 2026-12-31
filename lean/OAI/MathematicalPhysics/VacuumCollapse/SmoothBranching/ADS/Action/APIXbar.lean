module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGraph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathAtomic

/-!
# Conjugation on path norms

For a real wave operator, conjugation (including sign/component
exchange) is isometric on X; likewise on the graph and dual norms.
We apply this with the evolution operator of reversal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

open Ultra Micro RM Front

section

variable {I : Type} [Swap I] {x : CField I}

theorem wn (hx : Fits 1 x) : wnorm 1 (cbar x) = wnorm 1 x := by
  have h {y : CField I} (hy : Fits 1 y) : wnorm 1 (cbar y) ≤ wnorm 1 y := by
    exact (hy.self.cbar .one).wnorm_le
  exact (h hx).antisymm (by simpa only [cbar_cbar] using h (hx.cbar .one))

variable [Period]

variable [BaseAPI] {D : COp I I} (R : ℝ)
  (m : MMaps (full 1) 1 D) (h : cbarMat D = D)
include m h

public theorem Xgraph_cbar_of_real (hx : Fits (full 1) x) :
    Xgraph D R (cbar x) = Xgraph D R x := by
  have e := cbarMat_ap_cbar (.of_mmaps m hx)
  rw [h] at e
  rw [Xgraph, Xgraph, wn (hx.wmono (full.one_le zero_le_one)), e, wn (m.ap hx)]

public theorem Xr_cbar_of_real (hx : Fits (full 1) x) : Xr D R (cbar x) = Xr D R x := by
  have le {y : CField I} (hy : Fits (full 1) y) : Xr D R (cbar y) ≤ Xr D R y := by
    refine Xr_elim_one D R (fun x => Xr D R (cbar x)) ?_ ?_ hy
    · intro _ _ hu hv
      rw [map_add]
      exact Xr_add_le D R (hu.cbar (.full _)) (hv.cbar (.full _))
    · intro _ hu
      refine (Xr_le_atom D R (hu.cbar (.full _))).trans ?_
      rw [Xatom, Xatom, wn (hu.wmono (full.one_le zero_le_one)), Xgraph_cbar_of_real R m h hu]
  exact (le hx).antisymm (by simpa only [cbar_cbar] using le (hx.cbar (.full _)))

open scoped ComplexConjugate

public theorem XdualR_cbar_of_real (hx : Fits 1 x) : XdualR D R (cbar x) = XdualR D R x := by
  have le {y : CField I} (hy : Fits 1 y) : XdualR D R (cbar y) ≤ XdualR D R y := by
    refine XdualR_le D R (XdualR_nonneg ..) fun z hz => ?_
    have e : pair (cbar z) (cbar (cbar y)) = conj (pair z (cbar y)) := by
      have k := hy.cbar .one
      rw [cbar] at k ⊢
      exact Signed.pair_bar_of_one _ (hz.wmono (full.one_le zero_le_one)) k
    rw [← Complex.norm_conj, ← e, cbar_cbar, ← Xr_cbar_of_real R m h hz]
    exact pair_le_Xr D R (hz.cbar (.full _)) hy
  exact (le hx).antisymm (by simpa only [cbar_cbar] using le (hx.cbar .one))

end

variable [Request] [Design] [Scene] [Kit] [KitBasic] [JointAPI]

public theorem path_cbarMat : Ev (cbarMat opPath = opPath) :=
  KitBasic.h_bar.mono fun h => by
    rw [opPath, map_sub, h]
    congr 1
    joint_norm
    exact cjoint_congr fun _ _ _ _ _ => by
      simp only [map_mul, tau_neg, Sense.val_neg, Complex.ofReal_neg, neg_mul_neg,
        Complex.conj_ofReal]

variable [BaseAPI] [GraphAPI]

omit [KitBasic] [JointAPI] [BaseAPI] in
theorem maps : Ev (MMaps (full 1) 1 opPath) := by
  simpa only [zero_add, Lane.wt_F, SobWt.zero] using (shift_path.bound 0).maps

public theorem Xgraph_cbar :
    Ev (∀ R x, Fits (full 1) x → Xgraph opPath R (cbar x) = Xgraph opPath R x) :=
  (maps.and path_cbarMat).mono fun h R _ => Xgraph_cbar_of_real R h.1 h.2

public theorem Xr_cbar :
    Ev (∀ R x, Fits (full 1) x → Xr opPath R (cbar x) = Xr opPath R x) :=
  (maps.and path_cbarMat).mono fun h R _ => Xr_cbar_of_real R h.1 h.2

public theorem XdualR_cbar :
    Ev (∀ R x, Fits 1 x → XdualR opPath R (cbar x) = XdualR opPath R x) :=
  (maps.and path_cbarMat).mono fun h R _ => XdualR_cbar_of_real R h.1 h.2

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
